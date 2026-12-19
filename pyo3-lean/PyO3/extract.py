"""Translate typed Python expressions and exception handlers into shared Lean terms."""

from __future__ import annotations

import ast
import json
import sys
from pathlib import Path

type Term = dict[str, object] | str


def node(kind: str, **fields: object) -> Term:
    return {kind: fields}


def var(name: str) -> Term:
    return node("var", name=name)


def external(name: str) -> Term:
    return node("external", name=name)


def primitive(name: str) -> Term:
    return node("builtin", name=name)


def apply(head: Term, *args: Term) -> Term:
    for arg in args:
        head = node("app", f=head, x=arg)
    return head


def bind(name: str, value: Term, body: Term) -> Term:
    return node("letE", name=name, value=value, body=body)


def lexical(block: list[ast.stmt]) -> list[ast.stmt]:
    """Look in conditional suites without crossing another lexical scope."""
    result: list[ast.stmt] = []
    for stmt in block:
        if isinstance(stmt, ast.If):
            result.extend(lexical(stmt.body))
            result.extend(lexical(stmt.orelse))
        else:
            result.append(stmt)
    return result


def function(tree: ast.Module, selector: str) -> ast.FunctionDef:
    definition: ast.FunctionDef | ast.ClassDef | None = None
    body = tree.body
    for part in selector.split("."):
        candidates = [
            item
            for item in lexical(body)
            if isinstance(item, (ast.FunctionDef, ast.ClassDef)) and item.name == part
        ]
        if len(candidates) != 1:
            raise ValueError(f"expected a unique definition of {part}")
        (definition,) = candidates
        body = definition.body
    if not isinstance(definition, ast.FunctionDef):
        raise TypeError("expected a function")
    return definition


def unsupported(item: ast.stmt | ast.expr | ast.excepthandler) -> ValueError:
    return ValueError(
        f"unsupported Python at line {item.lineno} ({type(item).__name__})"
    )


OPERATORS: dict[type[ast.operator | ast.cmpop], str] = {
    ast.Add: "add",
    ast.Sub: "sub",
    ast.Mult: "mul",
    ast.Div: "div",
    ast.Eq: "eq",
    ast.NotEq: "ne",
    ast.Lt: "lt",
    ast.LtE: "le",
    ast.Gt: "gt",
    ast.GtE: "ge",
}


class Lower:
    """Pure local computations with explicit contracts for calls and effects."""

    def __init__(self, fn: ast.FunctionDef) -> None:
        if any(
            not isinstance(d, ast.Name)
            or d.id not in {"staticmethod", "classmethod", "property"}
            for d in fn.decorator_list
        ):
            raise unsupported(fn)
        args = fn.args
        self.params = [a.arg for a in args.posonlyargs + args.args]
        if args.vararg:
            self.params.append(args.vararg.arg)
        self.params.extend(a.arg for a in args.kwonlyargs)
        if args.kwarg:
            self.params.append(args.kwarg.arg)
        self.receiver = self.params[0] if self.params else ""
        self.locals = set(self.params) | {
            x.id
            for x in ast.walk(fn)
            if isinstance(x, ast.Name) and isinstance(x.ctx, ast.Store)
        }

    def expr(self, x: ast.expr) -> Term:
        match x:
            case ast.Name(id=n):
                return var(n) if n in self.locals else external("global_" + n)
            case ast.Constant(value=None):
                return primitive("none")
            case ast.Constant(value=bool(b)):
                return primitive("truth" if b else "falsehood")
            case ast.Constant(value=str(s)):
                return node("text", value=s)
            case ast.JoinedStr(values=parts):
                text = node("text", value="")
                for part in parts:
                    match part:
                        case ast.Constant(value=str()):
                            piece = self.expr(part)
                        case ast.FormattedValue(
                            value=v, conversion=conversion, format_spec=None
                        ) if conversion == ord("r"):
                            piece = apply(external("reprText"), self.expr(v))
                        case ast.FormattedValue(
                            value=v, conversion=-1, format_spec=None
                        ):
                            piece = apply(external("formatText"), self.expr(v))
                        case _:
                            raise unsupported(part)
                    text = apply(external("appendText"), text, piece)
                return text
            case ast.Constant(value=int(n)):
                return node("scalarInteger", value=n)
            case ast.Constant(value=float(v)):
                n, d = v.as_integer_ratio()
                return apply(
                    primitive("div"),
                    node("scalarInteger", value=n),
                    node("scalarInteger", value=d),
                )
            case ast.Attribute(value=obj, attr=n):
                return apply(external("field_" + n), self.expr(obj))
            case ast.Call(func=fn, args=args, keywords=kw):
                prefix: list[Term] = []
                if isinstance(fn, ast.Name):
                    head = (
                        var(fn.id)
                        if fn.id in self.locals
                        else external("call_" + fn.id)
                    )
                elif isinstance(fn, ast.Attribute):
                    head = external("method_" + fn.attr)
                    prefix.append(self.expr(fn.value))
                elif isinstance(fn, (ast.Call, ast.BoolOp)):
                    head = self.expr(fn)
                else:
                    raise unsupported(fn)
                if len(kw) == 1 and kw[0].arg is None:
                    return apply(
                        external("unpackKeywords"),
                        head,
                        *prefix,
                        *(self.expr(a) for a in args),
                        self.expr(kw[0].value),
                    )
                if kw:
                    if any(k.arg is None for k in kw):
                        raise unsupported(x)
                    head = apply(
                        external("keywords_" + "_".join(str(k.arg) for k in kw)), head
                    )
                values = [self.expr(a) for a in args] + [self.expr(k.value) for k in kw]
                return apply(head, *(prefix + values or [primitive("unit")]))
            case ast.Starred(value=v):
                return apply(external("spread"), self.expr(v))
            case ast.UnaryOp(op=ast.Not(), operand=v):
                return apply(primitive("not"), self.expr(v))
            case ast.UnaryOp(op=ast.USub(), operand=v):
                return apply(primitive("neg"), self.expr(v))
            case ast.BoolOp(op=op, values=operands):
                op_name = "andThen" if isinstance(op, ast.And) else "orElse"
                term = self.expr(operands[-1])
                for operand in reversed(operands[:-1]):
                    term = apply(
                        external(op_name),
                        self.expr(operand),
                        node("lam", name="#unit", body=term),
                    )
                return term
            case ast.IfExp(test=t, body=a, orelse=ast.Constant(value=None)):
                return node(
                    "ite",
                    test=self.expr(t),
                    yes=apply(primitive("some"), self.expr(a)),
                    no=primitive("none"),
                )
            case ast.IfExp(test=t, body=a, orelse=b):
                return node("ite", test=self.expr(t), yes=self.expr(a), no=self.expr(b))
            case ast.BinOp(left=a, op=ast.BitOr(), right=b):
                return apply(external("bitOr"), self.expr(a), self.expr(b))
            case ast.BinOp(left=a, op=ast.Pow(), right=b):
                return apply(external("power"), self.expr(a), self.expr(b))
            case ast.Compare(
                left=a,
                ops=[ast.Is() | ast.IsNot()],
                comparators=[ast.Constant(value=None)],
            ):
                test = apply(external("isNone"), self.expr(a))
                return (
                    apply(primitive("not"), test)
                    if isinstance(x.ops[0], ast.IsNot)
                    else test
                )
            case ast.Compare(
                left=a,
                ops=[ast.Is() | ast.IsNot() | ast.In() | ast.NotIn()],
                comparators=[b],
            ):
                op = x.ops[0]
                name = (
                    "contains" if isinstance(op, (ast.In, ast.NotIn)) else "identical"
                )
                test = apply(external(name), self.expr(a), self.expr(b))
                return (
                    apply(primitive("not"), test)
                    if isinstance(op, (ast.NotIn, ast.IsNot))
                    else test
                )
            case (
                ast.Compare(left=a, ops=[op], comparators=[b])
                | ast.BinOp(left=a, op=op, right=b)
            ):
                if type(op) not in OPERATORS:
                    raise unsupported(x)
                return apply(primitive(OPERATORS[type(op)]), self.expr(a), self.expr(b))
            case ast.Dict(keys=[]):
                return external("emptyDict")
            case ast.List(elts=[]):
                return external("emptyList")
            case ast.ListComp(
                elt=elt,
                generators=[
                    ast.comprehension(
                        target=ast.Name(id=item), iter=xs, ifs=[], is_async=0
                    )
                ],
            ):
                return apply(
                    external("listMap"),
                    self.expr(xs),
                    node("lam", name=item, body=self.expr(elt)),
                )
            case ast.Subscript(value=obj, slice=index):
                return apply(external("index"), self.expr(obj), self.expr(index))
            case ast.Tuple(elts=[a]):
                return apply(primitive("singletonTuple"), self.expr(a))
            case ast.Tuple(elts=[a, b]):
                return apply(primitive("pair"), self.expr(a), self.expr(b))
            case _:
                raise unsupported(x)

    def statements(self, block: list[ast.stmt], catching: bool = False) -> Term:
        if not block:
            raise ValueError("expected an explicit return")
        stmt, *rest = block
        match stmt:
            case ast.Import(names=[module]) | ast.ImportFrom(names=[module], level=0):
                path = (
                    stmt.module + "."
                    if isinstance(stmt, ast.ImportFrom) and stmt.module
                    else ""
                ) + module.name
                if any(not p.isidentifier() for p in path.split(".")) or (
                    isinstance(stmt, ast.Import) and "." in path and not module.asname
                ):
                    raise unsupported(stmt)
                name = module.asname or module.name
                self.locals.add(name)
                return bind(
                    name,
                    external("import_" + path.replace(".", "_")),
                    self.statements(rest, catching),
                )
            case ast.Try(
                body=[ast.Import(names=[module]) as imp, *suite],
                handlers=[
                    ast.ExceptHandler(
                        type=ast.Name(id="ImportError"), name=None, body=[ast.Pass()]
                    )
                ],
                orelse=[],
                finalbody=[],
            ):
                fallback = self.statements(rest, catching)
                return node(
                    "ite",
                    test=external("available_" + module.name.replace(".", "_")),
                    yes=self.statements([imp, *suite, *rest], catching),
                    no=fallback,
                )
            case ast.Assign(
                targets=[ast.Subscript(value=receiver, slice=index)], value=rhs
            ) if not rest:
                # The RHS is evaluated before the target in Python assignment.
                return bind(
                    "#rhs",
                    self.expr(rhs),
                    apply(
                        external("setItem"),
                        var("#rhs"),
                        self.expr(receiver),
                        self.expr(index),
                    ),
                )
            case ast.Return(value=None):
                return apply(primitive("ok"), primitive("unit"))
            case ast.Expr(value=ast.Call() as call) if (
                not rest or isinstance(rest[0], ast.Return) and rest[0].value is None
            ):
                # The call can raise even when the caller ignores its result.
                return apply(
                    primitive("bindResult"),
                    self.expr(call),
                    node(
                        "lam",
                        name="#ignored",
                        body=apply(primitive("ok"), primitive("unit")),
                    ),
                )
            case ast.Return(value=v) if v is not None:
                return self.expr(v)
            case ast.Raise(exc=None, cause=None) if catching:
                return apply(primitive("err"), var("#raised"))
            case ast.Raise(exc=v, cause=None) if v is not None:
                return apply(primitive("err"), self.expr(v))
            case (
                ast.Assign(targets=[ast.Name(id=n)], value=v)
                | ast.AnnAssign(target=ast.Name(id=n), value=v)
            ) if v is not None:
                return bind(n, self.expr(v), self.statements(rest, catching))
            case ast.Assign(targets=[ast.Tuple(elts=items)], value=v) if (
                len(items) >= 2
            ):
                # The typed interface represents fixed tuples by nested products.
                values: list[tuple[str, Term]] = []
                tail = var("#tuple")
                for position, item in enumerate(items):
                    if not isinstance(item, ast.Name):
                        raise unsupported(item)
                    last = position + 1 == len(items)
                    values.append(
                        (item.id, tail if last else apply(primitive("fst"), tail))
                    )
                    tail = apply(primitive("snd"), tail)
                body = self.statements(rest, catching)
                for name, value in reversed(values):
                    body = bind(name, value, body)
                return bind("#tuple", self.expr(v), body)
            case ast.If(test=t, body=yes, orelse=no):
                return node(
                    "ite",
                    test=self.expr(t),
                    yes=self.statements(yes + rest, catching),
                    no=self.statements(no + rest, catching),
                )
            case ast.Try(
                body=[ast.AnnAssign(target=ast.Name(id=name), value=val)],
                handlers=[
                    ast.ExceptHandler(type=ast.Name(id=n), name=None, body=handler)
                ],
                orelse=[],
                finalbody=[],
            ) if val and rest:
                return apply(
                    external("handleThen"),
                    external("exception_" + n),
                    self.expr(val),
                    node("lam", name=name, body=self.statements(rest, catching)),
                    node(
                        "lam",
                        name="#raised",
                        body=self.statements(handler + rest, True),
                    ),
                )
            case ast.Try(
                body=[
                    ast.AnnAssign(target=ast.Name(id=name), value=val),
                    ast.Return(value=ast.Name(id=ret)),
                ],
                handlers=[
                    ast.ExceptHandler(type=ast.Name(id=n), name=None, body=handler)
                ],
                orelse=[],
                finalbody=[],
            ) if not rest and val and name == ret:
                return apply(
                    external("handle"),
                    external("exception_" + n),
                    self.expr(val),
                    node("lam", name="#raised", body=self.statements(handler, True)),
                )
            case ast.Try(
                body=[ast.Return(value=v)],
                handlers=[
                    ast.ExceptHandler(type=ast.Name(id=n), name=None, body=handler)
                ],
                orelse=[],
                finalbody=[],
            ) if not rest and v:
                return apply(
                    external("handle"),
                    external("exception_" + n),
                    self.expr(v),
                    node("lam", name="#raised", body=self.statements(handler, True)),
                )
            case ast.For(
                target=ast.Name(id=item),
                iter=items,
                body=[ast.Assign(targets=[ast.Name(id=acc)], value=update)],
                orelse=[],
            ) if acc in self.params and item != acc:
                # The iteration target remains bound on loop exit in Python.
                # This lowering only carries the accumulator across the loop.
                if any(
                    isinstance(n, ast.Name) and n.id == item
                    for later in rest
                    for n in ast.walk(later)
                ):
                    raise unsupported(stmt)
                step = node(
                    "lam",
                    name=acc,
                    body=node("lam", name=item, body=self.expr(update)),
                )
                return bind(
                    acc,
                    apply(primitive("fold"), step, var(acc), self.expr(items)),
                    self.statements(rest, catching),
                )
            case ast.For(
                target=ast.Name(id=item),
                iter=items,
                body=[
                    ast.Assign(targets=[ast.Name(id=name)], value=value),
                    ast.If(test=condition, body=[ast.Return(value=ret)], orelse=[]),
                ],
                orelse=[],
            ) if ret is not None:
                step = bind(
                    name,
                    self.expr(value),
                    node(
                        "ite",
                        test=self.expr(condition),
                        yes=apply(primitive("some"), self.expr(ret)),
                        no=primitive("none"),
                    ),
                )
                return apply(
                    external("firstReturn"),
                    self.expr(items),
                    node("lam", name=item, body=step),
                    node("lam", name="#unit", body=self.statements(rest, catching)),
                )
            case ast.With(
                items=[ast.withitem(context_expr=ctx, optional_vars=None)], body=body
            ):
                return apply(
                    external("within"),
                    self.expr(ctx),
                    node("lam", name="#scope", body=self.statements(body, catching)),
                )
            case _:
                raise unsupported(stmt)

    def list_step(self, block: list[ast.stmt], acc: str) -> Term:
        """A local, unaliased list and a pure suite with explicit failure."""
        if not block:
            return apply(primitive("ok"), var(acc))
        stmt, *rest = block
        match stmt:
            case ast.If(test=t, body=yes, orelse=no):
                return node(
                    "ite",
                    test=self.expr(t),
                    yes=self.list_step(yes + rest, acc),
                    no=self.list_step(no + rest, acc),
                )
            case ast.Continue():
                return apply(primitive("ok"), var(acc))
            case ast.Raise(exc=v, cause=None) if v is not None:
                return apply(primitive("err"), self.expr(v))
            case (
                ast.Assign(targets=[ast.Name(id=name)], value=v)
                | ast.AnnAssign(target=ast.Name(id=name), value=v)
            ) if name not in {acc, self.receiver} and v is not None:
                if any(isinstance(n, ast.Name) and n.id == acc for n in ast.walk(v)):
                    raise unsupported(stmt)
                return bind(name, self.expr(v), self.list_step(rest, acc))
            case ast.Expr(
                value=ast.Call(
                    func=ast.Attribute(value=ast.Name(id=name), attr="append"),
                    args=[x],
                    keywords=[],
                )
            ) if name == acc:
                update = apply(primitive("push"), var(acc), self.expr(x))
                return bind(acc, update, self.list_step(rest, acc))
            case _:
                raise unsupported(stmt)

    def state(self, block: list[ast.stmt]) -> Term:
        """Sequence fallible calls with infallible direct writes to the receiver."""
        if not block:
            return apply(
                primitive("pair"),
                apply(primitive("ok"), primitive("unit")),
                var(self.receiver),
            )
        stmt, *rest = block
        match stmt:
            case ast.Return(value=v) if v is not None:
                return apply(
                    primitive("pair"),
                    apply(primitive("ok"), self.expr(v)),
                    var(self.receiver),
                )
            case ast.If(test=t, body=yes, orelse=no):
                return node(
                    "ite",
                    test=self.expr(t),
                    yes=self.state(yes + rest),
                    no=self.state(no + rest),
                )
            case ast.For(target=ast.Name(id=item), iter=items, body=body, orelse=[]):
                # Only a final store of the fresh local list can escape the loop.
                match rest:
                    case [
                        ast.Assign(
                            targets=[ast.Attribute(value=ast.Name(id=target))],
                            value=ast.Name(id=acc),
                        )
                    ] if target == self.receiver and acc not in {item, self.receiver}:
                        pass
                    case _:
                        raise unsupported(stmt)
                step = node(
                    "lam",
                    name=acc,
                    body=node("lam", name=item, body=self.list_step(body, acc)),
                )
                fold = apply(primitive("foldM"), step, var(acc), self.expr(items))
                return apply(
                    primitive("bindStateResult"),
                    apply(primitive("pair"), fold, var(self.receiver)),
                    node(
                        "lam",
                        name=acc,
                        body=node("lam", name=self.receiver, body=self.state(rest)),
                    ),
                )
            case _:
                pass
        tail = self.state(rest)
        match stmt:
            case ast.Assign(targets=[ast.Name(id=name)], value=value) if (
                name != self.receiver
            ):
                if not isinstance(value, ast.Call):
                    return bind(name, self.expr(value), tail)
            case ast.Assign(
                targets=[ast.Attribute(value=ast.Name(id=target), attr=field)],
                value=value,
            ) if target == self.receiver:
                name = "#result"
                call = isinstance(value, ast.Call)
                rhs = var(name) if call else self.expr(value)
                tail = bind(
                    self.receiver,
                    apply(external("set_" + field), var(self.receiver), rhs),
                    tail,
                )
                if not call:
                    return tail
            case _:
                raise unsupported(stmt)
        return apply(
            primitive("bindStateResult"),
            apply(primitive("pair"), self.expr(value), var(self.receiver)),
            node("lam", name=name, body=node("lam", name=self.receiver, body=tail)),
        )

    def lower(self, fn: ast.FunctionDef, state: bool = False) -> Term:
        body = fn.body[1:] if ast.get_docstring(fn) is not None else fn.body
        if state:
            if not self.receiver:
                raise unsupported(fn)
            if any(isinstance(s, ast.For) for s in ast.walk(fn)):
                match body:
                    case [
                        ast.Assign(
                            targets=[ast.Name(id=acc)],
                            value=ast.Call(
                                func=ast.Name(id="list"), args=[_], keywords=[]
                            ),
                        ),
                        ast.For(iter=ast.Name(id=items)),
                        ast.Assign(value=ast.Name(id=out)),
                    ] if (
                        acc == out
                        and acc not in self.params
                        and items in self.params
                        and "list" not in self.locals
                    ):
                        pass
                    case _:
                        raise unsupported(fn)
        result = self.state(body) if state else self.statements(body)
        for name in reversed(self.params):
            result = node("lam", name=name, body=result)
        return result


def protected_call(fn: ast.FunctionDef) -> Term:
    """Select the single guarded positional call and retain its source argument order."""
    (guard,) = [x for x in fn.body if isinstance(x, ast.Try)]
    match guard.body:
        case [
            ast.Return(
                value=ast.Call(
                    func=ast.Name(id=n),
                    args=[ast.Name(id=a), ast.Name(id=b)],
                    keywords=[],
                )
            )
        ]:
            return node(
                "invoke",
                name=n,
                args=node(
                    "concatLists",
                    left=node("singleton", value=var(a)),
                    right=node("singleton", value=var(b)),
                ),
            )
        case _:
            raise unsupported(guard)


def dispatch(tree: ast.Module, name: str) -> list[str]:
    """Read the saved native method and the module-level replacement in source order."""
    bindings: list[list[str]] = []
    for stmt in tree.body:
        match stmt:
            case ast.Assign(
                targets=[ast.Name(id=saved)],
                value=ast.Attribute(value=ast.Name(id=owner), attr=attr),
            ) if saved == name:
                bindings.append([owner, attr])
            case ast.Assign(
                targets=[ast.Attribute(value=ast.Name(id=owner), attr=attr)],
                value=ast.Name(id=wrapper),
            ) if bindings and bindings[0] == [owner, attr]:
                bindings.append([wrapper])
            case _:
                continue
    (receiver, method), (wrapper,) = bindings
    return [receiver, method, wrapper]


def bindings(tree: ast.Module) -> list[list[str]]:
    """List explicit module imports and assignments of named objects."""
    rows: list[list[str]] = []
    for stmt in tree.body:
        match stmt:
            case ast.ImportFrom(module=str(module), names=names, level=0):
                rows.extend(
                    ["import", module, item.name, item.asname or item.name]
                    for item in names
                )
            case ast.Assign(
                targets=[ast.Attribute(value=ast.Name(id=owner), attr=name)],
                value=ast.Name(id=value),
            ):
                rows.append(["set", owner, name, value])
            case ast.Assign(targets=[ast.Name(id=name)], value=ast.Name(id=value)):
                rows.append(["alias", name, value])
            case _:
                continue
    return rows


def main() -> None:
    """Lower one selected body without importing or executing the application."""
    mode, path, selector = sys.argv[1:]
    selector, _, captured = selector.partition("@")
    tree = ast.parse(Path(path).read_text(encoding="utf-8"), filename=path)
    result: object
    if mode == "bindings":
        result = bindings(tree)
    elif mode == "dispatch":
        result = dispatch(tree, selector)
    else:
        fn = function(tree, selector)
        lower = Lower(fn)
        if captured:
            for n in reversed(captured.split(",")):
                if n in lower.locals or not n.isidentifier():
                    raise unsupported(fn)
                lower.params.insert(0, n)
                lower.locals.add(n)
        result = (
            protected_call(fn) if mode == "call" else lower.lower(fn, mode == "state")
        )
    json.dump(result, sys.stdout)


if __name__ == "__main__":
    main()
