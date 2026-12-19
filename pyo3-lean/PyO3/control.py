"""Lower Python suites to source-located control flow with explicit operations."""

from __future__ import annotations

import ast
import json
import sys
from copy import copy
from pathlib import Path

type Node = str | dict[str, object]


def cmd(tag: str, **fields: object) -> Node:
    return {tag: fields} if fields else tag


def seq(left: Node, right: Node) -> Node:
    if left == "skip":
        return right
    if right == "skip":
        return left
    return cmd("seq", first=left, rest=right)


def dotted(x: ast.AST) -> str:
    if isinstance(x, ast.Name):
        return x.id
    if isinstance(x, ast.Attribute):
        return f"{dotted(x.value)}.{x.attr}"
    if isinstance(x, ast.Subscript):
        return f"{dotted(x.value)}[]"
    if isinstance(x, ast.Call):
        return f"{dotted(x.func)}()"
    return "?"


def binding(x: ast.AST) -> tuple[str, str, list[str]]:
    """Expose the assignment and immediate call arguments without executing code."""
    dest = ""
    if isinstance(x, ast.Assign) and len(x.targets) == 1:
        dest, x = dotted(x.targets[0]), x.value
    elif isinstance(x, ast.AnnAssign) and x.value is not None:
        dest, x = dotted(x.target), x.value
    elif isinstance(x, (ast.Expr, ast.Return)) and x.value is not None:
        x = x.value
    if isinstance(x, ast.Call):
        args = [
            "*" + dotted(arg.value) if isinstance(arg, ast.Starred) else dotted(arg)
            for arg in x.args
        ]
        args += [(kw.arg or "**") + "=" + dotted(kw.value) for kw in x.keywords]
        return dest, dotted(x), args
    return dest, dotted(x), []


def chain(plans: list[Node]) -> Node:
    if not plans:
        return "empty"
    end = plans[-1]
    for first in reversed(plans[:-1]):
        end = cmd("seq", first=first, rest=end)
    return end


def operation(label: str, *args: Node) -> Node:
    return cmd("op", label=label, args=chain(list(args)))


def location(x: ast.expr) -> Node:
    """Evaluate target addresses after the right hand side."""
    match x:
        case ast.Name():
            return "empty"
        case ast.Attribute(value=v):
            return expression(v)
        case ast.Subscript(value=v, slice=i):
            return chain([expression(v), expression(i)])
        case ast.Tuple() | ast.List():
            # Unpacking may interleave writes and address calculations. The
            # store contract owns them and may not hide a nested call.
            if not any(isinstance(n, ast.Call) for n in ast.walk(x)):
                return "empty"
        case ast.Starred(value=v):
            return location(v)
        case _:
            pass
    raise ValueError(f"unsupported target at {x.lineno}")


def expression(x: ast.expr | None) -> Node:
    match x:
        case None:
            return "empty"
        case ast.Name(id=n):
            return operation("read " + n)
        case ast.Constant(value=v):
            return operation("literal " + repr(v))
        case ast.Attribute(value=v, attr=k):
            return operation("attribute " + k, expression(v))
        case ast.Call(func=f, args=pos, keywords=kw):
            name = f.attr if isinstance(f, ast.Attribute) else ""
            site = {
                "name": name,
                "positional": len(pos),
                "line": x.lineno,
                "plain": not kw and not any(isinstance(v, ast.Starred) for v in pos),
            }
            args = [expression(v) for v in pos]
            args.extend(
                operation("keyword " + (k.arg or "**"), expression(k.value)) for k in kw
            )
            return cmd("call", site=site, callee=expression(f), args=chain(args))
        case ast.Starred(value=v):
            return operation("starred", expression(v))
        case ast.Subscript(value=v, slice=i):
            return operation("getitem", expression(v), expression(i))
        case ast.Slice(lower=l, upper=u, step=s):
            return operation(
                "slice",
                *(
                    expression(k) if k is not None else operation("literal None")
                    for k in (l, u, s)
                ),
            )
        case ast.IfExp(test=t, body=yes, orelse=no):
            return cmd(
                "choose", test=expression(t), yes=expression(yes), no=expression(no)
            )
        case ast.BoolOp(op=op, values=vs):
            result = expression(vs[-1])
            for v in reversed(vs[:-1]):
                result = cmd(
                    "logical",
                    conj=isinstance(op, ast.And),
                    test=expression(v),
                    rest=result,
                )
            return result
        case (
            ast.BinOp(left=a, op=op, right=b)
            | ast.Compare(left=a, ops=[op], comparators=[b])
        ):
            return operation(type(op).__name__, expression(a), expression(b))
        case ast.UnaryOp(op=op, operand=v):
            return operation(type(op).__name__, expression(v))
        case ast.Tuple(elts=vs) | ast.List(elts=vs) | ast.JoinedStr(values=vs):
            return operation(type(x).__name__, *(expression(v) for v in vs))
        case ast.FormattedValue(value=v, conversion=c, format_spec=spec):
            return operation("format " + str(c), expression(v), expression(spec))
        case ast.Dict(keys=ks, values=vs) if None not in ks:
            return operation(
                "dict",
                *(expression(v) for pair in zip(ks, vs, strict=True) for v in pair),
            )
        case ast.Lambda(args=a, body=b):
            return cmd(
                "scope",
                kind="lambda " + ast.dump(a),
                setup=chain([expression(d) for d in [*a.defaults, *a.kw_defaults]]),
                body=expression(b),
            )
        case (
            ast.ListComp(elt=v, generators=[g])
            | ast.SetComp(elt=v, generators=[g])
            | ast.GeneratorExp(elt=v, generators=[g])
        ) if not g.is_async:
            body = expression(v)
            for cond in reversed(g.ifs):
                body = cmd("choose", test=expression(cond), yes=body, no="empty")
            return cmd(
                "scope",
                kind=type(x).__name__ + " " + ast.dump(g.target),
                setup=expression(g.iter),
                body=body,
            )
        case _:
            raise ValueError(
                f"unsupported expression at {x.lineno}: {type(x).__name__}"
            )


def inputs(kind: str, x: ast.AST) -> Node:
    """Expression evaluations required before the statement-specific operation."""
    if kind in {"bindError", "clearError", "exitManager", "advance", "bindEnter"}:
        return "empty"
    match x:
        case ast.Yield(value=v) | ast.Expr(value=v) | ast.Return(value=v):
            return expression(v)
        case ast.Raise(exc=v, cause=c):
            return chain([expression(v), expression(c)])
        case ast.Assign(targets=targets, value=v):
            if len(targets) > 1 and any(location(t) != "empty" for t in targets):
                raise ValueError(f"multiple effectful targets at {x.lineno}")
            return chain([expression(v), *(location(t) for t in targets)])
        case ast.AnnAssign(target=t, value=v) if v is not None:
            return chain([expression(v), location(t)])
        case ast.AugAssign(target=t, value=v):
            return chain([expression(t), expression(v)])
        case ast.Delete(targets=[t]):
            return location(t)
        case ast.Assert(test=t, msg=m):
            return cmd(
                "choose",
                test=expression(t),
                yes=operation("assert pass"),
                no=operation("assert fail", expression(m)),
            )
        case ast.Import() | ast.ImportFrom():
            return "empty"
        case ast.FunctionDef(args=a, decorator_list=ds):
            return chain([expression(e) for e in [*ds, *a.defaults, *a.kw_defaults]])
        case ast.expr():
            return expression(x)
        case _:
            raise ValueError(f"unsupported operation: {ast.dump(x)}")


def action(kind: str, x: ast.stmt | ast.expr, name: str = "") -> dict[str, object]:
    """Retain the complete operation for primitive interpretations."""
    nodes = list(ast.walk(x))
    dest, rhs, args = binding(x)
    return {
        "dest": dest,
        "rhs": rhs,
        "arguments": args,
        "kind": kind,
        "line": x.lineno,
        "detail": ast.dump(x, include_attributes=False),
        "inputs": inputs(kind, x),
        "name": name,
        "targets": [
            dotted(n)
            for n in nodes
            if isinstance(n, (ast.Attribute, ast.Subscript))
            and isinstance(n.ctx, (ast.Store, ast.Del))
        ],
        "calls": [dotted(n.func) for n in nodes if isinstance(n, ast.Call)],
    }


def atom(kind: str, x: ast.stmt | ast.expr, name: str = "") -> Node:
    return cmd("atom", op=action(kind, x, name))


def block(stmts: list[ast.stmt]) -> Node:
    code: Node = "skip"
    for s in reversed(stmts):
        code = seq(statement(s), code)
    return code


def statement(s: ast.stmt) -> Node:
    match s:
        case ast.If():
            return cmd(
                "branch",
                test=action("test", s.test),
                yes=block(s.body),
                no=block(s.orelse),
            )
        case ast.While():
            return cmd(
                "loop",
                test=action("test", s.test),
                body=block(s.body),
                other=block(s.orelse),
            )
        case ast.For():
            init = atom("iterate", s.iter, str(s.lineno))
            return seq(
                init,
                cmd(
                    "loop",
                    test=action("advance", s.target, str(s.lineno)),
                    body=block(s.body),
                    other=block(s.orelse),
                ),
            )
        case ast.Try():
            body = block(s.body)
            if s.handlers:
                handlers: Node = "rethrow"
                for h in reversed(s.handlers):
                    selected = block(h.body)
                    if h.name is not None:
                        if h.type is None:
                            raise ValueError("a bare handler cannot bind an exception")
                        selected = seq(
                            atom("bindError", h.type, h.name),
                            cmd(
                                "cleanup",
                                body=selected,
                                finalizer=atom("clearError", h.type, h.name),
                            ),
                        )
                    if h.type is not None:
                        handlers = cmd(
                            "branch",
                            test=action("matches", h.type),
                            yes=selected,
                            no=handlers,
                        )
                    else:
                        handlers = selected
                body = cmd(
                    "protect", body=body, handler=handlers, other=block(s.orelse)
                )
            if s.finalbody:
                body = cmd("cleanup", body=body, finalizer=block(s.finalbody))
            return body
        case ast.With():
            body = block(s.body)
            for item in reversed(s.items):
                ctx = item.context_expr
                if item.optional_vars:
                    body = seq(atom("bindEnter", item.optional_vars), body)
                body = seq(
                    atom("enter", ctx),
                    cmd("managed", body=body, leave=action("exitManager", ctx)),
                )
            return body
        case ast.Break():
            return "stop"
        case ast.Continue():
            return "again"
        case ast.Pass() | ast.Global():
            return "skip"
        case ast.Return():
            return atom("returnValue", s, dotted(s.value) if s.value else "None")
        case ast.Raise(exc=None):
            return "rethrow"
        case ast.Raise(exc=ast.expr() as exc):
            return atom("raiseError", s, dotted(exc))
        case ast.FunctionDef():
            # Only defaults, decorators and definition-time work run in this scope.
            definition = copy(s)
            definition.body = []
            return atom("define", definition, s.name)
        case ast.Expr(value=ast.Yield()):
            return atom("suspend", s.value)
        case ast.AugAssign(op=op, target=target):
            return atom("execute", s, type(op).__name__ + " " + dotted(target))
        case (
            ast.Assign()
            | ast.AnnAssign()
            | ast.Delete()
            | ast.Import()
            | ast.ImportFrom()
            | ast.Expr()
            | ast.Assert()
        ):
            return atom("execute", s)
        case _:
            raise ValueError(
                f"unsupported control flow at {s.lineno}: {type(s).__name__}"
            )


class Reader(ast.NodeVisitor):
    """Select all lexical definitions, keeping nested bodies separate."""

    def __init__(self) -> None:
        self.stack: list[str] = []
        self.rows: list[dict[str, object]] = []

    def visit_ClassDef(self, node: ast.ClassDef) -> None:
        self.stack.append(node.name)
        self.generic_visit(node)
        self.stack.pop()

    def visit_AsyncFunctionDef(self, node: ast.AsyncFunctionDef) -> None:
        raise ValueError("asynchronous functions are unsupported")

    def visit_FunctionDef(self, node: ast.FunctionDef) -> None:
        self.stack.append(node.name)
        stmts = (
            node.body[1:]
            if ast.get_docstring(node, clean=False) is not None
            else node.body
        )
        self.rows.append(
            {"name": ".".join(self.stack), "line": node.lineno, "code": block(stmts)}
        )
        self.generic_visit(node)
        self.stack.pop()


def read(path: Path) -> list[dict[str, object]]:
    """Read each definition from a single source file in lexical order."""
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    reader = Reader()
    reader.visit(tree)
    return reader.rows


if __name__ == "__main__":
    json.dump(read(Path(sys.argv[1])), sys.stdout)
