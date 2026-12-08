"""Translate CPython AST nodes for a function in the supported fragment to JSON."""

import ast
import copy
import json
from importlib.util import resolve_name
import symtable
import sys
import tokenize
from pathlib import Path


def unsupported(node):
    return ValueError(
        f"unsupported {type(node).__name__} at line {getattr(node, 'lineno', '?')}"
    )


def comprehension(element, generators):
    match generators:
        case [
            ast.comprehension(
                target=ast.Name(id=name),
                iter=ast.Call(
                    func=ast.Name(id="itertools.product") as callee,
                    args=[ast.Starred(value=axes)],
                    keywords=[],
                ),
                ifs=[],
                is_async=0,
            )
        ] if getattr(callee, "resolved_import", False):
            return {
                "productFor": {"name": name, "axes": expr(axes), "body": expr(element)}
            }

        case [
            ast.comprehension(
                target=ast.Tuple(elts=[ast.Name(id=x), ast.Name(id=y)]),
                iter=ast.Call(
                    func=ast.Name(id="zip"),
                    args=[a, b],
                    keywords=[
                        ast.keyword(arg="strict", value=ast.Constant(value=True))
                    ],
                ),
                ifs=[],
                is_async=0,
            )
        ]:
            return {
                "strictZipFor": {
                    "first": x,
                    "second": y,
                    "left": expr(a),
                    "right": expr(b),
                    "body": expr(element),
                }
            }

        case [
            ast.comprehension(
                target=ast.Tuple(elts=[ast.Name(id=x), ast.Name(id=y)]),
                iter=source,
                ifs=[],
                is_async=0,
            )
        ]:
            return {
                "mapPairs": {
                    "first": x,
                    "second": y,
                    "source": expr(source),
                    "body": expr(element),
                }
            }

    if not all(isinstance(g.target, ast.Name) and not g.is_async for g in generators):
        raise unsupported(generators[0])
    # Python evaluates the outer iterable in the enclosing frame. Subsequent
    # iterables can only read comprehension targets that have already been bound.
    targets = {g.target.id for g in generators}
    bound = set()
    for index, generator in enumerate(generators):
        reads = {n.id for n in ast.walk(generator.iter) if isinstance(n, ast.Name)}
        if index and reads & (targets - bound):
            raise unsupported(generator.iter)
        bound.add(generator.target.id)
        for condition in generator.ifs:
            reads = {n.id for n in ast.walk(condition) if isinstance(n, ast.Name)}
            if reads & (targets - bound):
                raise unsupported(condition)
    body = {"singleton": {"value": expr(element)}}
    for generator in reversed(generators):
        for condition in reversed(generator.ifs):
            body = {"ite": {"test": expr(condition), "yes": body, "no": "emptyList"}}
        body = {
            "flatFor": {
                "name": generator.target.id,
                "iter": expr(generator.iter),
                "body": body,
            }
        }
    return body


def sequence_expr(node):  # noqa: PLR0911, PLR0912  # One translation per expression form.
    match node:
        case ast.Call(
            func=ast.Name(id="tuple"),
            args=[ast.GeneratorExp(elt=element, generators=generators)],
            keywords=[],
        ):
            return {"asTuple": {"values": comprehension(element, generators)}}
        case ast.Call(
            func=ast.Name(id="dict"),
            args=[
                ast.Call(
                    func=ast.Name(id="zip"),
                    args=[keys, values],
                    keywords=[
                        ast.keyword(arg="strict", value=ast.Constant(value=True))
                    ],
                )
            ],
            keywords=[],
        ):
            return {"zipDict": {"keys": expr(keys), "values": expr(values)}}
        case ast.List(elts=[head, ast.Starred(value=tail)]):
            return {
                "add": {
                    "left": {"singleton": {"value": expr(head)}},
                    "right": expr(tail),
                }
            }
        case ast.List(elts=[value]):
            return {"singleton": {"value": expr(value)}}
        case ast.List(elts=values):
            return argument_list(map(expr, values))
        case ast.BinOp(left=a, op=ast.Add(), right=b):
            return {"add": {"left": expr(a), "right": expr(b)}}
        case ast.Call(func=ast.Name(id="len"), args=[x], keywords=[]):
            return {"length": {"value": expr(x)}}
        case ast.Call(func=ast.Name(id="range"), args=[x], keywords=[]):
            return {"rangeTo": {"stop": expr(x)}}
        case ast.Call(
            func=ast.Attribute(value=ast.Constant(value=str(sep)), attr="join"),
            args=[ast.GeneratorExp(elt=element, generators=generators)],
            keywords=[],
        ):
            # join exhausts this finite, pure generator in iteration order.
            return {
                "joinStrings": {
                    "separator": sep,
                    "values": comprehension(element, generators),
                }
            }
        case ast.Call(
            func=ast.Attribute(value=ast.Constant(value=str(sep)), attr="join"),
            args=[x],
            keywords=[],
        ):
            return {"joinStrings": {"separator": sep, "values": expr(x)}}
        case ast.ListComp(elt=x, generators=generators):
            return comprehension(x, generators)
        case ast.Call(
            func=ast.Attribute(value=obj, attr=name), args=[arg], keywords=[]
        ):
            return {"methodArg": {"owner": expr(obj), "name": name, "arg": expr(arg)}}
        case ast.Call(
            func=ast.Attribute(value=obj, attr=name), args=[a, b, *rest], keywords=[]
        ):
            return {
                "methodArgs": {
                    "owner": expr(obj),
                    "name": name,
                    "args": argument_list(map(expr, [a, b, *rest])),
                }
            }
        case _:
            raise unsupported(node)


def numeric_expr(node):  # noqa: PLR0911, PLR0912  # One translation per operator.
    match node:
        case ast.UnaryOp(op=ast.Not(), operand=value):
            return {"logicalNot": {"value": expr(value)}}
        case ast.BoolOp(op=ast.And() | ast.Or() as op, values=[*prefix, last]):
            operator = "andOp" if isinstance(op, ast.And) else "orOp"
            result = expr(last)
            for operand in reversed(prefix):
                result = {
                    "boolOp": {"op": operator, "left": expr(operand), "right": result}
                }
            return result
        case ast.BinOp(left=a, op=ast.Mult(), right=b):
            return {"multiply": {"left": expr(a), "right": expr(b)}}
        case ast.BinOp(left=a, op=ast.Mod(), right=b):
            return {"modulo": {"left": expr(a), "right": expr(b)}}
        case ast.BinOp(left=a, op=ast.Div(), right=b):
            return {"divide": {"left": expr(a), "right": expr(b)}}
        case ast.BinOp(left=a, op=ast.Sub(), right=b):
            return {"subtractInt": {"left": expr(a), "right": expr(b)}}
        case ast.BinOp(left=a, op=ast.Pow(), right=b):
            return {"power": {"base": expr(a), "exponent": expr(b)}}
        case ast.Compare(left=a, ops=[ast.LtE() | ast.GtE() as op], comparators=[b]):
            tag = "atMost" if isinstance(op, ast.LtE) else "atLeast"
            return {tag: {"left": expr(a), "right": expr(b)}}
        case ast.BinOp(left=a, op=ast.FloorDiv(), right=b):
            return {"floorDiv": {"left": expr(a), "right": expr(b)}}
        case ast.Compare(left=a, ops=[ast.Lt()], comparators=[b]):
            return {"lessThan": {"left": expr(a), "right": expr(b)}}
        case ast.Compare(left=a, ops=[ast.Gt()], comparators=[b]):
            return {"above": {"left": expr(a), "right": expr(b)}}
        case ast.Compare(left=a, ops=[ast.NotEq()], comparators=[b]):
            return {
                "logicalNot": {"value": {"equals": {"left": expr(a), "right": expr(b)}}}
            }
        case ast.Compare(left=a, ops=[ast.Eq()], comparators=[b]):
            return {"equals": {"left": expr(a), "right": expr(b)}}
        case _:
            return sequence_expr(node)


def formatted_string(parts):
    values = None
    for part in parts:
        match part:
            case ast.Constant(value=str()):
                value = expr(part)
            case ast.FormattedValue(value=v, conversion=-1, format_spec=None):
                value = {"formatValue": {"arg": expr(v)}}
            case _:
                raise unsupported(part)
        singleton = {"singleton": {"value": value}}
        values = (
            singleton
            if values is None
            else {"concatLists": {"left": values, "right": singleton}}
        )
    if values is None:
        return {"stringLit": {"text": ""}}
    return {"joinStrings": {"separator": "", "values": values}}


def table_expr(node):  # noqa: PLR0911  # One translation per supported table expression.
    match node:
        case ast.Dict(keys=keys, values=values):
            table = "emptyTable"
            seen = set()
            for key, value in zip(keys, values, strict=True):
                if (
                    not isinstance(key, ast.Constant)
                    or not isinstance(key.value, str)
                    or key.value in seen
                ):
                    raise unsupported(node)
                seen.add(key.value)
                table = {
                    "tableField": {
                        "previous": table,
                        "key": key.value,
                        "value": expr(value),
                    }
                }
            return table
        case ast.BinOp(
            left=ast.Call(func=ast.Name(id="set"), args=[items], keywords=[]),
            op=ast.Sub(),
            right=ast.Set(elts=[key]),
        ):
            return {"withoutKey": {"collection": expr(items), "key": expr(key)}}
        case ast.DictComp(
            key=ast.Name(id=key),
            value=body,
            generators=[
                ast.comprehension(
                    target=ast.Tuple(elts=[ast.Name(id=i), ast.Name(id=k)]),
                    iter=ast.Call(
                        func=ast.Name(id="enumerate"), args=[values], keywords=[]
                    ),
                    ifs=[],
                    is_async=0,
                )
            ],
        ) if key == k and i != k:
            return {
                "enumeratedTable": {
                    "index": i,
                    "key": k,
                    "values": expr(values),
                    "body": expr(body),
                }
            }
        case ast.DictComp(
            key=ast.Name(id=key),
            value=body,
            generators=[
                ast.comprehension(
                    target=ast.Tuple(elts=[ast.Name(id=k), ast.Name(id=v)]),
                    iter=ast.Call(
                        func=ast.Attribute(value=t, attr="items"), args=[], keywords=[]
                    ),
                    ifs=[],
                    is_async=0,
                )
            ],
        ) if key == k and k != v:
            return {
                "tableItems": {
                    "key": k,
                    "value": v,
                    "table": expr(t),
                    "body": expr(body),
                }
            }
        case ast.DictComp(
            key=ast.Name(id=key),
            value=body,
            generators=[
                ast.comprehension(
                    target=ast.Name(id=name),
                    iter=ast.BinOp(left=a, op=ast.BitOr(), right=b),
                    ifs=[],
                    is_async=0,
                )
            ],
        ) if key == name:
            return {
                "tableFor": {
                    "name": name,
                    "left": expr(a),
                    "right": expr(b),
                    "body": expr(body),
                }
            }
        case ast.Call(func=ast.Attribute(value=d, attr="get"), args=[key], keywords=[]):
            return {
                "dictGet": {"table": expr(d), "key": expr(key), "fallback": "noneLit"}
            }
        case ast.Call(
            func=ast.Attribute(value=d, attr="get"), args=[key, fallback], keywords=[]
        ):
            return {
                "dictGet": {
                    "table": expr(d),
                    "key": expr(key),
                    "fallback": expr(fallback),
                }
            }
        case _:
            return numeric_expr(node)


def argument_list(values):
    result = "emptyList"
    for value in values:
        result = {
            "concatLists": {"left": result, "right": {"singleton": {"value": value}}}
        }
    return result


def object_expr(node):  # noqa: PLR0911  # One translation per expression form.
    match node:
        case ast.Call(
            func=ast.Name(id=name) as callee, args=args, keywords=[first, *rest]
        ) if getattr(callee, "resolved_import", False) or getattr(
            callee, "flow_function", False
        ):
            kws = [first, *rest]
            if any(kw.arg is None for kw in kws):
                raise unsupported(node)
            pairs = [
                {"pair": {"left": expr(ast.Constant(kw.arg)), "right": expr(kw.value)}}
                for kw in kws
            ]
            return {
                "invokeKeywords": {
                    "name": name,
                    "args": argument_list(map(expr, args)),
                    "keywords": argument_list(pairs),
                }
            }
        case ast.Attribute(value=obj, attr=field):
            return {"attribute": {"owner": expr(obj), "field": field}}
        case ast.Call(func=ast.Attribute(value=obj, attr=name), args=[], keywords=[]):
            return {"method": {"owner": expr(obj), "name": name}}
        case ast.Call(
            func=ast.Name(id="isinstance"), args=[x, ast.Name(id=cls)], keywords=[]
        ):
            return {"isInstance": {"value": expr(x), "className": cls}}
        case ast.Call(func=ast.Name(id="str"), args=[x], keywords=[]):
            return {"formatValue": {"arg": expr(x)}}
        case ast.Call(func=ast.Name(id=name) as callee, args=[], keywords=[]) if (
            getattr(callee, "resolved_import", False)
            or getattr(callee, "flow_function", False)
        ):
            return {"invoke": {"name": name, "args": "emptyList"}}
        case ast.Call(
            func=ast.Name(id=name),
            args=[ast.Starred(value=arguments)],
            keywords=[],
        ):
            return {"invoke": {"name": name, "args": expr(arguments)}}
        case ast.Call(func=ast.Name(id=name), args=[first, *rest], keywords=[]) if (
            name not in {"range", "len", "dict", "tuple"}
        ):
            args = {"singleton": {"value": expr(first)}}
            for arg in rest:
                args = {
                    "concatLists": {
                        "left": args,
                        "right": {"singleton": {"value": expr(arg)}},
                    }
                }
            return {"invoke": {"name": name, "args": args}}
        case _:
            return table_expr(node)


def expr(node):  # noqa: PLR0911, PLR0912  # Each supported expression maps to one constructor.
    if getattr(node, "flow_list_display", False):
        return {"listDisplay": {"elements": argument_list(map(expr, node.elts))}}
    match node:
        case ast.Name(id=name) if getattr(node, "flow_import", False):
            return {"importedName": {"name": name}}
        case ast.Name(id=name) if getattr(node, "module_function", False):
            return {"functionRef": {"name": name}}
        case ast.Name(id=name):
            return {"var": {"name": name}}
        case ast.Constant(value=None):
            return "noneLit"
        case ast.Subscript(
            value=a,
            slice=ast.Tuple(elts=[ast.Slice(lower=None, upper=stop, step=None), col]),
        ) if stop is not None:
            return {
                "columnPrefix": {
                    "matrix": expr(a),
                    "stop": expr(stop),
                    "column": expr(col),
                }
            }
        case ast.Subscript(
            value=a, slice=ast.Slice(lower=None, upper=stop, step=None)
        ) if stop is not None:
            return {"sliceTo": {"values": expr(a), "stop": expr(stop)}}
        case ast.Constant(value=b) if type(b) is bool:
            return {"booleanLit": {"value": b}}
        case ast.Constant(value=n) if type(n) is int:
            return {"integer": {"value": n}}
        case ast.UnaryOp(op=ast.USub(), operand=ast.Constant(value=n)) if (
            type(n) is int
        ):
            return {"integer": {"value": -n}}
        case ast.Call(func=ast.Name(id="bool"), args=[], keywords=[]):
            return {"booleanLit": {"value": False}}
        case ast.Call(func=ast.Name(id="bool"), args=[x], keywords=[]):
            return {"toBool": {"value": expr(x)}}
        case ast.Call(func=ast.Name(id="bool")):
            raise unsupported(node)
        case ast.Call(func=ast.Name(id="abs"), args=[x], keywords=[]):
            return {"absolute": {"arg": expr(x)}}
        case ast.Call(func=ast.Name(id="abs")):
            raise unsupported(node)
        case ast.Call(func=ast.Name(id="round"), args=[x], keywords=[]):
            return {"roundInt": {"arg": expr(x)}}
        case ast.Call(func=ast.Name(id="int"), args=[x], keywords=[]):
            return {"truncateInt": {"arg": expr(x)}}
        case ast.Constant(value=str(text)):
            return {"stringLit": {"text": text}}
        case ast.Tuple(elts=[a, b]):
            return {"pair": {"left": expr(a), "right": expr(b)}}
        case ast.Tuple(elts=values):
            return {"asTuple": {"values": argument_list(map(expr, values))}}
        case ast.Call(
            func=ast.Name(id="isinstance"), args=[x, ast.Name(id="str")], keywords=[]
        ):
            return {"isStr": {"arg": expr(x)}}
        case ast.Compare(
            left=k, ops=[ast.In()], comparators=[ast.Set(elts=members)]
        ) if all(
            isinstance(m, ast.Constant) and isinstance(m.value, str) for m in members
        ):
            return {
                "inStringSet": {"key": expr(k), "members": [m.value for m in members]}
            }
        case ast.Compare(
            left=x, ops=[ast.Is()], comparators=[ast.Constant(value=None)]
        ):
            return {"isNone": {"arg": expr(x)}}
        case ast.Compare(
            left=x, ops=[ast.IsNot()], comparators=[ast.Constant(value=None)]
        ):
            return {"logicalNot": {"value": {"isNone": {"arg": expr(x)}}}}
        case ast.Compare(left=a, ops=[ast.Is() | ast.IsNot() as op], comparators=[b]):
            test = {"sameIdentity": {"left": expr(a), "right": expr(b)}}
            return (
                {"logicalNot": {"value": test}} if isinstance(op, ast.IsNot) else test
            )
        case ast.Compare(left=k, ops=[ast.In()], comparators=[d]):
            return {"contains": {"table": expr(d), "key": expr(k)}}
        case ast.Compare(left=k, ops=[ast.NotIn()], comparators=[d]):
            return {"missing": {"key": expr(k), "table": expr(d)}}
        case ast.Constant(value=float(x)):
            n, d = x.as_integer_ratio()
            return {"floatRatio": {"numerator": n, "denominator": d}}
        case ast.List(elts=[]):
            return "emptyList"
        case ast.Subscript(
            value=a, slice=ast.Slice(lower=start, upper=None, step=None)
        ) if start is not None:
            return {"sliceFrom": {"values": expr(a), "start": expr(start)}}
        case ast.Subscript(value=a, slice=ast.Constant(value=i)) if (
            type(i) is int and i == 0
        ):
            return {"first": {"values": expr(a)}}
        case ast.Subscript(
            value=a, slice=ast.UnaryOp(op=ast.USub(), operand=ast.Constant(value=i))
        ) if type(i) is int and i == 1:
            return {"last": {"values": expr(a)}}
        case ast.Subscript(value=table, slice=key):
            return {"lookup": {"table": expr(table), "key": expr(key)}}
        case ast.IfExp(test=t, body=a, orelse=b):
            return {"ite": {"test": expr(t), "yes": expr(a), "no": expr(b)}}
        case ast.JoinedStr(values=parts):
            return formatted_string(parts)
        case _:
            return object_expr(node)


def block(nodes):
    if not nodes:
        return "skip"
    result = stmt(nodes[-1])
    for node in reversed(nodes[:-1]):
        result = {"seq": {"first": stmt(node), "rest": result}}
    return result


def loop_body(nodes):
    """A guarded continue skips the remaining statements of this iteration."""
    for i, node in enumerate(nodes):
        if (
            isinstance(node, ast.If)
            and not node.orelse
            and node.body
            and isinstance(node.body[-1], ast.Continue)
        ):
            guarded = {
                "branch": {
                    "test": expr(node.test),
                    "yes": block(node.body[:-1]),
                    "no": loop_body(nodes[i + 1 :]),
                }
            }
            if i:
                return {"seq": {"first": block(nodes[:i]), "rest": guarded}}
            return guarded
    return block(nodes)


def field_init(keyword):
    match keyword:
        case ast.keyword(arg=str(name), value=ast.List(elts=[])):
            return {"emptyList": {"field": name}}
        case ast.keyword(arg=str(name), value=ast.Name(id=value)):
            return {"scalar": {"field": name, "localName": value}}
        case _:
            raise unsupported(keyword)


def is_int_table(node):
    match node:
        case ast.AnnAssign(
            target=ast.Name(),
            annotation=ast.Subscript(
                value=ast.Name(id="dict"), slice=ast.Tuple(elts=[ast.Name(id="int"), _])
            ),
            value=ast.Dict(keys=[]),
        ):
            return True
        case _:
            return False


def stmt(node):  # noqa: PLR0911, PLR0912  # Each supported statement maps to one constructor.
    if is_int_table(node):
        return {"newIntTable": {"name": node.target.id}}
    match node:
        case ast.Expr(
            value=ast.Call(
                func=ast.Attribute(value=obj, attr="add"), args=[v], keywords=[]
            )
        ):
            return {"setAdd": {"owner": expr(obj), "value": expr(v)}}
        case ast.Assign(
            targets=[ast.Name(id=name)],
            value=ast.Call(func=ast.Name(id=cls), args=[], keywords=kws),
        ) if "." in cls and kws:
            return {
                "newRecord": {
                    "name": name,
                    "qualifiedName": cls,
                    "fields": [field_init(k) for k in kws],
                }
            }
        case ast.Expr(
            value=ast.Call(
                func=ast.Attribute(
                    value=ast.Attribute(value=owner, attr=field), attr="append"
                ),
                args=[v],
                keywords=[],
            )
        ):
            return {
                "appendField": {"owner": expr(owner), "field": field, "value": expr(v)}
            }
        case ast.Assign(
            targets=[ast.Name(id=name)],
            value=ast.Call(
                func=ast.Attribute(value=source, attr="copy"), args=[], keywords=[]
            ),
        ):
            return {"copyList": {"name": name, "source": expr(source)}}
        case ast.Assign(targets=[ast.Name(id=name)], value=e):
            return {"assign": {"name": name, "value": expr(e)}}
        case ast.Assign(
            targets=[ast.Tuple(elts=[ast.Name(id=a), ast.Name(id=b)])], value=e
        ):
            return {"unpack": {"first": a, "second": b, "value": expr(e)}}
        case ast.Assign(targets=[ast.Subscript(value=d, slice=k)], value=e):
            return {"store": {"table": expr(d), "key": expr(k), "value": expr(e)}}
        case ast.AugAssign(
            target=ast.Subscript(value=d, slice=k), op=ast.Add(), value=e
        ):
            return {"addTo": {"table": expr(d), "key": expr(k), "value": expr(e)}}
        case ast.If(test=t, body=a, orelse=b):
            return {"branch": {"test": expr(t), "yes": block(a), "no": block(b)}}
        case ast.For(
            target=ast.Tuple(elts=[ast.Name(id=k), ast.Name(id=v)]),
            iter=ast.Call(
                func=ast.Attribute(value=t, attr="items"), args=[], keywords=[]
            ),
            body=body,
            orelse=[],
        ):
            return {
                "loopItems": {
                    "key": k,
                    "value": v,
                    "table": expr(t),
                    "body": loop_body(body),
                }
            }
        case ast.For(target=ast.Name(id=name), iter=it, body=body, orelse=[]):
            return {"loop": {"name": name, "iter": expr(it), "body": loop_body(body)}}
        case ast.Pass():
            return "skip"
        case _:
            raise unsupported(node)


def parse_module(path):
    with tokenize.open(path) as source:
        module = ast.parse(source.read(), filename=str(path))
    directory = Path(path).resolve().parent
    package = []
    while (directory / "__init__.py").is_file():
        package.append(directory.name)
        directory = directory.parent
    module.fragment_package = ".".join(reversed(package))
    return module


# Names whose Python behavior is implemented directly by a fragment instruction.
MODELED_BUILTINS = {
    "abs",
    "bool",
    "dict",
    "enumerate",
    "int",
    "isinstance",
    "len",
    "list",
    "range",
    "round",
    "set",
    "str",
    "tuple",
    "zip",
}


def module_symbols(module):
    """Ask CPython which identifiers are bound in the module's lexical scope."""
    table = symtable.symtable(ast.unparse(module), "<fragment>", "exec")
    return {s.get_name(): s for s in table.get_symbols()}


def wildcard_import(module):
    return any(
        isinstance(n, ast.ImportFrom) and any(a.name == "*" for a in n.names)
        for n in ast.walk(module)
    )


def check_builtin_names(module, body, symbols, local_names=(), extra_builtins=()):
    reads = {
        node.id
        for root in body
        for node in ast.walk(root)
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load)
    } & (MODELED_BUILTINS | set(extra_builtins))
    if not reads:
        return
    bound = {
        name
        for name, s in symbols.items()
        if s.is_assigned() or s.is_imported() or s.is_declared_global()
    }
    if wildcard_import(module) or "__builtins__" in bound:
        raise ValueError("cannot resolve modeled built-ins in this module")
    shadowed = reads & (bound | set(local_names))
    if shadowed:
        raise ValueError(f"shadowed modeled built-in: {', '.join(sorted(shadowed))}")


def check_import(module, symbols, name):
    """A lowered import must have one unambiguous binding in the module."""
    symbol = symbols[name]
    if symbol.is_assigned() or symbol.is_declared_global() or wildcard_import(module):
        raise ValueError(f"ambiguous imported name: {name}")
    # Imports under module-level guards also compete with the visible import.
    pending = list(module.body)
    count = 0
    while pending:
        node = pending.pop()
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            count += sum((a.asname or a.name.split(".")[0]) == name for a in node.names)
        elif not isinstance(
            node, (ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)
        ):
            pending.extend(ast.iter_child_nodes(node))
    if count != 1:
        raise ValueError(f"ambiguous imported name: {name}")


def imports(module):
    return {
        item.asname or item.name: f"{node.module}.{item.name}"
        for node in module.body
        if isinstance(node, ast.ImportFrom) and node.level == 0
        for item in node.names
    }


def integer_constant(module, name):
    """Read a module-level integer literal by name."""
    (value,) = [
        node.value
        for node in module.body
        if isinstance(node, ast.Assign)
        and len(node.targets) == 1
        and isinstance(node.targets[0], ast.Name)
        and node.targets[0].id == name
    ]
    if isinstance(value, ast.Constant) and type(value.value) is int:
        return value.value
    raise unsupported(value)


def record_fields(module, name):
    """Read the fields of a plain dataclass with a generated initializer."""
    (cls,) = [n for n in module.body if isinstance(n, ast.ClassDef) and n.name == name]
    check_builtin_names(module, cls.body, module_symbols(module))
    names = imports(module)
    match cls.decorator_list:
        case [ast.Name(id=deco)] if names.get(deco) == "dataclasses.dataclass":
            pass
        case _:
            raise unsupported(cls)
    if cls.bases or cls.keywords:
        raise unsupported(cls)
    fields = []
    for node in cls.body:
        match node:
            case ast.Expr(value=ast.Constant(value=str())):
                pass
            case ast.FunctionDef(name="__str__", decorator_list=[]):
                pass
            case ast.AnnAssign(
                target=ast.Name(id=field),
                annotation=ast.Name(id="str"),
                value=ast.Constant(value=str()),
            ):
                fields.append(field)
            case ast.AnnAssign(
                target=ast.Name(id=field),
                annotation=ast.Subscript(value=ast.Name(id="list")),
                value=ast.Call(
                    func=ast.Name(id=f),
                    args=[],
                    keywords=[
                        ast.keyword(arg="default_factory", value=ast.Name(id="list"))
                    ],
                ),
            ) if names.get(f) == "dataclasses.field":
                fields.append(field)
            case _:
                raise unsupported(node)
    if len(set(fields)) != len(fields):
        raise unsupported(cls)
    return fields


def returning(nodes, *, checked=False):
    """Lower an exhaustive sequence of pure guarded returns to a conditional."""
    match nodes:
        case [
            ast.For(
                target=ast.Tuple(elts=[ast.Name(id=i), ast.Name(id=x)]),
                iter=ast.Call(
                    func=ast.Name(id="enumerate"),
                    args=[values],
                    keywords=keywords,
                ),
                body=[ast.If(test=test, body=[terminal], orelse=[])],
                orelse=[],
            ),
            *rest,
        ] if rest:
            match keywords:
                case []:
                    start = ast.Constant(value=0)
                case [ast.keyword(arg="start", value=start)]:
                    pass
                case _:
                    raise unsupported(nodes[0])
            return {
                "enumeratedReturn": {
                    "index": i,
                    "value": x,
                    "values": expr(values),
                    "start": expr(start),
                    "test": expr(test),
                    "body": returning([terminal], checked=checked),
                    "fallback": returning(rest, checked=checked),
                }
            }
        case [ast.Return(value=result)] if result is not None:
            value = expr(result)
            return {"pair": {"left": "noneLit", "right": value}} if checked else value
        case [
            ast.Raise(
                exc=ast.Call(func=ast.Name(id=cls) as callee, args=[msg], keywords=[]),
                cause=None,
            )
        ] if checked and getattr(callee, "resolved_import", False):
            return {"pair": {"left": {"stringLit": {"text": cls}}, "right": expr(msg)}}
        case [ast.If(test=test, body=yes, orelse=[]), *rest] if rest:
            return {
                "ite": {
                    "test": expr(test),
                    "yes": returning(yes, checked=checked),
                    "no": returning(rest, checked=checked),
                }
            }
        case _:
            raise ValueError("expected an exhaustive sequence of pure returns")


def return_block(nodes):
    """Terminal return paths, local bindings, and a single built-in Exception handler."""
    match nodes:
        case [ast.Return(value=value)]:
            return {"ret": {"value": expr(value or ast.Constant(None))}}
        case [ast.Assign(targets=[ast.Name(id=name)], value=value), *rest] if rest:
            return {
                "bind": {"name": name, "value": expr(value), "rest": return_block(rest)}
            }
        case [ast.If(test=test, body=yes, orelse=no), *rest]:
            # Both paths must end in a return. A returning branch with no else
            # skips the subsequent statements; the false branch executes them.
            return {
                "branch": {
                    "test": expr(test),
                    "yes": return_block(yes),
                    "no": return_block(no + rest),
                }
            }
        case [
            ast.Try(
                body=body,
                handlers=[
                    ast.ExceptHandler(
                        type=ast.Name(id="Exception"), name=None, body=handler
                    )
                ],
                orelse=[],
                finalbody=[],
            )
        ]:
            return {
                "catchException": {
                    "body": return_block(body),
                    "handler": return_block(handler),
                }
            }
        case _:
            raise ValueError(
                "expected terminal returns, local assignments, or try/except Exception"
            )


# Only these unshadowed, built-in exception classes are modeled by structured control flow.
FLOW_EXCEPTIONS = frozenset(
    {
        "BaseException",
        "Exception",
        "ArithmeticError",
        "ZeroDivisionError",
        "OverflowError",
        "LookupError",
        "IndexError",
        "KeyError",
        "RuntimeError",
        "NotImplementedError",
        "ValueError",
        "TypeError",
        "AssertionError",
        "AttributeError",
        "KeyboardInterrupt",
        "SystemExit",
    }
)


def exception_name(node):
    if isinstance(node, ast.Name):
        name = node.id.removeprefix("builtins.")
        if name in FLOW_EXCEPTIONS:
            return name
        if getattr(node, "resolved_import", False) or getattr(node, "linkable", False):
            return node.id
    raise unsupported(node)


class QualifiedNames(ast.NodeTransformer):
    """Resolve static imports in the function body, without importing the project."""

    def __init__(self, module, symbols, locals_):
        self.module, self.symbols = module, symbols
        self.names = imports(module)
        self.from_names = {
            alias.asname or alias.name
            for node in module.body
            if isinstance(node, ast.ImportFrom)
            for alias in node.names
        }
        for node in module.body:
            if isinstance(node, ast.ImportFrom) and node.level:
                package = getattr(module, "fragment_package", "")
                if package:
                    origin = resolve_name(
                        "." * node.level + (node.module or ""), package
                    )
                    for alias in node.names:
                        self.names[alias.asname or alias.name] = (
                            f"{origin}.{alias.name}"
                        )
            if isinstance(node, ast.Import):
                for alias in node.names:
                    root = alias.name.split(".")[0]
                    self.names[alias.asname or root] = (
                        alias.name if alias.asname else root
                    )
        for local in locals_:
            self.names.pop(local, None)

    def visit_Attribute(self, node):
        path = []
        root = node
        while isinstance(root, ast.Attribute):
            path.append(root.attr)
            root = root.value
        if isinstance(root, ast.Name) and root.id in self.names:
            if isinstance(node.ctx, ast.Store) and (
                len(path) > 1 or root.id in self.from_names
            ):
                # The destination stays an attribute of the resolved class or instance.
                node.value = self.visit(node.value)
                return node
            if not isinstance(node.ctx, ast.Load):
                raise unsupported(node)
            check_import(self.module, self.symbols, root.id)
            name = ".".join([self.names[root.id], *reversed(path)])
            result = ast.copy_location(ast.Name(id=name, ctx=node.ctx), node)
            result.resolved_import = True
            return result
        return self.generic_visit(node)

    def visit_Name(self, node):
        if isinstance(node.ctx, ast.Load) and node.id in self.names:
            check_import(self.module, self.symbols, node.id)
            node.id = self.names[node.id]
            node.resolved_import = True
        return node


def literal_default(value):
    return isinstance(value, ast.Constant) or (
        isinstance(value, ast.UnaryOp)
        and isinstance(value.op, ast.USub)
        and isinstance(value.operand, ast.Constant)
    )


def class_initializer(value):
    """Literal attributes are evaluated once, in the class definition."""
    if isinstance(value, ast.List):
        return {
            "listDisplay": {
                "elements": argument_list(map(class_initializer, value.elts))
            }
        }
    if literal_default(value):
        return expr(value)
    raise unsupported(value)


def flow_signature(fn):
    args = fn.args
    if args.vararg or args.kwarg:
        raise unsupported(fn)
    positional = [a.arg for a in [*args.posonlyargs, *args.args]]
    kwonly = [a.arg for a in args.kwonlyargs]
    defaults = [
        *zip(positional[len(positional) - len(args.defaults) :], args.defaults),
        *zip(kwonly, args.kw_defaults),
    ]
    encoded = []
    for key, value in defaults:
        if value is None:  # required keyword-only argument
            continue
        if not literal_default(value):
            raise unsupported(value)
        encoded.append([key, expr(value)])
    return positional, {
        "posOnly": len(args.posonlyargs),
        "kwOnly": kwonly,
        "defaults": encoded,
    }


def check_class_binding(module, name):
    """Require a single top-level declaration for a class resolved by its name."""
    pending = list(module.body)
    count = 0
    while pending:
        node = pending.pop()
        if isinstance(node, (ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
            count += node.name == name
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            count += sum((a.asname or a.name.split(".")[0]) == name for a in node.names)
        else:
            if isinstance(node, ast.Name) and isinstance(
                node.ctx, (ast.Store, ast.Del)
            ):
                count += node.id == name
            pending.extend(ast.iter_child_nodes(node))
    if count != 1 or wildcard_import(module):
        raise ValueError(f"ambiguous class binding: {name}")


def plain_class(module, name):
    short_name = name.rsplit(".", 1)[-1]
    check_class_binding(module, short_name)
    (cls,) = [
        n for n in module.body if isinstance(n, ast.ClassDef) and n.name == short_name
    ]
    if (
        cls.bases
        or cls.keywords
        or cls.decorator_list
        or getattr(cls, "type_params", [])
    ):
        raise unsupported(cls)
    body = cls.body[1:] if ast.get_docstring(cls) is not None else cls.body
    methods, attributes = [], []
    names = set()
    for node in body:
        if isinstance(node, ast.Pass):
            continue
        match node:
            case (
                ast.Assign(targets=[ast.Name(id=field)], value=value)
                | ast.AnnAssign(target=ast.Name(id=field), value=value)
            ) if value is not None:
                if field in names or field.startswith("__"):
                    raise unsupported(node)
                names.add(field)
                attributes.append([field, class_initializer(value)])
                continue
        if not isinstance(node, ast.FunctionDef) or node.name in names:
            raise unsupported(node)
        names.add(node.name)
        if node.name.startswith("__") and node.name != "__init__":
            raise unsupported(node)
        if not (node.args.posonlyargs or node.args.args):
            raise unsupported(node)
        methods.append(
            [
                node.name,
                function(
                    module,
                    copy.deepcopy(node),
                    flow=True,
                    receiver=(node.args.posonlyargs + node.args.args)[0].arg,
                ),
            ]
        )
    return {
        "name": name,
        "shortName": short_name,
        "methods": methods,
        "attributes": attributes,
    }


def flow_iterable(node):
    """Eager observation of a finite iterable used only as a for-loop source."""
    match node:
        case ast.Call(func=ast.Name(id="range"), args=args, keywords=[]) if (
            1 <= len(args) <= 3
        ):
            start, stop = (ast.Constant(0), args[0]) if len(args) == 1 else args[:2]
            step = args[2] if len(args) == 3 else ast.Constant(1)
            return {
                "span": {"start": expr(start), "stop": expr(stop), "step": expr(step)}
            }
        case ast.Call(func=ast.Name(id="reversed"), args=[source], keywords=[]):
            # enumerate and reversed return one-shot, non-reversible iterators.
            if isinstance(source, ast.Call) and isinstance(source.func, ast.Name):
                if source.func.id in {"enumerate", "reversed"}:
                    raise unsupported(node)
            return {"backwards": {"source": flow_iterable(source)}}
        case ast.Call(
            func=ast.Name(id="enumerate"), args=[source, *tail], keywords=[]
        ) if len(tail) <= 1:
            return {
                "numbered": {
                    "source": flow_iterable(source),
                    "start": expr(tail[0] if tail else ast.Constant(0)),
                }
            }
        case ast.Call(func=ast.Name(id="range" | "enumerate" | "reversed")):
            raise unsupported(node)
        case ast.Call(
            func=ast.Attribute(value=table, attr="items"), args=[], keywords=[]
        ):
            return {"entries": {"table": expr(table)}}
        case _:
            return {"values": {"source": expr(node)}}


def flow_block(nodes, receiver=None):
    def translate(node):
        destination = None
        match node:
            case ast.Return(value=ast.Call() as call):
                destination = "result"
            case ast.Expr(value=ast.Call() as call):
                destination = "discard"
            case ast.Assign(targets=[ast.Name(id=target)], value=ast.Call() as call):
                destination = {"localVar": {"name": target}}
            case ast.Assign(
                targets=[ast.Attribute(value=owner, attr=name)],
                value=ast.Call() as call,
            ):
                if name.startswith("__"):
                    raise unsupported(node)
                destination = {"field": {"owner": expr(owner), "name": name}}
        if destination is not None and isinstance(call.func, ast.Name):
            if getattr(call.func, "linkable", False) or getattr(
                call.func, "resolved_import", False
            ):
                if any(kw.arg is None for kw in call.keywords):
                    raise unsupported(call)
                args = [expr(a) for a in call.args]
                keywords = [[kw.arg, expr(kw.value)] for kw in call.keywords]
                fallback = (
                    {
                        "invokeKeywords": {
                            "name": call.func.id,
                            "args": argument_list(args),
                            "keywords": argument_list(
                                {"pair": {"left": expr(ast.Constant(k)), "right": e}}
                                for k, e in keywords
                            ),
                        }
                    }
                    if keywords
                    else {"invoke": {"name": call.func.id, "args": argument_list(args)}}
                )
                return {
                    "namedCall": {
                        "name": call.func.id,
                        "args": args,
                        "keywords": keywords,
                        "fallback": fallback,
                        "destination": destination,
                    }
                }
        if destination is not None and isinstance(call.func, ast.Attribute):
            owner = call.func.value
            if isinstance(owner, (ast.Attribute, ast.Subscript)) or (
                isinstance(owner, ast.Name)
                and (owner.id == receiver or getattr(owner, "flow_local", False))
            ):
                if any(kw.arg is None for kw in call.keywords):
                    raise unsupported(call)
                return {
                    "methodCall": {
                        "owner": expr(owner),
                        "name": call.func.attr,
                        "args": [expr(a) for a in call.args],
                        "fallback": expr(call) if not call.keywords else "noneLit",
                        "keywords": [[kw.arg, expr(kw.value)] for kw in call.keywords],
                        "destination": destination,
                    }
                }
        match node:
            case ast.Raise(exc=exception, cause=None) if exception is not None:
                if isinstance(exception, ast.Call) and not exception.keywords:
                    kind, args = (
                        exception_name(exception.func),
                        [expr(a) for a in exception.args],
                    )
                else:
                    kind, args = exception_name(exception), []
                return {"raiseError": {"kind": kind, "args": args}}
            case ast.Try(
                body=body, handlers=handlers, orelse=otherwise, finalbody=cleanup
            ):
                if len(handlers) > 1 or (handlers and handlers[0].name is not None):
                    raise unsupported(node)
                kinds, handler = [], []
                if handlers:
                    clause = handlers[0]
                    if clause.type is None:
                        kinds = ["BaseException"]
                    elif isinstance(clause.type, ast.Tuple):
                        kinds = [exception_name(t) for t in clause.type.elts]
                    else:
                        kinds = [exception_name(clause.type)]
                    handler = clause.body
                return {
                    "protect": {
                        "body": flow_block(body, receiver),
                        "kinds": kinds,
                        "handler": flow_block(handler, receiver),
                        "onSuccess": flow_block(otherwise, receiver),
                        "cleanup": flow_block(cleanup, receiver),
                    }
                }
            case ast.Return(value=value):
                return {"ret": {"value": expr(value or ast.Constant(None))}}
            case ast.Break():
                return "stopLoop"
            case ast.Continue():
                return "nextItem"
            case ast.If(test=test, body=body, orelse=otherwise):
                return {
                    "branch": {
                        "test": expr(test),
                        "yes": flow_block(body, receiver),
                        "no": flow_block(otherwise, receiver),
                    }
                }
            case ast.While(test=test, body=body, orelse=otherwise):
                return {
                    "whileLoop": {
                        "test": expr(test),
                        "body": flow_block(body, receiver),
                        "onExhaustion": flow_block(otherwise, receiver),
                    }
                }
            case ast.For(target=target, iter=source, body=body, orelse=otherwise):
                match target:
                    case ast.Name(id=name):
                        binding = {"name": {"id": name}}
                    case ast.Tuple(elts=[ast.Name(id=a), ast.Name(id=b)]):
                        binding = {"pair": {"first": a, "second": b}}
                    case _:
                        raise unsupported(target)
                return {
                    "forLoop": {
                        "target": binding,
                        "source": flow_iterable(source),
                        "body": flow_block(body, receiver),
                        "onExhaustion": flow_block(otherwise, receiver),
                    }
                }
            case (
                ast.Assign(targets=[ast.Attribute(value=owner, attr=name)], value=value)
                | ast.AnnAssign(
                    target=ast.Attribute(value=owner, attr=name), value=value
                )
            ) if value is not None:
                if name.startswith("__"):
                    raise unsupported(node)
                return {
                    "putField": {
                        "owner": expr(owner),
                        "field": name,
                        "value": expr(value),
                        "augmented": False,
                    }
                }
            case ast.AugAssign(
                target=ast.Name(id=name) as lhs, op=ast.Add(), value=rhs
            ):
                return {
                    "addAssign": {
                        "target": {"localVar": {"name": name}},
                        "left": expr(lhs),
                        "right": expr(rhs),
                    }
                }
            case ast.AugAssign(
                target=ast.Attribute(value=ast.Name() as owner, attr=name) as lhs,
                op=ast.Add(),
                value=rhs,
            ):
                if name.startswith("__"):
                    raise unsupported(node)
                return {
                    "addAssign": {
                        "target": {"field": {"owner": expr(owner), "name": name}},
                        "left": expr(lhs),
                        "right": expr(rhs),
                    }
                }
            case ast.AugAssign(
                target=ast.Attribute(value=ast.Name() as owner, attr=name) as lhs,
                op=op,
                value=rhs,
            ):
                if name.startswith("__"):
                    raise unsupported(node)
                return {
                    "putField": {
                        "owner": expr(owner),
                        "field": name,
                        "value": expr(ast.BinOp(lhs, op, rhs)),
                        "augmented": True,
                    }
                }
            case ast.AugAssign(target=ast.Name(id=name) as lhs, op=op, value=rhs):
                return {
                    "scalarUpdate": {
                        "name": name,
                        "value": expr(ast.BinOp(lhs, op, rhs)),
                    }
                }
            case ast.AnnAssign(target=ast.Name(id=name), value=value) if (
                value is not None and not is_int_table(node)
            ):
                return {
                    "simple": {
                        "statement": {"assign": {"name": name, "value": expr(value)}}
                    }
                }
            case _:
                try:
                    statement = stmt(node)
                except ValueError:
                    if isinstance(node, ast.Expr):
                        return {"evaluate": {"value": expr(node.value)}}
                    raise
                if (
                    receiver
                    and isinstance(statement, dict)
                    and "newRecord" in statement
                ):
                    raise unsupported(node)
                return {"simple": {"statement": statement}}

    if not nodes:
        return {"simple": {"statement": "skip"}}
    result = translate(nodes[-1])
    for node in reversed(nodes[:-1]):
        result = {"seq": {"first": translate(node), "rest": result}}
    return result


def extract(module, name, *, checked=False, protected=False, flow=False):
    scope = module
    if "." in name:
        owner, name = name.split(".", 1)
        (scope,) = [
            n for n in module.body if isinstance(n, ast.ClassDef) and n.name == owner
        ]
    (fn,) = [n for n in scope.body if isinstance(n, ast.FunctionDef) and n.name == name]
    return function(module, fn, checked=checked, protected=protected, flow=flow)


def finite_generator(module, name):
    """Observe the complete finite output of a generator delegating to one iterable."""
    (fn,) = [
        n for n in module.body if isinstance(n, ast.FunctionDef) and n.name == name
    ]
    body = fn.body[1:] if ast.get_docstring(fn) is not None else fn.body
    match body:
        case [ast.Expr(value=ast.YieldFrom(value=source))]:
            fn.body = [ast.Return(value=source)]
            return function(module, fn)
        case _:
            raise unsupported(fn)


def positional_params(fn):
    match fn.args:
        case ast.arguments(
            posonlyargs=[],
            args=args,
            vararg=None,
            kwonlyargs=[],
            kwarg=None,
            defaults=defaults,
        ) if all(isinstance(d, ast.Constant) and d.value is None for d in defaults):
            # Reflected calls still supply every positional argument.
            return [arg.arg for arg in args]
        case _:
            raise unsupported(fn)


def function(
    module,
    fn,
    captured=(),
    *,
    checked=False,
    protected=False,
    flow=False,
    receiver=None,
):
    if flow:
        params, signature = flow_signature(fn)
    else:
        params = positional_params(fn)
    if fn.decorator_list or getattr(fn, "type_params", []):
        raise unsupported(fn)
    bindings = {
        n.id
        for n in ast.walk(fn)
        if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)
    }
    if flow:
        bindings.update(signature["kwOnly"])
    symbols = module_symbols(module)
    check_builtin_names(
        module,
        fn.body,
        symbols,
        bindings | set(params) | set(captured),
        extra_builtins=("Exception",)
        if protected
        else ("reversed", *FLOW_EXCEPTIONS)
        if flow
        else (),
    )
    imported = imports(module)
    functions = {item.name for item in module.body if isinstance(item, ast.FunctionDef)}
    class_names = {item.name for item in module.body if isinstance(item, ast.ClassDef)}
    local_names = bindings | set(params) | set(captured)
    if flow:
        resolver = QualifiedNames(module, symbols, local_names)
        fn = copy.deepcopy(fn)
        fn.body = [resolver.visit(st) for st in fn.body]
    for node in ast.walk(fn):
        if flow and isinstance(node, ast.List) and isinstance(node.ctx, ast.Load):
            node.flow_list_display = True
        if flow and isinstance(node, ast.Name):
            node.flow_import = getattr(node, "resolved_import", False)
            if node.id in class_names - local_names:
                check_class_binding(module, node.id)
                node.linkable = True
            if node.id in local_names:
                node.flow_local = True
        if isinstance(node, ast.Name) and node.id in functions - local_names:
            node.module_function = True
            node.flow_function = flow

        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            local = node.func.id
            if local in imported and local not in local_names:
                check_import(module, symbols, local)
                node.func.id = imported[local]
                node.func.resolved_import = True
    body = fn.body[1:] if ast.get_docstring(fn) is not None else fn.body
    if flow:
        return {
            "params": params,
            **signature,
            "locals": sorted(bindings),
            "body": flow_block(body, receiver),
        }
    if protected:
        return {
            "params": params,
            "locals": sorted(bindings),
            "body": return_block(body),
        }
    if body and isinstance(body[-1], ast.Return):
        statements, result = body[:-1], body[-1].value or ast.Constant(value=None)
    else:
        statements, result = body, ast.Constant(value=None)
    if checked or any(
        isinstance(n, ast.Return) for st in statements for n in ast.walk(st)
    ):
        return {
            "params": params,
            "table": None,
            "body": "skip",
            "result": returning(
                [*statements, ast.Return(value=result)], checked=checked
            ),
        }
    table = None
    match statements:
        case [
            ast.AnnAssign(target=ast.Name(id=name), value=ast.Dict(keys=[]))
            | ast.Assign(targets=[ast.Name(id=name)], value=ast.Dict(keys=[])),
            *rest,
        ] if not is_int_table(statements[0]):
            table, statements = name, rest
    return {
        "params": params,
        "table": table,
        "body": block(statements),
        "result": expr(result),
    }


def closure(module, name):
    """Extract both functions and the local binding used to pass the callback."""
    (outer,) = [
        n for n in module.body if isinstance(n, ast.FunctionDef) and n.name == name
    ]
    body = outer.body[1:] if ast.get_docstring(outer) is not None else outer.body
    match body:
        case [ast.FunctionDef() as inner, ast.Return() as result]:
            outer.body = [result]
            caller = function(module, outer, [inner.name])
            callee = function(module, inner, [*caller["params"], inner.name])
            return {"outer": caller, "localName": inner.name, "inner": callee}
        case _:
            raise unsupported(outer)


def generator_steps(module, name):
    """Reflect for loops, one-argument callback statements and yielded nullary calls."""
    (fn,) = [
        n for n in module.body if isinstance(n, ast.FunctionDef) and n.name == name
    ]
    args = fn.args
    if (
        fn.decorator_list
        or getattr(fn, "type_params", [])
        or args.posonlyargs
        or args.vararg
        or args.kwonlyargs
        or args.kwarg
        or args.defaults
    ):
        raise unsupported(fn)
    params = [arg.arg for arg in args.args]

    def block_steps(statements, scope):
        result = None
        for st in reversed(statements):
            match st:
                case ast.For(
                    target=ast.Name(id=var), iter=ast.Name(id=src), body=body, orelse=[]
                ) if src in scope and var not in scope:
                    step = {
                        "forEach": {
                            "name": var,
                            "source": src,
                            "body": block_steps(body, scope | {var}),
                        }
                    }
                case ast.Expr(
                    value=ast.Yield(
                        value=ast.Call(func=ast.Name(id=cb), args=[], keywords=[])
                    )
                ) if cb in params:
                    step = {"yieldCall": {"callback": cb}}
                case ast.Expr(
                    value=ast.Call(
                        func=ast.Name(id=cb), args=[ast.Name(id=arg)], keywords=[]
                    )
                ) if cb in params and arg in scope:
                    step = {"invoke": {"callback": cb, "arg": arg}}
                case _:
                    raise unsupported(st)
            result = (
                step
                if result is None
                else {"sequence": {"left": step, "right": result}}
            )
        if result is None:
            raise unsupported(fn)
        return result

    body = fn.body[1:] if ast.get_docstring(fn) is not None else fn.body
    return {"params": params, "body": block_steps(body, set(params))}


if __name__ == "__main__":
    reader = {
        "class": plain_class,
        "function": extract,
        "flow": lambda module, name: extract(module, name, flow=True),
        "protected": lambda module, name: extract(module, name, protected=True),
        "integerConstant": integer_constant,
        "checked": lambda module, name: extract(module, name, checked=True),
        "generator": finite_generator,
        "generatorSteps": generator_steps,
        "fields": record_fields,
        "closure": closure,
    }[sys.argv[1]]
    print(json.dumps(reader(parse_module(Path(sys.argv[2])), sys.argv[3])))
