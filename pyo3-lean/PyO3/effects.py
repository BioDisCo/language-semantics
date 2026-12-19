"""Report explicit attribute writes and calls for all Python function bodies."""

from __future__ import annotations

import ast
import json
import sys
from pathlib import Path


class Inventory(ast.NodeVisitor):
    """Include nested and conditional definitions, with their lexical owner."""

    def __init__(self) -> None:
        self.prefix: list[str] = []
        self.rows: list[dict[str, object]] = []

    def visit_ClassDef(self, node: ast.ClassDef) -> None:
        """Extend the owner path for methods."""
        self.prefix.append(node.name)
        self.generic_visit(node)
        self.prefix.pop()

    def visit_FunctionDef(self, node: ast.FunctionDef | ast.AsyncFunctionDef) -> None:
        """Overapproximate paths, including writes inside lexical closures."""
        self.prefix.append(node.name)
        writes: list[str] = []
        calls: list[str] = []
        for stmt in node.body:
            for expr in ast.walk(stmt):
                if isinstance(expr, ast.Attribute) and isinstance(
                    expr.ctx, (ast.Store, ast.Del)
                ):
                    writes.append(expr.attr)
                if isinstance(expr, ast.Call):
                    if isinstance(expr.func, ast.Attribute):
                        calls.append(expr.func.attr)
                    elif isinstance(expr.func, ast.Name):
                        calls.append(expr.func.id)
        self.rows.append(
            {
                "name": ".".join(self.prefix),
                "writes": writes,
                "calls": calls,
                "exposed": False,
                "unchecked": 0,
            }
        )
        self.generic_visit(node)
        self.prefix.pop()

    visit_AsyncFunctionDef = visit_FunctionDef


if __name__ == "__main__":
    path = Path(sys.argv[1])
    inventory = Inventory()
    inventory.visit(ast.parse(path.read_text(encoding="utf-8"), filename=str(path)))
    json.dump(inventory.rows, sys.stdout)
