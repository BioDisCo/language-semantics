"""Count source functions accepted by structured extraction, without importing a project."""

import argparse
import ast
import re
import runpy
from collections import Counter
from pathlib import Path

EXTRACTOR = Path(__file__).resolve().parents[1] / "PythonFragment" / "extract.py"


def survey(root):
    extractor = runpy.run_path(str(EXTRACTOR))
    total = accepted = 0
    rejected = Counter()
    files = [root] if root.is_file() else sorted(root.rglob("*.py"))
    if not files:
        raise SystemExit(f"No Python sources under {root}")
    for path in files:
        # Use the same parser and encoding detection as source extraction.
        module = extractor["parse_module"](path)
        for node in module.body:
            definitions = node.body if isinstance(node, ast.ClassDef) else [node]
            for fn in definitions:
                if isinstance(fn, ast.AsyncFunctionDef):
                    total += 1
                    rejected["async function"] += 1
                elif isinstance(fn, ast.FunctionDef):
                    total += 1
                    try:
                        extractor["function"](module, fn, flow=True)
                    except (ValueError, SyntaxError) as error:
                        reason = re.sub(r" at line [0-9?]+$", "", str(error))
                        rejected[reason] += 1
                    else:
                        accepted += 1
    return accepted, total, rejected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "source", type=Path, help="Python file or package source directory"
    )
    args = parser.parse_args()
    accepted, total, reasons = survey(args.source)
    print(
        f"{accepted}/{total} module functions and directly declared methods extracted"
    )
    for reason, count in reasons.most_common():
        print(f"{count:5}  {reason}")
