"""Compare both Lean evaluators with CPython, observing the order of callbacks."""

import ast
import itertools
import json
import runpy
import subprocess
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / "tests" / "fixtures" / "short_circuit.py"
extract = runpy.run_path(str(ROOT / "PythonFragment" / "extract.py"))["extract"]


class Opaque:
    def __bool__(self):
        raise TypeError("no modeled truth value")


def test_results_and_callback_order():
    functions = runpy.run_path(str(FIXTURE))
    tree = ast.parse(FIXTURE.read_text())
    trials, expected = [], []
    for definition in tree.body:
        name = definition.name
        function = extract(tree, name)
        operands = list(itertools.product([False, True], repeat=3))
        # A missing slot raises, but only when that operand is reached.
        operands += [[], [False], [True], [False, True], [True, False]]
        operands += [[x, "second", 9] for x in (None, 0, -7, 0.0, -0.5, "", "x", [], [1], {}, {"x": 1})]
        opaque = {"opaque": True}
        operands += [[False, opaque, opaque], [True, opaque, opaque], [opaque, False, True]]
        for values in operands:
            trace = []

            def tap(index):
                trace.append(index)
                value = values[index]
                return Opaque() if value is opaque else value

            try:
                result = functions[name](tap)
            except (IndexError, TypeError):
                observed = []
            else:
                if isinstance(result, float):
                    result = {"ratio": list(result.as_integer_ratio())}
                observed = [opaque if isinstance(result, Opaque) else result]
            trials.append({"function": function, "operands": values})
            expected.append({"result": observed, "pure": observed, "trace": trace})

    subprocess.run(["lake", "build", "PythonFragment"], cwd=ROOT, check=True)
    execution = subprocess.run(
        ["lake", "env", "lean", "--run", "tests/CheckShortCircuit.lean"],
        cwd=ROOT, input=json.dumps(trials), capture_output=True, text=True, check=True,
    )
    for trial, want, got in zip(trials, expected, json.loads(execution.stdout), strict=True):
        # JSON distinguishes 0 from false, which compare equal in Python.
        assert json.dumps(got, sort_keys=True) == json.dumps(want, sort_keys=True), trial


def test_shadowed_bool_is_rejected():
    tree = ast.parse("def convert(bool, x): return bool(x)")
    with pytest.raises(ValueError, match="shadowed modeled built-in: bool"):
        extract(tree, "convert")
