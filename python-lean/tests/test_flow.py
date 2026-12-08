import ast
import itertools
import json
import runpy
import subprocess
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
PROGRAM = runpy.run_path(str(ROOT / "tests/fixtures/structured.py"))
EXTRACT = runpy.run_path(str(ROOT / "PythonFragment/extract.py"))


def test_structured_execution_agrees_with_cpython():
    cases, expected = [], []

    def add(op, args, value, fuel=0):
        cases.append(dict(op=op, args=args, fuel=fuel))
        expected.append(value)

    for a, b, step, limit in itertools.product(
        (-5, 0, 7), (-6, 0, 8), (-3, -1, 0, 1, 2), (-4, 3)
    ):
        args = [a, b, step, limit]
        if step:
            value = PROGRAM["search"](*args)
        else:
            with pytest.raises(ValueError):
                PROGRAM["search"](*args)
            value = None
        add("search", args, value)
    for i in range(-4, 5):
        add("triple", [5, i], PROGRAM["triple"](5, i) if -3 <= i < 3 else None)
    for x in (0, 1):
        add("custom", [x], PROGRAM["custom_error"](x))
    add("unknownClass", [1], None)
    for kind, override in itertools.product(range(4), range(2)):
        try:
            result = PROGRAM["protected"](kind, override)
        except KeyboardInterrupt as error:
            result = [type(error).__name__, error.args[0]]
        add("protected", [kind, override], result)
    for n in range(-2, 15):
        add("cleanup", [n], PROGRAM["cleanup_loop"](n))
        add("nested", [n], PROGRAM["nested"](n), 20)
        if n > 0:
            add("nested", [n], "bound", 0)
    for a, b in itertools.product(range(-5, 6), range(-4, 5)):
        add("quotient", [a, b], PROGRAM["quotient"](a, b) if b else None)
    for x, scale, delta in itertools.product((-7, 0, 11), (-3, 5), (0, 10)):
        args = [x, scale, delta]
        add("counter", args, PROGRAM["Counter"](x, scale=scale).advance(delta), 1)
        add("counter", args, "bound")
    with pytest.raises(UnboundLocalError):
        PROGRAM["shadow"](0)
    add("shadow", [0], None)
    add("shadow", [1], PROGRAM["shadow"](1))
    for xs in ([], [1], [1, 2, 3]):
        add("entries", xs, PROGRAM["entries"](dict(enumerate(xs))))
    subprocess.run(["lake", "build", "PythonFragment"], cwd=ROOT, check=True)
    run = subprocess.run(
        ["lake", "env", "lean", "--run", "tests/CheckFlow.lean"],
        cwd=ROOT,
        input=json.dumps(cases),
        text=True,
        capture_output=True,
    )
    assert run.returncode == 0, run.stderr + run.stdout
    for case, got, want in zip(cases, json.loads(run.stdout), expected, strict=True):
        assert got == want, case


@pytest.mark.parametrize(
    "source",
    [
        "class C(Base): pass",
        "class C(metaclass=M): pass",
        "@decorate\nclass C: pass",
        "class C:\n @property\n def x(self): return 1",
        "class C:\n def __new__(self): pass",
        "class C:\n x = [factory()]",
        "class C:\n def f(self, xs=[]): return xs",
    ],
)
def test_dynamic_class_features_are_rejected(source):
    with pytest.raises(ValueError):
        EXTRACT["plain_class"](ast.parse(source), "C")


@pytest.mark.parametrize(
    "source",
    [
        "def f(reversed, xs):\n for x in reversed(xs): pass",
        "import operator as op\nop = other\ndef f(x): return op.add(x, x)",
        "def f(xs):\n for x in reversed(enumerate(xs)): pass",
        "import operator as op\ndef f(x): op.add = x",
        "def f(ValueError): raise ValueError",
    ],
)
def test_unsupported_resolution_and_iteration(source):
    with pytest.raises(ValueError):
        EXTRACT["extract"](ast.parse(source), "f", flow=True)


def test_relative_import_uses_source_package(tmp_path):
    outer = tmp_path / "model"
    sub = outer / "compiler"
    sub.mkdir(parents=True)
    (outer / "__init__.py").touch()
    (sub / "__init__.py").touch()
    source = sub / "entry.py"
    source.write_text(
        "from ..errors import InputError as Invalid\ndef run(): raise Invalid(3)\n"
    )
    fn = EXTRACT["extract"](EXTRACT["parse_module"](source), "run", flow=True)
    assert fn["body"]["raiseError"]["kind"] == "model.errors.InputError"
