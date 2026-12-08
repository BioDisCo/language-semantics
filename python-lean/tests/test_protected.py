import ast
import runpy
import subprocess
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / "tests" / "fixtures" / "protected.py"


def test_handler_and_identity_agree_with_python():
    guarded = runpy.run_path(str(FIXTURE))["guarded"]
    value = object()

    def fail(_):
        raise ValueError

    def interrupt(_):
        raise KeyboardInterrupt

    expected = []
    for sentinel in (value, object()):
        for callback in (lambda _: 9, fail, interrupt):
            try:
                result = guarded(value, sentinel, callback)
            except KeyboardInterrupt:
                expected.append("base")
            else:
                expected.append("saved" if result is value else str(result))
        # A missing model for the callback matters only if Python reaches it.
        expected.append("7" if sentinel is value else "unsupported")
    subprocess.run(["lake", "build", "PythonFragment"], cwd=ROOT, check=True)
    actual = subprocess.check_output(
        ["lake", "env", "lean", "--run", "tests/CheckProtected.lean"],
        cwd=ROOT,
        text=True,
    )
    assert actual.splitlines() == expected


def test_shadowed_exception_is_rejected():
    tree = ast.parse("Exception = ValueError\n" + FIXTURE.read_text())
    extract = runpy.run_path(str(ROOT / "PythonFragment" / "extract.py"))["extract"]
    with pytest.raises(ValueError, match="shadowed modeled built-in: Exception"):
        extract(tree, "guarded", protected=True)
