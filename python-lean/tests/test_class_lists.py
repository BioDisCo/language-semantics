"""Compare the lifetime of class lists across calls and module bindings."""

import json
import runpy
import subprocess
import sys
from pathlib import Path
from types import ModuleType

ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / "tests" / "fixtures"


def test_class_lists_match_cpython(monkeypatch):
    cases = [(0, 0), (3, -7), (2**80, 5)]
    expected = []
    for x, y in cases:
        model = ModuleType("class_lists")
        model.__dict__.update(runpy.run_path(str(FIXTURES / "class_lists.py")))
        monkeypatch.setitem(sys.modules, "class_lists", model)
        imported = runpy.run_path(str(FIXTURES / "imported_class.py"))
        shared, inherited, local = model.share_and_shadow(x, y)
        assert shared and inherited is model.Box.items and local is not inherited
        values = model.append_from_class(y)
        before, after = imported["update_imported"](x)
        assert before is values and after is model.Box.items
        nested_lists = model.nested(x)
        shared_values = [values.copy(), [before.copy(), after.copy()], list(nested_lists)]
        same, old, new = model.replace_class_list(x, y)
        expected.append([*shared_values, [same, old, new]])
    subprocess.run(["lake", "build", "PythonFragment"], cwd=ROOT, check=True)
    run = subprocess.run(
        ["lake", "env", "lean", "--run", "tests/CheckClassLists.lean"],
        cwd=ROOT,
        input=json.dumps(cases),
        text=True,
        capture_output=True,
        check=False,
    )
    assert run.returncode == 0, run.stderr + run.stdout
    assert json.loads(run.stdout) == expected
