"""Cross-check caller-visible objects and lists in the extracted heap programs."""

import json
import runpy
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PROGRAM = runpy.run_path(str(ROOT / "tests/fixtures/shared.py"))


def test_heap_proofs_and_cpython_agree():
    cases, expected = [], []
    for initial in ([], [0], [1, 2, 1]):
        for x, y in ((0, 0), (1, -3), (2**80, 2**80)):
            items = initial.copy()
            left, right = PROGRAM["shared"](items, x, y)
            aliases = (
                left is not right
                and left.peer is right
                and right.peer is left
                and right.items is items
                and left.items is not right.items
            )
            old, new = PROGRAM["in_place"](x, y)
            cases.append({"xs": initial, "x": x, "y": y})
            expected.append(
                [
                    aliases,
                    left.items,
                    right.items,
                    old is not new,
                    old,
                    new,
                    PROGRAM["child_result"](x, y),
                    PROGRAM["after_error"](x),
                    PROGRAM["indexed"](x, y),
                    PROGRAM["shared_element"](x, y),
                    True,
                ]
            )
    subprocess.run(["lake", "build", "PythonFragment"], cwd=ROOT, check=True)
    run = subprocess.run(
        ["lake", "env", "lean", "--run", "tests/CheckHeap.lean"],
        cwd=ROOT,
        input=json.dumps(cases),
        text=True,
        capture_output=True,
        check=False,
    )
    assert run.returncode == 0, run.stderr + run.stdout
    assert json.loads(run.stdout) == expected
