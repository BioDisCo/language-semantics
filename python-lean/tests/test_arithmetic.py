"""Cross-check finite scalar results against CPython and binary interchange formats."""

import json
import math
import operator
import random
import struct
import subprocess
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OPERATIONS = {
    "add": operator.add,
    "sub": operator.sub,
    "mul": operator.mul,
    "div": operator.truediv,
}


def test_finite_arithmetic():
    trials, expected = [], []

    def add(width, op, args, result):
        def encode(x):
            f = Fraction(x)
            return {"integer": type(x) is int, "num": f.numerator, "den": f.denominator}

        trials.append(
            {"width": width, "operation": op, "args": [encode(x) for x in args]}
        )
        expected.append(
            None if result is None else list(Fraction(result).as_integer_ratio())
        )

    rng = random.Random(431)
    for width, fmt, p, emin, emax in [
        (16, "e", 11, -14, 15),
        (32, "f", 24, -126, 127),
        (64, "d", 53, -1022, 1023),
    ]:

        def cast(x, fmt=fmt):
            (y,) = struct.unpack(fmt, struct.pack(fmt, x))
            if not math.isfinite(y):
                raise OverflowError
            return y

        tiny = math.ldexp(1.0, emin - p + 1)
        largest = math.ldexp(2.0 - 2.0 ** (1 - p), emax)
        cases = [
            (tiny, 2.0),
            (-tiny, 2.0),
            (3 * tiny, 2.0),
            (largest, largest),
            (largest, math.ldexp(1.0, emax - p)),
            (float(2**p), 1.0),
            (2**p + 1, -float(2**p)),
            (2**p + 1, 3),
            (2**1100, 2**1100),
            (4.0, 0.0),
            (float(2**p + 2), 1.0),
        ]
        cases += [
            (cast(rng.uniform(-50, 50)), cast(rng.uniform(-50, 50))) for _ in range(24)
        ]
        for op, operation in OPERATIONS.items():
            for a, b in cases:
                try:
                    if type(a) is int and type(b) is int:
                        result = operation(a, b)
                        if op == "div":
                            result = cast(result)
                    else:
                        result = cast(operation(cast(a), cast(b)))
                except (OverflowError, ZeroDivisionError, struct.error):
                    result = None
                add(width, op, (a, b), result)
        for value in (0, -(2**1100), -0.0, -tiny, -largest, largest):
            add(width, "abs", (value,), abs(value))
        add(width, "cancel", (float(2**p),), 0)
    # A custom three-bit significand on the interval of normal exponents [-2, 3].
    add(0, "add", (4.0, 0.5), 4)
    add(0, "add", (5.0, 0.5), 6)
    add(0, "mul", (14.0, 2.0), None)

    subprocess.run(["lake", "build", "PythonFragment"], cwd=ROOT, check=True)
    run = subprocess.run(
        ["lake", "env", "lean", "--run", "tests/CheckArithmetic.lean"],
        cwd=ROOT,
        input=json.dumps(trials),
        check=False,
        capture_output=True,
        text=True,
    )
    assert run.returncode == 0, run.stderr + run.stdout
    for case, got, want in zip(trials, json.loads(run.stdout), expected, strict=True):
        assert got == want, case
