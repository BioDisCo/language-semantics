# Python semantics in Lean

`PythonFragment` extracts a named function from a Python source file using CPython’s AST parser. Lean evaluates the extracted syntax. A downstream theorem can state a property for every input in its domain. The package uses Lean 4.35.0 and requires `python3` on the build path.

[Worked example: prove that a Python loop sums a range of integers.](example.md)

[Functions and classes](structured.md) covers constructors, instance attributes, shared class lists, object identity, module namespaces, method calls and structured loops. This interface is available in the development checkout. The release tag below pins the earlier API.

## Using the package

Add this dependency to the downstream project's `lakefile.toml`, run `lake update pythonLean`, and commit both the lakefile and the generated `lake-manifest.json`. The tag names the release and the manifest fixes its exact Git commit. To upgrade, change the tag, run the same update command, and rebuild the proofs. The downstream project pins its Lean compiler separately in `lean-toolchain`.

```toml
[[require]]
name = "pythonLean"
git = "https://github.com/BioDisCo/language-semantics.git"
rev = "python-lean-v0.3.0"
subDir = "python-lean"
```

In a proof file, `import PythonFragment` and use `pythonFromFile% "example.py" "list_length"`. The Python path is relative to that proof file. Register each Python source as a Lake `input_file` and list it in the proof library’s `needs` so edits trigger a rebuild. The [minimal list-length example](examples/list-length/) includes the Python function, the theorem and the complete consumer lakefile.

## Choosing arithmetic

Set `arithmetic` in the same `Globals` you pass to `call`. The selection applies to every supported floating-point operation in that call.

```lean
open PythonFragment

def exactGlobals : Globals String := { arithmetic := .exact }
def f32Globals : Globals String := { arithmetic := .binary32 }
def f64Globals : Globals String := { arithmetic := .binary64 }
def bf16Globals : Globals String :=
  { arithmetic := .binary { precision := 8, minExponent := -126, maxExponent := 127 } }
```

* `.exact` computes over exact rational inputs. For addition, subtraction, multiplication and defined division this gives the real-arithmetic result on those inputs. Python integers use unbounded integer arithmetic in all profiles. In a project upgrading from 0.1, replace `exactArithmetic := true` with `arithmetic := .exact`.
* The finite binary profiles round each basic operation to nearest, ties to even, including subnormal results. Precision counts the leading significand bit. Choose the format of the numerical backend being verified. Direct floating scalar arguments are converted on entry. Supply representable float values inside containers, opaque objects and external callbacks. The model identifies the two signed zeros and returns no result on overflow or division by zero. NaNs, infinities and floating-point powers are outside the finite profiles. Source float literals start from the binary64 value parsed by CPython. [Format parameters](https://bpb-us-e1.wpmucdn.com/wp.nyu.edu/dist/8/24616/files/2024/01/RevisedBookForStudentsJan24.pdf#page=27)
* For a homogeneous scalar function over **arbitrary reals**, extract it with `pythonProtectedFromFile%`. Pass `Protected.Operations.exactField (fun q : Rat => (q : ℝ))` with Mathlib’s real field and classical decidability, or `Protected.Operations.finite .binary64` to interpret the same function on finite binary64 inputs. This interface supports local assignments and the four basic operations. For fixed-width integer code, `Protected.Operations.unsignedWord w` gives modular addition, subtraction and multiplication at any positive width `w`. A different carrier or arithmetic policy can supply literal conversion and the four operations via `Protected.Operations.scalars`. [Source-linked examples](tests/CheckArithmetic.lean)

### Proving rounding bounds

For a binary format with precision `p`, let `y` be the finite result of rounding the exact rational `x`. The library proves two bounds on the implemented rounder.

* `BinaryFormat.round_half_ulp` gives `|y − x| ≤ ulp(x) / 2` for every successful rounding, including at zero and in the subnormal range. Here one ulp is the spacing between adjacent values at the magnitude of the input.
* `BinaryFormat.round_relative` gives `|y − x| ≤ |x| · 2⁻ᵖ` when `|x|` is at least the smallest positive normal value and the precision is positive. For binary64, `p = 53`.

Use `Arithmetic.calculate_eq_round` for operations on converted floating operands and `Arithmetic.int_div_eq_round` for Python's true division of two integers. The [source-linked division proof](tests/CheckArithmetic.lean) applies the relative bound to `return x / y` for every integer pair in its domain. Python's built-in `abs(x)` is supported for integers, booleans and finite floats in the general evaluator. [Rounding lemmas](PythonFragment/Rounding.lean)

## Language coverage

| Module | What it defines |
| --- | --- |
| [Syntax](PythonFragment/Syntax.lean) | The expressions, statements and function bodies that a proof can inspect. |
| [Runtime](PythonFragment/Runtime.lean) | Python values, local variables, and dictionary contents. |
| [Dictionary](PythonFragment/Dictionary.lean) and [DictionaryLoop](PythonFragment/DictionaryLoop.lean) | Insertion order and the rule for copying dictionary entries to a record field. |
| [Numeric](PythonFragment/Numeric.lean) | Nearest-even rounding and truncation toward zero on the exact value of a finite float. |
| [Arithmetic](PythonFragment/Arithmetic.lean) | Exact rational and configurable finite binary arithmetic. |
| [Protected](PythonFragment/Protected.lean) | Pure return paths with local assignments, identity tests and external calls. Only an ordinary Python exception activates an `except Exception` handler. |
| [Semantics](PythonFragment/Semantics.lean) | How expressions evaluate, statements update a frame, and a function returns its result. |
| [Calls](PythonFragment/Calls.lean) and [ShortCircuit](PythonFragment/ShortCircuit.lean) | Evaluate expressions with a caller-supplied effect. Use `Calls.chain_prefix` to follow an arbitrary prefix of an `and` or `or` chain and `Calls.stop` to discard the remaining operands. |
| [SharedSet](PythonFragment/SharedSet.lean) | Evaluation of ordered calls with a single shared set of object identities. A local function captures its enclosing bindings, and `set.add` updates the caller’s set. |
| [Generator](PythonFragment/Generator.lean) | Ordered callback calls and yield points in a generator with nested loops. The proof can inspect every finite prefix of a reporting schedule. |
| [ForLoop](PythonFragment/ForLoop.lean) | A proof rule for a loop over a finite list. Prove an invariant for the empty prefix and show that executing one iteration preserves it. |
| [Comprehension](PythonFragment/Comprehension.lean) | Evaluation of nested comprehensions over finite lists, dictionary keys and integer ranges. Each generator binds its target locally and evaluates its filters in order. A false filter skips that iteration. The expression fragment also supports identity comparison with `None`. |
| [Extract](PythonFragment/Extract.lean) and [extract.py](PythonFragment/extract.py) | The Lean term `pythonFromFile%` reads a named function using CPython’s AST parser. The term `pythonDataclassFields%` reads the fields of a supported dataclass. The extractor maps supported AST nodes to the shared syntax and rejects unsupported nodes. |
| [Cartesian](PythonFragment/Cartesian.lean) | Order of finite products used by comprehensions. |

Python’s `and` and `or` evaluate operands from left to right and return the deciding operand, or the final operand if execution reaches it. The fragment shares one truth test across these operators, `bool`, `not`, conditions and comprehension filters. It covers the modeled built-in numbers, strings with a supplied text representation, and finite containers. Custom `__bool__` and `__len__` methods are outside its scope. The [short-circuit tests](tests/test_short_circuit.py) compare returned values and the order of callbacks with CPython.

The extractor checks static name bindings before interpreting built-ins. The [differential tests](tests/test_fragment_names.py) compare accepted programs with CPython and check rejection when an imported or built-in name is shadowed.

## Assumptions

The proof assumes that extraction and the evaluation rules agree with Python on the stated input domain. The model assumes built-in argument types, unmodified built-ins and module bindings, and sufficient resources. Integers are exact. A finite float is represented by its exact rational value for the one-argument calls to `round` and `int`. Unit-scaling proofs opt into exact rational multiplication, division by nonzero scalars, and integer powers of positive scalars. This abstracts floating-point rounding, underflow and overflow. Formal unit products retain the exponents of each native unit generator. The printed form of a scalar is supplied by the caller. Nonfinite values, mutation of an imported dictionary and dynamic class hierarchies require further semantics.

## Developing the library

Run `lake build --wfail` and `python3 -m pytest tests` here, then run `lake build --wfail` in both `examples/list-length/` and `examples/range-sum/`. The Python tests require pytest. To extend the fragment, add the syntax, AST translation and evaluation rule together, then test the new behavior against CPython. Downstream projects supply the behavior of any external functions used in their proofs.
