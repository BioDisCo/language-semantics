# Python semantics in Lean

`PythonFragment` extracts a named function from a Python source file using CPython’s AST parser. Lean evaluates the extracted syntax. A downstream theorem can state a property for every input in its domain. The package uses Lean 4.35.0 and requires `python3` on the build path.

[Worked example: prove that a Python loop sums a range of integers.](example.md)

## Using the package

Add this dependency to the downstream project's `lakefile.toml`, run `lake update pythonLean`, and commit both the lakefile and the generated `lake-manifest.json`. The tag names the release and the manifest fixes its exact Git commit. To upgrade, change the tag, run the same update command, and rebuild the proofs. The downstream project pins its Lean compiler separately in `lean-toolchain`.

```toml
[[require]]
name = "pythonLean"
git = "https://github.com/BioDisCo/language-semantics.git"
rev = "python-lean-v0.1.0"
subDir = "python-lean"
```

In a proof file, `import PythonFragment` and use `pythonFromFile% "example.py" "list_length"`. The Python path is relative to that proof file. Register each Python source as a Lake `input_file` and list it in the proof library’s `needs` so edits trigger a rebuild. The [minimal list-length example](examples/list-length/) includes the Python function, the theorem and the complete consumer lakefile.

## Language coverage

| Module | What it defines |
| --- | --- |
| [Syntax](PythonFragment/Syntax.lean) | The expressions, statements and function bodies that a proof can inspect. |
| [Runtime](PythonFragment/Runtime.lean) | Python values, local variables, and dictionary contents. |
| [Dictionary](PythonFragment/Dictionary.lean) and [DictionaryLoop](PythonFragment/DictionaryLoop.lean) | Insertion order and the rule for copying dictionary entries to a record field. |
| [Numeric](PythonFragment/Numeric.lean) | Nearest-even rounding and truncation toward zero on the exact value of a finite float. |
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
