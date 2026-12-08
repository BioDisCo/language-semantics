# Language semantics in Lean

This repository is intended for reusable Lean semantics for **Python and Rust**. A project can use a language package to state and prove properties of its own source code. The language definitions and their tests live here. Application code and theorems about it live in the consuming project.

To verify the core behavior of another library, start with the [philosophy](approach/README.md#philosophy) or copy the [example prompt](approach/README.md#possible-prompt).

| Language | Status |
| --- | --- |
| [Python](python-lean/) | A Lake package for extracting and evaluating a supported fragment of Python. Includes a [standalone example](python-lean/examples/list-length/). |
| Rust | Planned. |

The initial Python library was extracted from [MobsPy](https://github.com/ROBACON/mobspy/tree/06ae8a590b68bb2cefd9d737eebe3390b11aff04/lean/PythonFragment). It is designed for MobsPy, unit-jit and other projects verifying Python code.

## Contributors

Matthias Fuegger and Thomas Nowak.

[MIT license](LICENSE).
