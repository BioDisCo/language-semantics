# Rust source proofs in Lean

`rustFromFile% "file.rs" "Type::method"` and `rustFromFile% "file.rs" "function"` read a real Rust file relative to the calling Lean file. The extractor parses the file with the locked Rust crate `syn`. It selects one top-level function or inherent method, lowers its body to expressions, and rejects unsupported syntax in that body. The Lean evaluator binds arguments in declaration order and evaluates the resulting expressions. The Rust compiler should type-check the input independently.

The fragment covers immutable `f64` arguments, a shared receiver, reading `*self`, names, parentheses, immutable initialized lets, tail expressions, and exhaustive matches with unguarded tuple or named variant fields. It supports the four arithmetic operations, `powf`, `ln`, `exp`, `to_bits`, and equality on the resulting words. Direct unary functions receive a separate call model keyed by the Rust path. An undefined function or numeric primitive fails evaluation. Variant inputs carry a qualified name and fields. Tuple positions start at zero. The fragment assumes ordinary built-in numeric types and methods and plain enums with their declared fields. It does not expand macros, resolve crate-wide names, check traits, model memory, or type-check Rust. Compile-time configuration and procedural attributes on the selected function or impl are rejected.

Choose an `Arithmetic` interpretation in each theorem. The supplied `binary64` uses Lean's Float operations and exposes the 64-bit representation. A consumer can interpret the operations over exact reals for algebraic properties and impose domain hypotheses for division and logarithms.

### Result-returning registry and lookup code

`rustCheckedFromFile%` reads functions with immutable locals, an optional borrowed receiver, early-return guards, named record construction, ordinary calls, method calls, `!`, short-circuit `&&`, inequality, and `?`. A `Checked.Interface` specifies the observable results of the external calls, equality of opaque values and the error conversion applied by `?`. Tuple constructors and calls such as `Box::new` have explicit contracts. The evaluator preserves argument order and distinguishes a Rust `Err` from an undefined observation. A mutable receiver is supported only under an interface whose observations remain valid after preceding calls, for example a transparent lookup cache. Allocation failure, panics and arbitrary mutable state are outside this model.

### Typed loops, matches and mutable receivers

`rustFoldFromFile% "file.rs" "Type::method" using Model` elaborates a Rust body to a typed Lean function. It accepts finite iterator loops, initialized and mutable locals, owned records, immutable borrows, shared `ref` bindings in match arms, tuple and enum patterns, closures, early returns, refutable `let ... else` bindings whose failure block returns, and propagation of an `Option` or `Result` with `?`. A trait implementation can be selected as `"&Type::Trait::method"`. The selector can include the qualified trait path and its type arguments, for example `"Choice::From<i16>::from"`. Lifetime parameters in function signatures are erased. The Rust compiler checks borrowing and types.

Guarded enum matches with a final wildcard evaluate the scrutinee once. A false guard continues at the next arm in its original scope.

The extractor emits a closed term language. Lean resolves field projections, constructors and external calls in the consumer's explicit `Model` namespace. A consumer can bind a method to another extracted body. The built-in meanings cover finite folds, short-circuit conditions, ordered map updates, arithmetic operators and vector stack operations. A call `value.hash(&mut state)` threads the updated local hasher into the next statement. Casts to `isize` use the consumer’s target-width interpretation. Vector lists preserve Rust iteration order. Map proofs use unique keys. Methods on iterators and primitive numeric types have the contracts supplied at the use site. Inspect those contracts when interpreting a theorem.

`rustStateFromFile% "file.rs" "Type::method" using Model` targets methods with an `&mut self` receiver. Its result pairs the return value with the final receiver. For fallible calls the state is present on both success and failure. Updating a map field applies the corresponding field setter. A sequenced call to another mutable inherent method threads its updated receiver through the continuation. The fragment accepts conditionals, early returns outside loops and finite loops in infallible receiver methods. The test fixture includes a method that updates a map and subsequently returns an error.

The elaborators reject unsupported syntax in selected bodies. Their trusted boundary includes parsing and lowering with `syn`, the chosen standard-library and call models, and the correspondence of modeled values to the compiled Rust types. Numeric theorems may choose exact arithmetic or binary64. These are source-level proofs, with ordinary Rust type checking performed separately.

## Use from another project

With adjacent checkouts and the consumer's Lake package in `lean/`, add the dependency and track each Rust input:

```toml
[[require]]
name = "rustLean"
path = "../../language-semantics/rust-lean"

[[input_file]]
name = "rustSource"
path = "../src/example.rs"
text = true

[[lean_lib]]
name = "Proofs"
needs = ["rustSource"]
```

Generate the manifest with `lake update`. Run `lake build --wfail` to check the proofs. Rust and Cargo are required at elaboration time. Cargo downloads the locked extractor dependencies on first use. Pin a published Git revision and set `subDir = "rust-lean"` when distributing a consumer independently.

The shared tests in `CheckRust.lean` cover variant patterns, failed bindings, fallible calls, weighted loops, vector order and receiver updates. Run `lake test` and `cargo test --locked --manifest-path extractor/Cargo.toml` in this directory.

The typed fragment also supports zero-based finite `usize` ranges, passing a
source function item to an iterator, calling a bound callback, single-field
tuples, character and string patterns, borrowed byte ranges, iterator steps, closures with multiple arguments, and the FIFO order of `VecDeque::pop_front` / `push_back`. Models
supply contracts for callbacks, including state threading when they mutate an
owner. `rustPyO3FromFile%` reads Rust bodies before PyO3 generates the binding
trampolines. It accepts a bare `#[pymethods]` implementation and optional
`#[pyo3(signature = ...)]` metadata on a method. The ordinary extraction modes
continue to reject those attribute macros.

In an infallible `&mut self` method a `for` loop threads the receiver
along with mutable locals. A fallible stateful loop is rejected until
the lowering can preserve its final receiver on early error.

A method statement on a mutable local with no built-in rule requires a
typed `update_<method>` contract from the old receiver and arguments to the
new receiver. Its Rust return value is discarded. Other effects must be
outside the observation. A local `sort()` uses the ordering contract
`method_sort`.

A selected local `next` or `swap_remove` binds both its return value and the updated container. Sorting uses the consumer’s typed key-order model. String slice proofs must establish UTF-8 boundaries and vector-index proofs must establish valid indices.

Use `rustPyO3StateFromFile% "file.rs" "Type::method" using Model` to retain the mutable receiver on success and failure in a PyO3 method. It accepts the same binding attributes as the PyO3 body extractor.

A tail `if` or `if let` may contain fallible bindings in either branch.
The unselected branch has no effect. Plain local record fields support the
same map updates as receiver fields, with the corresponding field setter.

A generic `get_type::<T>()` retains its named type argument in the model operation. The PyO3 extractor accepts the spelling lint `#[allow(non_snake_case)]`.

In a fold returning `Result` or `Option`, a local initialized by an `if` or `if let`
or a block may use `?` in local bindings and in the final branch value.
The continuation runs only on success. These value blocks support local
bindings without changes to outer state.

For `Hash::hash` with a shared receiver, a borrowed mutable hasher and an
implicit unit return, the fold result is the final hasher state. Each
`key.hash(state)` uses the model's `method_hash`. A `sort_by` statement
uses `method_sort_by` with the extracted comparator. The model must supply
the Rust order and account for ties. As with other folds, external calls
must have no unmodeled effects.

Methods with a mutable receiver and implicit unit return retain the final
receiver beside `()`. A standalone `drop(x);` uses the caller's `call_drop`
contract. Only use this for drops whose effects are unobservable in the
chosen model, such as releasing a guard in a single-threaded snapshot.

### Additional typed expressions

The fold extractor supports shared reference patterns, nullary local
closures, literal module-level `usize` constants, and chained fallible
method calls such as `reader.read()?.extract()?`. Earlier errors bypass
the rest of the chain. For immutable patterns of the form `E::V { .. }`,
the type model supplies a `tag_E_V` pattern and must retain any payload
observed by the caller. A model can supply contracts for a selected
`format!` or `write!` call and typed extraction or instance checks.
PyO3 method selection uses Rust identifiers and permits a Python name
attribute. Generated methods, the ABI and the actual Python class binding
remain outside that selection.

The `--effects` mode uses `syn` to collect function bodies, direct assignments
to named fields, method call sites, explicit unsafe blocks and unsafe
function declarations. It skips test functions and test modules. This is
a projection before macro expansion. See [the PyO3 package](../pyo3-lean/)
for the corresponding frame theorem across Rust and Python files.

For an ordered map local, `map.sort_keys()` uses the model's
`method_sort_keys`. Prove that the result has exactly the original entries
in key order before relying on determinism of downstream computations.

For a map field, a statement of the form
`self.map.entry(k).or_insert_with(|| v);` preserves an occupied entry and
inserts the fallback only at a missing key. The closure must be pure and
total. The model observes the resulting map and ignores allocation cost.

A `while` loop in an `Option` function carries the mutable locals through
`Fold.whileOption`. The step evaluates the Rust condition and returns
`some (.yield state)` for another iteration, `some (.done state)` on exit,
and `none` on propagated failure. A `continue` uses the latest local values
in the innermost loop. A `Fold.Run` derivation proves finite execution,
including for a failing run. The equation returning `none` alone cannot
distinguish failure from divergence in this partial fixed point.
`Advance` in `CheckRust.lean` proves termination and the result for all
starting positions and bounds.

For a mutable local `x`, discarded calls of the forms `let _ = x.f(a);`,
`x.f(a)?;` and `x.f(a).convert()?;` use a model operation `transition_f`
returning the result and updated local. The latter two forms are supported
in `Result` folds. A nullary adapter consumes the result before propagation.
The next statement and next loop iteration see the updated local, even
when `let _` ignores an error. This rule assumes an owned receiver without
observable aliasing. The `Slots` fixture checks both success and failure.

List-form `vec!` preserves element order, including for the empty vector.
The repetition form is rejected. Unguarded `matches!` without pattern
bindings evaluates its scrutinee once. Top-level or-patterns denote the
union of their cases. Compound assignment to a named field of a mutable
local or tracked receiver uses the corresponding field setter.

A `Result` loop uses `Fold.whileResult` and the model's `diverged` marker.
Reserve a marker outside the ordinary error classes, for instance `none`
in an optional error type. `Fold.ResultRun` proves finite execution on
success, a loop exit, or a propagated error. Its result is independent of
the choice of marker. The fragment still rejects loops that also mutate a
borrowed receiver in a fallible method.

A binding of the form `let r = self.action(...);` in a mutable receiver
method carries both the returned value and the updated receiver. A bare
`return;` retains the receiver's current state. An independent update
`for v in self.field.values_mut() { v.action(...); }` maps the supplied
`update_action` transition over the values in an ordered map, preserving
its keys. Arguments must be invariant across iterations. The model
assumes no other observable effect of this call. The typed fragment
exposes a floating-point half-open range as a pair of endpoints with a
consumer-supplied membership operation. A literal `include_str!` path
is passed to `macro_include_str` so clients can quantify over the contents.

The PyO3 extractor accepts an unadorned `#[pymodule]` free function.
Generic `add_class` calls retain the specified class path, including
the module qualifier. The model for module creation must specify the
outcome of registering each class and exception.

For ordinary instance methods the export scan also emits `inputs` rows
with the owner, Rust name and declared argument slots in order. It drops
the Rust receiver (including a leading `Bound<Self>` or `PyRef<Self>`)
and injected `Python` tokens. These are implementation slots. Default
arguments, keyword rules, Python overrides and the generated wrapper
require separate checks.
