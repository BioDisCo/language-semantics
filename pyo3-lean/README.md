# PyO3 calls in Lean

This package relates the existing Python evaluator to Rust source selections.
Run `lake build --wfail CheckBridge` and `lake test` here with Python 3.12 or
later and the sibling `rust-lean` checkout. Lake resolves `pythonLean` at
`python-lean-v0.3.0`. See [the fixture](tests/fixture.py) and
[the proofs](CheckBridge.lean).

## What crosses the boundary

* `pythonDispatch%` reads a saved method and the module-level assignment
  replacing it. `pythonGuardedCall%` produces a `PythonFragment.Expr` for
  the two-argument positional call inside a selected try block.
* `invoke` runs `PythonFragment.Protected.eval` with an operation for a
  callable, receiver, argument and result. The outer error describes the
  supported Python fragment. A successful evaluation can still contain
  a raised extension exception. The argument and result types can be
  instantiated with the actual records of a Rust extraction.
* `Codec`, `marshal` and `handle` give rules for decoding, raising an
  exception class and selecting a handler. `mutate` and `read_after`
  compare receiver state across aliases. `ArrayView` tracks the number
  and order of logical elements independently of physical strides.
* `pythonTypedFromFile%` uses CPython's AST for the surrounding typed
  fragment. It shares the typed term representation and elaborator with
  Rust. A dotted selector follows lexical scopes. An optional `@f,g`
  suffix abstracts free variables as extra parameters, in that order.
  A finite `for` loop updating one accumulator parameter lowers to a left
  fold when the iteration variable is unused after the loop.
  A call with one `**mapping` and no other keyword arguments passes the
  callable, positional arguments and mapping to `unpackKeywords`. The
  model must check that the callee accepts those names.
  Short-circuit operations pass subsequent operands as thunks. A final
  indexed assignment binds the right-hand side before the target and
  calls the model's `setItem` contract with value, receiver and index.
  Fixed tuple unpacking into names uses right-nested products. F-strings
  with `!r` use the model's `reprText` and `appendText` operations.
  Bare returns and final statement calls use `Except` with a unit result.
  A failing call still propagates its exception when its value is discarded.
  This translation is separate from the pinned Python evaluator.
* `pythonStateFromFile%` supports sequences of local bindings, fallible
  calls and direct receiver writes. Each successful call threads the
  current receiver into the continuation. A failure returns the state
  at the failing statement, including any earlier writes.
  The receiver can also be the first parameter of a free function.
  A stateful function can branch and return a value. A fresh local list
  copied from an existing value can accumulate changes in a finite loop
  before a single receiver assignment. Branches, local bindings,
  `continue`, `append` and explicit raises lower to `List.foldlM`.
  Only successful iterations feed the next one. This requires a pure
  iterator and lookups and an unaliased temporary list. Plain f-string
  fields use `formatText`. Dictionary literals without keys and the
  binary `|` operator use `emptyDict` and `bitOr`.
* `pythonControlFile%` reads all lexical function bodies in a file.
  `pythonControlFromFile%` selects a single unambiguous dotted name.
  [Control](PyO3/Control.lean) describes finite executions and their
  ordered actions. `Run` distinguishes fallthrough, break, continue,
  return and raised exceptions. It tracks the exception available to
  bare raises in handlers, executes loop and try else suites on normal
  completion and gives a transferring finalizer precedence over the
  saved outcome. The exit of a context manager may suppress an exception.
  A standalone yield includes the subsequent resume, throw or close.
  `Run.checked` lifts a static policy to every executed action.
  `Run.preserves` lifts local invariants over those actions, including
  failing steps and cleanup. `Run.completes` rules out escaping loop
  transfers from well-scoped code.
  Each action carries the source line, the CPython AST and a plan
  for evaluating its input expressions. The caller can supply a
  `Machine` directly or use `Runtime.machine` with the expression model.
* [Expression](PyO3/Expression.lean) sequences callee and arguments,
  preserves short-circuit operands and propagates exceptions and effects.
  A failed lookup or argument stops the invocation. `Eval.call_success`
  decomposes an invocation into the callee, evaluated arguments and
  dispatch. For ordinary positional calls `Eval.checked` proves policies
  for the actual number of arguments handed to dispatch. `Within.checked`
  applies the same checks to deferred code. The closure operation takes
  a body and setup values, including the outer iterable for a comprehension.
  The model is responsible for binding and running that body.
  Contracts interpret primitive operators, unpacking, star and keyword
  expansion, imports, assignment, suspension, truth tests and dynamic
  dispatch. Use pure truth tests when a nested logical operation in a
  Boolean context would duplicate a test. Statement completion receives
  the resulting values only on success. Multiple assignment to indexed
  targets delegates unpacking and stores to that contract.
  Summary fields for target paths and calls describe syntax only.
  A control proof by itself gives no value contract for those operations.
* [Post](PyO3/Post.lean) checks per-function value and effect contracts.
  A `Contract` names a lexical body and gives its return predicate and
  optional clauses for assignments, calls, exceptions and other operations.
  `verify_sound` requires exactly one definition. For every finite `Run`,
  `Conforms` relates actual evaluated values to the primitives that
  produced them. `Returns` assumes that a successful return delivers the
  value of its expression or the distinguished null for a bare return.
  A required clause must be visited successfully on every normal path.
  An optional clause still requires a matching source instruction and
  checks every matching evaluation. A write specifies the arguments of
  the store. Its effect on the heap needs a law for statement completion.
  `origins` takes the union over branch alternatives and short circuits.
  This loses correlations with guards, previous assignments, and between
  separate evaluations. A comprehension exposes its setup values here.
  The closure contract owns the computation over the iterable.
  `normal` and `no_success` distinguish returning a value from a body that
  always fails. For operations with a single expression origin, `inputs_eq`
  reduces the actual inputs to an equation in a deterministic algebra.
  That agreement assumption can be local to the individual action.
  The `earlier` theorem checks that reaching a consumer requires a
  successful producer earlier in the trace, even on an execution that
  eventually raises. The check is conservative inside loops and handlers.
* [Agreement](PyO3/Agreement.lean) relates two runtimes with the same
  observable values and possibly different states. Given a relation
  preserved by corresponding primitives and statement completions,
  `Eval.compare` and `Run.compare` prove equal results and traces with
  related final states. This includes exceptions and cleanup. Taking
  equality for the relation gives determinism under deterministic
  contracts. Termination of either interpreter is a premise.
* `rustExports%` reads PyO3 classes, renamed methods, constructors and
  module registrations from Rust. `pythonBindings%` records the imports,
  aliases and assignments in Python. Comparing the two checks declarations
  before macro expansion and execution of module initializers.
* `effectsFromFile%` projects every function onto explicit field writes
  and call names. The frame theorem applies to any sequence of those
  writes. This is a syntactic property. It does not detect effects of
  macro expansion, mutation through a buffer or arbitrary callees.

## Assumptions

The extractors parse files without importing the application. The parser,
lowering and correspondence between actual Python or Rust types and their
representations are trusted. A model supplies the meaning of globals,
methods, type tests, exceptions, keywords and library operations. It must
account for any observable failure or side effect. A typed expression is
pure unless its contract explicitly carries a result or state. Imports
use model-provided module bindings. The supported import guard models
module availability and assumes no subsequent import failure in the suite.
The first-return loop uses a model-provided sequential search operation.
Exception matching uses the class relation specified by the caller.
The bridge does not expand PyO3 macros, verify generated C code, the GIL,
lifetime and reference-count invariants, allocator failures or dynamic
replacement of the selected bindings.

List all consumed Python and Rust files as Lake inputs. Keep application
contracts and proofs in the consuming project. Test the actual extension
through its public API.
