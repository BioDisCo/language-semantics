# Verifying functions and classes

Use `pythonFlowFromFile%` for a function with ordinary branches, loops or early returns. Use `pythonClassFromFile%` to read a plain class, including its initializer and methods. Both use the same expression evaluator and arithmetic profiles as `pythonFromFile%`.

## A constructor and a method call

The [Python example](tests/fixtures/structured.py) defines a counter. Its constructor sets the value to the initial input times its scale. The function `counted(x, delta)` constructs a counter with scale two, calls a method which delegates to another method, and reads the field. We prove that it returns \(2x + \mathit{delta}\) for all Python integers.

```lean
import PythonFragment
open PythonFragment

private def counted := pythonFlowFromFile% "tests/fixtures/structured.py" "counted"
private def counter := pythonClassFromFile% "tests/fixtures/structured.py" "example.Counter"

example (x delta : Int) :
    (do
      let (.returned (.integer v), _) ← PlainClass.runFunction [("Counter", counter)] counted
        [.integer x, .integer delta] (K := String) (depth := 1) | none
      return v) = some (x * 2 + delta) := by
  unfold counted counter
  simp_heap
```

The Python path is relative to the Lean proof file. The binding connects the name used at the call site to the extracted class. Give classes from different modules their qualified names, for example `metrics.Counter`. A method starts with fresh local variables and shares the caller’s heap. The depth of one permits the call from `advance` to `add`. Register the Python files as Lake inputs for automatic rebuilding. [Compiled example and tests](tests/CheckFlow.lean)

## Supported programs

| Python feature | How to use it |
| --- | --- |
| Local variables and signatures | Bind positional-only, ordinary and keyword-only parameters. Immutable literal defaults are supported. Missing, duplicate and unexpected arguments fail binding before the body runs. |
| Module namespaces | Static absolute imports and relative imports in packages with `__init__.py`, including dotted module names, `import … as …` and `from … import … as …`, resolve to qualified names. Supply external values and pure operations through `Globals`. Local bindings take precedence. |
| Branches and loops | Nest `if`, `elif`, `for` and `while`. Return from inside a loop, use `break` or `continue`, and use a loop `else` on normal exhaustion. A bare return or falling off the end returns Python `None`. |
| Iteration | Iterate over finite sequences, signed one-, two- and three-argument ranges, ordered dictionary items, `reversed` and `enumerate` with a positional starting index. Two-name loop targets unpack pairs. The iterable and its iteration order must stay stable during the loop. |
| Exceptions and cleanup | Explicitly raise a supported built-in exception with its arguments. For a project exception with a standard constructor, supply its ancestor names in `Globals.exceptionAncestors`. A single unnamed handler may match a class, a tuple of classes or all modeled exceptions. Loop transfers, returns and explicit raises run the `finally` block. A `return` or `raise` in cleanup takes precedence. |
| Arithmetic | Python integers are unbounded. Integer floor division and remainder support either sign of nonzero divisor. Scalar ordered comparisons include `<=` and `>=`. Exact and finite binary profiles are selectable for arithmetic on floats. |
| Classes and attributes | Construct an ordinary class with an explicit `__init__`, or use the default empty constructor. Class attributes accept scalar literals and list displays, including nested lists. Read, mutate or rebind attributes through the class and its instances. An instance assignment shadows the class attribute. |
| Methods | A receiver method can delegate to another method as a statement, as a simple assignment, or in a return. `PlainClass.construct` and `PlainClass.invoke` also let a proof examine state across calls. |

## Lists declared on a class

For `class Box: items = []`, Python allocates the list when the class definition executes. Every instance inherits that same list until it assigns its own `items`. An append through an instance changes the shared list. Assigning `box.items = []` creates an instance field. With `box.items += [x]`, Python both extends the list and stores it on the instance, so a later `Box.items = []` leaves that instance pointing to the former list. [Python example](tests/fixtures/class_lists.py) · [Lean proofs](tests/CheckClassLists.lean)

To model successive calls in one module, pass the preceding result’s `frame.heap` to the next `runFunction` call and reuse the qualified class name given to `pythonClassFromFile%`. The name used at a call site may differ across modules. A fresh heap starts at the class definition. If module setup later mutates the class, run that setup before the function you want to verify.

## Bounds and assumptions

Finite `for` loops need no iteration bound. Pass `fuel := n` for a `while` loop that enters its body at most \(n\) times. Each nested loop gets its own bound. If a true guard requires another iteration, `Flow.call` returns `.outOfFuel`. The [loop proof rule](PythonFragment/FlowRules.lean) lets you establish a sufficient bound for every input by showing that a natural-number variant decreases at each iteration.

Objects and mutable list displays have addresses in a shared heap. Assignment copies a reference. A field rebind changes one slot, and a list mutation is visible through every alias. Nested calls share the heap even when a method or constructor raises. For example, if two boxes refer to the same list, appending through either box updates that list. Replacing the list in one box leaves the other box pointing at the original. [Python example](tests/fixtures/shared.py) · [Source proof](tests/CheckHeap.lean) · [Heap laws](PythonFragment/Heap.lean)

To supply an existing mutable list to a proof, use `Heap.allocate` with `.listData xs`, pass `.heapRef address` at each aliased argument, and supply `heap := h` to `PlainClass.runFunction`. Read the result through `frame.heap.listAt` or `frame.heap.recordAt`. A `Value.list` argument supplies a read-only sequence. Supported mutations include `append`, indexed writes, and in-place list addition. A shallow copy gets a fresh address and retains the references of its elements. Finite loops over heap lists require a stable iterable between iterations. A write through an alias invalidates that rule.

Shared mutable dictionaries, inheritance, descriptors, metaclasses, dynamic imports and arbitrary decorators need further semantics. Method calls embedded inside larger arithmetic expressions also need further support for their effects. The namespace model assumes stable module bindings, and external functions have the interpretation supplied by the proof. Source annotations serve as type documentation. `Flow.call` represents an unsupported operation or a failed binding by an absent result. Explicit raises carry their exception class and arguments. Built-in operation failures such as division by zero still return no result in this interface. To model an external operation that raises, use the [protected fragment](PythonFragment/Protected.lean).

## Checking a new project

Run `python3 tools/survey.py path/to/package` from this directory. The report counts accepted module functions and directly declared methods and lists the first extraction blocker for each rejected body. Acceptance measures syntax coverage. A correctness claim also requires an input domain, interpretations for external calls and a proof.
