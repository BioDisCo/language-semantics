import PythonFragment

open Lean PythonFragment

private def counter := pythonClassFromFile% "fixtures/structured.py" "example.Counter"
private def searchFn := pythonFlowFromFile% "fixtures/structured.py" "search"
private def nestedFn := pythonFlowFromFile% "fixtures/structured.py" "nested"
private def quotientFn := pythonFlowFromFile% "fixtures/structured.py" "quotient"
private def shadowFn := pythonFlowFromFile% "fixtures/structured.py" "shadow"
private def customFn := pythonFlowFromFile% "fixtures/structured.py" "custom_error"
private def protectedFn := pythonFlowFromFile% "fixtures/structured.py" "protected"
private def cleanupFn := pythonFlowFromFile% "fixtures/structured.py" "cleanup_loop"
private def tripleFn := pythonFlowFromFile% "fixtures/structured.py" "triple"
private def entriesFn := pythonFlowFromFile% "fixtures/structured.py" "entries"

private def environment : Globals String where
  arithmetic := .exact
  constants := fun name => if name == "number" then some (.integer 42) else none
  functionCall
    | "operator.add", [.integer a, .integer b] => some (.integer (a + b))
    | _, _ => none

/-- Construction and a delegated method call preserve the update for all integer inputs. -/
example (x scale delta : Int) :
    (do
      let record ← counter.construct [.integer x] environment (keywords := [("scale", .integer scale)])
      let (.returned (.integer value), frame) ← counter.invoke record "advance" [.integer delta]
        environment (depth := 1) | none
      let .integer field ← (← frame.heap.recordAt record.address).fields "value" | none
      return (value, field)) = some (x * scale + delta, x * scale + delta) := by
  unfold counter environment
  simp_heap

private def counted := pythonFlowFromFile% "fixtures/structured.py" "counted"

example (x delta : Int) :
    (do
      let (.returned (.integer v), _) ← PlainClass.runFunction [("Counter", counter)] counted
        [.integer x, .integer delta] environment (depth := 1) | none
      return v) = some (x * 2 + delta) := by
  unfold counted counter environment
  simp_heap

set_option maxHeartbeats 800000 in
example :
    (do
      let r ← counter.construct [] environment
      let (.returned (.integer n), _) ← counter.invoke r "override" [] environment | none
      return n) = some 4 := by
  decide +kernel

structure Case where
  op : String
  args : List Int
  fuel : Nat := 0
  deriving FromJson

private def observe (run : Option (Flow.Outcome String)) : Json :=
  match run with
  | some (.returned (.integer n), _) => toJson n
  | some (.raised kind [.integer n], _) => Json.arr #[toJson kind, toJson n]
  | some (.outOfFuel, _) => toJson "bound"
  | _ => Json.null

private def check (c : Case) : Json := Id.run do
  let args := c.args.map (Value.integer (K := String))
  match c.op with
  | "custom" =>
    let g := {environment with exceptionAncestors := fun name =>
      if name == "InputError" then some ["ValueError", "Exception", "BaseException"] else none}
    return observe (Flow.call customFn args g)
  | "unknownClass" => return observe (Flow.call customFn args environment)
  | "protected" => return observe (Flow.call protectedFn args environment)
  | "cleanup" => return observe (Flow.call cleanupFn args environment)
  | "triple" => return observe (Flow.call tripleFn args environment)
  | "search" => return observe (Flow.call searchFn args environment)
  | "nested" => return observe (Flow.call nestedFn args environment c.fuel)
  | "quotient" => return observe (Flow.call quotientFn args environment)
  | "shadow" => return observe (Flow.call shadowFn args environment)
  | "entries" =>
    let rows := args.zipIdx.map fun (v, i) => (toString i, v)
    return observe (Flow.call entriesFn [.table rows] environment)
  | "counter" =>
    let [x, scale, change] := args | return Json.null
    let some r := counter.construct [x] environment (keywords := [("scale", scale)]) | return Json.null
    return observe (counter.invoke r "advance" [change] environment (depth := c.fuel))
  | _ => return Json.null

def main : IO Unit := do
  let input ← (← IO.getStdin).getLine
  let cases : List Case ← IO.ofExcept (Json.parse input >>= fromJson?)
  IO.println (toJson (cases.map check)).compress

private def bindFn := pythonFlowFromFile% "fixtures/structured.py" "bind"
private def emptyClass := pythonClassFromFile% "fixtures/structured.py" "example.Empty"
private def invalidClass := pythonClassFromFile% "fixtures/structured.py" "example.InvalidInitializer"
private def two := pythonFlowFromFile% "fixtures/structured.py" "allocate_twice"

example : observe (Flow.call bindFn [.integer 1] environment
    (keywords := [("c", .integer 3)])) = toJson (123 : Int) := by rfl
example : (Flow.call bindFn [.integer 1] environment).isNone := by decide
example : (Flow.call bindFn [] environment (keywords := [("a", .integer 1), ("c", .integer 3)])).isNone := by decide
example : (Flow.call bindFn [.integer 1, .integer 2] environment
    (keywords := [("b", .integer 4), ("c", .integer 3)])).isNone := by decide
example : (emptyClass.construct [] environment).isSome := by decide
example : (emptyClass.construct [.integer 1] environment).isNone := by decide
example : (invalidClass.construct [] environment).isNone := by decide
example : (PlainClass.runFunction [("Empty", emptyClass)] two [] environment).isSome := by decide
