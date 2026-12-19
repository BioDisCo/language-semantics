import PythonFragment

open Lean PythonFragment

set_option maxHeartbeats 400000

private def box := pythonClassFromFile% "fixtures/shared.py" "example.Box"
private def shared := pythonFlowFromFile% "fixtures/shared.py" "shared"
private def indexed := pythonFlowFromFile% "fixtures/shared.py" "indexed"
private def interrupted := pythonClassFromFile% "fixtures/shared.py" "example.Interrupted"
private def afterError := pythonFlowFromFile% "fixtures/shared.py" "after_error"

private def visible (xs : List (Value String)) (x y : Value String) := do
  let (original, h) := Heap.allocate (#[] : Heap String) (.listData xs)
  let (.returned (.pair (.heapRef left) (.heapRef right)), f) ←
    PlainClass.runFunction [("Box", box)] shared [.heapRef original, x, y] (depth := 1) (heap := h)
    | none
  let l ← f.heap.recordAt left
  let r ← f.heap.recordAt right
  let .heapRef a ← l.fields "items" | none
  let .heapRef b ← r.fields "items" | none
  let .heapRef peerR ← l.fields "peer" | none
  let .heapRef peerL ← r.fields "peer" | none
  return (left != right && peerR == right && peerL == left && b == original && a != b,
    ← f.heap.listAt a, ← f.heap.listAt b)

/-- For every initial list and pair of integer payloads, exactly one field is rebound;
the other still aliases the input list. The two objects retain their mutual references. -/
theorem shared_fields (xs : List (Value String)) (x y : Int) :
    visible xs (.integer x) (.integer y) =
      some (true, [.integer y], (xs ++ [.integer x]) ++ [.integer y]) := by
  unfold visible box shared
  simp_heap

private def integerResult (out : Option (Flow.Outcome String)) := do
  let (.returned (.integer n), _) ← out | none
  return n

example (x : Int) : integerResult (PlainClass.runFunction [("Interrupted", interrupted)]
    afterError [.integer x]) = some x := by
  unfold integerResult interrupted afterError
  simp_heap

example (x y : Int) : integerResult (Flow.call indexed [.integer x, .integer y] (K := String))
    = some (y + x) := by
  unfold integerResult indexed
  simp_heap


private def inPlace := pythonFlowFromFile% "fixtures/shared.py" "in_place"
private def parent := pythonClassFromFile% "fixtures/shared.py" "example.Parent"
private def childResult := pythonFlowFromFile% "fixtures/shared.py" "child_result"
private def sharedElement := pythonFlowFromFile% "fixtures/shared.py" "shared_element"
private def mutateLoop := pythonFlowFromFile% "fixtures/shared.py" "mutation_during_iteration"

private def numbers (vs : List (Value String)) : Option (List Int) :=
  vs.mapM fun v => do
    let .integer n := v | none
    return n

structure Case where
  xs : List Int
  x : Int
  y : Int
  deriving FromJson

private def observe (c : Case) : Option Json := do
  let x := Value.integer (K := String) c.x
  let y := Value.integer (K := String) c.y
  let (aliases, left, right) ← visible (c.xs.map Value.integer) x y
  let (.returned (.pair (.heapRef a) (.heapRef b)), frame) ←
    PlainClass.runFunction [("Box", box)] inPlace [x, y] | none
  let old ← frame.heap.listAt a >>= numbers
  let new ← frame.heap.listAt b >>= numbers
  let child ← integerResult (PlainClass.runFunction [("Box", box), ("Parent", parent)] childResult [x, y] (depth := 1))
  let caught ← integerResult (PlainClass.runFunction [("Interrupted", interrupted)] afterError [x])
  let index ← integerResult (Flow.call indexed [x, y])
  let (.returned (.boolean same), _) ← Flow.call sharedElement [x, y] | none
  return Json.arr #[toJson aliases, toJson (← numbers left), toJson (← numbers right),
    toJson (a != b), toJson old, toJson new, toJson child, toJson caught, toJson index,
    toJson same, toJson ((Flow.call mutateLoop [x]).isNone)]

def main : IO Unit := do
  let cases : List Case ← IO.ofExcept (Json.parse (← (← IO.getStdin).getLine) >>= fromJson?)
  IO.println (toJson (cases.map observe)).compress
