import PythonFragment

open Lean PythonFragment

private def box := pythonClassFromFile% "fixtures/class_lists.py" "example.Box"
private def other := pythonClassFromFile% "fixtures/class_lists.py" "example.Other"
private def share := pythonFlowFromFile% "fixtures/class_lists.py" "share_and_shadow"
private def replaceList := pythonFlowFromFile% "fixtures/class_lists.py" "replace_class_list"
private def appendFromClass := pythonFlowFromFile% "fixtures/class_lists.py" "append_from_class"
private def nested := pythonFlowFromFile% "fixtures/class_lists.py" "nested"

private def observed (out : Option (Flow.Outcome String)) := do
  let (.returned (.tuple [.boolean shared, .heapRef a, .heapRef b]), f) ← out | none
  return (shared, a != b, ← f.heap.listAt a, ← f.heap.listAt b)

/-- A mutation is visible through the class and a newly constructed instance.
Assigning a list to the second instance creates a separate field. -/
theorem share_and_shadow (x y : Int) :
    observed (PlainClass.runFunction [("Box", box)] share [.integer x, .integer y]) =
      some (true, true, [.integer x], [.integer y]) := by
  unfold observed box share
  simp_heap

/-- Augmented assignment mutates the inherited list and binds it on the instance.
After a class rebind, only the instance with its own field retains the old list. -/
theorem replace_class_list (x y : Int) :
    observed (PlainClass.runFunction [("Box", box)] replaceList [.integer x, .integer y]) =
      some (false, true, [.integer x], [.integer y, .integer x]) := by
  unfold observed box replaceList
  simp_heap

private def imported := pythonFlowFromFile% "fixtures/imported_class.py" "update_imported"

private def numbers (h : Heap String) (a : Nat) : Option (List Int) := do
  (← h.listAt a).mapM fun v => do
    let .integer n := v | none
    return n

private def resultPair (out : Option (Flow.Outcome String)) := do
  let (.returned (.pair (.heapRef a) (.heapRef b)), f) ← out | none
  return (← numbers f.heap a, ← numbers f.heap b)

private def scenario (x y : Int) : Option Json := do
  let args := [Value.integer (K := String) x, .integer y]
  let classes := [("Box", box)]
  let (.returned _, f) ← PlainClass.runFunction classes share args | none
  let (.returned (.heapRef addr), g) ← PlainClass.runFunction classes appendFromClass
    [.integer y] (heap := f.heap) | none
  let shared ← numbers g.heap addr
  let updated := PlainClass.runFunction [("class_lists.Box", box)]
    imported [.integer x] (heap := g.heap)
  let importedLists ← resultPair updated
  let (_, lastFrame) ← updated
  let nestedLists ← resultPair (PlainClass.runFunction [("Other", other)]
    nested [.integer x] (heap := g.heap))
  let (.returned (.tuple [.boolean same, .heapRef a, .heapRef b]), lastFrame) ←
    PlainClass.runFunction classes replaceList args (heap := lastFrame.heap) | none
  let replaced := Json.arr #[toJson same, toJson (← numbers lastFrame.heap a), toJson (← numbers lastFrame.heap b)]
  return Json.arr #[toJson shared, toJson importedLists, toJson nestedLists, replaced]

def main : IO Unit := do
  let cases : List (Int × Int) ← IO.ofExcept (Json.parse (← (← IO.getStdin).getLine) >>= fromJson?)
  IO.println (toJson (cases.map fun (x, y) => scenario x y)).compress
