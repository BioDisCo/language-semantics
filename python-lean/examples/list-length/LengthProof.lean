import PythonFragment

open PythonFragment

private def listLength : Function := pythonFromFile% "example.py" "list_length"

/-- For every finite list, the extracted Python function returns its length. -/
theorem listLength_correct (items : List (Value String)) :
    (call listLength [.list items]).map Prod.fst = some (.integer items.length) := by
  rfl
