import PythonFragment

open PythonFragment.Protected

private def fn := pythonProtectedFromFile% "fixtures/protected.py" "guarded"

private inductive V where
  | token (id : Nat) | integer (i : Int) | boolean (b : Bool) | callback

private def ops (result : Result V) : Operations V where
  integer i := .ok (.integer i)
  boolean b := .ok (.boolean b)
  truth | .boolean b => .ok b | _ => .error .unsupported
  identical | .token i, .token j => .ok (i == j) | _, _ => .error .unsupported
  name _ := .error .unsupported
  attr _ _ := .error .unsupported
  apply | .callback, [.token _] => result | _, _ => .error .unsupported
  multiply _ _ := .error .unsupported
  divide _ _ := .error .unsupported

def main : IO Unit := do
  for sentinel in [0, 1] do
    for result in [Except.ok (V.integer 9), .error .exception, .error .baseException, .error .unsupported] do
      match call (ops result) fn [.token 0, .token sentinel, .callback] with
      | .ok (.integer i) => IO.println i
      | .ok (.token 0) => IO.println "saved"
      | .error .baseException => IO.println "base"
      | .error .unsupported => IO.println "unsupported"
      | _ => throw (IO.userError "unexpected outcome")
