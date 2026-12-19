import PythonFragment.Extract
import RustFragment

namespace PyO3
open Lean Elab Term

private def translator := include_str "extract.py"

private def read (mode source name : String) : TermElabM Json := do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let proc ← IO.Process.output {cmd := "python3", args := #["-I","-B","-c",translator,
    mode,(dir / source).toString,name]}
  unless proc.exitCode == 0 do throwError "Python extraction failed: {proc.stderr}"
  Lean.ofExcept (Json.parse proc.stdout)

elab "pythonGuardedCall% " source:str name:str : term => do
  let json ← read "call" source.getString name.getString
  return toExpr (← Lean.ofExcept (fromJson? (α := PythonFragment.Expr) json))

elab "pythonDispatch% " source:str name:str : term => do
  let json ← read "dispatch" source.getString name.getString
  return toExpr (← Lean.ofExcept (fromJson? (α := List String) json))

elab "pythonTypedFromFile% " source:str name:str " using " model:ident : term <= expected => do
  let json ← read "typed" source.getString name.getString
  let program ← Lean.ofExcept (fromJson? (α := RustFragment.Fold.Term) json)
  elabTerm (← program.syntax model.getId) expected

elab "pythonStateFromFile% " source:str name:str " using " model:ident : term <= expected => do
  let json ← read "state" source.getString name.getString
  let program ← Lean.ofExcept (fromJson? (α := RustFragment.Fold.Term) json)
  elabTerm (← program.syntax model.getId) expected

elab "pythonBindings% " source:str : term => do
  let json ← read "bindings" source.getString ""
  return toExpr (← Lean.ofExcept (fromJson? (α := List (List String)) json))

elab "rustExports% " source:str : term => do
  let json ← RustFragment.extract source.getString "" #["--pyo3-exports"]
  return toExpr (← Lean.ofExcept (fromJson? (α := List (List String)) json))

end PyO3
