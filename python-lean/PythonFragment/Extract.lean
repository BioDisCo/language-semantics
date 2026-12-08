import PythonFragment.Protected
import PythonFragment.Classes

/-! Reflect the function parsed from disk into a literal syntax tree. The
extractor and source file are tracked inputs of this Lake library. -/
open Lean Elab Term

namespace PythonFragment

/-- Embed the extractor from this library. Only the Python input path is relative
to the Lean file containing the proof. -/
private def extractor : String := include_str "extract.py"

private def readSource (mode path name : String) : TermElabM Json := do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let proc ← IO.Process.output {cmd := "python3", args := #["-I", "-B",
    "-c", extractor, mode, (dir / path).toString, name]}
  unless proc.exitCode == 0 do throwError "Python extraction failed: {proc.stderr}"
  Lean.ofExcept (Json.parse proc.stdout)

/-- Read a module-level integer literal used by an extracted function. -/
elab "pythonIntFromFile% " path:str name:str : term => do
  let json ← readSource "integerConstant" path.getString name.getString
  return toExpr (← Lean.ofExcept (fromJson? (α := Int) json))

elab "pythonFromFile% " path:str name:str : term => do
  let json ← readSource "function" path.getString name.getString
  return toExpr (← Lean.ofExcept (fromJson? (α := Function) json))

/-- Extract the initializer and instance methods of one plain Python class. -/
elab "pythonClassFromFile% " path:str name:str : term => do
  let json ← readSource "class" path.getString name.getString
  return toExpr (← Lean.ofExcept (fromJson? (α := PlainClass) json))

/-- Read a function with structured loops and early exits from production Python. -/
elab "pythonFlowFromFile% " path:str name:str : term => do
  let json ← readSource "flow" path.getString name.getString
  return toExpr (← Lean.ofExcept (fromJson? (α := Flow.Function) json))

/-- Reflect pure return paths that can catch ordinary Python exceptions. -/
elab "pythonProtectedFromFile% " path:str name:str : term => do
  let json ← readSource "protected" path.getString name.getString
  return toExpr (← Lean.ofExcept (fromJson? (α := Protected.Function) json))

/-- Observe a pure guarded function's terminal return or explicit exception.
Outcomes carry a None or exception-class tag and the value or message. -/
elab "pythonCheckedFromFile% " path:str name:str : term => do
  let json ← readSource "checked" path.getString name.getString
  return toExpr (← Lean.ofExcept (fromJson? (α := Function) json))

elab "pythonDataclassFields% " path:str name:str : term => do
  let json ← readSource "fields" path.getString name.getString
  return toExpr (← Lean.ofExcept (fromJson? (α := List String) json))

elab "pythonClosureFromFile% " path:str name:str : term => do
  let json ← readSource "closure" path.getString name.getString
  return toExpr (← Lean.ofExcept (fromJson? (α := ClosureFunction) json))

/-- Observe the yielded sequence of a finite, fully exhausted delegating generator. -/
elab "pythonYieldedFromFile% " path:str name:str : term => do
  let json ← readSource "generator" path.getString name.getString
  return toExpr (← Lean.ofExcept (fromJson? (α := Function) json))

elab "pythonGeneratorSteps% " path:str name:str : term => do
  let json ← readSource "generatorSteps" path.getString name.getString
  return toExpr (← Lean.ofExcept (fromJson? (α := GeneratorFunction) json))

end PythonFragment
