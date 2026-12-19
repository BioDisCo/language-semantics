import RustFragment
import PythonFragment

/-! A direct-write effect is an explicit assignment to a field or attribute,
including augmented assignment and Python deletion. This is a syntactic
overapproximation. Effects of callees, macros, descriptors, aliases to mutable
containers and foreign code require their own contracts. -/
namespace PyO3.Effects
open Lean Elab Term

structure Body where
  name : String
  writes : List String
  calls : List String
  exposed : Bool
  unchecked : Nat
  deriving Lean.FromJson, Lean.ToExpr, Inhabited

private def program := include_str "effects.py"

elab "effectsFromFile% " source:str : term => do
  let path := source.getString
  let json ← if path.endsWith ".rs" then
      RustFragment.extract path "" #["--effects"]
    else do
      unless path.endsWith ".py" do throwError "expected .rs or .py"
      let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
      let proc ← IO.Process.output {cmd := "python3", args := #["-I","-B","-c",program,
        (dir / path).toString]}
      unless proc.exitCode == 0 do throwError "Python extraction failed: {proc.stderr}"
      Lean.ofExcept (Json.parse proc.stdout)
  return toExpr (← Lean.ofExcept (fromJson? (α := List Body) json))

/-- The order, multiplicity and values of writes are unrestricted. -/
inductive Execution (b : Body) : (String → α) → (String → α) → Prop where
  | start (state) : Execution b state state
  | write {s t} (step : Execution b s t) (k : String) (v : α) (h : k ∈ b.writes) :
      Execution b s (fun j => if j = k then v else t j)

theorem frame {b : Body} {s t : String → α} (run : Execution b s t)
    {k : String} (untouched : k ∉ b.writes) : t k = s k := by
  induction run with
  | start => rfl
  | write _ j v h ih =>
    have ne : k ≠ j := by rintro rfl; contradiction
    simp [ne,ih]

/-- Composition allows a call stack or repeated invocations in any order. -/
inductive Calls (allowed : Body → Prop) : (String → α) → (String → α) → Prop where
  | start (s) : Calls allowed s s
  | step {s t u b} (before : Calls allowed s t) (ok : allowed b)
      (next : Execution b t u) : Calls allowed s u

theorem calls_frame {allowed : Body → Prop} {s t : String → α} (run : Calls allowed s t)
    {k : String} (untouched : ∀ b, allowed b → k ∉ b.writes) : t k = s k := by
  induction run with
  | start => rfl
  | step _ ok next ih => exact (frame next (untouched _ ok)).trans ih

end PyO3.Effects
