import RustFragment.Checked
import RustFragment.Fold

open Lean Elab Term

namespace RustFragment

/-- Run the source parser with a selected lowering mode. -/
def extract (path name : String) (options : Array String) : TermElabM Json := do
  let modulePath ← findOLean `RustFragment.Semantics
  let lib := (modulePath.parent >>= (·.parent)).getD "."
  let exe := (lib / "rust-tools" / "debug" / "rust-fragment-extract").addExtension
    System.FilePath.exeExtension
  let source := (System.FilePath.mk (← getFileName)).parent.getD "." / path
  let proc ← IO.Process.output { cmd := exe.toString, args := #[source.toString, name] ++ options }
  unless proc.exitCode == 0 do throwError "Rust extraction failed: {proc.stderr}"
  Lean.ofExcept (Json.parse proc.stdout)

/-- Parse a top-level function or an inherent method in a Rust source file.
Paths are relative to the Lean module containing the invocation. -/
elab "rustFromFile% " path:str name:str : term => do
  let json ← extract path.getString name.getString #[]
  return toExpr (← Lean.ofExcept (fromJson? (α := Function) json))

/-- Extract Result-returning Rust control flow with explicit call contracts. -/
elab "rustCheckedFromFile% " path:str name:str : term => do
  let json ← extract path.getString name.getString #["--checked"]
  return toExpr (← Lean.ofExcept (fromJson? (α := Checked.Function) json))

/-- Compile a Rust body with ordered-map iteration into a typed Lean function.
Interface operations supply the Rust calls listed at the use site. -/
syntax (name := foldFromFile) "rustFoldFromFile% " str str " using " ident : term

@[term_elab foldFromFile] def elabFoldFromFile : TermElab := fun stx expected => do
  match stx with
  | `(rustFoldFromFile% $path:str $name:str using $model:ident) => do
    let json ← extract path.getString name.getString #["--fold"]
    let program ← Lean.ofExcept (fromJson? (α := Fold.Term) json)
    let term ← program.syntax model.getId
    elabTerm term expected
  | _ => throwUnsupportedSyntax

/-- Compile a Rust body exposed through PyO3. Trust the binding macro for
dispatch and signature translation. Conditional compilation and other macros
on the selected method or implementation are rejected. -/
syntax (name := pyO3FromFile) "rustPyO3FromFile% " str str " using " ident : term

@[term_elab pyO3FromFile] def elabPyO3FromFile : TermElab := fun stx expected => do
  match stx with
  | `(rustPyO3FromFile% $path:str $name:str using $model:ident) => do
    let json ← extract path.getString name.getString #["--pyo3-body"]
    let program ← Lean.ofExcept (fromJson? (α := Fold.Term) json)
    elabTerm (← program.syntax model.getId) expected
  | _ => throwUnsupportedSyntax

/-- Evaluate a mutable receiver and retain its state on success and error.
Calls to mutable methods of the same type use state-transforming contracts. -/
syntax (name := stateFromFile) "rustStateFromFile% " str str " using " ident : term

@[term_elab stateFromFile] def elabStateFromFile : TermElab := fun stx expected => do
  match stx with
  | `(rustStateFromFile% $path:str $name:str using $model:ident) => do
    let json ← extract path.getString name.getString #["--state"]
    let program ← Lean.ofExcept (fromJson? (α := Fold.Term) json)
    elabTerm (← program.syntax model.getId) expected
  | _ => throwUnsupportedSyntax

/-- Compile a PyO3 method with a mutable receiver and retain the state on both
outcomes. The binding and standard-library trust boundaries match the body and
state extractors. -/
syntax (name := pyO3StateFromFile) "rustPyO3StateFromFile% " str str " using " ident : term

@[term_elab pyO3StateFromFile] def elabPyO3StateFromFile : TermElab := fun stx expected => do
  match stx with
  | `(rustPyO3StateFromFile% $path:str $name:str using $model:ident) => do
    let json ← extract path.getString name.getString #["--pyo3-state"]
    let program ← Lean.ofExcept (fromJson? (α := Fold.Term) json)
    elabTerm (← program.syntax model.getId) expected
  | _ => throwUnsupportedSyntax

end RustFragment
