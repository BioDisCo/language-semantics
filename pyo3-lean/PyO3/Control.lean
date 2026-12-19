import PyO3.Expression

/-! Structured Python execution over a parameterized expression and storage
semantics. The active exception and completion of each suite are distinct.
For generator bodies a suspension operation includes the eventual resume,
throw or close. Only finite executions are described. -/
namespace PyO3.Control
open Lean Elab Term

inductive Kind where
  | execute | returnValue | raiseError | define | suspend
  | iterate | advance | test | matches | bindError | clearError
  | enter | bindEnter | exitManager
  deriving Lean.FromJson, Lean.ToExpr, Inhabited, DecidableEq

structure Action where
  kind : Kind
  line : Nat
  detail : String
  inputs : Expression.Plan
  dest : String
  rhs : String
  arguments : List String
  name : String
  targets : List String
  calls : List String
  deriving Lean.FromJson, Lean.ToExpr, Inhabited, DecidableEq

inductive Code where
  | skip | stop | again | rethrow
  | atom (op : Action)
  | seq (first rest : Code)
  | branch (test : Action) (yes no : Code)
  | loop (test : Action) (body other : Code)
  | protect (body handler other : Code)
  | cleanup (body finalizer : Code)
  | managed (body : Code) (leave : Action)
  deriving Lean.FromJson, Lean.ToExpr, Inhabited

structure Body where
  name : String
  line : Nat
  code : Code
  deriving Lean.FromJson, Lean.ToExpr, Inhabited

private def translator := include_str "control.py"

private def read (path : String) : TermElabM (List Body) := do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let proc ← IO.Process.output {cmd := "python3", args := #["-I","-B","-c",translator,
    (dir / path).toString]}
  unless proc.exitCode == 0 do throwError "Python extraction failed: {proc.stderr}"
  Lean.ofExcept (Json.parse proc.stdout >>= fromJson?)

elab "pythonControlFile% " source:str : term => do
  return toExpr (← read source.getString)

elab "pythonControlFromFile% " source:str name:str : term => do
  let [body] := (← read source.getString).filter (·.name == name.getString)
    | throwError "expected one function named {name.getString}"
  return toExpr body.code

inductive Exit (V : Type) where
  | next | stop | again
  | returned (value : V)
  | raised (error : V)
  deriving Inhabited, DecidableEq

abbrev Reply (V : Type) := Except V (V × Bool)

variable {V S : Type}

/-- An expression contract produces a value and, for conditions, the
truth decision, or raises an exception. It may change the state even
on an exceptional path. The operation includes its full CPython AST. -/
abbrev Machine (S V : Type) := Action → Option V → S → Reply V → S → Prop

/-- The caller supplies variable lookup, primitive operators and dynamic
dispatch. Statement completion can bind targets, write or raise. Control
selects the next suite only after the expression inputs are evaluated. -/
structure Runtime (S V : Type) where
  model : Action → Option V → Expression.Model S V
  complete : Action → Option V → List V → S → Reply V → S → Prop

inductive Execution (rt : Runtime S V) (a : Action) (e : Option V) (s : S) :
    Reply V → S → List Expression.Site → Prop where
  | failed : Expression.Eval (rt.model a e) a.inputs s (.error err) t sites →
      Execution rt a e s (.error err) t sites
  | completed : Expression.Eval (rt.model a e) a.inputs s (.ok vs) u sites →
      rt.complete a e vs u r t → Execution rt a e s r t sites

def Runtime.machine (rt : Runtime S V) : Machine S V :=
  fun a e s r t => ∃ sites, Execution rt a e s r t sites

theorem Execution.checked {rt : Runtime S V} {a : Action} {e s r t sites}
    (h : Execution rt a e s r t sites) (policy : Expression.Site → Bool)
    (ok : a.inputs.all policy) : sites.all policy := by
  cases h with
  | failed run | completed run => exact run.checked policy ok

def finish (k : Kind) : Reply V → Exit V
  | .error e => .raised e
  | .ok (v,_) => match k with
    | .returnValue => .returned v
    | .raiseError => .raised v
    | _ => .next

def active (old : Option V) : Exit V → Option V
  | .raised e => some e
  | _ => old

def restore (saved : Exit V) : Exit V → Exit V
  | .next => saved
  | final => final

def leaveResult (saved : Exit V) : Reply V → Exit V
  | .error e => .raised e
  | .ok (_,b) => match saved with
    | .raised _ => if b then .next else saved
    | _ => saved

/-- All primitive invocations in execution order, including tests and
cleanup. A return, break or exception prevents ordinary sequencing. -/
inductive Run (m : Machine S V) :
    Option V → Code → S → Exit V → S → List Action → Prop where
  | skip : Run m e .skip s .next s []
  | stop : Run m e .stop s .stop s []
  | again : Run m e .again s .again s []
  | rethrow : Run m (some v) .rethrow s (.raised v) s []
  | atom : m a e s r t → Run m e (.atom a) s (finish a.kind r) t [a]
  | seq : Run m e x s .next t xs → Run m e y t r u ys →
      Run m e (.seq x y) s r u (xs ++ ys)
  | short : Run m e x s r t xs → r ≠ .next → Run m e (.seq x y) s r t xs
  | branch : m a e s (.ok (v,b)) t → Run m e (if b then x else y) t r u xs →
      Run m e (.branch a x y) s r u (a::xs)
  | branchError : m a e s (.error err) t → Run m e (.branch a x y) s (.raised err) t [a]
  | loopError : m a e s (.error err) t → Run m e (.loop a x y) s (.raised err) t [a]
  | endLoop : m a e s (.ok (v,false)) t → Run m e y t r u xs →
      Run m e (.loop a x y) s r u (a::xs)
  | iterate : m a e s (.ok (v,true)) t → Run m e x t q u xs → (q = .next ∨ q = .again) →
      Run m e (.loop a x y) u r w ys → Run m e (.loop a x y) s r w (a::(xs ++ ys))
  | halt : m a e s (.ok (v,true)) t → Run m e x t q u xs → q ≠ .next → q ≠ .again →
      Run m e (.loop a x y) s (match q with | .stop => .next | z => z) u (a::xs)
  | handle : Run m e x s (.raised err) t xs → Run m (some err) h t r u ys →
      Run m e (.protect x h y) s r u (xs ++ ys)
  | success : Run m e x s .next t xs → Run m e y t r u ys →
      Run m e (.protect x h y) s r u (xs ++ ys)
  | transfer : Run m e x s r t xs → r ≠ .next → (∀ v, r ≠ .raised v) →
      Run m e (.protect x h y) s r t xs
  | cleanup : Run m e x s q t xs → Run m (active e q) y t r u ys →
      Run m e (.cleanup x y) s (restore q r) u (xs ++ ys)
  | managed : Run m e x s q t xs → m a (active e q) t r u →
      Run m e (.managed x a) s (leaveResult q r) u (xs ++ [a])

def Code.all (p : Action → Bool) : Code → Bool
  | .skip | .stop | .again | .rethrow => true
  | .atom a => p a
  | .seq x y | .cleanup x y => x.all p && y.all p
  | .branch a x y | .loop a x y => p a && x.all p && y.all p
  | .protect x h y => x.all p && h.all p && y.all p
  | .managed x a => x.all p && p a

variable {m : Machine S V} {e : Option V} {c : Code} {s t : S} {r : Exit V} {xs : List Action}

theorem Run.checked (run : Run m e c s r t xs) (p : Action → Bool) (ok : c.all p) :
    xs.all p := by
  induction run <;> simp only [Code.all, Bool.and_eq_true, List.all_cons, List.all_append,
    List.all_nil, and_true] at *
  case branch => split at * <;> grind
  all_goals grind

theorem Run.invariant (run : Run m e c s r t xs) (P : S → Prop)
    (step : ∀ a ∈ xs, ∀ e s r t, m a e s r t → P s → P t) (h : P s) : P t := by
  induction run <;> try simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at *
  all_goals grind

theorem Run.preserves (run : Run m e c s r t xs) (p : Action → Bool) (ok : c.all p)
    (P : S → Prop) (step : ∀ a, p a → ∀ e s r t, m a e s r t → P s → P t)
    (h : P s) : P t :=
  run.invariant P (fun a ha => step a (List.all_eq_true.mp (run.checked p ok) a ha)) h

/-- Only loops can consume a break or continue. -/
def Code.scoped (inside : Bool) : Code → Bool
  | .stop | .again => inside
  | .seq x y | .cleanup x y | .branch _ x y => x.scoped inside && y.scoped inside
  | .loop _ x y => x.scoped true && y.scoped inside
  | .protect x h y => x.scoped inside && h.scoped inside && y.scoped inside
  | .managed x _ => x.scoped inside
  | _ => true

def Completes : Exit V → Prop
  | .stop | .again => False
  | _ => True

theorem Run.completes (run : Run m e c s r t xs) (ok : c.scoped false) : Completes r := by
  induction run <;> simp only [Code.scoped,Bool.and_eq_true] at *
  case atom =>
    unfold finish
    split <;> first | trivial | split <;> trivial
  case branch => split at * <;> grind
  case halt => split <;> first | trivial | rename_i cond; unfold Completes; split <;> grind
  case cleanup => unfold restore; split <;> grind
  case managed =>
    unfold leaveResult
    split
    · trivial
    · split
      · split <;> trivial
      · grind
  all_goals first | trivial | grind

/-- This includes exceptions from tests, loop bodies and return
expressions. A cleanup exception takes precedence over a saved exit. -/
theorem Run.finalized {x y : Code} (run : Run m e (.cleanup x y) s r t xs) :
    ∃ q u first final rest, Run m e x s q u first ∧ Run m (active e q) y u final t rest ∧
      xs = first ++ rest ∧ r = restore q final := by
  cases run with
  | cleanup a b => exact ⟨_,_,_,_,_,a,b,rfl,rfl⟩

theorem Run.primitive {a : Action} (run : Run m e (.atom a) s r t xs) :
    ∃ reply, m a e s reply t ∧ r = finish a.kind reply ∧ xs = [a] := by
  cases run with
  | atom h => exact ⟨_,h,rfl,rfl⟩

theorem Run.sequence {x y : Code} (run : Run m e (.seq x y) s r t xs) :
    (Run m e x s r t xs ∧ r ≠ .next) ∨
    ∃ u first rest, Run m e x s .next u first ∧ Run m e y u r t rest ∧ xs = first ++ rest := by
  cases run with
  | seq a b => exact .inr ⟨_,_,_,a,b,rfl⟩
  | short a b => exact .inl ⟨a,b⟩

end PyO3.Control
