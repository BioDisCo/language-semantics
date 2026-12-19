import PythonFragment

namespace PyO3.Expression

structure Site where
  name : String
  positional : Nat
  plain : Bool
  line : Nat
  deriving Lean.FromJson, Lean.ToExpr, Inhabited, DecidableEq

/-- A tuple of evaluation results is separate from a Python tuple object.
An operation receives its evaluated operands in source order. A closure
carries code to be evaluated when called, resumed or iterated. -/
inductive Plan where
  | empty
  | seq (first rest : Plan)
  | op (label : String) (args : Plan)
  | call (site : Site) (callee args : Plan)
  | choose (test yes no : Plan)
  | logical (conj : Bool) (test rest : Plan)
  | scope (kind : String) (setup body : Plan)
  deriving Lean.FromJson, Lean.ToExpr, Inhabited, DecidableEq

inductive Primitive (V : Type) where
  | op (label : String)
  | invoke (site : Site) (callee : V)
  | closure (kind : String) (body : Plan)

structure Model (S V : Type) where
  perform : Primitive V → List V → S → Except V V → S → Prop
  truth : V → S → Except V Bool → S → Prop

variable {S V : Type}

def single : Except V V → Except V (List V)
  | .error e => .error e
  | .ok v => .ok [v]

def observed (k : Site) (n : Nat) : Site :=
  if k.plain then {k with positional := n} else k

/-- Every attempted invocation is recorded, including one that raises.
A failed receiver or argument prevents the invocation itself. -/
inductive Eval (m : Model S V) : Plan → S → Except V (List V) → S → List Site → Prop where
  | empty : Eval m .empty s (.ok []) s []
  | seq : Eval m x s (.ok a) t xs → Eval m y t (.ok b) u ys →
      Eval m (.seq x y) s (.ok (a ++ b)) u (xs ++ ys)
  | seqLeft : Eval m x s (.error e) t xs → Eval m (.seq x y) s (.error e) t xs
  | seqRight : Eval m x s (.ok a) t xs → Eval m y t (.error e) u ys →
      Eval m (.seq x y) s (.error e) u (xs ++ ys)
  | op : Eval m x s (.ok a) t xs → m.perform (.op k) a t r u →
      Eval m (.op k x) s (single r) u xs
  | opFail : Eval m x s (.error e) t xs → Eval m (.op k x) s (.error e) t xs
  | calleeFail : Eval m f s (.error e) t xs → Eval m (.call k f args) s (.error e) t xs
  | argumentFail : Eval m f s (.ok [g]) t xs → Eval m args t (.error e) u ys →
      Eval m (.call k f args) s (.error e) u (xs ++ ys)
  | invoke : Eval m f s (.ok [g]) t xs → Eval m args t (.ok a) u ys →
      m.perform (.invoke k g) a u r w →
      Eval m (.call k f args) s (single r) w (xs ++ ys ++ [observed k a.length])
  | choose : Eval m x s (.ok [a]) t xs → m.truth a t (.ok b) u →
      Eval m (if b then y else z) u r w ys → Eval m (.choose x y z) s r w (xs ++ ys)
  | testFail : Eval m x s (.error e) t xs → Eval m (.choose x y z) s (.error e) t xs
  | truthFail : Eval m x s (.ok [a]) t xs → m.truth a t (.error e) u →
      Eval m (.choose x y z) s (.error e) u xs
  | done : Eval m x s (.ok [a]) t xs → m.truth a t (.ok b) u → b ≠ c →
      Eval m (.logical c x y) s (.ok [a]) u xs
  | more : Eval m x s (.ok [a]) t xs → m.truth a t (.ok c) u → Eval m y u r w ys →
      Eval m (.logical c x y) s r w (xs ++ ys)
  | operandFail : Eval m x s (.error e) t xs → Eval m (.logical c x y) s (.error e) t xs
  | logicalFail : Eval m x s (.ok [a]) t xs → m.truth a t (.error e) u →
      Eval m (.logical c x y) s (.error e) u xs
  | scope : Eval m x s (.ok a) t xs → m.perform (.closure k y) a t r u →
      Eval m (.scope k x y) s (single r) u xs
  | scopeFail : Eval m x s (.error e) t xs → Eval m (.scope k x y) s (.error e) t xs

def Plan.width : Plan → Option Nat
  | .empty => some 0
  | .seq x y => match x.width, y.width with
    | some i, some j => some (i+j)
    | _,_ => none
  | .choose _ y z => if y.width = z.width then y.width else none
  | .logical _ _ y => if y.width = some 1 then some 1 else none
  | _ => some 1

def Plan.all (p : Site → Bool) : Plan → Bool
  | .empty => true
  | .seq x y | .logical _ x y | .scope _ x y => x.all p && y.all p
  | .op _ x => x.all p
  | .call k x y => p k && x.all p && y.all p && (!k.plain || y.width == some k.positional)
  | .choose x y z => x.all p && y.all p && z.all p

/-- Includes deferred bodies such as generator elements and comprehensions. -/
inductive Within : Plan → Plan → Prop where
  | here : Within x x
  | op : Within x y → Within x (.op k y)
  | seq0 : Within x y → Within x (.seq y z)
  | seq1 : Within x z → Within x (.seq y z)
  | call0 : Within x y → Within x (.call k y z)
  | call1 : Within x z → Within x (.call k y z)
  | choose0 : Within x a → Within x (.choose a b c)
  | choose1 : Within x b → Within x (.choose a b c)
  | choose2 : Within x c → Within x (.choose a b c)
  | logical0 : Within x y → Within x (.logical c y z)
  | logical1 : Within x z → Within x (.logical c y z)
  | scope0 : Within x y → Within x (.scope k y z)
  | scope1 : Within x z → Within x (.scope k y z)

theorem Within.checked {x y : Plan} (h : Within x y) (p : Site → Bool)
    (ok : y.all p) : x.all p := by
  induction h <;> try simp only [Plan.all, Bool.and_eq_true] at *
  all_goals grind

variable {m : Model S V} {s t : S} {c : Plan} {r : Except V (List V)} {xs : List Site}

theorem Eval.width (run : Eval m c s r t xs) :
    ∀ n vs, c.width = some n → r = .ok vs → vs.length = n := by
  induction run <;> intro n vs w success <;>
    simp only [Plan.width] at w
  case seq =>
    simp only [Except.ok.injEq] at success
    subst vs
    rw [List.length_append]
    split at w <;> grind
  case choose =>
    split at w <;> try contradiction
    split at * <;> grind
  case more => split at w <;> grind
  case done => split at w <;> grind
  all_goals first | contradiction | simp [single] at success; split at success <;> grind | grind

theorem Eval.checked (run : Eval m c s r t xs) (p : Site → Bool) (ok : c.all p) :
    xs.all p := by
  induction run <;> simp only [Plan.all, Bool.and_eq_true, List.all_cons, List.all_append,
    List.all_nil, and_true] at *
  case choose => split at * <;> grind
  case invoke f args effect _ _ =>
    unfold observed
    split
    · have h := args.width
      simp_all
      rename_i hp
      rw [← hp]
      exact ok.1.1.1.trans hp.symm
    · grind
  all_goals grind

theorem Eval.call_success {k : Site} {f args : Plan} {vs : List V}
    (run : Eval m (.call k f args) s (.ok vs) t xs) :
    ∃ g a v u w first rest, Eval m f s (.ok [g]) u first ∧
      Eval m args u (.ok a) w rest ∧ m.perform (.invoke k g) a w (.ok v) t ∧
      xs = first ++ rest ++ [observed k a.length] ∧ vs = [v] := by
  generalize he : (Except.ok vs : Except V (List V)) = out at run
  cases run with
  | calleeFail | argumentFail => contradiction
  | invoke f a effect =>
    rename_i r
    cases r <;> simp [single] at he
    exact ⟨_,_,_,_,_,_,_,f,a,effect,rfl,he⟩

end PyO3.Expression
