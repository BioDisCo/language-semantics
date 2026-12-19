import PyO3.Control

/-! A refinement check for two interpretations of the same source. The
interpreters may have different domains and different internal states.
Only matching input observations need to yield matching output observations.
The theorems compare terminating executions, including exceptional exits. -/
namespace PyO3
open Expression Control
set_option maxHeartbeats 2200000
variable {S T V : Type} {R : S → T → Prop}

/-- Operations may retain different caches on the two sides. -/
structure Agree (R : S → T → Prop) (m : Model S V) (n : Model T V) : Prop where
  perform : ∀ k a s t u w r q, R s t → m.perform k a s r u → n.perform k a t q w →
    r = q ∧ R u w
  truth : ∀ v s t u w r q, R s t → m.truth v s r u → n.truth v t q w →
    r = q ∧ R u w

theorem Expression.Eval.compare {m : Model S V} {n : Model T V} (law : Agree R m n)
    {c s t r q u w xs ys} (left : Eval m c s r u xs)
    (right : Eval n c t q w ys) (initial : R s t) :
    r = q ∧ R u w ∧ xs = ys := by
  obtain ⟨perform,truth⟩ := law
  induction left generalizing t q w ys <;> cases right <;> grind

def Matches (R : S → T → Prop) (m : Machine S V) (n : Machine T V) : Prop :=
  ∀ a e s t r q u w, R s t → m a e s r u → n a e t q w → r = q ∧ R u w

structure Compatible (R : S → T → Prop) (m : Runtime S V) (n : Runtime T V) : Prop where
  inputs : ∀ a e, Agree R (m.model a e) (n.model a e)
  complete : ∀ a e vs s t r q u w, R s t → m.complete a e vs s r u →
    n.complete a e vs t q w → r = q ∧ R u w

theorem Compatible.actions {m : Runtime S V} {n : Runtime T V}
    (law : Compatible R m n) : Matches R m.machine n.machine := by
  rintro a e s t r q u w initial ⟨_,left⟩ ⟨_,right⟩
  cases left <;> cases right
  all_goals
    have compare := @Expression.Eval.compare S T V R _ _ (law.inputs a e)
    have complete := law.complete a e
    grind

theorem Control.Run.compare {m : Machine S V} {n : Machine T V}
    (law : Matches R m n) {e c s t r q u w xs ys}
    (left : Run m e c s r u xs) (right : Run n e c t q w ys) (initial : R s t) :
    r = q ∧ R u w ∧ xs = ys := by
  unfold Matches at law
  induction left generalizing t q w ys <;> cases right <;> grind

end PyO3
