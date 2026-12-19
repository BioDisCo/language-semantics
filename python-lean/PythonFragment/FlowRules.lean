import PythonFragment.Flow

namespace PythonFragment.Flow

/-- Prove termination of a Python while loop by giving a natural-number variant.
If every normal or continuing iteration decreases it and preserves the invariant,
the initial variant is a sufficient iteration bound. The loop then executes its
else block on a state satisfying the invariant and the false guard. -/
theorem whileDo_variant {test : Frame K → Option Bool} {body onEnd : Frame K → Option (Outcome K)}
    (inv : Frame K → Prop) (rank : Frame K → Nat)
    (testDefined : ∀ f, inv f → ∃ b, test f = some b)
    (advance : ∀ f, inv f → test f = some true →
      ∃ g, (body f = some (.normal, g) ∨ body f = some (.continuing, g)) ∧ inv g ∧ rank g < rank f)
    {fuel : Nat} {f : Frame K} (h : inv f) (bound : rank f ≤ fuel) :
    ∃ last, inv last ∧ test last = some false ∧ whileDo test body onEnd fuel f = onEnd last := by
  induction fuel generalizing f with
  | zero =>
    obtain ⟨b, hb⟩ := testDefined f h
    cases b with
    | false => exact ⟨f, h, hb, by simp [whileDo, hb]⟩
    | true => obtain ⟨_, _, _, decrease⟩ := advance f h hb; omega
  | succ n ih =>
    obtain ⟨b, hb⟩ := testDefined f h
    cases b with
    | false => exact ⟨f, h, hb, by simp [whileDo, hb]⟩
    | true =>
      obtain ⟨g, action, hg, decrease⟩ := advance f h hb
      obtain ⟨last, ok, stopped, ran⟩ := ih hg (by omega)
      refine ⟨last, ok, stopped, ?_⟩
      rcases action with action | action <;> simpa [whileDo, hb, action] using ran

/-- Normal cleanup preserves any pending Python exit and its return or exception
payload, while retaining the field and local updates performed by cleanup. -/
theorem finish_normal {cleanup : Frame K → Option (Outcome K)} {f g : Frame K}
    (ran : cleanup f = some (.normal, g)) (pending : Exit K) (h : pending ≠ .outOfFuel) :
    finish cleanup (pending, f) = some (pending, g) := by
  cases pending <;> simp_all [finish]

end PythonFragment.Flow
