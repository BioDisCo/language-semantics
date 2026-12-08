import PythonFragment

open PythonFragment

private def sumFn := pythonFromFile% "example.py" "f"

theorem f_correct (x : Int) :
    (call (K := String) sumFn [.integer x]).map Prod.fst =
      some (.integer (List.range x.toNat).sum) := by
  let before := (initial (K := String) sumFn [.integer x]).bind "total" (.integer 0)
  let invariant := fun (st : Frame String) (seen : List Nat) =>
    st.locals "total" = some (.integer seen.sum)
  let loop := match sumFn.body with | .seq _ rest => rest | other => other
  have runs : ∃ last, exec loop before = some last ∧ invariant last (List.range x.toNat) := by
    apply exec_for_invariant (encode := fun i : Nat => .integer i)
    · rfl  -- The loop visits the indices in range(x).
    · rfl  -- Before the first iteration, total is zero.
    · intro st seen ih i _  -- One iteration adds i to the previous sum.
      refine ⟨(st.bind "i" (.integer i)).bind "total" (.integer (seen.sum + i)), ?_, ?_⟩
      · simp [exec, eval, Frame.bind, show st.locals "total" = _ from ih]
      · simp [invariant, Frame.bind, List.sum_append]
  obtain ⟨last, ran, total⟩ := runs
  change ((exec loop before).bind fun st =>
    (st.locals "total").bind fun value => some (value, st)).map Prod.fst = _
  rw [ran]
  simp [show last.locals "total" = _ from total]
