# Proving a Python loop in Lean

What does `f(x)` return for **every** integer `x`?

```python
def f(x: int) -> int:
    total = 0
    for i in range(x):
        total = total + i
    return total
```

For `x = 4`, the loop adds `0 + 1 + 2 + 3` and returns `6`. For `x ≤ 0`, the range is empty and the result is `0`.

## The proof

The **loop invariant** is that after any prefix `seen` of the range, `total` equals the sum of `seen`. It holds at the start because the empty sum is zero. Each iteration adds the next index `i`, giving the sum of `seen ++ [i]`. At the end, `seen` is the whole range.

`pythonFromFile%` reads the [Python source](examples/range-sum/example.py). In the theorem, `x.toNat` turns negative bounds into zero, just as Python needs for `range(x)`. The expression `.map Prod.fst` selects the function’s return value from the execution result.

```lean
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
```

To check the [proof file](examples/range-sum/SumProof.lean), run this from the repository root.

```sh
cd python-lean/examples/range-sum
lake build --wfail
```

Try changing `total + i` to `total + 1` in `example.py` and rebuilding. The induction step now fails because adding one does not in general add the next index.
