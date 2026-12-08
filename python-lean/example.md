# Proving a Python loop in Lean

We work in the **exact arithmetic fragment**. It models Python’s built-in `int` as an unbounded mathematical integer. Fixed-width machine arithmetic and its overflow behavior are outside the scope of this proof.

We prove that for every $x \in \mathbb{Z}$, the following function terminates and returns the sum of the nonnegative integers strictly less than $x$.

$$
f(x) = \sum_{\substack{i \in \mathbb{Z} \\ 0 \le i < x}} i.
$$

```python
def f(x: int) -> int:
    total = 0
    for i in range(x):
        total = total + i
    return total
```

## The proof

We use the **loop invariant** that after $k$ iterations, `total` equals $\sum_{0 \le i < k} i$. Initially $k=0$ and `total` is the empty sum. If another iteration runs, its index is $k$, so the assignment adds exactly the next term. The loop ends after $\max(0,x)$ iterations, when the invariant gives the claimed return value.

Lean reads the [Python source](examples/range-sum/example.py) with `pythonFromFile%`. In the theorem below, `List.range x.toNat` lists the indices in the sum, and `.map Prod.fst` selects the return value.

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
