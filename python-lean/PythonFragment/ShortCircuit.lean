import PythonFragment.Calls

/-! Rules for reasoning about Python's operand-returning boolean operators. -/
namespace PythonFragment

/-- A nonempty chain. Python returns the last operand without truth-testing it. -/
def BoolOp.chain (op : BoolOp) (xs : List Expr) (last : Expr) : Expr :=
  xs.foldr (.boolOp op) last

theorem eval_boolOp_stop [DecidableEq K] {f : Frame K} {left right : Expr}
    (read : eval f left = some v) (truth : truthValue f v = some b)
    (stop : op.stops b = true) : eval f (.boolOp op left right) = some v := by
  simp only [eval, read, truth, stop, Option.bind_some, pure, Option.bind_eq_bind, ite_true]

theorem eval_boolOp_continue [DecidableEq K] {f : Frame K} {left right : Expr}
    (read : eval f left = some v) (truth : truthValue f v = some b)
    (next : op.stops b = false) : eval f (.boolOp op left right) = eval f right := by
  simp only [eval, read, truth, next, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ite_false]

namespace Calls

variable [DecidableEq K] (f : Frame K)
  (dispatch : Value K → List (Value K) → StateT σ Option (Value K))

/-- Evaluate one operand with the current state and keep its new state only if
Python would continue to the next operand. -/
def continuing (op : BoolOp) (state : σ) (operand : Expr) : Option σ := do
  let (v, s) ← expr f dispatch operand state
  if op.stops (← truthValue f v) then none else
    return s

private theorem step {op : BoolOp} {e rest : Expr} {s t : σ}
    (read : expr f dispatch e s = some (v, t)) (truth : truthValue f v = some b) :
    expr f dispatch (.boolOp op e rest) s =
      (if op.stops b then some (v, t) else expr f dispatch rest t) := by
  rw [expr]
  change ((expr f dispatch e s).bind _) = _
  rw [read]
  simp only [Option.bind_some]
  change (((truthValue f v).bind _) >>= _) = _
  rw [truth]
  cases op <;> cases b <;> rfl

/-- An arbitrary prefix of nondeciding operands runs once, in source order.
The remaining expression starts with precisely the state left by that prefix,
including when its evaluation fails. The state can record a callback trace. -/
theorem chain_prefix {op : BoolOp} {xs : List Expr} {rest : Expr} {s t : σ}
    (runs : xs.foldlM (continuing f dispatch op) s = some t) :
    expr f dispatch (op.chain xs rest) s = expr f dispatch rest t := by
  induction xs generalizing s with
  | nil => simp_all [BoolOp.chain]
  | cons e es ih =>
    cases h : expr f dispatch e s with
    | none => simp [List.foldlM_cons, continuing, h] at runs
    | some result =>
      obtain ⟨v, s'⟩ := result
      cases ht : truthValue f v with
      | none => simp [List.foldlM_cons, continuing, h, ht, -truthValue] at runs
      | some b =>
        cases hs : op.stops b <;> simp [List.foldlM_cons, continuing, h, ht, hs, -truthValue, -BoolOp.stops] at runs
        change expr f dispatch (.boolOp op e (op.chain es rest)) s = _
        rw [step f dispatch h ht, hs]; exact ih runs

/-- A deciding operand returns its original value and state for every suffix. -/
theorem stop {op : BoolOp} {operand suffix : Expr} {s t : σ}
    (read : expr f dispatch operand s = some (v, t)) (truth : truthValue f v = some b)
    (stop : op.stops b = true) :
    expr f dispatch (.boolOp op operand suffix) s = some (v, t) := by
  rw [step f dispatch read truth, stop]; rfl

end Calls
end PythonFragment
