import PythonFragment.Semantics

/-! Interpretation of calls in expressions using a caller-supplied effect. -/
namespace PythonFragment.Calls

/-- Only expressions without calls may use the pure evaluator. -/
def readOnly : Expr → Bool
  | .var _ | .functionRef _ | .integer _ | .stringLit _ | .booleanLit _ | .noneLit
  | .floatRatio .. | .emptyList | .emptyTable => true
  | .attribute x _ | .isInstance x _ => readOnly x
  | .equals x y | .lookup x y | .contains x y => readOnly x && readOnly y
  | _ => false

/-- Evaluate expressions with a caller-provided effect for calls. Shared-set
proofs use their set store. Other consumers can observe calls in their own state. -/
def expr [DecidableEq K] [Monad m] [Alternative m] [MonadLiftT Option m] (f : Frame K)
    (dispatch : Value K → List (Value K) → m (Value K)) : Expr → m (Value K)
  | .ite t a b => do
    let cond ← liftM (truthValue f (← expr f dispatch t))
    if cond then expr f dispatch a else expr f dispatch b
  | .boolOp op left right => do
    let value ← expr f dispatch left
    if op.stops (← liftM (truthValue f value)) then return value else expr f dispatch right
  | .toBool e => do return .boolean (← liftM (truthValue f (← expr f dispatch e)))
  | .logicalNot e => do return .boolean (!(← liftM (truthValue f (← expr f dispatch e))))
  | .invoke name args => do
    let callee := (f.locals name).getD (.callable name)
    let .list vs ← expr f dispatch args | failure
    dispatch callee vs
  | .method owner name => do
    let obj ← expr f dispatch owner
    let .object tag _ := obj | failure
    dispatch (.callable (tag ++ "." ++ name)) [obj]
  | .singleton x => do return .list [← expr f dispatch x]
  | .concatLists a b => do
    let .list xs ← expr f dispatch a | failure
    let .list ys ← expr f dispatch b | failure
    return .list (xs ++ ys)
  | .formatValue x => do
    let value ← expr f dispatch x
    liftM (eval (f.bind "value" value) (.formatValue (.var "value")))
  | .joinStrings sep xs => do
    let values ← expr f dispatch xs
    liftM (eval (f.bind "values" values) (.joinStrings sep (.var "values")))
  | e => if readOnly e then liftM (eval f e) else failure

end PythonFragment.Calls
