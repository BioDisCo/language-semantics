import PythonFragment.Semantics

/-! Evaluate allocating list displays in source order. The lists used internally
to hold call arguments are bookkeeping and never acquire Python identities. -/
namespace PythonFragment.Flow

abbrev HeapEval (K : Type) := StateT (Heap K) Option

def read [DecidableEq K] (f : Frame K) : Expr → HeapEval K (Value K)
  | .listDisplay elements => do
    let .list xs ← read f elements | failure
    guard (xs.all Value.shareable)
    let (a, h) := (← get).allocate (.listData xs)
    set h
    return .heapRef a
  | .singleton x => do return .list [← read f x]
  | .concatLists a b => do
    let .list xs ← read f a | failure
    let .list ys ← read f b | failure
    return .list (xs ++ ys)
  | .add a b => do
    let x ← read f a
    let y ← read f b
    let h ← get
    match x, y with
    | .heapRef i, .heapRef j =>
      let xs ← liftM (h.listAt i)
      let ys ← liftM (h.listAt j)
      let (address, next) := h.allocate (.listData (xs ++ ys))
      set next
      return .heapRef address
    | _, _ => liftM (addValues f x y)
  | .pair a b => do return .pair (← read f a) (← read f b)
  | .asTuple es => do
    let .list xs ← read f es | failure
    return .tuple xs
  | .ite t a b => do
    let v ← read f t
    if ← liftM (truthValue {f with heap := ← get} v) then read f a else read f b
  | .boolOp op a b => do
    let v ← read f a
    if op.stops (← liftM (truthValue {f with heap := ← get} v)) then return v else read f b
  | e => do liftM (eval {f with heap := ← get} e)

/-- Positional arguments precede keyword arguments, and share their allocations. -/
def arguments [DecidableEq K] (f : Frame K) (args : List Expr) (kws : List (String × Expr)) :
    HeapEval K (List (Value K) × List (String × Value K)) := do
  let vs ← args.mapM (read f)
  let ks ← kws.mapM fun (k, e) => do return (k, ← read f e)
  return (vs, ks)

end PythonFragment.Flow
