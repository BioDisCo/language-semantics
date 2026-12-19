import RustFragment.Semantics

/-! Rust control flow at an interface whose calls have specified observations.
The observer must account for receiver and argument identity, and its answers
must be stable across the sequence of calls in the function. -/
namespace RustFragment.Checked
open Lean (FromJson ToExpr)

inductive Expr where
  | var (name : String)
  | letE (name : String) (value body : Expr)
  | ite (test yes no : Expr)
  | notE (value : Expr)
  | ne (left right : Expr)
  | andE (left right : Expr)
  | record (tag : String)
  | field (init : Expr) (name : String) (value : Expr)
  | invoke (name : String) (args : Expr)
  | tryE (value : Expr)
  deriving FromJson, ToExpr, Inhabited

structure Function where
  params : List String
  body : Expr
  deriving FromJson, ToExpr, Inhabited

/-- An external call returns its Rust value, including any Result tag. A missing
contract or an ill-typed observation makes evaluation undefined. -/
structure Interface (α : Type) where
  invoke : String → List (Value α) → Option (Value α)
  equal : Value α → Value α → Option Bool := fun _ _ => none
  /-- The error type's From implementation used by the question mark operator. -/
  fromError : Value α → Option (Value α)

def ok (v : Value α) : Value α := .variant "Ok" [("0", v)]
def err (v : Value α) : Value α := .variant "Err" [("0", v)]

private abbrev M (α : Type) := ExceptT (Value α) Option

private def require (v : Option β) : M α β := liftM v

/-- `ExceptT` distinguishes Rust's early error return from a missing semantic
rule. Boolean conjunction evaluates the right operand only when necessary. -/
def eval (api : Interface α) (env : Env α) : Expr → M α (Value α)
  | .var name => require (env.lookup name)
  | .letE name v body => do eval api ((name, ← eval api env v) :: env) body
  | .ite test yes no => do
    let .boolean cond ← eval api env test | require none
    if cond then eval api env yes else eval api env no
  | .notE v => do
    let .boolean b ← eval api env v | require none
    return .boolean (!b)
  | .ne a b => do
    let equal ← require (api.equal (← eval api env a) (← eval api env b))
    return .boolean (!equal)
  | .andE a b => do
    let .boolean x ← eval api env a | require none
    if x then
      let .boolean y ← eval api env b | require none
      return .boolean y
    else return .boolean false
  | .record tag => pure (.variant tag [])
  | .field init key value => do
    let .variant tag fields ← eval api env init | require none
    let v ← eval api env value
    return .variant tag (fields ++ [(key, v)])
  | .invoke name args => do
    let .variant "args" fields ← eval api env args | require none
    require (api.invoke name (fields.map Prod.snd))
  | .tryE value => do
    match ← eval api env value with
    | .variant "Ok" [("0", v)] => pure v
    | .variant "Err" [("0", e)] => throw (← require (api.fromError e))
    | _ => require none

def call (api : Interface α) (f : Function) (args : List (Value α)) : Option (Value α) :=
  if f.params.length = args.length then do
    match ← (eval api (f.params.zip args) f.body).run with
    | .ok v => some v
    | .error e => some (err e)
  else none

end RustFragment.Checked
