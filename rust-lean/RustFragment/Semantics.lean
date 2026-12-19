import Lean

namespace RustFragment

open Lean (FromJson ToExpr)

inductive Op where
  | add | sub | mul | div | pow | equal
  deriving FromJson, ToExpr, Inhabited

/-- Each match arm maps Rust field names (or tuple positions) to local bindings. -/
inductive Expr where
  | var (name : String)
  | binary (op : Op) (left right : Expr)
  | method (name : String) (receiver argument : Expr)
  | methodTwo (name : String) (receiver first second : Expr)
  | unaryCall (name : String) (value : Expr)
  | exp (value : Expr)
  | ln (value : Expr)
  | bits (value : Expr)
  | letE (name : String) (value body : Expr)
  | arm (subject : Expr) (tag : String) (fields : List (String × String)) (body next : Expr)
  | noMatch
  deriving FromJson, ToExpr, Inhabited

structure Function where
  params : List String
  body : Expr
  deriving FromJson, ToExpr, Inhabited

/-- A proof selects the interpretation of Rust's numeric primitives. An exact
model without an IEEE representation leaves `toBits` undefined. -/
structure Arithmetic (α : Type) where
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  div : α → α → α
  pow : α → α → α
  ln : α → α
  exp : α → Option α := fun _ => none
  toBits : α → Option (BitVec 64) := fun _ => none

inductive Value (α : Type) where
  | num (x : α)
  | word (x : BitVec 64)
  | boolean (b : Bool)
  | variant (tag : String) (fields : List (String × Value α))
  | arguments (first second : Value α)
  deriving Inhabited

abbrev Env (α : Type) := List (String × Value α)

def op (m : Arithmetic α) : Op → Value α → Value α → Option (Value α)
  | .add, .num x, .num y => some (.num (m.add x y))
  | .sub, .num x, .num y => some (.num (m.sub x y))
  | .mul, .num x, .num y => some (.num (m.mul x y))
  | .div, .num x, .num y => some (.num (m.div x y))
  | .pow, .num x, .num y => some (.num (m.pow x y))
  | .equal, .word x, .word y => some (.boolean (x == y))
  | _, _, _ => none

def bindFields (values : Env α) : List (String × String) → Option (Env α)
  | [] => some []
  | (key, name) :: rest => do
    let value ← values.lookup key
    return (name, value) :: (← bindFields values rest)

abbrev UnaryFunctions (α : Type) := String → Value α → Option (Value α)

abbrev Methods (α : Type) := String → Value α → Value α → Option (Value α)

/-- Pure expression evaluation. A mismatched value, missing field or unbound
variable fails. Rust type checking is a prerequisite for source verification. -/
def evalIn (m : Arithmetic α) (methods : Methods α) (functions : UnaryFunctions α) (env : Env α) : Expr → Option (Value α)
  | .var name => env.lookup name
  | .binary o l r => do op m o (← evalIn m methods functions env l) (← evalIn m methods functions env r)
  | .method name receiver arg => do methods name (← evalIn m methods functions env receiver) (← evalIn m methods functions env arg)
  | .methodTwo name receiver first second => do
    let target ← evalIn m methods functions env receiver
    let a ← evalIn m methods functions env first
    let b ← evalIn m methods functions env second
    methods name target (.arguments a b)
  | .unaryCall name e => do functions name (← evalIn m methods functions env e)
  | .exp e => do
    let .num x ← evalIn m methods functions env e | none
    return .num (← m.exp x)
  | .ln e => do
    let .num x ← evalIn m methods functions env e | none
    return .num (m.ln x)
  | .bits e => do
    let .num x ← evalIn m methods functions env e | none
    return .word (← m.toBits x)
  | .letE name e body => do evalIn m methods functions ((name, ← evalIn m methods functions env e) :: env) body
  | .arm subject tag fields body next => do
    let .variant actual values ← evalIn m methods functions env subject | none
    if actual == tag then
      evalIn m methods functions ((← bindFields values fields) ++ env) body
    else evalIn m methods functions env next
  | .noMatch => none

abbrev evalWith (m : Arithmetic α) (methods : Methods α) := evalIn m methods (fun _ _ => none)

def eval (m : Arithmetic α) := evalWith m (fun _ _ _ => none)

def call (m : Arithmetic α) (f : Function) (args : List (Value α))
    (methods : Methods α := fun _ _ _ => none) (functions : UnaryFunctions α := fun _ _ => none) : Option (Value α) :=
  if f.params.length = args.length then evalIn m methods functions (f.params.zip args) f.body else none

/-- Native binary64 operations, including the uninterpreted payload of a NaN. -/
def binary64 : Arithmetic Float where
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  div := (· / ·)
  pow := Float.pow
  ln := Float.log
  exp := fun x => some x.exp
  toBits := fun x => some x.toBits.toBitVec

end RustFragment
