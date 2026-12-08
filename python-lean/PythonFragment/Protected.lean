import PythonFragment.Arithmetic
import PythonFragment.Syntax

/-! Source-linked pure calls with Python exception handling. External operations
explicitly distinguish ordinary exceptions, non-Exception exits (e.g. KeyboardInterrupt),
and a missing interpretation. Only the first activates an `except Exception` handler. -/
namespace PythonFragment.Protected

inductive Failure where
  | exception | baseException | unsupported
  deriving DecidableEq, Repr

abbrev Result := Except Failure

/-- External objects, their special methods and Python built-ins are interpreted on
the consumer's value domain. Operations have no observable mutation in this evaluator. -/
structure Operations (V : Type) where
  input : V → Result V := .ok
  integer : Int → Result V
  floating : Rat → Result V := fun _ => .error .unsupported
  add : V → V → Result V := fun _ _ => .error .unsupported
  subtract : V → V → Result V := fun _ _ => .error .unsupported
  boolean : Bool → Result V
  truth : V → Result Bool
  identical : V → V → Result Bool
  name : String → Result V
  attr : V → String → Result V
  apply : V → List V → Result V
  multiply : V → V → Result V
  divide : V → V → Result V

/-- A homogeneous scalar carrier for arithmetic functions (literals, local
assignments and +, -, *, /). Each conversion and operation can fail explicitly. -/
def Operations.scalars (literal : Rat → Result α)
    (operation : FloatOp → α → α → Result α) : Operations α where
  integer n := literal n
  floating := literal
  add := operation .add
  subtract := operation .sub
  multiply := operation .mul
  divide := operation .div
  boolean _ := .error .unsupported
  truth _ := .error .unsupported
  identical _ _ := .error .unsupported
  name _ := .error .unsupported
  attr _ _ := .error .unsupported
  apply _ _ := .error .unsupported

/-- Exact operations on the consuming project's field, for example Mathlib's Real. -/
def Operations.exactField [Add α] [Sub α] [Mul α] [Div α] [Zero α] [DecidableEq α]
    (ofRat : Rat → α) : Operations α :=
  .scalars (fun x => .ok (ofRat x)) fun op x y =>
    (op.exact x y).elim (.error .exception) .ok

/-- Uniform finite scalars. Out-of-domain inputs and overflow stay unsupported. -/
def Operations.finite (format : BinaryFormat) : Operations Rat :=
  let cast := fun x => (format.round x).elim (.error .unsupported) .ok
  { Operations.scalars cast (fun op x y =>
      if op = .div ∧ y = 0 then .error .exception
      else ((Arithmetic.binary format).calculate op x y).elim (.error .unsupported) .ok) with
    input := cast }

/-- Fixed-width modular integer arithmetic. Python true division and floating
literals are outside this word model. The same source can be checked at any width. -/
def Operations.unsignedWord (width : Nat) [NeZero width] : Operations (BitVec width) :=
  { Operations.scalars (fun _ => .error .unsupported) (fun op x y =>
      match op with
      | .add => .ok (x + y)
      | .sub => .ok (x - y)
      | .mul => .ok (x * y)
      | .div => .error .unsupported) with
    integer := fun i => .ok (BitVec.ofInt width i) }

inductive Block where
  | ret (value : Expr)
  | bind (name : String) (value : Expr) (rest : Block)
  | branch (test : Expr) (yes no : Block)
  | catchException (body handler : Block)
  deriving Lean.FromJson, Lean.ToExpr, Inhabited

structure Function where
  params : List String
  locals : List String
  body : Block
  deriving Lean.FromJson, Lean.ToExpr, Inhabited

abbrev Env (V : Type) := String → Result V

def bind (env : Env V) (name : String) (value : V) : Env V :=
  fun key => if key = name then .ok value else env key

mutual
  def eval (ops : Operations V) (env : Env V) : Expr → Result V
    | .var n | .functionRef n => env n
    | .integer i => ops.integer i
    | .floatRatio n d => ops.floating (mkRat n d)
    | .add a b => do ops.add (← eval ops env a) (← eval ops env b)
    | .subtractInt a b => do ops.subtract (← eval ops env a) (← eval ops env b)
    | .booleanLit b => ops.boolean b
    | .sameIdentity a b => do
      let x ← eval ops env a
      let y ← eval ops env b
      ops.boolean (← ops.identical x y)
    | .logicalNot e => do ops.boolean (!(← ops.truth (← eval ops env e)))
    | .boolOp op a b => do
      let x ← eval ops env a
      if op.stops (← ops.truth x) then return x else eval ops env b
    | .attribute owner field => do ops.attr (← eval ops env owner) field
    | .invoke name args => do
      let fn ← env name
      ops.apply fn (← arguments ops env args)
    | .method owner name => do
      let fn ← ops.attr (← eval ops env owner) name
      ops.apply fn []
    | .methodArg owner name arg => do
      let fn ← ops.attr (← eval ops env owner) name
      ops.apply fn [← eval ops env arg]
    | .methodArgs owner name args => do
      let fn ← ops.attr (← eval ops env owner) name
      ops.apply fn (← arguments ops env args)
    | .multiply a b => do ops.multiply (← eval ops env a) (← eval ops env b)
    | .divide a b => do ops.divide (← eval ops env a) (← eval ops env b)
    | _ => .error .unsupported

  def arguments (ops : Operations V) (env : Env V) : Expr → Result (List V)
    | .emptyList => .ok []
    | .singleton arg => do return [← eval ops env arg]
    | .concatLists a b => do return (← arguments ops env a) ++ (← arguments ops env b)
    | _ => .error .unsupported
end

/-- Keep assignments made before an exception visible to its handler. -/
def run (ops : Operations V) (env : Env V) : Block → Result V × Env V
  | .ret e => (eval ops env e, env)
  | .bind name value rest =>
    match eval ops env value with
    | .error e => (.error e, env)
    | .ok v => run ops (bind env name v) rest
  | .branch test yes no =>
    match (eval ops env test).bind ops.truth with
    | .ok true => run ops env yes
    | .ok false => run ops env no
    | .error e => (.error e, env)
  | .catchException body handler =>
    match run ops env body with
    | (.error .exception, atRaise) => run ops atRaise handler
    | other => other

def call (ops : Operations V) (fn : Function) (args : List V) : Result V :=
  if args.length = fn.params.length then do
    let args ← args.mapM ops.input
    let locals := fun n => if n ∈ fn.locals then .error .exception else ops.name n
    let env := (fn.params.zip args).foldl (fun e (k,v) => bind e k v) locals
    (run ops env fn.body).1
  else .error .exception

end PythonFragment.Protected
