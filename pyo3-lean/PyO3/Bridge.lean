import PythonFragment.Protected
import RustFragment

/-! Composition rules at a Python extension boundary. The outer error layer
keeps unsupported Python operations distinct from exceptions raised by Rust. -/
namespace PyO3
open PythonFragment
variable {Key S A B C D E V : Type}

structure Codec (V A : Type) where
  encode : A → V
  decode : V → Option A
  roundTrip : ∀ a, decode (encode a) = some a

def marshal (input : Codec V A) (output : Codec V B) (typeError : E)
    (raise : D → E) (method : A → Except D B) (v : V) : Except E V :=
  match input.decode v with
  | none => .error typeError
  | some a => (method a).mapError raise |>.map output.encode

theorem marshal_correct (input : Codec V A) (output : Codec V B) (typeError : E)
    (raise : D → E) (method : A → Except D B) (a : A) :
    marshal input output typeError raise method (input.encode a) =
      ((method a).mapError raise).map output.encode := by
  simp [marshal, input.roundTrip]

/-- Extension methods have an observable post-state even if they raise. -/
def mutate [DecidableEq Key] (heap : Key → S) (obj : Key) (f : S → Except E A × S) :
    Except E A × (Key → S) :=
  let step := f (heap obj)
  (step.1, fun key => if key = obj then step.2 else heap key)

theorem read_after [DecidableEq Key] (heap : Key → S) (obj key : Key)
    (f : S → Except E A × S) :
    (mutate heap obj f).2 key = if key = obj then (f (heap obj)).2 else heap key := rfl

theorem no_write [DecidableEq Key] (heap : Key → S) (obj : Key) (f : S → Except E A × S)
    (e : E) (h : f (heap obj) = (.error e, heap obj)) :
    mutate heap obj f = (.error e, heap) := by
  simp only [mutate, h, Prod.mk.injEq, true_and]
  funext k
  split <;> simp_all

def handle [DecidableEq E] (caught : E) (outcome : Except E V)
    (handler : E → Except E V) : Except E V :=
  match outcome with
  | .ok v => .ok v
  | .error e => if e = caught then handler e else .error e

theorem propagate [DecidableEq E] {caught e : E} (h : e ≠ caught)
    (handler : E → Except E V) : handle caught (.error e) handler = .error e := by
  simp [handle, h]

/-- A source-level call in the Python evaluator. The method result retains
its specific exception class until the enclosing typed handler is tested. -/
inductive Value (A B E C : Type) where
  | function
  | receiver (v : A)
  | argument (v : B)
  | result (r : Except E C)

def operations (f : A → B → Except E C) : Protected.Operations (Value A B E C) where
  integer _ := .error .unsupported
  boolean _ := .error .unsupported
  truth _ := .error .unsupported
  identical _ _ := .error .unsupported
  name _ := .error .unsupported
  attr _ _ := .error .unsupported
  apply
    | .function, [.receiver a, .argument b] => .ok (.result (f a b))
    | _, _ => .error .unsupported
  multiply _ _ := .error .unsupported
  divide _ _ := .error .unsupported

def invoke (expr : Expr) (fn receiver arg : String) (f : A → B → Except E C)
    (a : A) (b : B) : Protected.Result (Value A B E C) :=
  Protected.eval (operations f) (fun key =>
    if key = receiver then .ok (.receiver a)
    else if key = arg then .ok (.argument b)
    else if key = fn then .ok .function
    else .error .unsupported) expr

/-- A logical C-order array, with its element count checked independently. -/
structure ArrayView (A : Type) where
  shape : List Nat
  elements : List A
  size : elements.length = shape.prod

def ArrayView.map (v : ArrayView A) (f : A → B) : ArrayView B :=
  ⟨v.shape, v.elements.map f, by simpa using v.size⟩

theorem ArrayView.index (v : ArrayView A) (f : A → B) (i : Nat) :
    (v.map f).elements[i]? = v.elements[i]?.map f := by simp [map]

end PyO3
