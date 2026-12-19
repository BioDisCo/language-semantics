import PythonFragment.HeapEval

/-! Structured control flow for finite built-in iterables and bounded while loops.
Expressions and straight-line statements use the main evaluator and its arithmetic profile. -/
namespace PythonFragment.Flow

inductive Target where
  | name (id : String)
  | pair (first second : String)
  deriving Lean.FromJson, Lean.ToExpr, Inhabited

inductive Iterable where
  | values (source : Expr)
  | entries (table : Expr)
  | span (start stop step : Expr)
  | backwards (source : Iterable)
  | numbered (source : Iterable) (start : Expr)
  deriving Lean.FromJson, Lean.ToExpr, Inhabited

inductive Destination where
  | discard | localVar (name : String) | field (owner : Expr) (name : String) | result
  deriving Lean.FromJson, Lean.ToExpr, Inhabited

inductive Block where
  | simple (statement : Stmt)
  | evaluate (value : Expr)
  | namedCall (name : String) (args : List Expr) (keywords : List (String × Expr))
      (fallback : Expr) (destination : Destination)
  | methodCall (owner : Expr) (name : String) (args : List Expr) (fallback : Expr)
      (keywords : List (String × Expr)) (destination : Destination)
  | putField (owner : Expr) (field : String) (value : Expr) (augmented : Bool)
  | addAssign (target : Destination) (left right : Expr)
  | scalarUpdate (name : String) (value : Expr)
  | seq (first rest : Block)
  | branch (test : Expr) (yes no : Block)
  | forLoop (target : Target) (source : Iterable) (body onExhaustion : Block)
  | whileLoop (test : Expr) (body onExhaustion : Block)
  | raiseError (kind : String) (args : List Expr)
  | protect (body : Block) (kinds : List String) (handler onSuccess cleanup : Block)
  | ret (value : Expr)
  | stopLoop
  | nextItem
  deriving Lean.FromJson, Lean.ToExpr, Inhabited

structure Function where
  params : List String
  posOnly : Nat
  kwOnly : List String
  defaults : List (String × Expr)
  locals : List String
  body : Block
  deriving Lean.FromJson, Lean.ToExpr, Inhabited

/-- The arithmetic progression includes its start and excludes its stop. -/
def rangeValues (start stop step : Int) : Option (List Int) := do
  guard (step ≠ 0)
  let distance := if step > 0 then stop - start else start - stop
  let length := (distance.toNat + step.natAbs - 1) / step.natAbs
  return (List.range length).map fun (i : Nat) => start + (i : Int) * step

private def indexValue : Value K → Option Int
  | .integer i => some i
  | .boolean b => some (if b then 1 else 0)
  | _ => none

def items [DecidableEq K] (f : Frame K) : Iterable → Option (List (Value K))
  | .values e => do
    match ← eval f e with
    | .table rows => return rows.map fun (k, _) => .string k
    | .dictRef => return f.keys.map Value.string
    | .heapRef a => f.heap.listAt a
    | .listRef => f.listValues
    | v => iterValues v
  | .entries table => do
    match ← eval f table with
    | .table rows => return rows.map fun (k, v) => .pair (.string k) v
    | .dictRef => f.keys.mapM fun k => do return .pair (.string k) (.integer (← f.dict k))
    | .dictionary d =>
      d.keys.mapM fun k => do return .pair (.string k) (.integer (← d.lookup k))
    | _ => none
  | .span a b c => do
    let start ← eval f a >>= indexValue
    let stop ← eval f b >>= indexValue
    let step ← eval f c >>= indexValue
    return (← rangeValues start stop step).map Value.integer
  | .backwards source => List.reverse <$> items f source
  | .numbered source start => do
    let xs ← items f source
    let i ← eval f start >>= indexValue
    return xs.zipIdx.map fun (v, j) => .pair (.integer (i + j)) v

/-- The finite-loop rule requires stable iteration. Detect a write through
any alias of a heap list before taking another step from its snapshot. -/
private def listVersion [DecidableEq K] (f : Frame K) : Iterable → Option (Nat × Nat)
  | .backwards it | .numbered it _ => listVersion f it
  | .values e => do
    let .heapRef a ← eval f e | none
    let .listData _ version ← f.heap[a]? | none
    return (a, version)
  | _ => none

def bindTarget (f : Frame K) (target : Target) (v : Value K) : Option (Frame K) := do
  match target with
  | .name id => return f.bind id v
  | .pair a b =>
    let [x, y] ← (match v with
      | .heapRef a => f.heap.listAt a
      | _ => iterValues v) | none
    return (f.bind a x).bind b y

/-- Loop control belongs to the nearest enclosing loop. A return or exhausted
while bound propagates through all enclosing blocks. -/
inductive Exit (K : Type) where
  | normal | breaking | continuing | returned (v : Value K) | raised (kind : String) (args : List (Value K)) | outOfFuel

abbrev Outcome (K : Type) := Exit K × Frame K

def walk (step : Frame K → Value K → Option (Outcome K)) (onEnd : Frame K → Option (Outcome K)) :
    List (Value K) → Frame K → Option (Outcome K)
  | [], f => onEnd f
  | x :: xs, f => do
    match ← step f x with
    | (.normal, g) | (.continuing, g) => walk step onEnd xs g
    | (.breaking, g) => return (.normal, g)
    | other => return other

def whileDo (test : Frame K → Option Bool) (body onEnd : Frame K → Option (Outcome K)) :
    Nat → Frame K → Option (Outcome K)
  | fuel, f => do
    if !(← test f) then onEnd f else
      match fuel with
      | 0 => return (.outOfFuel, f)
      | n + 1 =>
        match ← body f with
        | (.normal, g) | (.continuing, g) => whileDo test body onEnd n g
        | (.breaking, g) => return (.normal, g)
        | other => return other

def updatable : Value K → Bool
  | .integer _ | .finiteFloat _ | .string _ => true
  | _ => false

abbrev Dispatch (K : Type) := Heap K → Nat → String → List (Value K) →
  List (String × Value K) → Option (Outcome K)

abbrev Constructors (K : Type) := String → Option (Heap K → List (Value K) → List (String × Value K) →
  Option (Outcome K))

def deliver [DecidableEq K] (g : Frame K) (dest : Destination) (v : Value K) :
    Option (Outcome K) := do
  match dest with
  | .discard => return (.normal, g)
  | .localVar k => return (.normal, g.bind k v)
  | .result => return (.returned v, g)
  | .field owner k =>
    let .heapRef a ← eval g owner | none
    return (.normal, {g with heap := ← g.heap.putField a k v})

/-- The modeled built-in exception hierarchy. User-defined exception types require
an interpretation of their constructors and base classes. -/
def exceptionParents (g : Globals K) : String → Option (List String)
  | "BaseException" => some []
  | "KeyboardInterrupt" | "SystemExit" | "Exception" => some ["BaseException"]
  | "IndexError" | "KeyError" => some ["LookupError", "Exception", "BaseException"]
  | "OverflowError" | "ZeroDivisionError" => some ["ArithmeticError", "Exception", "BaseException"]
  | "NotImplementedError" => some ["RuntimeError", "Exception", "BaseException"]
  | "ValueError" | "TypeError" | "LookupError" | "RuntimeError" | "ArithmeticError"
  | "AttributeError" | "AssertionError" => some ["Exception", "BaseException"]
  | other => do
    let parents ← g.exceptionAncestors other
    guard (parents.contains "BaseException")
    return parents

def catches (g : Globals K) (kind : String) (handlers : List String) : Option Bool := do
  let parents ← exceptionParents g kind
  guard (handlers.all fun k => (exceptionParents g k).isSome)
  return (kind :: parents).any handlers.contains

/-- A normally completing finally suite preserves the pending control transfer.
A return, raise or loop transfer in that suite supersedes it. -/
def finish (cleanup : Frame K → Option (Outcome K)) : Outcome K → Option (Outcome K)
  | (.outOfFuel, f) => some (.outOfFuel, f)
  | (pending, f) => do
    match ← cleanup f with
    | (.normal, g) => return (pending, g)
    | other => return other

/-- Evaluate a method call with a resolved receiver. Local and imported names
use the same dispatch and propagate the same heap effects. -/
def invokeMember [DecidableEq K] (dispatch : Dispatch K) (a : Nat) (name : String)
    (args : List Expr) (keywords : List (String × Expr)) (dest : Destination) (f : Frame K) :
    Option (Outcome K) := do
  let ((vs, kws), h) ← arguments f args keywords f.heap
  guard (vs.all Value.shareable && kws.all (fun kv => kv.2.shareable))
  match ← h[a]? with
  | .listData xs _ =>
    match name, vs, kws with
    | "append", [v], [] =>
      let h ← h.editList a fun ys => some (ys ++ [v])
      deliver {f with heap := h} dest .noneValue
    | "copy", [], [] =>
      let (b, h) := h.allocate (.listData xs)
      deliver {f with heap := h} dest (.heapRef b)
    | _, _, _ => none
  | .classData _ => none
  | .instanceData _ =>
    let (status, inner) ← dispatch h a name vs kws
    let g := { f with heap := inner.heap }
    match status with
    | .returned v => do
      guard v.shareable
      deliver g dest v
    | .outOfFuel | .raised .. => return (status, g)
    | _ => none

def run [DecidableEq K] (fuel : Nat) (dispatch : Dispatch K) (classes : Constructors K) : Block → Frame K → Option (Outcome K)
  | .evaluate e, f => do
    let _ ← eval f e
    return (.normal, f)
  | .simple (.assign name e), f => do
    let (v, h) ← read f e f.heap
    return (.normal, ({f with heap := h}.bind name v))
  | .simple (.unpack a b e), f => do
    let (v, h) ← read f e f.heap
    return (.normal, ← bindTarget {f with heap := h} (.pair a b) v)
  | .simple (.store d k e), f => do
    let (v, h) ← read f e f.heap
    let (dest, h) ← read f d h
    let (key, h) ← read f k h
    return (.normal, ← storeAt {f with heap := h} dest key v)
  | .simple statement, f => do return (.normal, ← exec statement f)
  | .namedCall name args keywords fallback dest, f => do
    match f.globals.className name >>= classes with
    | none =>
      if let some (a, path) := f.globals.classPath name then
        let method ← path.getLast?
        let .heapRef owner ← f.followAttributes a path.dropLast | none
        invokeMember dispatch owner method args keywords dest f
      else deliver f dest (← eval f fallback)
    | some make =>
      let ((vs, kws), h) ← arguments f args keywords f.heap
      guard (vs.all Value.shareable && kws.all (fun kv => kv.2.shareable))
      let (status, initialized) ← make h vs kws
      let g := { f with heap := initialized.heap }
      match status with
      | .returned v => do
        guard v.shareable
        deliver g dest v
      | .outOfFuel | .raised .. => return (status, g)
      | _ => none
  | .methodCall owner name args fallback keywords dest, f => do
    let .heapRef a ← eval f owner | do
      guard keywords.isEmpty
      deliver f dest (← eval f fallback)
    invokeMember dispatch a name args keywords dest f
  | .putField owner field value augmented, f => do
    let (v, h) ← read f value f.heap
    let .heapRef a ← eval {f with heap := h} owner | none
    if augmented then
      let old ← h.attributeAt a field (f.globals.getClassField h)
      guard (updatable old && updatable v)
    return (.normal, {f with heap := ← h.putField a field v})
  | .addAssign target left right, f => do
    let old ← eval f left
    let (v, h) ← read f right f.heap
    if let .heapRef a := old then
      let extra ← match v with
        | .heapRef b => h.listAt b
        | _ => iterValues v
      guard (extra.all Value.shareable)
      let h ← h.editList a fun xs => some (xs ++ extra)
      deliver {f with heap := h} target old
    else
      guard (updatable old)
      let v ← addValues f old v
      guard (updatable v)
      deliver {f with heap := h} target v
  | .scalarUpdate name value, f => do
    let old ← f.locals name
    guard (updatable old)
    let result ← eval f value
    guard (updatable result)
    return (.normal, f.bind name result)
  | .seq first rest, f => do
    match ← run fuel dispatch classes first f with
    | (.normal, g) => run fuel dispatch classes rest g
    | other => return other
  | .branch test yes no, f => do
    if ← eval f test >>= truthValue f then run fuel dispatch classes yes f else run fuel dispatch classes no f
  | .forLoop target source body onEnd, f => do
    let xs ← items f source
    let version := listVersion f source
    walk (fun g v => do
      let (status, after) ← bindTarget g target v >>= run fuel dispatch classes body
      if let some (a, n) := version then
        match status with
        | .normal | .continuing =>
          let .listData _ m ← after.heap[a]? | none
          guard (n = m)
        | _ => pure ()
      return (status, after)) (run fuel dispatch classes onEnd) xs f
  | .whileLoop test body onEnd, f =>
    whileDo (fun g => eval g test >>= truthValue g) (run fuel dispatch classes body) (run fuel dispatch classes onEnd) fuel f
  | .raiseError kind args, f => do
    let _ ← exceptionParents f.globals kind
    let (vs, h) ← (args.mapM (read f)) f.heap
    guard (vs.all Value.shareable)
    return (.raised kind vs, {f with heap := h})
  | .protect body kinds handler onSuccess cleanup, f => do
    let pending ← run fuel dispatch classes body f
    let handled ← match pending with
      | (.normal, g) => run fuel dispatch classes onSuccess g
      | (.raised kind _, g) =>
        if ← catches g.globals kind kinds then run fuel dispatch classes handler g else some pending
      | _ => some pending
    finish (run fuel dispatch classes cleanup) handled
  | .ret value, f => do
    let (v, h) ← read f value f.heap
    return (.returned v, {f with heap := h})
  | .stopLoop, f => some (.breaking, f)
  | .nextItem, f => some (.continuing, f)

/-- Bind positional and keyword arguments, then fill missing immutable literal defaults.
Every parameter is checked before any part of the body executes. -/
def bindArgs [DecidableEq K] (fn : Function) (args : List (Value K))
    (keywords : List (String × Value K)) (globals : Globals K) : Option (Frame K) := do
  guard (args.length ≤ fn.params.length)
  let args ← scalarInputs globals.arithmetic args
  let allowed := fn.params.drop fn.posOnly ++ fn.kwOnly
  let supplied := fn.params.take args.length ++ keywords.map Prod.fst
  guard (supplied.Nodup ∧ keywords.all (fun kv => allowed.contains kv.1))
  let locals := fn.locals ++ fn.params ++ fn.kwOnly
  let environment := { globals with
    className := fun k => if locals.contains k then none else globals.className k
    constants := fun k => if locals.contains k then none else globals.constants k
    functionCall := fun k vs => if locals.contains k then none else globals.functionCall k vs }
  let f := initial ⟨fn.params, none, .skip, .noneLit⟩ args environment
  let f ← keywords.foldlM (fun (g : Frame K) (k, v) => do
    let [v] ← scalarInputs globals.arithmetic [v] | none
    return g.bind k v) f
  (fn.params ++ fn.kwOnly).foldlM (fun g name => do
    if supplied.contains name then return g
    let literal ← fn.defaults.lookup name
    return g.bind name (← eval g literal)) f

/-- Each dynamic while loop may enter its body at most `fuel` times. Finite
for loops need no bound. Falling off the end returns Python None. -/
def call [DecidableEq K] (fn : Function) (args : List (Value K)) (globals : Globals K := {})
    (fuel := 0) (heap : Heap K := #[])
    (keywords : List (String × Value K) := [])
    (dispatch : Dispatch K := fun _ _ _ _ _ => none)
    (classes : Constructors K := fun _ => none) : Option (Outcome K) := do
  let f ← bindArgs fn args keywords globals
  match ← run fuel dispatch classes fn.body { f with heap := heap } with
  | (.normal, g) => return (.returned .noneValue, g)
  | (.returned v, g) => return (.returned v, g)
  | (.outOfFuel, g) => return (.outOfFuel, g)
  | (.raised kind vs, g) => return (.raised kind vs, g)
  | _ => none

end PythonFragment.Flow
