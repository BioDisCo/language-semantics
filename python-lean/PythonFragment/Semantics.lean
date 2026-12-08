import PythonFragment.Syntax
import PythonFragment.Runtime
import PythonFragment.Cartesian
import PythonFragment.Numeric

/-! Evaluation for the supported Python fragment. Expressions are pure. A failed lookup
or unsupported operand returns `none`. Loops iterate over finite lists or the keys of a returned dictionary. -/

namespace PythonFragment

def integerConversion (convert : Rat → Int) : Value K → Option (Value K)
  | .finiteFloat x => some (.integer (convert x))
  | .integer i => some (.integer i)
  | .boolean b => some (.integer (if b then 1 else 0))
  | _ => none

def iterValues : Value K → Option (List (Value K))
  | .list xs | .tuple xs => some xs
  | .pair a b => some [a, b]
  | .range n => some ((List.range n).map fun (i : Nat) => .integer i)
  | .dictionary d => some (d.keys.map Value.string)
  | _ => none

def textOf (f : Frame K) : Value K → Option String
  | .string k => f.globals.toText k
  | _ => none

/-- Truth testing for built-in values with a known numeric value or size.
Opaque objects and containers with only a lookup operation have no default here. -/
@[simp] def truthValue (f : Frame K) : Value K → Option Bool
  | .noneValue => some false
  | .boolean b => some b
  | .integer n => some (n != 0)
  | .finiteFloat x => some (x != 0)
  | .string k => (f.globals.toText k).map fun s => !s.isEmpty
  | .pair .. | .callable _ => some true
  | .list xs | .tuple xs => some (!xs.isEmpty)
  | .range n => some (n != 0)
  | .table rows => some (!rows.isEmpty)
  | .dictionary d => some (!d.keys.isEmpty)
  | .dictRef => some (!f.keys.isEmpty)
  | .heapRef a => do
    match ← f.heap[a]? with
    | .instanceData _ | .classData _ => return true
    | .listData xs _ => return !xs.isEmpty
  | .listRef => f.listValues.map fun xs => !xs.isEmpty
  | _ => none

/-- Numerical projection for the exact-arithmetic interpretation of finite scalars. -/
def scalar : Value K → Option Rat
  | .finiteFloat x => some x
  | .integer i => some i
  | _ => none

/-- Numerical operands arrive after Python overload resolution for units and sequences. -/
def floatOperation (model : Arithmetic) (op : FloatOp) (x y : Value K) : Option (Value K) := do
  let bothInts := match x, y with | .integer _, .integer _ => true | _, _ => false
  return .finiteFloat (← model.calculate op (← scalar x) (← scalar y) bothInts)

def integralExponent : Value K → Option Int
  | .integer i => some i
  | .finiteFloat x => if x.den = 1 then some x.num else none
  | _ => none

/-- Early return from an enumerated list. The fallback sees the final loop bindings. -/
def runEnumerated (index value : String) (test body fallback : Frame K → Option (Value K)) :
    List (Value K) → Int → Frame K → Option (Value K)
  | [], _, f => fallback f
  | x :: xs, i, f => do
    let row := (f.bind index (.integer i)).bind value x
    let matched ← test row >>= truthValue row
    if matched then body row else runEnumerated index value test body fallback xs (i + 1) row

/-- Resolve a Python integer index, including negative indexing. -/
def listIndex (size : Nat) (i : Int) : Option Nat := do
  let j := if i < 0 then size + i else i
  guard (0 ≤ j ∧ j.toNat < size)
  return j.toNat

@[simp] theorem listIndex_nat {i size : Nat} (h : i < size) :
    listIndex size (i : Int) = some i := by
  have pos : ¬ (i : Int) < 0 := by omega
  simp [listIndex, guard, pos, h]

@[simp] def addValues (f : Frame K) (x y : Value K) : Option (Value K) := do
  match x, y with
  | .list xs, .list ys => return .list (xs ++ ys)
  | .string a, .string b =>
    return .string (← f.globals.fromText ((← f.globals.toText a) ++ (← f.globals.toText b)))
  | .integer i, .integer j => return .integer (i + j)
  | _, _ => floatOperation f.globals.arithmetic .add x y

/-- Resolve an imported class member using the current class and instance namespaces. -/
def Frame.followAttributes (f : Frame K) (address : Nat) (path : List String) : Option (Value K) :=
  path.foldlM (fun v key => do
    let .heapRef a := v | none
    f.heap.attributeAt a key (f.globals.getClassField f.heap)) (.heapRef address)

def eval [DecidableEq K] (f : Frame K) : Expr → Option (Value K)
  | .var name => f.locals name
  | .importedName name =>
    match f.globals.classPath name with
    | some (a, path) => f.followAttributes a path
    | none => f.locals name
  | .functionRef name => some (.callable name)
  | .integer i => some (.integer i)
  | .stringLit text => return .string (← f.globals.fromText text)
  | .booleanLit b => return .boolean b
  | .floatRatio n d => return .finiteFloat (← f.globals.arithmetic.cast (mkRat n d))
  | .noneLit => return .noneValue
  | .boolOp op left right => do
    let value ← eval f left
    if op.stops (← truthValue f value) then return value else eval f right
  | .toBool value => return .boolean (← eval f value >>= truthValue f)
  | .logicalNot value => return .boolean (!(← eval f value >>= truthValue f))
  | .above left right => do
    let x ← eval f left >>= scalar
    let y ← eval f right >>= scalar
    return .boolean (decide (y < x))
  | .lessThan left right => do
    let x ← eval f left
    let y ← eval f right >>= scalar
    match x with
    | .numericVector xs => return .boolVector (xs.map (fun v => decide (v < y)))
    | _ => return .boolean (decide ((← scalar x) < y))
  | .columnPrefix matrix stop column => do
    let .numericMatrix cols ← eval f matrix | none
    let .integer j ← eval f column | none
    let xs ← cols[← listIndex cols.length j]?
    let .integer i ← eval f stop | none
    return .numericVector (xs.take (if i < 0 then (xs.length + i).toNat else i.toNat))
  | .sliceTo values stop => do
    let .list xs ← eval f values | none
    let .integer i ← eval f stop | none
    return .list (xs.take (if i < 0 then (xs.length + i).toNat else i.toNat))
  | .tableItems key value table body => do
    let .table rows ← eval f table | none
    return .table (← rows.mapM fun (k, v) => do
      return (k, ← eval ((f.bind key (.string k)).bind value v) body))
  | .enumeratedTable index key values body => do
    let .list xs ← eval f values | none
    let rows ← xs.zipIdx.mapM fun (v, i) => do
      let .string k := v | none
      return (k, ← eval ((f.bind index (.integer i)).bind key v) body)
    guard ((rows.map Prod.fst).Nodup)
    return .table rows
  | .enumeratedReturn index value values start test body fallback => do
    let .list xs ← eval f values | none
    let .integer i ← eval f start | none
    runEnumerated index value (fun row => eval row test) (fun row => eval row body)
      (fun row => eval row fallback) xs i f
  | .emptyTable => return .table []
  | .tableField previous key value => do
    let .table entries ← eval f previous | none
    let k ← f.globals.fromText key
    guard (!(entries.map Prod.fst).contains k)
    return .table (entries ++ [(k, ← eval f value)])
  | .listDisplay es => eval f es
  | .emptyList => return .list []
  | .add a b => do
    let x ← eval f a
    let y ← eval f b
    addValues f x y
  | .first a => do
    match ← eval f a with
    | .list xs | .tuple xs => xs.head?
    | .heapRef a => (← f.heap.listAt a).head?
    | .pair x _ => return x
    | .intTableRef addr => f.intTables addr 0
    | _ => none
  | .last a => do
    match ← eval f a with
    | .list xs | .tuple xs => xs.getLast?
    | .heapRef a => (← f.heap.listAt a).getLast?
    | .pair _ y => return y
    | .intTableRef addr => f.intTables addr (-1)
    | _ => none
  | .sliceFrom a start => do
    let .list xs ← eval f a | none
    let .integer i ← eval f start | none
    return .list (xs.drop (if i < 0 then (xs.length + i).toNat else i.toNat))
  | .dictGet table key fallback => do
    let t ← eval f table
    let .string k ← eval f key | none
    let v ← eval f fallback
    match t with
    | .table rows => return (rows.lookup k).getD v
    | .readTable get => return (get k).getD v
    | .tableRef => return (f.tableValues k).getD v
    | _ => none
  | .tableFor name left right body => do
    let .table l ← eval f left | none
    let .table r ← eval f right | none
    let old := l.map Prod.fst
    let keys := old ++ (r.map Prod.fst).filter (fun k => !(old.contains k))
    return .table (← keys.mapM fun k => do return (k, ← eval (f.bind name (.string k)) body))
  | .singleton value => return .list [← eval f value]
  | .concatLists a b => do
    let .list xs ← eval f a | none
    let .list ys ← eval f b | none
    return .list (xs ++ ys)
  | .atMost a b => do
    let x ← eval f a >>= scalar
    let y ← eval f b >>= scalar
    return .boolean (decide (x ≤ y))
  | .atLeast a b => do
    let x ← eval f a >>= scalar
    let y ← eval f b >>= scalar
    return .boolean (decide (x ≥ y))
  | .floorDiv a b => do
    let .integer x ← eval f a | none
    let .integer y ← eval f b | none
    guard (y ≠ 0)
    return .integer (x.fdiv y)
  | .modulo a b => do
    let .integer x ← eval f a | none
    let .integer y ← eval f b | none
    if 0 < y then return .integer (x % y)
    guard (y < 0)
    return .integer (x.fmod y)
  | .divide a b => do
    let x ← eval f a
    let y ← eval f b
    match x, y with
    | .unit p, .unit q => return .unit (fun u => p u - q u)
    | _, _ => floatOperation f.globals.arithmetic .div x y
  | .multiply a b => do
    let x ← eval f a
    let y ← eval f b
    match x, y with
    | .list xs, .integer n => return .list (List.replicate n.toNat xs).flatten
    | .unit x, .unit y => return .unit (fun u => x u + y u)
    | .integer i, .integer j => return .integer (i * j)
    | _, _ => floatOperation f.globals.arithmetic .mul x y
  | .subtractInt a b => do
    let x ← eval f a
    let y ← eval f b
    match x, y with
    | .integer i, .integer j => return .integer (i - j)
    | _, _ => floatOperation f.globals.arithmetic .sub x y
  | .power a b => do
    let base ← eval f a
    let i ← eval f b >>= integralExponent
    match base with
    | .unit x => return .unit (fun u => x u * i)
    | .finiteFloat x => return .finiteFloat (← f.globals.arithmetic.power x i)
    | _ => none
  | .attribute owner field => do
    match ← eval f owner with
    | .heapRef a => f.heap.attributeAt a field (f.globals.getClassField f.heap)
    | .recordRef => do
      let record ← f.record
      record.fields field <|> f.globals.getClassField f.heap record.className field
    | .object _ fields => fields field
    | _ => none
  | .sameIdentity a b => do
    match ← eval f a, ← eval f b with
    | .identity i, .identity j | .heapRef i, .heapRef j => return .boolean (i == j)
    | _, _ => none
  | .methodArgs owner name args => do
    let obj ← eval f owner
    let .object tag _ := obj | none
    let .list vs ← eval f args | none
    f.globals.functionCall (tag ++ "." ++ name) (obj :: vs)
  | .isInstance x className => do
    match ← eval f x with
    | .object tag _ => return .boolean (tag == className)
    | .heapRef a => do
      let record ← f.heap.recordAt a
      return .boolean (record.className == (← f.globals.className className))
    | _ => none
  | .invoke name args => do
    let .list vs ← eval f args | none
    match f.locals name with
    | some (.callable label) => f.globals.functionCall label vs
    | none => f.globals.functionCall name vs
    | _ => none
  | .invokeKeywords name args keywords => do
    let .list vs ← eval f args | none
    let .list kws ← eval f keywords | none
    f.globals.keywordCall name vs kws
  | .methodArg owner name arg => do
    let obj ← eval f owner
    let .object tag _ := obj | none
    f.globals.functionCall (tag ++ "." ++ name) [obj, ← eval f arg]
  | .method owner name => do
    let obj ← eval f owner
    match obj with
    | .object tag _ => f.globals.functionCall (tag ++ "." ++ name) [obj]
    | .string k => do
      guard (name = "lower")
      let s ← f.globals.toText k
      guard (s.toList.all (fun c => c.toNat < 128))
      return .string (← f.globals.fromText s.toLower)
    | .boolVector xs =>
      match name with
      | "any" => return .boolean (xs.any id)
      | "argmax" => do
        guard (!xs.isEmpty)
        return .integer (if xs.any id then xs.findIdx id else 0)
      | _ => none
    | _ => none
  | .equals a b => do
    let x ← eval f a
    let y ← eval f b
    match x, y with
    | .string s, .string t => return .boolean (decide (s = t))
    | .boolean s, .boolean t => return .boolean (s == t)
    | _, _ => return .boolean ((← scalar x) == (← scalar y))
  | .formatValue a => do
    match ← eval f a with
    | .string k => return .string k
    | .integer i => return .string (← f.globals.fromText (toString i))
    | .finiteFloat x => return .string (← f.globals.fromText (← f.globals.formatNumber x))
    | _ => none
  | .length value => do
    match ← eval f value with
    | .list xs | .tuple xs => return .integer xs.length
    | .heapRef a => return .integer (← f.heap.listAt a).length
    | .pair .. => return .integer 2
    | _ => none
  | .rangeTo stop => do
    let .integer n ← eval f stop | none
    return .range n.toNat
  | .joinStrings sep values => do
    let .list xs ← eval f values | none
    let parts ← xs.mapM (textOf f)
    return .string (← f.globals.fromText (sep.intercalate parts))
  | .asTuple values => do
    let .list vs ← eval f values | none
    return .tuple vs
  | .zipDict keys values => do
    let ks ← eval f keys >>= iterValues
    let vs ← eval f values >>= iterValues
    let names ← ks.mapM fun k => match k with | .string s => some s | _ => none
    guard (names.length = vs.length ∧ names.Nodup)
    return .table (names.zip vs)
  | .productFor name axes body => do
    let .list pools ← eval f axes | none
    let elements ← pools.mapM iterValues
    return .list (← (cartesian elements).mapM fun row => eval (f.bind name (.tuple row)) body)
  | .mapPairs first second source body => do
    let .list rows ← eval f source | none
    return .list (← rows.mapM fun row => do
      let .pair x y := row | none
      eval ((f.bind first x).bind second y) body)
  | .strictZipFor first second left right body => do
    let .list xs ← eval f left | none
    let .list ys ← eval f right | none
    guard (xs.length = ys.length)
    return .list (← (xs.zip ys).mapM fun (x, y) => eval ((f.bind first x).bind second y) body)
  | .flatFor name iter body => do
    let xs ← eval f iter >>= iterValues
    let lists ← xs.mapM fun v => do
      let .list ys ← eval (f.bind name v) body | none
      return ys
    return .list lists.flatten
  | .pair a b => return .pair (← eval f a) (← eval f b)
  | .lookup table key => do
    let t ← eval f table
    let i ← eval f key
    match t, i with
    | .heapRef a, .integer j => do
      let xs ← f.heap.listAt a
      xs[← listIndex xs.length j]?
    | .list xs, .integer j | .tuple xs, .integer j => xs[← listIndex xs.length j]?
    | .pair a b, .integer j => [a, b][← listIndex 2 j]?
    | .intTableRef addr, .integer j => f.intTables addr j
    | .table rows, .string k => rows.lookup k
    | .readTable get, .string k => get k
    | .tableRef, .string k => f.tableValues k
    | .dictionary d, .string k => return .integer (← d.lookup k)
    | .mapping lookup, .string k => return .identity (← lookup k)
    | _, _ => none
  | .absolute a => do
    match ← eval f a with
    | .integer i => return .integer i.natAbs
    | .finiteFloat x => return .finiteFloat x.abs
    | .boolean b => return .integer (if b then 1 else 0)
    | _ => none
  | .roundInt a => eval f a >>= integerConversion roundEven
  | .truncateInt a => eval f a >>= integerConversion truncateInt
  | .isNone a => do
    return .boolean (match ← eval f a with | .noneValue => true | _ => false)
  | .isStr a => do
    let v ← eval f a
    return .boolean (match v with | .string _ => true | _ => false)
  | .withoutKey collection key => do
    let .mapping members ← eval f collection | none
    let .string omitted ← eval f key | none
    return .mapping (fun k => if k = omitted then none else members k)
  | .inStringSet key members => do
    let name ← eval f key >>= textOf f
    return .boolean (members.contains name)
  | .contains table key => do
    let .mapping lookup ← eval f table | none
    let .string k ← eval f key | none
    return .boolean (lookup k).isSome
  | .missing k d => do
    let key ← eval f k
    match ← eval f d, key with
    | .dictRef, .string s => return .boolean (f.dict s).isNone
    | .intTableRef addr, .integer i => return .boolean (f.intTables addr i).isNone
    | _, _ => none
  | .ite t a b => do
    if ← eval f t >>= truthValue f then eval f a else eval f b

/-- Each empty-list keyword creates a distinct list, and scalar keywords copy
immutable values. The supported functions allocate at most one record. -/
private def initField (f : Frame K) (r : RecordValue K) : FieldInit → Option (RecordValue K)
  | .emptyList field => some (r.set field (.list []))
  | .scalar field name => do
    let v ← f.locals name
    match v with
    | .integer _ | .string _ | .finiteFloat _ | .boolean _ => return r.set field v
    | _ => none

/-- Assign an evaluated value to an evaluated subscript target. -/
@[simp] def storeAt [DecidableEq K] (f : Frame K) (dest key v : Value K) : Option (Frame K) := do
  match dest, key, v with
  | .heapRef a, .integer i, _ => do
    guard v.shareable
    let h ← f.heap.editList a fun xs => do
      return xs.set (← listIndex xs.length i) v
    return { f with heap := h }
  | .dictRef, .string k, .integer i => return f.write k i
  | .intTableRef addr, .integer i, _ =>
    return {f with intTables := fun a j => if a = addr ∧ j = i then some v else f.intTables a j}
  | .tableRef, .string k, _ => return {f with tableValues := fun x => if x = k then some v else f.tableValues x}
  | .listRef, .integer i, _ => do
    let xs ← f.listValues
    let j ← listIndex xs.length i
    return {f with listValues := some (xs.set j v)}
  | _, _, _ => none

def exec [DecidableEq K] (s : Stmt) (f : Frame K) : Option (Frame K) :=
  match s with
  | .setAdd .. => none  -- Requires the shared-set interpreter.
  | .copyList name src => do
    let .list xs ← eval f src | none
    guard f.listValues.isNone
    return {f.bind name .listRef with listValues := some xs}
  | .newRecord name cls fields => do
    let declared ← f.globals.recordFields cls
    let names := fields.map fun | .emptyList k | .scalar k _ => k
    guard (f.record.isNone && names.length == declared.length && declared.all names.contains)
    let r ← fields.foldlM (initField f) ⟨cls, fun _ => none⟩
    return {f.bind name .recordRef with record := some r}
  | .appendField owner field value => do
    let .recordRef ← eval f owner | none
    let r ← f.record
    let .list xs ← r.fields field | none
    let v ← eval f value
    return { f with record := some (r.set field (.list (xs ++ [v]))) }
  | .newIntTable name =>
    let addr := f.nextAddress
    return { (f.bind name (.intTableRef addr)) with
      nextAddress := addr + 1
      intTables := fun a => if a = addr then fun _ => none else f.intTables a}
  | .skip => some f
  | .seq a b => do exec b (← exec a f)
  | .assign name e => return f.bind name (← eval f e)
  | .unpack a b e => do
    let .pair x y ← eval f e | none
    return (f.bind a x).bind b y
  | .store d k e => do
    let v ← eval f e
    let dest ← eval f d
    let key ← eval f k
    storeAt f dest key v
  | .addTo d k e => do
    let .dictRef ← eval f d | none
    let .string key ← eval f k | none
    let old ← f.dict key
    let .integer i ← eval f e | none
    return f.write key (old + i)
  | .branch t a b => do
    let cond ← eval f t >>= truthValue f
    if cond then exec a f else exec b f
  | .loopItems key value table body => do
    let .table rows ← eval f table | none
    rows.foldlM (fun st (k, v) => exec body ((st.bind key (.string k)).bind value v)) f
  | .loop name it body => do
    let xs ← eval f it >>= iterValues
    xs.foldlM (fun st v => exec body (st.bind name v)) f

def initial (fn : Function) (args : List (Value K)) (globals : Globals K := {})
    (tableValues : K → Option (Value K) := fun _ => none) : Frame K :=
  let empty : Frame K := { locals := globals.constants, dict := fun _ => none, globals, tableValues }
  let bound := (fn.params.zip args).foldl (fun f (name, value) => f.bind name value) empty
  match fn.table with
  | none => bound
  | some name => bound.bind name .dictRef

/-- Convert floating scalar arguments at the call boundary. Consumers provide
already encoded values inside opaque objects, containers and external callbacks. -/
@[simp] def scalarInputs (model : Arithmetic) (args : List (Value K)) : Option (List (Value K)) :=
  match model with
  | .rounded round => args.mapM fun
    | .finiteFloat x => Value.finiteFloat <$> round x
    | v => some v
  | _ => some args

/-- Call with positional arguments, returning the value together with the frame
that owns locally allocated objects. -/
def call [DecidableEq K] (fn : Function) (args : List (Value K)) (globals : Globals K := {})
    (tableValues : K → Option (Value K) := fun _ => none) : Option (Value K × Frame K) := do
  guard (args.length = fn.params.length)
  let args ← scalarInputs globals.arithmetic args
  let f ← exec fn.body (initial fn args globals tableValues)
  return (← eval f fn.result, f)

def runDictionary [DecidableEq K] (fn : Function) (args : List (Value K)) :
    Option (Dictionary K) := do
  let (.dictRef, f) ← call fn args | none
  return ⟨f.keys, f.dict⟩

def runDict [DecidableEq K] (fn : Function) (args : List (Value K)) : Option (Dict K) :=
  (runDictionary fn args).map Dictionary.lookup

def runRecord [DecidableEq K] (fn : Function) (args : List (Value K)) (globals : Globals K) :
    Option (RecordValue K) := do
  let (.recordRef, f) ← call fn args globals | none
  f.record

/-- Observe a scalar return value. -/
def runValue [DecidableEq K] (fn : Function) (args : List (Value K)) : Option (Value K) :=
  (call fn args).map Prod.fst

end PythonFragment
