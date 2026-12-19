import PythonFragment.Flow

/-! Construction and invocation for ordinary classes with instance fields.
The caller threads the resulting receiver through successive method calls. -/
namespace PythonFragment

structure PlainClass where
  name : String
  shortName : String
  attributes : List (String × Expr)
  methods : List (String × Flow.Function)
  deriving Lean.FromJson, Lean.ToExpr, Inhabited

namespace PlainClass

/-- A qualified class name identifies a single definition in a linked program. -/
def classIndex (tag : String) : List (Cell K) → Option Nat
  | [] => none
  | .classData r :: rest => if r.className = tag then some 0 else Nat.succ <$> classIndex tag rest
  | _ :: rest => Nat.succ <$> classIndex tag rest

/-- Execute literal initializers once per class definition in a heap. -/
def loadClass [DecidableEq K] (cls : PlainClass) (globals : Globals K) (h : Heap K) :
    Option (Nat × Heap K) := do
  if let some a := classIndex cls.name h.toList then return (a, h)
  let f := initial ⟨[], none, .skip, .noneLit⟩ [] globals
  let (r, h) ← cls.attributes.foldlM (fun (state : RecordValue K × Heap K) (key, e) => do
    let (v, h) ← Flow.read f e state.2
    return (state.1.set key v, h)) (⟨cls.name, fun _ => none⟩, h)
  return h.allocate (.classData r)

/-- Linking an already loaded definition preserves the entire heap, including subsequent
mutations and rebindings, for every class and every prior execution. -/
theorem loadClass_existing [DecidableEq K] (cls : PlainClass) (globals : Globals K)
    (h : Heap K) (a : Nat) (loaded : classIndex cls.name h.toList = some a) :
    loadClass cls globals h = some (a, h) := by
  simp [loadClass, loaded]

/-- Names denote a class object. A field lookup uses the heap at the point of the read. -/
def withClass (globals : Globals K) (binding tag : String) (a : Nat) : Globals K :=
  {globals with
    constants := fun k => if k = binding then some (.heapRef a) else globals.constants k
    classPath := fun k =>
      if k.startsWith (binding ++ ".") then some (a, ((k.drop (binding.length + 1)).toString.splitOn "."))
      else globals.classPath k
    className := fun k => if k = binding then some tag else globals.className k
    classAddress := fun k => if k = tag then some a else globals.classAddress k}

/-- Link a class and register its source name in this scope. -/
def register [DecidableEq K] (state : Globals K × Heap K) (binding : String) (cls : PlainClass) :
    Option (Globals K × Heap K) := do
  let (a, h) ← loadClass cls state.1 state.2
  return (withClass state.1 binding cls.name a, h)

/-- A receiver together with the heap in which its address is meaningful. -/
structure Instance (K : Type) where
  address : Nat
  heap : Heap K

structure Calls (K : Type) where
  method : Flow.Dispatch K
  constructor : Flow.Constructors K

def stopped (h : Heap K) : Flow.Outcome K :=
  (.outOfFuel, {locals := fun _ => none, dict := fun _ => none, heap := h})

def dispatchMethod [DecidableEq K] (nested : Calls K) (bindings : List (String × PlainClass))
    (globals : Globals K) (fuel : Nat) : Flow.Dispatch K := fun h a name args kws => do
  let r ← h.recordAt a
  guard (r.fields name).isNone
  let (binding, cls) ← bindings.find? fun entry => entry.2.name == r.className
  let classAddr ← globals.classAddress cls.name
  guard (h.classField classAddr name).isNone
  let fn ← cls.methods.lookup name
  -- Methods resolve their own class by its source name, even if linked under an alias.
  let environment := if binding = cls.shortName then globals else withClass globals cls.shortName cls.name classAddr
  Flow.call fn (.heapRef a :: args) environment fuel h kws nested.method nested.constructor

def constructors [DecidableEq K] (invokeMethod : Flow.Dispatch K)
    (bindings : List (String × PlainClass)) : Flow.Constructors K := fun name =>
  (bindings.find? (fun entry => entry.2.name == name)).map fun (_, cls) h args kws => do
    let (a, h) := h.allocate (.instanceData ⟨cls.name, fun _ => none⟩)
    if (cls.methods.lookup "__init__").isNone then
      guard (args.isEmpty && kws.isEmpty)
      return (.returned (.heapRef a), {locals := fun _ => none, dict := fun _ => none, heap := h})
    match ← invokeMethod h a "__init__" args kws with
    | (.returned .noneValue, g) => return (.returned (.heapRef a), g)
    | (.outOfFuel, g) => return (.outOfFuel, g)
    | (.raised kind vs, g) => return (.raised kind vs, g)
    | _ => none

def link [DecidableEq K] (bindings : List (String × PlainClass))
    (globals : Globals K) (fuel : Nat) (nested : Calls K) : Calls K :=
  let method := dispatchMethod nested bindings globals fuel
  ⟨method, constructors method bindings⟩

/-- Each nested constructor or method call consumes one unit of depth. Allocation,
method dispatch and explicit raises thread a common heap through fresh locals. -/
def calls [DecidableEq K] (bindings : List (String × PlainClass))
    (globals : Globals K) (fuel : Nat) : Nat → Calls K
  | 0 => link bindings globals fuel {
      method := fun h _ _ _ _ => some (stopped h)
      constructor := fun k => (bindings.find? (fun entry => entry.2.name == k)).map fun _ h _ _ => some (stopped h) }
  | n + 1 => link bindings globals fuel (calls bindings globals fuel n)

def invoke [DecidableEq K] (cls : PlainClass) (receiver : Instance K) (name : String)
    (args : List (Value K)) (globals : Globals K := {}) (fuel := 0)
    (keywords : List (String × Value K) := []) (depth := 0) : Option (Flow.Outcome K) := do
  let (globals, h) ← register (globals, receiver.heap) cls.shortName cls
  (calls [(cls.shortName, cls)] globals fuel depth).method h receiver.address name args keywords

def construct [DecidableEq K] (cls : PlainClass) (args : List (Value K)) (globals : Globals K := {})
    (fuel := 0) (keywords : List (String × Value K) := []) (depth := 0) (heap : Heap K := #[]) :
    Option (Instance K) := do
  let (globals, heap) ← register (globals, heap) cls.shortName cls
  let make ← (calls [(cls.shortName, cls)] globals fuel depth).constructor cls.name
  let (.returned (.heapRef a), g) ← make heap args keywords | none
  return ⟨a, g.heap⟩

/-- Execute a source function with linked constructors. To supply shared arguments,
allocate them once in the initial heap and pass their addresses as Python values. -/
def runFunction [DecidableEq K] (bindings : List (String × PlainClass)) (fn : Flow.Function)
    (args : List (Value K)) (globals : Globals K := {}) (fuel := 0) (depth := 0)
    (keywords : List (String × Value K) := []) (heap : Heap K := #[]) : Option (Flow.Outcome K) := do
  guard ((bindings.map Prod.fst).Nodup ∧ (bindings.map (fun b => b.2.name)).Nodup)
  let (globals, heap) ← bindings.foldlM (fun state (k, cls) => register state k cls) (globals, heap)
  let linked := calls bindings globals fuel depth
  Flow.call fn args globals fuel heap keywords linked.method linked.constructor

end PlainClass
end PythonFragment
