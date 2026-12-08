import PythonFragment.Arithmetic
import PythonFragment.Heap

/-! Runtime values and local storage. All local dictionary references share one
mutable dictionary. A verified callee can return a fresh dictionary for read-only
iteration. Local record references share the record allocated by the function. -/

namespace PythonFragment

/-- Implementations of imported pure dictionary functions and plain record constructors. -/
structure Globals (K : Type) where
  /-- Floating arithmetic selected by the proof; Python integers remain unbounded. -/
  arithmetic : Arithmetic := .disabled
  /-- Read-only module constants in the supplied environment. -/
  constants : String → Option (Value K) := fun _ => none
  /-- Printed form of a finite scalar, supplied for proofs about formatting. -/
  formatNumber : Rat → Option String := fun _ => none
  fromText : String → Option K := fun _ => none
  toText : K → Option String := fun _ => none
  functionCall : String → List (Value K) → Option (Value K) := fun _ _ => none
  keywordCall : String → List (Value K) → List (Value K) → Option (Value K) := fun _ _ _ => none
  /-- All ancestor names of an external plain exception type with standard arguments. -/
  exceptionAncestors : String → Option (List String) := fun _ => none
  /-- Static import paths rooted at a linked class, with its address and remaining attributes. -/
  classPath : String → Option (Nat × List String) := fun _ => none
  className : String → Option String := fun _ => none
  classAddress : String → Option Nat := fun _ => none
  classAttribute : String → String → Option (Value K) := fun _ _ => none
  recordFields : String → Option (List String) := fun _ => none

/-- Linked class assignments live in the current heap. External classes use the supplied interpretation. -/
@[simp] def Globals.getClassField (g : Globals K) (h : Heap K) (tag key : String) : Option (Value K) :=
  match g.classAddress tag with
  | some a => h.classField a key
  | none => g.classAttribute tag key

structure Frame (K : Type) where
  locals : String → Option (Value K)
  dict : Dict K
  tableValues : K → Option (Value K) := fun _ => none
  nextAddress : Nat := 0
  intTables : Nat → Int → Option (Value K) := fun _ _ => none
  listValues : Option (List (Value K)) := none
  keys : List K := []
  heap : Heap K := #[]
  record : Option (RecordValue K) := none
  globals : Globals K := {}

def Frame.bind (f : Frame K) (name : String) (v : Value K) : Frame K :=
  { f with locals := fun x => if x = name then some v else f.locals x }

def Frame.write [DecidableEq K] (f : Frame K) (key : K) (i : Int) : Frame K :=
  { f with dict := fun x => if x = key then some i else f.dict x, keys := remember f.keys key }

end PythonFragment
