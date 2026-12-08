import PythonFragment.Dictionary

namespace PythonFragment

/-- Keys can be abstract. String literals and joining require a concrete text encoding. -/
inductive Value (K : Type) where
  /-- Formal powers of the native unit generators, including their scales. -/
  | unit (powers : String → Int)
  | integer (i : Int)
  /-- The exact numerical value of a finite Python float. -/
  | finiteFloat (x : Rat)
  | string (s : K)
  | pair (a b : Value K)
  | list (xs : List (Value K))
  | tuple (xs : List (Value K))
  | range (stop : Nat)
  | numericMatrix (columns : List (List Rat))
  | numericVector (values : List Rat)
  | boolVector (values : List Bool)
  | noneValue
  | boolean (b : Bool)
  | heapRef (address : Nat)
  | listRef
  | tableRef
  | readTable (get : K → Option (Value K))
  | table (rows : List (K × Value K))
  | dictionary (d : Dictionary K)
  | object (className : String) (field : String → Option (Value K))
  | callable (name : String)
  | mapping (lookup : K → Option Nat)
  | identity (id : Nat)
  | setRef
  | closureRef
  | recordRef
  | dictRef
  | intTableRef (address : Nat)

mutual
  /-- Frame-local references cannot escape through a shared object. Opaque external
  objects are supplied by the proof with stable fields. -/
  def Value.shareable : Value K → Bool
    | .recordRef | .listRef | .setRef | .closureRef | .dictRef | .tableRef | .intTableRef _ => false
    | .pair a b => a.shareable && b.shareable
    | .list xs | .tuple xs => shareableValues xs
    | .table rows => shareableRows rows
    | _ => true

  private def shareableValues : List (Value K) → Bool
    | [] => true
    | x :: xs => x.shareable && shareableValues xs

  private def shareableRows : List (K × Value K) → Bool
    | [] => true
    | (_, x) :: xs => x.shareable && shareableRows xs
end

structure RecordValue (K : Type) where
  className : String
  fields : String → Option (Value K)

def RecordValue.set (r : RecordValue K) (name : String) (v : Value K) : RecordValue K :=
  { r with fields := fun field => if field = name then some v else r.fields field }

end PythonFragment
