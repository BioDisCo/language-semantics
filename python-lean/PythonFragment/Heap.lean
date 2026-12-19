import PythonFragment.Values

/-! Addressed objects and lists for Python functions that share mutable state. -/
namespace PythonFragment

inductive Cell (K : Type) where
  | classData (attributes : RecordValue K)
  | instanceData (record : RecordValue K)
  | listData (values : List (Value K)) (revision : Nat := 0)

abbrev Heap (K : Type) := Array (Cell K)

namespace Heap

def allocate (h : Heap K) (cell : Cell K) : Nat × Heap K := (h.size, h.push cell)

def recordAt (h : Heap K) (a : Nat) : Option (RecordValue K) := do
  let .instanceData r ← h[a]? | none
  return r

def listAt (h : Heap K) (a : Nat) : Option (List (Value K)) := do
  let .listData xs _ ← h[a]? | none
  return xs

def putField (h : Heap K) (a : Nat) (key : String) (v : Value K) : Option (Heap K) := do
  guard v.shareable
  match ← h[a]? with
  | .instanceData r => return h.setIfInBounds a (.instanceData (r.set key v))
  | .classData r => return h.setIfInBounds a (.classData (r.set key v))
  | .listData .. => none

/-- Class and instance namespaces occupy distinct cells. Instance fields take precedence. -/
def attributeAt (h : Heap K) (a : Nat) (key : String)
    (inherited : String → String → Option (Value K)) : Option (Value K) := do
  match ← h[a]? with
  | .instanceData r => r.fields key <|> inherited r.className key
  | .classData r => r.fields key
  | .listData .. => none

def classField (h : Heap K) (a : Nat) (key : String) : Option (Value K) := do
  let .classData r ← h[a]? | none
  r.fields key


/-- For any heap, two instances of a class inherit the same value at a field
that neither instance has assigned. This includes the address of a mutable list. -/
theorem shared_inherited_field {h : Heap K} {left right : Nat} {l r : RecordValue K}
    (hl : h[left]? = some (.instanceData l)) (hr : h[right]? = some (.instanceData r))
    (same : l.className = r.className) (key : String)
    (absentLeft : l.fields key = none) (absentRight : r.fields key = none)
    (inherited : String → String → Option (Value K)) :
    h.attributeAt left key inherited = h.attributeAt right key inherited := by
  simp [attributeAt, hl, hr, absentLeft, absentRight, same]

def editList (h : Heap K) (a : Nat) (edit : List (Value K) → Option (List (Value K))) :
    Option (Heap K) := do
  let .listData xs n ← h[a]? | none
  return h.setIfInBounds a (.listData (← edit xs) (n + 1))

/-- Allocation uses a previously absent address and preserves every existing cell. -/
theorem allocate_fresh (h : Heap K) (cell : Cell K) :
    h[(h.allocate cell).1]? = none ∧ (h.allocate cell).2[(h.allocate cell).1]? = some cell ∧
    ∀ a, a < h.size → (h.allocate cell).2[a]? = h[a]? := by
  simp [allocate, Array.getElem?_push]
  intro a ha
  have ne : a ≠ h.size := by omega
  simp [ne]

/-- Every successful list update is visible to every reference to that address.
It preserves the heap size and every other cell, including objects holding aliases. -/
theorem editList_effect {h after : Heap K} {a : Nat} {xs ys : List (Value K)} {n : Nat}
    {edit : List (Value K) → Option (List (Value K))}
    (present : h[a]? = some (.listData xs n)) (changed : edit xs = some ys)
    (ran : h.editList a edit = some after) :
    after[a]? = some (.listData ys (n + 1)) ∧ after.size = h.size ∧
    ∀ b, a ≠ b → after[b]? = h[b]? := by
  obtain ⟨valid, _⟩ := Array.getElem?_eq_some_iff.mp present
  simp [editList, present, changed] at ran
  subst after
  exact ⟨Array.getElem?_setIfInBounds_self_of_lt valid, Array.size_setIfInBounds,
    fun _ ne => Array.getElem?_setIfInBounds_ne ne⟩

/-- Rebinding an existing instance field changes only the chosen slot. All other
heap cells retain their contents even if their fields alias the former referent. -/
theorem putField_effect {h after : Heap K} {a : Nat} {r : RecordValue K} {key : String} {v : Value K}
    (present : h[a]? = some (.instanceData r)) (storable : v.shareable = true)
    (ran : h.putField a key v = some after) :
    after.recordAt a = some (r.set key v) ∧ (r.set key v).fields key = some v ∧
    (∀ k, k ≠ key → (r.set key v).fields k = r.fields k) ∧
    ∀ b, a ≠ b → after[b]? = h[b]? := by
  obtain ⟨valid, _⟩ := Array.getElem?_eq_some_iff.mp present
  simp [putField, present, storable, guard] at ran
  subst after
  refine ⟨?_, by simp [RecordValue.set], fun k ne => by simp [RecordValue.set, ne], ?_⟩
  · simp [recordAt, Array.getElem?_setIfInBounds_self_of_lt valid]
  · exact fun _ ne => Array.getElem?_setIfInBounds_ne ne

end Heap
end PythonFragment
