import PythonFragment.Classes

/-! Symbolic execution rules for finite programs over ordinary classes and lists. -/
namespace PythonFragment

private theorem bind_apply (m : StateT σ Option α) (k : α → StateT σ Option β) (s : σ) :
    (m >>= k) s = ((m s).bind fun (v, s') => k v s') := rfl
private theorem map_apply (m : StateT σ Option α) (k : α → β) (s : σ) :
    (k <$> m) s = ((m s).map fun (v, s') => (k v, s')) := by
  change ((m s).bind fun (v, s') => some (k v, s')) = _
  cases m s <;> rfl
private theorem lift_apply (m : Option α) (s : σ) :
    (liftM m : StateT σ Option α) s = (m.map fun v => (v, s)) := by cases m <;> rfl
private theorem get_apply (s : σ) : (get : StateT σ Option σ) s = some (s, s) := rfl
private theorem set_apply (s t : σ) : (set t : StateT σ Option PUnit) s = some (PUnit.unit, t) := rfl
private theorem pure_apply (v : α) (s : σ) : (pure v : StateT σ Option α) s = some (v, s) := rfl

/-- Reduce concrete Python control flow, retaining symbolic field values. -/
macro "simp_heap" : tactic => `(tactic|
  simp! +decide (maxSteps := 500000) [PlainClass.runFunction, PlainClass.invoke, PlainClass.construct, PlainClass.calls,
    PlainClass.register, PlainClass.loadClass, PlainClass.classIndex, Heap.classField, Heap.attributeAt,
    PlainClass.link, PlainClass.dispatchMethod, PlainClass.constructors, PlainClass.withClass,
    Flow.invokeMember, Flow.call, Flow.bindArgs, Flow.run, Flow.read, Flow.arguments, Flow.deliver, Flow.updatable,
    initial, eval, exec, addValues, storeAt, listIndex, Flow.finish, Flow.catches, Flow.exceptionParents, Frame.bind, RecordValue.set, Heap.allocate, Heap.putField,
    Heap.recordAt, Heap.listAt, Heap.editList, scalarInputs, Value.shareable,
    bind_apply, map_apply, lift_apply, get_apply, set_apply, pure_apply, guard, Option.bind,
    List.mapM, List.foldlM_cons, List.lookup, Array.getElem?_push, Array.getElem?_setIfInBounds])

end PythonFragment
