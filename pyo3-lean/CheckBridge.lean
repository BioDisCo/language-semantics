import PyO3

namespace Fixture
inductive Error where
  | lookup | invalid
  deriving DecidableEq

abbrev method := Unit → Int → Except Error Int
abbrev handle := @PyO3.handle Error Int _
abbrev exception_LookupError := Error.lookup

def extracted : method → method → method :=
  pythonTypedFromFile% "tests/fixture.py" "checked@native,fallback" using Fixture

theorem dispatch (f g : method) (x : Int) :
    extracted f g () x = match f () x with
    | .error .lookup => g () x
    | other => other := by
  unfold extracted
  cases f () x with
  | error e => cases e <;> rfl
  | ok => rfl

theorem invocation (f : method) (x : Int) :
    PyO3.invoke (pythonGuardedCall% "tests/fixture.py" "checked")
      "native" "receiver" "arg" f () x = .ok (.result (f () x)) := by rfl
end Fixture

namespace Counter
abbrev call_native (_ : Int) (n : Int) : Except Unit Int :=
  if n < 0 then .error () else .ok n
abbrev set_value (_ n : Int) := n

def replace : Int → Int → Except Unit Unit × Int :=
  pythonStateFromFile% "tests/fixture.py" "Counter.replace" using Counter
def publish : Int → Int → Except Unit Unit × Int :=
  pythonStateFromFile% "tests/fixture.py" "Counter.publish_first" using Counter

example (old n : Int) (hn : n < 0) :
    replace old n = (.error (),old) ∧ publish old n = (.error (),n) := by
  simp [replace, publish, call_native, hn, RustFragment.Fold.bindStateResult, set_value]

example (old n : Int) (hn : 0 ≤ n) : replace old n = (.ok (),n) := by
  simp [replace, call_native, show ¬ n < 0 by omega, RustFragment.Fold.bindStateResult, set_value]

example : ((effectsFromFile% "tests/fixture.py").filter
    (fun b => b.writes.contains "value")).map PyO3.Effects.Body.name =
      ["Counter.replace","Counter.publish_first"] := by decide
end Counter

namespace Choice
abbrev orElse (x : Int) (y : Unit → Int) := if x = 0 then y () else x
def choose : Int → Int → Int → Int :=
  pythonTypedFromFile% "tests/fixture.py" "choose" using Choice
example (x y z : Int) :
    choose x y z = if x = 0 then (if y = 0 then z else y) else x := rfl
end Choice

namespace Store
abbrev setItem (v : Int) (xs : List Int) (i : Nat) := xs.set i v
def store : List Int → Nat → Int → List Int :=
  pythonTypedFromFile% "tests/fixture.py" "store" using Store
example (xs : List Int) (i : Nat) (v : Int) : store xs i v = xs.set i v := rfl
end Store

namespace Accumulation
def accumulate : Int → List Int → Int :=
  pythonTypedFromFile% "tests/fixture.py" "accumulate" using Accumulation
example (x : Int) (xs : List Int) :
    accumulate x xs = xs.foldl (fun s i => s + s + i) x := rfl
end Accumulation

namespace Forward
abbrev Options := String → Option Int
abbrev call_target (x : Int) (s : String) (kw : Options) := (kw s).getD x
abbrev unpackKeywords := @id (Int → String → Options → Int)
def forward : Int → String → Options → Int :=
  pythonTypedFromFile% "tests/fixture.py" "forward" using Forward
example (x : Int) (s : String) (kw : Options) : forward x s kw = (kw s).getD x := rfl
end Forward

namespace Notify
abbrev reprText := @id String
abbrev appendText := String.append
abbrev call_sink (msg : String) : Except String Unit := .error msg
def notify : String × String × String → Bool → Except String Unit :=
  pythonTypedFromFile% "tests/fixture.py" "notify" using Notify

example (a b c : String) : notify (a,b,c) false = .error ("value=" ++ b) := rfl
example (xs : String × String × String) : notify xs true = .ok () := rfl
end Notify

namespace ControlTests
open PyO3.Control
def code : Code := pythonControlFromFile% "tests/fixture.py" "scoped"

example : (pythonControlFile% "tests/fixture.py").all (fun b => b.code.scoped false) := by
  decide

example {S V : Type} {m : Machine S V} {s t : S} {out : Exit V} {xs : List Action}
    (h : Run m none code s out t xs) :
    Completes out ∧ xs.all (fun a => a.targets.isEmpty) :=
  ⟨h.completes (by decide),h.checked _ (by decide)⟩

example {S V : Type} {m : Machine S V} {s t : S} {out : Exit V} {xs : List Action}
    (h : Run m none code s out t xs) :
    ∃ a ∈ xs, a.calls = ["native"] := by
  unfold code at h
  obtain ⟨_,_,_,_,_,_,final,rfl,_⟩ := h.finalized
  obtain ⟨_,_,_,rfl⟩ := final.primitive
  exact ⟨_,List.mem_append_right _ (List.mem_singleton_self _),rfl⟩
end ControlTests

namespace Batch
abbrev field_values := @id (List Int)
abbrev set_values (_ : List Int) := @id (List Int)
abbrev call_list (l : List Int) : Except String (List Int) := .ok l
abbrev contains (n : Int) (xs : List Int) := n ∈ xs
abbrev call_ValueError := @id String
abbrev formatText := @toString Int _
abbrev appendText := String.append
abbrev Scalar := Int
def extend : List Int → List Int → Except String Unit × List Int :=
  pythonStateFromFile% "tests/fixture.py" "Batch.extend" using Batch
example (xs : List Int) : extend xs [] = (.ok (), xs) := rfl
example : extend [1] [1,2,2] = (.ok (), [1,2]) := rfl
example : extend [1] [2,-3] = (.error "negative: -3", [1]) := rfl
end Batch

namespace Options
abbrev Map := String → Option Int
abbrev bitOr (a b : Map) : Map := fun k => (b k).or (a k)
def merge : Map → Map → Map :=
  pythonTypedFromFile% "tests/fixture.py" "merge_options" using Options
example (a b : Map) (k : String) (v : Int) (h : b k = some v) : merge a b k = some v := by
  simp [merge, bitOr, h]
end Options

namespace Arguments
open PyO3.Control PyO3.Expression
def fixed (site : Site) := site.name != "append" || (site.plain && site.positional == 1)
def source : Code := pythonControlFromFile% "tests/fixture.py" "Batch.extend"

example {S V : Type} {rt : Runtime S V} {s t : S} {out : Exit V} {xs : List Action}
    (h : Run rt.machine none source s out t xs) {a : Action} (mem : a ∈ xs)
    {e i r j sites} (invoked : Execution rt a e i r j sites) :
    sites.all fixed = true :=
  invoked.checked _ (List.all_eq_true.mp
    (h.checked (fun a => a.inputs.all fixed) (by decide)) _ mem)
end Arguments

namespace Agreement
open PyO3 Control
example {S T V : Type} {m : Runtime S V} {n : Runtime T V} {R : S → T → Prop}
    (law : Compatible R m n) {s t r q u w xs ys}
    (left : Run m.machine none ControlTests.code s r u xs)
    (right : Run n.machine none ControlTests.code t q w ys)
    (initial : R s t) : r = q ∧ R u w ∧ xs = ys :=
  Run.compare law.actions left right initial
end Agreement

namespace Outcomes
open PyO3.Control PyO3.Post
def file : List Body := pythonControlFile% "tests/fixture.py"
def read (name : String) := operator ("read " ++ name)
def assigned (dst : String) (p : Test) : Clause :=
  ⟨fun a => a.dest == dst,component 0 p,true⟩
def claims : List Contract := [
  ⟨"choose",.value (either (read "x") (either (read "y") (read "z"))),[]⟩,
  ⟨"Counter.replace",.unit,[assigned "self.value" (read "x")]⟩,
  ⟨"native",.value (read "arg"),[]⟩]

example : Verified claims file := verify_sound (by decide)
example : verify [⟨"choose",.value (read "y"),[]⟩] file = false := by decide
example : verify [⟨"Counter.replace",.unit,[assigned "self.value" (read "n")]⟩] file =
    false := by decide

def replaceCode : Code := pythonControlFromFile% "tests/fixture.py" "Counter.replace"
def repeated : Code := pythonControlFromFile% "tests/fixture.py" "Counter.publish_first"
def publishes (a : Action) := a.dest == "self.value"
def validated (a : Action) := a.dest == "x"
example : guarded validated publishes replaceCode := by decide
example : guarded validated publishes repeated = false := by decide
def writeOrigin := (collect publishes replaceCode).headD .empty
example : unique publishes replaceCode writeOrigin := by decide
example : unique publishes repeated writeOrigin = false := by decide
example : unique (fun a => a.dest == "absent") replaceCode writeOrigin = false := by decide

example {S V : Type} {rt : Runtime S V} {s t : S} {out : Exit V} {xs : List Action}
    (h : Run rt.machine none replaceCode s out t xs) {a : Action} (mem : a ∈ xs)
    (sel : publishes a) {e i vs j sites}
    (ev : PyO3.Expression.Eval (rt.model a e) a.inputs i (.ok vs) j sites)
    (d : Algebra V) (laws : Agrees d (rt.model a e)) (null : V) :
    vs = [d.op "read x" [],d.op "read self" []] :=
  inputs_eq (x := writeOrigin) (select := publishes) (by decide) h mem sel ev d laws null
end Outcomes
