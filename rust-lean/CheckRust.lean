import RustFragment
import Init.Data.Rat.Lemmas

open RustFragment

private def fn := rustFromFile% "tests/fixture.rs" "Operation::apply"

example (x y : Float) :
    call binary64 fn [.variant "Operation::Multiply" [("factor", .num y)], .num x] =
      some (.num (y * x)) := by rfl

example (x y : Float) :
    call binary64 fn [.variant "Operation::Add" [("0", .num y)], .num x] =
      some (.num (x + y)) := by rfl

example : call binary64 fn [] = none := by rfl
example (x : Float) : call binary64 fn [.variant "Operation::Add" [], .num x] = none := by rfl

namespace Borrowed
inductive Operation where
  | add (increment : Nat)
  | multiply (factor : Nat)
abbrev deref := @id Operation
@[match_pattern] abbrev variant_Operation_Add := Operation.add
@[match_pattern] abbrev variant_Operation_Multiply_factor := Operation.multiply
end Borrowed

private def borrowed := (rustFoldFromFile% "tests/fixture.rs" "Operation::apply" using Borrowed :
  Borrowed.Operation → Nat → Nat)
example (a x : Nat) : borrowed (.add a) x = x + a := rfl

private def readFn := rustCheckedFromFile% "tests/fixture.rs" "Sensor::read"

private def sensor : Value Float := .variant "Sensor" []
private def offline : Value Float := .variant "Offline" []

private def api (ready : Bool) : Checked.Interface Float where
  fromError := some
  invoke
    | ".ready", [_] => some (.boolean ready)
    | ".accepts", [_, _] => if ready then some (.boolean true) else none
    | ".fallback", [_, _] => some (Checked.err offline)
    | "Ok", [x] => some (Checked.ok x)
    | _, _ => none

example (x : Float) : Checked.call (api true) readFn [sensor, .num x] =
    some (Checked.ok (.num x)) := by rfl

example (x : Float) : Checked.call (api false) readFn [sensor, .num x] =
    some (Checked.err offline) := by rfl

namespace WeightModel
abbrev Scalar := Rat
end WeightModel

private def weighted : Unit → List (Rat × Rat) → Rat :=
  rustFoldFromFile% "tests/fixture.rs" "Sensor::weighted" using WeightModel

example (a b c d : Rat) : weighted () [(a,b), (c,d)] = (0 + a*b) + c*d := by rfl

namespace StackModel
inductive Action where | store (x : Rat) | remove | ignore
@[match_pattern] abbrev variant_Action_Store := Action.store
@[match_pattern] abbrev variant_Action_Remove := Action.remove
@[match_pattern] abbrev variant_Action_Ignore := Action.ignore
end StackModel

private def updateStack : List Rat → StackModel.Action → List Rat :=
  rustFoldFromFile% "tests/fixture.rs" "update_stack" using StackModel

-- The representation preserves Rust iteration order, with the last element on top.
example (xs : List Rat) (x : Rat) : updateStack xs (.store x) = xs ++ [x] := by rfl
example (xs : List Rat) (x : Rat) : updateStack (xs ++ [x]) .remove = xs := by simp [updateStack]
example : updateStack [] .remove = [] := by rfl

namespace ReadingModel
abbrev Scalar := Rat
abbrev Store := Fold.Entries Rat
abbrev field_samples := @id Store
abbrev set_samples (_ : Store) (s : Store) := s
abbrev method_to_string := @id String

def method_record : Store → String → Rat → Except Unit Unit × Store :=
  rustStateFromFile% "tests/fixture.rs" "Readings::record" using ReadingModel

def accepted : Store → String → Rat → Except Unit Rat × Store :=
  rustStateFromFile% "tests/fixture.rs" "Readings::accepted" using ReadingModel

example (s : Store) (key : String) (value : Rat) (h : value < 0) :
    (accepted s key value).1 = .error () ∧ Fold.lookup (accepted s key value).2 key = some value := by
  simp [accepted, method_record, Fold.bindStateResult, h, field_samples, set_samples, method_to_string]

example (s : Store) (key : String) (value : Rat) (h : ¬value < 0) :
    (accepted s key value).1 = .ok value ∧ Fold.lookup (accepted s key value).2 key = some value := by
  simp [accepted, method_record, Fold.bindStateResult, h, field_samples, set_samples, method_to_string]

end ReadingModel

namespace SampleModel
abbrev Scalar := Rat
abbrev record_Sample_value := @id Rat
abbrev deref := @id Rat
abbrev field_value := @id Rat
def call_interpret : Rat → Rat :=
  rustFoldFromFile% "tests/fixture.rs" "interpret" using SampleModel
end SampleModel

private def firstComponents : List (Rat × Rat) → Rat :=
  rustFoldFromFile% "tests/fixture.rs" "first_components" using SampleModel

example (a b c d : Rat) : firstComponents [(a,b),(c,d)] = (0 + a) + c := by rfl

namespace TextModel
abbrev method_starts_with (s : String) (c : Char) := s.toList.head? = some c
end TextModel

private def startsWithDelta : String → Prop :=
  rustFoldFromFile% "tests/fixture.rs" "starts_with_delta" using TextModel
example : startsWithDelta "Δ°C" := rfl
example : ¬ startsWithDelta "K" := by intro h; cases h

private def genericScale := rustFromFile% "tests/fixture.rs" "generic_scale"
example (x f : Float) : call binary64 genericScale [.num x, .num f] = some (.num (x*f)) := rfl

namespace TripleModel
abbrev Scalar := Rat
inductive Reading where | present (first second last : Rat) | absent
@[match_pattern] abbrev variant_Triple_Reading_first_second_last := Reading.present
abbrev deref := @id Reading
abbrev call_Some {α : Type} := @some α
def method_fields : Reading → Option (Rat × Rat × Rat) :=
  rustFoldFromFile% "tests/fixture.rs" "Triple::fields" using TripleModel
def difference : Reading → Rat :=
  rustFoldFromFile% "tests/fixture.rs" "Triple::difference" using TripleModel
example (a b c : Rat) : difference (.present a b c) = (a-b)*c := rfl
example : difference .absent = 0 := rfl
end TripleModel

private def genericTypedScale : Rat → Rat → Rat :=
  rustFoldFromFile% "tests/fixture.rs" "generic_scale" using WeightModel
example (x f : Rat) : genericTypedScale x f = x*f := rfl

namespace StopModel
abbrev Scalar := Rat
abbrev deref {α : Type} := @id α
abbrev call_Some {α : Type} := @some α
def total : List Rat → Rat :=
  rustFoldFromFile% "tests/fixture.rs" "until_negative" using StopModel
def optional : List (Option Rat) → Option Rat :=
  rustFoldFromFile% "tests/fixture.rs" "until_zero" using StopModel
example (xs : List Rat) : total (3 :: (-1) :: xs) = 3 := by
  simp [total, Fold.foldUntil, deref, show ¬ (3 : Rat) < 0 by decide, show (-1 : Rat) < 0 by decide]
  exact Rat.zero_add _
example (xs : List (Option Rat)) : optional (some 3 :: some 0 :: xs) = some 3 := by
  simp [optional, Fold.foldUntilM, deref, show (3 : Rat) ≠ 0 by decide]
  exact Rat.zero_add _
example (xs : List (Option Rat)) : optional (some 3 :: none :: xs) = none := rfl
end StopModel

private def selectReading : Except Rat (Option Rat) → Rat :=
  rustFoldFromFile% "tests/fixture.rs" "select_reading" using StopModel
example (x : Rat) : selectReading (.ok (.some x)) = x := rfl
example : selectReading (.ok .none) = 0 := rfl
example (x : Rat) : selectReading (.error x) = -x := rfl

namespace QueueModel
abbrev method_len := @List.length Nat
end QueueModel

private def rotateApply : List Nat → (Nat → Nat) → Fold.SingletonTuple (List Nat) :=
  rustFoldFromFile% "tests/fixture.rs" "rotate_apply" using QueueModel

example (a b c : Nat) (f : Nat → Nat) : (rotateApply [a,b,c] f).value = [f a,f b,f c] := by rfl
example (f : Nat → Nat) : (rotateApply [] f).value = [] := by rfl

namespace ItemModel
abbrev method_into_iter := @id (List Nat)
abbrev method_map (xs : List Nat) (f : Nat → Nat) := xs.map f
abbrev method_collect := @id (List Nat)
def item_plus_one : Nat → Nat :=
  rustFoldFromFile% "tests/fixture.rs" "plus_one" using ItemModel
end ItemModel

private def successors : List Nat → List Nat :=
  rustFoldFromFile% "tests/fixture.rs" "map_successor" using ItemModel
example (xs : List Nat) : successors xs = xs.map (· + 1) := rfl

namespace JournalModel
abbrev deref := @id Nat
abbrev call_Some := @some Nat
abbrev method_clone := @id (List Nat)
abbrev set_items (_ : List Nat) (xs : List Nat) := xs
abbrev field_items := @id (List Nat)
def method_replacement : List Nat → Except Unit (List Nat) → Except Unit (List Nat) :=
  rustFoldFromFile% "tests/fixture.rs" "Journal::replacement" using JournalModel
abbrev method_append (items tail : List Nat) : Unit × List Nat := ((),items ++ tail)
def revise : List Nat → Except Unit (List Nat) → List Nat → Except Unit Unit × List Nat :=
  rustStateFromFile% "tests/fixture.rs" "Journal::revise" using JournalModel
example (xs tail : List Nat) : revise xs (.error ()) tail = (.error (), xs) := rfl
example (xs head tail : List Nat) : revise xs (.ok head) tail = (.ok (), head ++ tail) := rfl
end JournalModel


def sole : List Nat → Option Nat :=
  rustFoldFromFile% "tests/fixture.rs" "sole" using JournalModel
example (n : Nat) : sole [n] = some n := rfl
example (a b : Nat) (xs : List Nat) : sole (a :: b :: xs) = none := rfl

namespace SliceModel
abbrev slice_from {α : Type} (xs : List α) (n : Nat) := xs.drop n
abbrev slice_to {α : Type} (xs : List α) (n : Nat) := xs.take n
end SliceModel

def delimiter : Char → Prop :=
  rustFoldFromFile% "tests/fixture.rs" "delimit" using SliceModel
example : delimiter '×' := by trivial
example : ¬delimiter 'x' := by intro h; exact h
def suffixBytes : List Nat → List Nat :=
  rustFoldFromFile% "tests/fixture.rs" "bytes_after_dot" using SliceModel
example : suffixBytes [46] = [] := rfl
example : suffixBytes [46,46] = [] := rfl

namespace CharsModel
abbrev method_chars := String.toList
abbrev method_as_str := String.ofList
abbrev method_next_step (xs : List Char) := (xs.head?, xs.tail)
end CharsModel

def firstChar : String → Option Char × String :=
  rustFoldFromFile% "tests/fixture.rs" "first_char" using CharsModel
example (c : Char) (cs : List Char) :
    firstChar (String.ofList (c :: cs)) = (some c, String.ofList cs) := by
  simp [firstChar, CharsModel.method_chars, CharsModel.method_as_str]

namespace SortModel
abbrev deref := @id Nat
abbrev method_swap_remove (xs : List Nat) (i : Nat) :=
  (xs[i]!, (xs.set i (xs.getLastD 0)).dropLast)
abbrev method_sort_unstable_by_key (xs : List Nat) (k : Nat → Nat) :=
  xs.mergeSort fun x y => k x ≤ k y
end SortModel

def removeAndSort : List Nat → Nat → Nat × List Nat :=
  rustFoldFromFile% "tests/fixture.rs" "remove_and_sort" using SortModel
example : removeAndSort [4,1,7,3] 0 =
    (4, [3,1,7].mergeSort fun x y => x ≤ y) := rfl

namespace FoldArgs
abbrev method_iter := @id (List Nat)
abbrev method_fold (xs : List Nat) (init : Nat) (f : Nat → Nat → Nat) := xs.foldl f init
end FoldArgs
def foldWeighted : List Nat → Nat :=
  rustFoldFromFile% "tests/fixture.rs" "weighted" using FoldArgs
example (a b : Nat) : foldWeighted [a,b] = 2 * (2 * 0 + a) + b := rfl

namespace GenericPair
abbrev field_a := @Prod.fst Int Int
abbrev field_b := @Prod.snd Int Int
abbrev method_times := @HMul.hMul Int Int Int _
def product : Int × Int → Int := rustFoldFromFile% "tests/fixture.rs" "Pair::product" using GenericPair
example (a b : Int) : product (a,b) = a*b := rfl
end GenericPair

private def scaledShift := rustFromFile% "tests/fixture.rs" "scaled_shift"

private def multiplyAdd : Methods Float
  | "mul_add", .num x, .arguments (.num scale) (.num shift) => some (.num (x*scale+shift))
  | _,_,_ => none

example (x scale shift : Float) :
    call binary64 scaledShift [.num x,.num scale,.num shift] multiplyAdd =
      some (.num (x*scale+shift)) := rfl

namespace ShiftModel
abbrev Scalar := Rat
abbrev method_clamp (r a b : Rat) := max a (min b r)
abbrev cast_i32 (r : Rat) := r.floor
abbrev method_unsigned_abs := Int.natAbs
abbrev shift_left (x n : Nat) := x <<< n
end ShiftModel

private def shiftByReading : Nat → Rat → Nat :=
  rustFoldFromFile% "tests/fixture.rs" "shift_by_reading" using ShiftModel
example (x : Nat) (e : Rat) :
    shiftByReading x e = x <<< (max 0 (min 40 e)).floor.natAbs := rfl

private def resultBranches : Except Rat Rat → Rat :=
  rustFoldFromFile% "tests/fixture.rs" "result_branches" using StopModel
example (v : Rat) : resultBranches (.ok v) = v := rfl
example (e : Rat) : resultBranches (.error e) = -e := rfl

namespace IntegerCastModel
abbrev cast_f64 (z : Int) := (z : Rat)
end IntegerCastModel

private def widenInteger : Int → Rat :=
  rustFoldFromFile% "tests/fixture.rs" "widen_integer" using IntegerCastModel

example (z : Int) : widenInteger z = (z : Rat) := rfl

namespace FloatLiteralModel
abbrev remainder (x y : Rat) := x - ((x / y).num.tdiv ((x / y).den : Int) : Rat) * y
abbrev literal_f64_bits (n : Nat) := (RustFragment.Fold.finiteBinary64 (UInt64.ofNat n)).getD 0
end FloatLiteralModel

private def halfRem : Rat → Rat → Rat :=
  rustFoldFromFile% "tests/fixture.rs" "half_remainder" using FloatLiteralModel
example : halfRem (-5) 3 = -3/2 := by decide +kernel
example : RustFragment.Fold.finiteBinary64 0x7ff0000000000000 = none := by decide +kernel
example : RustFragment.Fold.finiteBinary64 0x8000000000000000 = some 0 := by decide +kernel

private def tupleArguments : Int × Int → Int × Int → Int :=
  rustFoldFromFile% "tests/fixture.rs" "tuple_arguments" using IntegerCastModel
example (a b c d : Int) : tupleArguments (a,b) (c,d) = a-b+c-d := rfl

private def nonnegativeSum : List Rat → Except Rat Rat :=
  rustFoldFromFile% "tests/fixture.rs" "nonnegative_sum" using ShiftModel
example : nonnegativeSum [5,-2,-3] = .error (-2) := rfl
example : nonnegativeSum [2,3] = .ok 5 := by
  simp [nonnegativeSum,show ¬ (2 : Rat) < 0 by decide,show ¬ (3 : Rat) < 0 by decide]
  apply congrArg (Except.ok (ε := Rat))
  decide +kernel

private def choosePair : Option (RustFragment.Fold.SingletonTuple Int × Int) → Int :=
  rustFoldFromFile% "tests/fixture.rs" "choose_pair" using IntegerCastModel
example (a b : Int) : choosePair (some (⟨a⟩,b)) = a-b := rfl
example : choosePair none = 0 := rfl

private def expSquare := rustFromFile% "tests/fixture.rs" "exp_square"
example (x : Float) :
    call binary64 expSquare [.num x] (fun _ _ _ => none)
      (fun name v => match name,v with
        | "arithmetic::square",.num y => some (.num (y*y))
        | _,_ => none) = some (.num ((x*x).exp)) := by rfl

example (x : Float) : call binary64 expSquare [.num x] = none := by rfl

private def requirePair : Option Int → Except Int Int → Int :=
  rustFoldFromFile% "tests/fixture.rs" "require_pair" using IntegerCastModel
example (b : Except Int Int) : requirePair none b = -1 := rfl
example (a e : Int) : requirePair (some a) (.error e) = a := rfl
example (a b : Int) : requirePair (some a) (.ok b) = a+b := rfl

namespace ChoiceModel
abbrev call_Self := @id Int
abbrev call_i32_from := @id Int
end ChoiceModel

private def smallChoice : Int → Int :=
  rustFoldFromFile% "tests/fixture.rs" "Choice::From<i16>::from" using ChoiceModel
private def largeChoice : Int → Int :=
  rustFoldFromFile% "tests/fixture.rs" "Choice::From<i32>::from" using ChoiceModel
example (v : Int) : smallChoice v = v+v := rfl
example (v : Int) : largeChoice v = v := rfl

namespace CombinedHashModel
abbrev call_std_hash_DefaultHasher_new := ([] : List Int)
abbrev method_hash (v : Int) (state : List Int) := state ++ [v]
abbrev method_finish := @id (List Int)
abbrev cast_isize := @id (List Int)
end CombinedHashModel

private def combinedHash : Int → Int → List Int :=
  rustFoldFromFile% "tests/fixture.rs" "combined_hash" using CombinedHashModel
example (a b : Int) : combinedHash a b = [a,b] := rfl

namespace Guard
abbrev Scalar := Int
end Guard
private def guarded : Option Int → Int → Int :=
  rustFoldFromFile% "tests/fixture.rs" "guarded_value" using Guard
example (n f : Int) : guarded (some n) f = if f < n then n else if 0 < n then 0 else f := rfl
example (f : Int) : guarded none f = f := rfl

namespace OrderedReadings
abbrev field_0 := @id (List Int)
abbrev method_clone := @id (List Int)
abbrev method_cmp (a b : Int) := decide (a ≤ b)
abbrev method_sort_by := @List.mergeSort Int
abbrev method_hash (a : Int) (s : List Int) := s ++ [a]

def hash : List Int → List Int → List Int :=
  rustFoldFromFile% "tests/fixture.rs" "OrderedReadings::Hash::hash" using OrderedReadings
example (s : List Int) : hash [7, -2] s = (s ++ [-2]) ++ [7] := by
  have sorted : method_sort_by [7, -2] method_cmp = [-2, 7] := by
    rw [method_sort_by, List.mergeSort]
    simp [method_cmp]
  simp [hash, field_0, method_clone, sorted, method_hash]
def transform : Except Int Int → Except Int Int → Except Int Int :=
  rustFoldFromFile% "tests/fixture.rs" "transform" using OrderedReadings
example (x : Int) (r : Except Int Int) : transform (.ok x) r = .ok x := rfl
example (x y : Int) : transform (.error x) (.error y) = .error y := rfl
example (x y : Int) : transform (.error x) (.ok y) = .ok (-y) := rfl
end OrderedReadings

namespace SelectedReading
abbrev call_Some := @some Int
def checked : Bool → Except Int Int → Int → Except Int Int :=
  rustFoldFromFile% "tests/fixture.rs" "select_reading_result" using SelectedReading
def optional : Bool → Option Int → Int → Option Int :=
  rustFoldFromFile% "tests/fixture.rs" "select_reading_option" using SelectedReading
example (e x : Int) : checked true (.error e) x = .error e := by simp [checked, Except.bind]
example (r : Except Int Int) (x : Int) : checked false r x = .ok (-x) := by simp [checked, Except.bind]
example (x y : Int) : checked true (.ok y) x = .ok (-y) := by simp [checked, Except.bind]
example (x : Int) : optional true none x = some x := by simp [optional, call_Some]
example (x : Int) : optional false none x = none := by simp [optional]
example (x y : Int) : optional false (some y) x = some (-y) := by simp [optional, call_Some]
end SelectedReading

namespace ReadingModel
def updated : Store → String → Rat → Store :=
  rustFoldFromFile% "tests/fixture.rs" "with_sample" using ReadingModel
example (s : Store) (k : String) (v : Rat) : Fold.lookup (updated s k v) k = some v := by
  simp [updated, set_samples, field_samples]
end ReadingModel

namespace SampleModel
abbrev set_value (_ : Rat) (v : Rat) := v
abbrev call_drop (_ : String) := ()
def replace : Rat → Rat → Unit × Rat :=
  rustStateFromFile% "tests/fixture.rs" "Sample::replace" using SampleModel
def read : String → Rat → Rat :=
  rustFoldFromFile% "tests/fixture.rs" "discard_then_read" using SampleModel
example (x y : Rat) (label : String) : read label (replace x y).2 = y := rfl
end SampleModel

namespace Chaining
def capped : Option (String × Nat) → Nat :=
  rustFoldFromFile% "tests/fixture.rs" "capped" using Chaining
abbrev method_read := @id (Except Nat Nat)
def chained : Except Nat (Except Nat Nat) → Except Nat Nat :=
  rustFoldFromFile% "tests/fixture.rs" "chained" using Chaining
example (s : String) (n : Nat) : capped (some (s,n)) = min n 6 := by
  simp [capped]
  split <;> omega
example (e : Nat) : chained (.error e) = .error e := rfl
example (r : Except Nat Nat) : chained (.ok r) = r := by cases r <;> rfl
end Chaining

namespace SharedPattern
abbrev method_clone := @id String
abbrev deref := @id (Option String)
def choose : Option String → String → String :=
  rustFoldFromFile% "tests/fixture.rs" "name_or_default" using SharedPattern
example (x : Option String) (s : String) : choose x s = x.getD s := by cases x <;> rfl
end SharedPattern

namespace Borrowed
abbrev Scalar := Nat
def offset : Operation → Nat :=
  rustFoldFromFile% "tests/fixture.rs" "additive_offset" using Borrowed
example (n : Nat) : offset (.add n) = n ∧ offset (.multiply n) = 0 := ⟨rfl,rfl⟩
end Borrowed

namespace Counter
abbrev field_total := @id Nat
abbrev set_total (_ : Nat) := @id Nat
def method_add : Nat → Nat → Unit × Nat :=
  rustStateFromFile% "tests/fixture.rs" "Counter::add" using Counter
def sum : Nat → List Nat → Unit × Nat :=
  rustStateFromFile% "tests/fixture.rs" "Counter::sum" using Counter

example (s : Nat) (xs : List Nat) : sum s xs = ((),s + xs.sum) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.sum_cons, ← Nat.add_assoc]
    exact ih (s+x)
end Counter

namespace ReadingModel
def first : Store → String → Rat → Unit × Store :=
  rustStateFromFile% "tests/fixture.rs" "Readings::first" using ReadingModel

example (s : Store) (key : String) (value : Rat) :
    Fold.lookup (first s key value).2 key = some ((Fold.lookup s key).getD value) := by
  cases h : Fold.lookup s key <;>
    simp [first, field_samples, set_samples, method_to_string, Fold.ensure, h]
end ReadingModel

namespace Advance
abbrev call_Some := @some Nat

def advance : Nat → Nat → Option Nat :=
  rustFoldFromFile% "tests/fixture.rs" "advance" using Advance

example (start bound : Nat) : advance start bound = some (max start bound) := by
  let step := fun i : Nat =>
    if i < bound then some (ForInStep.yield (i+1)) else some (.done i)
  have run (n i : Nat) (h : bound ≤ i+n) : Fold.Run step i (some (max i bound)) := by
    induction n generalizing i with
    | zero =>
      rw [Nat.max_eq_left (by omega)]
      exact .stop (by simp [step, show ¬i < bound by omega])
    | succ n ih =>
      by_cases lt : i < bound
      · have next := ih (i+1) (by omega)
        rw [Nat.max_eq_right lt] at next
        rw [Nat.max_eq_right (Nat.le_of_lt lt)]
        exact .next (by simp [step,lt]) next
      · rw [Nat.max_eq_left (by omega)]
        exact .stop (by simp [step,lt])
  change (Fold.whileOption step start).bind some = _
  rw [(run bound start (by omega)).value]
  rfl
end Advance

namespace Slots
abbrev field_available := @id Nat
abbrev set_available (_ : Nat) := @id Nat
abbrev record_Slots_available := @id Nat
def transition_take : Nat → Nat → Except Unit Unit × Nat :=
  rustStateFromFile% "tests/fixture.rs" "Slots::take" using Slots
def reserve : Nat → Nat → Nat → Except Unit Nat :=
  rustFoldFromFile% "tests/fixture.rs" "reserve" using Slots
example (n a b : Nat) : reserve n a b =
    let k := if n < a then n else n-a
    if k < b then .error () else .ok (k-b) := by
  simp only [reserve, transition_take, field_available, set_available,
    record_Slots_available, id_eq]
  split <;> split <;> rfl
end Slots

namespace SyntaxExamples
open scoped Classical
noncomputable def separators : Char → List Char :=
  rustFoldFromFile% "tests/fixture.rs" "separators" using SyntaxExamples

example (c : Char) : separators c = if c = ',' ∨ c = ';' then [c,c] else [] := by
  unfold separators
  by_cases a : c = ','
  · subst c; simp
  by_cases b : c = ';'
  · subst c; simp
  simp only [a,b,or_self,ite_false]
end SyntaxExamples

namespace Guarded
abbrev diverged : Option Unit := none
def checked : Nat → Nat → Except (Option Unit) Unit → Except (Option Unit) Nat :=
  rustFoldFromFile% "tests/fixture.rs" "checked_advance" using Guarded
example (n limit : Nat) (lt : n < limit) :
    checked n limit (.error (some ())) = .error (some ()) := by
  unfold checked
  dsimp only
  have fail (step : Nat → Except (Option Unit) (ForInStep Nat))
      (h : step n = .error (some ())) :
      Fold.whileResult diverged step n = .error (some ()) :=
    (Fold.ResultRun.fail h).value _
  rw [fail]
  · rfl
  · simp [lt,Except.bind]
end Guarded

namespace Batch
open RustFragment.Fold
abbrev field_values := @id (Entries Nat)
abbrev set_values (_ : Entries Nat) := field_values
abbrev update_take (s x : Nat) := (Slots.transition_take s x).2
def reduce : Entries Nat → Nat → Unit × Entries Nat :=
  rustStateFromFile% "tests/fixture.rs" "Batch::reduce" using Batch
example (xs : Entries Nat) : reduce xs 0 = ((),xs) := by simp [reduce,equal_structural]
example (xs : Entries Nat) (k : Nat) (nz : k ≠ 0) :
    (reduce xs k).2 = xs.map (fun p => (p.1, update_take p.2 k)) := by
  simp [reduce,equal_structural,nz,set_values,field_values,mapValues]
abbrev method_take := Slots.transition_take
abbrev method_is_ok (r : Except Unit Unit) := r.isOk = true
def consume : Nat → Nat → Prop × Nat :=
  rustStateFromFile% "tests/fixture.rs" "Slots::consume" using Batch
example (n k : Nat) (le : k ≤ n) : consume n k = (True,n-k) := by
  simp [consume,method_take,Slots.transition_take,Slots.field_available,Slots.set_available,
    Nat.not_lt.mpr le,method_is_ok,Except.isOk]
  rfl
abbrev Scalar := Nat
abbrev method_contains (p : Nat × Nat) (v : Nat) := p.1 ≤ v ∧ v < p.2
def within : Nat → Prop := rustFoldFromFile% "tests/fixture.rs" "within" using Batch
example (v : Nat) : within v ↔ 1 ≤ v ∧ v < 1000 := Iff.rfl
abbrev macro_include_str := @id String
def source : String := rustFoldFromFile% "tests/fixture.rs" "included" using Batch
example : source = "fixture.rs" := rfl
abbrev method_add_class_api_Counter := @id (Except Unit Unit)
def load : Except Unit Unit → Except Unit Unit :=
  rustPyO3FromFile% "tests/fixture.rs" "module" using Batch
example (r : Except Unit Unit) : load r = r := by cases r <;> rfl
end Batch
