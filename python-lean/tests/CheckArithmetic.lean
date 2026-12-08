import PythonFragment

open Lean PythonFragment

private def magnitude := pythonFromFile% "fixtures/arithmetic.py" "magnitude"
private def identityFn := pythonFromFile% "fixtures/arithmetic.py" "identity"
private def scalarIdentity := pythonProtectedFromFile% "fixtures/arithmetic.py" "identity"
private def plus := pythonFromFile% "fixtures/arithmetic.py" "add"
private def minus := pythonFromFile% "fixtures/arithmetic.py" "subtract"
private def times := pythonFromFile% "fixtures/arithmetic.py" "multiply"
private def over := pythonFromFile% "fixtures/arithmetic.py" "divide"
private def cancel := pythonFromFile% "fixtures/arithmetic.py" "cancel"
private def scalarAdd := pythonProtectedFromFile% "fixtures/arithmetic.py" "add"
private def scalarCancel := pythonProtectedFromFile% "fixtures/arithmetic.py" "cancel"

example (α : Type) [Add α] [Sub α] [Mul α] [Div α] [Zero α] [DecidableEq α]
    (embed : Rat → α) (x : α) :
    Protected.call (.exactField embed) scalarCancel [x] = .ok ((x + embed 1) - x) := by rfl

example (w : Nat) [NeZero w] (a b : BitVec w) :
    Protected.call (.unsignedWord w) scalarAdd [a, b] = .ok (a + b) := by rfl

#guard (Protected.call (.unsignedWord 8) scalarAdd [255, 1]).toOption == some 0
#guard (Protected.call (.unsignedWord 16) scalarAdd [255, 1]).toOption == some 256
#guard (Protected.call (.finite .binary32) scalarCancel [2^24]).toOption == some 0
#guard (Protected.call (.finite .binary64) scalarCancel [2^24]).toOption == some 1
#guard ((call (K := String) cancel [.finiteFloat (2^53)] {arithmetic := .exact}).bind
    (fun p => scalar p.1)) == some 1

#guard (Protected.call (.finite .binary32) scalarIdentity [2^24 + 1]).toOption == some ((2 : Rat)^24)
#guard ((call (K := String) identityFn [.finiteFloat (2^24 + 1)] {arithmetic := .binary32}).bind
    (fun p => scalar p.1)) == some ((2 : Rat)^24)

example (n : Int) :
    runValue (K := String) magnitude [.integer n] = some (.integer n.natAbs) := by rfl

example (b : Bool) :
    runValue (K := String) magnitude [.boolean b] = some (.integer (if b then 1 else 0)) := by rfl

example (x : Rat) :
    runValue (K := String) magnitude [.finiteFloat x] = some (.finiteFloat x.abs) := by rfl

/-- A bound for the extracted Python division for every integer input pair
whose exact quotient has normal magnitude and rounds to a finite result. -/
example (fmt : BinaryFormat) (a b : Int) (nonzero : b ≠ 0) (result : Rat)
    (precision : 0 < fmt.precision)
    (normal : (2 : Rat) ^ fmt.minExponent ≤ ((a : Rat) / b).abs)
    (success : (call (K := String) over [.integer a, .integer b]
      {arithmetic := .binary fmt}).bind (fun p => scalar p.1) = some result) :
    (a : Rat) / b - ((a : Rat) / b).abs * fmt.unitRoundoff ≤ result ∧
    result ≤ (a : Rat) / b + ((a : Rat) / b).abs * fmt.unitRoundoff := by
  apply BinaryFormat.round_relative precision normal
  rw [← Arithmetic.int_div_eq_round fmt a b nonzero]
  let f := initial (K := String) over [.integer a, .integer b] {arithmetic := .binary fmt}
  have body : eval f over.result =
      ((Arithmetic.binary fmt).calculate .div a b true).bind (fun x => some (.finiteFloat x)) := by rfl
  change ((eval f over.result).bind (fun v => some (v, f))).bind _ = _ at success
  rw [body] at success
  cases h : (Arithmetic.binary fmt).calculate .div a b true <;> simp_all [scalar]

structure Number where
  integer : Bool
  num : Int
  den : Nat
  deriving FromJson

structure Trial where
  width : Nat
  operation : String
  args : List Number
  deriving FromJson

private def runTrial (t : Trial) : Json := Id.run do
  let format := match t.width with
    | 16 => BinaryFormat.binary16 | 32 => .binary32 | 64 => .binary64
    | _ => {precision := 3, minExponent := -2, maxExponent := 3}
  let model := Arithmetic.binary format
  let fn := match t.operation with
    | "add" => plus | "sub" => minus | "mul" => times | "div" => over
    | "abs" => magnitude | _ => cancel
  let result : Option Rat := do
    let args : List (Value String) ← t.args.mapM fun v => do
      if v.integer then return Value.integer v.num
      return Value.finiteFloat (← model.cast (mkRat v.num v.den))
    let (value, _) ← call (K := String) fn args {arithmetic := model}
    scalar value
  match result with
  | none => return .null
  | some x => return toJson [x.num, (x.den : Int)]

def main : IO Unit := do
  let input ← (← IO.getStdin).getLine
  let trials ← IO.ofExcept (Json.parse input >>= fromJson? (α := List Trial))
  IO.println (toJson (trials.map runTrial)).compress
