import PythonFragment.Numeric

namespace PythonFragment

/-- Finite binary floating point. The precision includes the leading bit.
The exponent bounds are for normal values. -/
structure BinaryFormat where
  precision : Nat
  minExponent : Int
  maxExponent : Int
  deriving Repr

namespace BinaryFormat

def binary16 : BinaryFormat := ⟨11, -14, 15⟩
def binary32 : BinaryFormat := ⟨24, -126, 127⟩
def binary64 : BinaryFormat := ⟨53, -1022, 1023⟩

/-- Unbiased binary exponent of a positive rational. -/
def exponentOf (magnitude : Rat) : Int :=
  let estimate : Int := (magnitude.num.natAbs.log2 : Int) - magnitude.den.log2
  if magnitude < (2 : Rat) ^ estimate then estimate - 1 else estimate

/-- Distance between adjacent values in a binade, clamped to the subnormal spacing. -/
def spacingAt (fmt : BinaryFormat) (exponent : Int) : Rat :=
  (2 : Rat) ^ (max exponent fmt.minExponent - (fmt.precision - 1 : Nat))

/-- Round the exact value once to the nearest representable finite number;
ties select the even significand. Subnormals use the minimum normal spacing.
Return none on overflow. Zero denotes either sign of zero. -/
def round (fmt : BinaryFormat) (x : Rat) : Option Rat := do
  guard (0 < fmt.precision ∧ fmt.minExponent ≤ fmt.maxExponent)
  if x = 0 then return 0
  let magnitude := if x < 0 then -x else x
  let exponent := exponentOf magnitude
  guard (exponent ≤ fmt.maxExponent)
  let spacing := fmt.spacingAt exponent
  let rounded := (roundEven (magnitude / spacing) : Rat) * spacing
  guard (rounded < (2 : Rat) ^ (fmt.maxExponent + 1))
  return if x < 0 then -rounded else rounded

end BinaryFormat

inductive FloatOp where
  | add | sub | mul | div
  deriving DecidableEq

/-- Exact field operations. The carrier and its arithmetic are supplied by the
proof project, so an exact-real interpretation can use Mathlib's Real. -/
def FloatOp.exact [Add α] [Sub α] [Mul α] [Div α] [Zero α] [DecidableEq α]
    (op : FloatOp) (x y : α) : Option α := do
  match op with
  | .add => return x + y
  | .sub => return x - y
  | .mul => return x * y
  | .div => do guard (y ≠ 0); return x / y

/-- Pluggable finite scalar arithmetic. Values use their exact rational encoding.
A rounding function can reject unrepresentable values. -/
inductive Arithmetic where
  | disabled
  | exact
  | rounded (round : Rat → Option Rat)

namespace Arithmetic

def binary (format : BinaryFormat) : Arithmetic := .rounded format.round
def binary16 := binary BinaryFormat.binary16
def binary32 := binary BinaryFormat.binary32
def binary64 := binary BinaryFormat.binary64

/-- Encode a finite input or a parsed Python float literal in this model. -/
@[simp] def cast : Arithmetic → Rat → Option Rat
  | .rounded round, x => round x
  | _, x => some x

/-- Integer true division rounds the exact quotient once. In mixed arithmetic,
convert the integer to the selected floating format before the operation. -/
def calculate (model : Arithmetic) (op : FloatOp) (a b : Rat) (bothInts := false) : Option Rat := do
  if let .disabled := model then none else
    let x ← if bothInts then some a else model.cast a
    let y ← if bothInts then some b else model.cast b
    model.cast (← op.exact x y)

/-- Python's libm power is platform-dependent. A rounded model leaves it open. -/
def power : Arithmetic → Rat → Int → Option Rat
  | .exact, x, i => do guard (0 < x); return x ^ i
  | _, _, _ => none

end Arithmetic
end PythonFragment
