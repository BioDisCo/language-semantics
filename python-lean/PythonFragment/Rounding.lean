import Std
import PythonFragment.Arithmetic

namespace PythonFragment

/-- Nearest-even integer rounding moves any rational by at most one half. -/
theorem roundEven_error (x : Rat) :
    x - 1 / 2 ≤ (roundEven x : Rat) ∧ (roundEven x : Rat) ≤ x + 1 / 2 := by
  have lower := Rat.floor_le (x + 1 / 2)
  have upper := Rat.lt_floor_add_one (x + 1 / 2)
  simp only [roundEven]
  split <;> grind

namespace BinaryFormat

private theorem grid_error (x step : Rat) (positive : 0 < step) :
    x - step / 2 ≤ (roundEven (x / step) : Rat) * step ∧
    (roundEven (x / step) : Rat) * step ≤ x + step / 2 := by
  obtain ⟨lo, hi⟩ := roundEven_error (x / step)
  have hlo := Rat.mul_le_mul_of_nonneg_right lo (Rat.le_of_lt positive)
  have hhi := Rat.mul_le_mul_of_nonneg_right hi (Rat.le_of_lt positive)
  have cancel : x / step * step = x := Rat.div_mul_cancel (by grind)
  grind

private theorem pow_shift (i : Int) (j k : Nat) (h : i + j = k) :
    (2 : Rat) ^ i * 2 ^ j = 2 ^ k := by
  rw [← Rat.zpow_natCast _ j, ← Rat.zpow_add (by decide : (2 : Rat) ≠ 0), h, Rat.zpow_natCast]

/-- The rounder selects precisely the binade containing each positive rational. -/
theorem exponentOf_bounds (x : Rat) (positive : 0 < x) :
    (2 : Rat) ^ exponentOf x ≤ x ∧ x < (2 : Rat) ^ (exponentOf x + 1) := by
  let n := x.num.natAbs
  let d := x.den
  let estimate : Int := (n.log2 : Int) - d.log2
  have hn : n ≠ 0 := by
    have h : x.num ≠ 0 := by simpa using (show x ≠ 0 by grind)
    exact Int.natAbs_ne_zero.mpr h
  have hd : (0 : Rat) < d := by exact_mod_cast x.den_pos
  have frac : (n : Rat) = x * d := by
    have num_eq : (n : Rat) = (x.num : Rat) := by
      exact_mod_cast Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (Rat.le_of_lt positive))
    rw [num_eq]
    have h := Rat.mkRat_self x
    rw [Rat.mkRat_eq_div] at h
    change (x.num : Rat) / d = x at h
    have cancel := Rat.div_mul_cancel (a := (x.num : Rat)) (Rat.ne_of_gt hd)
    rwa [h, eq_comm] at cancel
  change (2 : Rat) ^ (if x < 2 ^ estimate then estimate - 1 else estimate) ≤ x ∧
    x < (2 : Rat) ^ ((if x < 2 ^ estimate then estimate - 1 else estimate) + 1)
  split
  · constructor
    · have numLo : (2 : Rat) ^ n.log2 ≤ (n : Rat) := by
        simpa using Rat.natCast_le_natCast.mpr (Nat.log2_self_le hn)
      have denHi : (d : Rat) ≤ (2 : Rat) ^ (d.log2 + 1) := by
        simpa using Rat.natCast_le_natCast.mpr (Nat.le_of_lt (Nat.lt_log2_self (n := d)))
      have shift := pow_shift (estimate - 1) (d.log2 + 1) n.log2 (by dsimp [estimate]; omega)
      have bound := Rat.mul_le_mul_of_nonneg_left denHi
        (Rat.zpow_nonneg (n := estimate - 1) (by decide : (0 : Rat) ≤ 2))
      apply Rat.le_of_mul_le_mul_right (c := (d : Rat)) _ hd
      grind
    · simpa only [Int.sub_add_cancel] using ‹x < 2 ^ estimate›
  · constructor
    · grind
    · have numHi : (n : Rat) < (2 : Rat) ^ (n.log2 + 1) := by
        simpa using Rat.natCast_lt_natCast.mpr (Nat.lt_log2_self (n := n))
      have denLo : (2 : Rat) ^ d.log2 ≤ (d : Rat) := by
        simpa using Rat.natCast_le_natCast.mpr (Nat.log2_self_le x.den_nz)
      have shift := pow_shift (estimate + 1) d.log2 (n.log2 + 1) (by dsimp [estimate]; omega)
      have bound := Rat.mul_le_mul_of_nonneg_left denLo
        (Rat.zpow_nonneg (n := estimate + 1) (by decide : (0 : Rat) ≤ 2))
      apply (Rat.mul_lt_mul_right hd).mp
      grind

/-- Spacing in the binade containing the exact input. Zero and subnormal
inputs use the distance from zero to the smallest positive representable value. -/
def ulp (fmt : BinaryFormat) (x : Rat) : Rat :=
  fmt.spacingAt (if x = 0 then fmt.minExponent else exponentOf x.abs)

/-- Unit roundoff for rounding to nearest with the given significand precision. -/
def unitRoundoff (fmt : BinaryFormat) : Rat := (2 : Rat) ^ (-(fmt.precision : Int))

private theorem guard_bind_some {p : Prop} [Decidable p] {v : α}
    {k : Unit → Option α} : (Option.bind (guard p) k) = some v ↔ p ∧ k () = some v := by
  by_cases h : p <;> simp [guard, h, failure, Alternative.failure, Option.bind]

/-- Every successful rounding is within half a unit in the last place,
including at zero, at a midpoint and in the subnormal range. -/
theorem round_half_ulp {fmt : BinaryFormat} {x y : Rat} (h : fmt.round x = some y) :
    x - fmt.ulp x / 2 ≤ y ∧ y ≤ x + fmt.ulp x / 2 := by
  by_cases zero : x = 0
  · subst x
    simp [round, guard_bind_some] at h
    have pos : 0 < fmt.ulp 0 := Rat.zpow_pos (by decide : (0 : Rat) < 2)
    grind
  have mag : (if x < 0 then -x else x) = x.abs := by
    split
    · exact (Rat.abs_of_nonpos (by grind)).symm
    · exact (Rat.abs_of_nonneg (by grind)).symm
  let step := fmt.spacingAt (exponentOf x.abs)
  have positive : 0 < step := Rat.zpow_pos (by decide : (0 : Rat) < 2)
  have grid := grid_error x.abs step positive
  simp only [ulp, ite_eq_right zero]
  change x - step / 2 ≤ y ∧ y ≤ x + step / 2
  simp only [round, ite_eq_right zero, mag] at h
  by_cases neg : x < 0
  · have sign := Rat.abs_of_nonpos (Rat.le_of_lt neg)
    simp [neg, guard_bind_some] at h
    dsimp [step] at grid ⊢
    grind
  · have sign := Rat.abs_of_nonneg (show 0 ≤ x by grind)
    simp [neg, guard_bind_some] at h
    dsimp [step] at grid ⊢
    grind

/-- At or above the minimum normal magnitude, the half-ulp bound implies
the relative error bound with factor two to the negative precision. -/
theorem round_relative {fmt : BinaryFormat} {x y : Rat}
    (precision : 0 < fmt.precision) (normal : (2 : Rat) ^ fmt.minExponent ≤ x.abs)
    (h : fmt.round x = some y) :
    x - x.abs * fmt.unitRoundoff ≤ y ∧ y ≤ x + x.abs * fmt.unitRoundoff := by
  have minPos := Rat.zpow_pos (n := fmt.minExponent) (by decide : (0 : Rat) < 2)
  have pos : 0 < x.abs := by grind
  have nonzero := Rat.abs_pos_iff.mp pos
  let e := max (exponentOf x.abs) fmt.minExponent
  have scale : (2 : Rat) ^ e ≤ x.abs := by
    have lower := (exponentOf_bounds x.abs pos).1
    simp only [e, Int.max_def]
    split <;> assumption
  have factor : fmt.ulp x / 2 = 2 ^ e * fmt.unitRoundoff := by
    simp only [ulp, ite_eq_right nonzero, spacingAt, unitRoundoff]
    change (2 : Rat) ^ (e - ↑(fmt.precision - 1)) / 2 = 2 ^ e * 2 ^ (-(fmt.precision : Int))
    have index : e - ↑(fmt.precision - 1) = (e + -(fmt.precision : Int)) + 1 := by omega
    rw [index, Rat.zpow_add_one (by decide : (2 : Rat) ≠ 0),
      Rat.mul_div_cancel (by decide), Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]
  have bound := Rat.mul_le_mul_of_nonneg_right scale
    (show 0 ≤ fmt.unitRoundoff from Rat.zpow_nonneg (by decide : (0 : Rat) ≤ 2))
  obtain ⟨lo, hi⟩ := round_half_ulp h
  rw [factor] at lo hi
  grind

end BinaryFormat

/-- For floating operands, compare the computed result with the exact operation
on the values obtained after conversion to the chosen format. -/
theorem Arithmetic.calculate_eq_round {fmt : BinaryFormat} {op : FloatOp} {a b x y exact : Rat}
    (left : fmt.round a = some x) (right : fmt.round b = some y)
    (operation : op.exact x y = some exact) :
    (Arithmetic.binary fmt).calculate op a b = fmt.round exact := by
  simp [Arithmetic.binary, Arithmetic.calculate, left, right, operation]

/-- Python true division on two integers rounds their exact quotient once. -/
theorem Arithmetic.int_div_eq_round (fmt : BinaryFormat) (a b : Int) (nonzero : b ≠ 0) :
    (Arithmetic.binary fmt).calculate .div a b true = fmt.round ((a : Rat) / b) := by
  have hb : (b : Rat) ≠ 0 := by exact_mod_cast nonzero
  simp [Arithmetic.binary, Arithmetic.calculate, FloatOp.exact, guard, hb]

end PythonFragment
