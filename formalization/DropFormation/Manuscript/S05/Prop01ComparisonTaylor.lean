import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Remainders for the normal factors in the Stokes comparison

The substitution `sqrt (1 + x) = 1 + t` makes the remainder and its upper
bound polynomial after clearing the positive denominator. The coefficients
of the resulting nonnegative polynomials give bounds on the whole half-line.
-/

namespace DropFormation.Manuscript.S05.Prop01ComparisonTaylor

private theorem sqrt_offset {x : ℝ} (hx : 0 ≤ x) :
    ∃ t : ℝ, 0 ≤ t ∧ Real.sqrt (1 + x) = 1 + t ∧ x = 2 * t + t ^ 2 := by
  have hbase : 0 ≤ 1 + x := by positivity
  have hs : 1 ≤ Real.sqrt (1 + x) :=
    (Real.le_sqrt zero_le_one hbase).2 (by
      rw [one_pow]
      exact le_add_of_nonneg_right hx)
  refine ⟨Real.sqrt (1 + x) - 1, sub_nonneg.mpr hs, by ring, ?_⟩
  calc
    x = Real.sqrt (1 + x) ^ 2 - 1 := by rw [Real.sq_sqrt hbase]; ring
    _ = _ := by ring

private theorem abs_inv_sub_le_of_mul {d p B : ℝ} (hd : 0 < d)
    (h : |1 - d * p| ≤ d * B) : |d⁻¹ - p| ≤ B := by
  have hclear : d * (d⁻¹ - p) = 1 - d * p := by
    rw [mul_sub, mul_inv_cancel₀ hd.ne']
  rw [← hclear, abs_mul, abs_of_pos hd] at h
  exact le_of_mul_le_mul_left h hd

/-- Quadratic approximation of `ι` with `x = a₁²`. -/
theorem abs_inverseSqrt_sub_quadratic_le {x : ℝ} (hx : 0 ≤ x) :
    |(Real.sqrt (1 + x))⁻¹ - (1 - x / 2 + 3 * x ^ 2 / 8)| ≤ (5 / 16) * x ^ 3 := by
  obtain ⟨t, ht, hs, hx'⟩ := sqrt_offset hx
  rw [hs, hx']
  apply abs_inv_sub_le_of_mul (d := 1 + t) (by positivity)
  let p := 1 - (2 * t + t ^ 2) / 2 + 3 * (2 * t + t ^ 2) ^ 2 / 8
  let r := t ^ 3 * (20 + 15 * t + 3 * t ^ 2) / 8
  have hnum : 1 - (1 + t) * p = -r := by dsimp [p, r]; ring
  have hgap : (1 + t) * ((5 / 16) * (2 * t + t ^ 2) ^ 3) - r =
      t ^ 4 * (70 + 84 * t + 35 * t ^ 2 + 5 * t ^ 3) / 16 := by
    dsimp [r]
    ring
  change |1 - (1 + t) * p| ≤ (1 + t) * ((5 / 16) * (2 * t + t ^ 2) ^ 3)
  calc
    _ = r := by rw [hnum, abs_neg, abs_of_nonneg (show 0 ≤ r by dsimp [r]; positivity)]
    _ ≤ _ := sub_nonneg.mp (by rw [hgap]; positivity)

/-- Linear approximation of `ι³` with `x = a₁²`. -/
theorem abs_inverseSqrtCubed_sub_linear_le {x : ℝ} (hx : 0 ≤ x) :
    |((Real.sqrt (1 + x))⁻¹) ^ 3 - (1 - 3 * x / 2)| ≤ (15 / 8) * x ^ 2 := by
  obtain ⟨t, ht, hs, hx'⟩ := sqrt_offset hx
  rw [hs, hx', inv_pow]
  apply abs_inv_sub_le_of_mul (d := (1 + t) ^ 3) (by positivity)
  let p := 1 - 3 * (2 * t + t ^ 2) / 2
  let r := t ^ 2 * (15 + 25 * t + 15 * t ^ 2 + 3 * t ^ 3) / 2
  have hnum : 1 - (1 + t) ^ 3 * p = r := by dsimp [p, r]; ring
  have hgap : (1 + t) ^ 3 * ((15 / 8) * (2 * t + t ^ 2) ^ 2) - r =
      t ^ 3 * (140 + 315 * t + 273 * t ^ 2 + 105 * t ^ 3 + 15 * t ^ 4) / 8 := by
    dsimp [r]
    ring
  change |1 - (1 + t) ^ 3 * p| ≤ (1 + t) ^ 3 * ((15 / 8) * (2 * t + t ^ 2) ^ 2)
  calc
    _ = r := by rw [hnum, abs_of_nonneg (show 0 ≤ r by dsimp [r]; positivity)]
    _ ≤ _ := sub_nonneg.mp (by rw [hgap]; positivity)

/-- Quadratic approximation of `ι³` with `x = a₁²`. -/
theorem abs_inverseSqrtCubed_sub_quadratic_le {x : ℝ} (hx : 0 ≤ x) :
    |((Real.sqrt (1 + x))⁻¹) ^ 3 - (1 - 3 * x / 2 + 15 * x ^ 2 / 8)| ≤ (35 / 16) * x ^ 3 := by
  obtain ⟨t, ht, hs, hx'⟩ := sqrt_offset hx
  rw [hs, hx', inv_pow]
  apply abs_inv_sub_le_of_mul (d := (1 + t) ^ 3) (by positivity)
  let p := 1 - 3 * (2 * t + t ^ 2) / 2 + 15 * (2 * t + t ^ 2) ^ 2 / 8
  let r := t ^ 3 * (140 + 315 * t + 273 * t ^ 2 + 105 * t ^ 3 + 15 * t ^ 4) / 8
  have hnum : 1 - (1 + t) ^ 3 * p = -r := by dsimp [p, r]; ring
  have hgap : (1 + t) ^ 3 * ((35 / 16) * (2 * t + t ^ 2) ^ 3) - r =
      t ^ 4 * (630 + 1764 * t + 1995 * t ^ 2 + 1125 * t ^ 3 + 315 * t ^ 4 + 35 * t ^ 5) / 16 := by
    dsimp [r]
    ring
  change |1 - (1 + t) ^ 3 * p| ≤ (1 + t) ^ 3 * ((35 / 16) * (2 * t + t ^ 2) ^ 3)
  calc
    _ = r := by rw [hnum, abs_neg, abs_of_nonneg (show 0 ≤ r by dsimp [r]; positivity)]
    _ ≤ _ := sub_nonneg.mp (by rw [hgap]; positivity)

end DropFormation.Manuscript.S05.Prop01ComparisonTaylor
