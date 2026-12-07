import DropFormation.Definitions.SimilarityProfile

/-!
# Global growth of the similarity profile

The height equation gives the first comparison in (boot:data-f). The proof
compares the two factors of the height coordinate with powers of the height.
-/

namespace DropFormation.Manuscript.AppF

open Similarity

private theorem heightPower_factorization {δ x : ℝ} (hx : 0 < x) :
    Real.sqrt x * x ^ ((2 * δ - 1) / 2) = x ^ δ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
  congr 1
  ring

private theorem heightCoordinate_le {δ x : ℝ} (hδ : 2 < δ) (hx : 1 ≤ x) :
    heightCoordinate δ x ≤ (2 * δ) ^ ((2 * δ - 1) / 2) * x ^ δ := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hExponent : 0 ≤ (2 * δ - 1) / 2 := by linarith
  have hBase : 0 ≤ x + (2 * δ - 1) := by linarith
  have hProduct : x + (2 * δ - 1) ≤ 2 * δ * x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 2 * δ - 1 by linarith)]
  calc
    heightCoordinate δ x ≤ Real.sqrt x * (2 * δ * x) ^ ((2 * δ - 1) / 2) := by
      unfold heightCoordinate
      exact mul_le_mul (Real.sqrt_le_sqrt (by linarith))
        (Real.rpow_le_rpow hBase hProduct hExponent)
        (Real.rpow_nonneg hBase _) (Real.sqrt_nonneg _)
    _ = (2 * δ) ^ ((2 * δ - 1) / 2) * x ^ δ := by
      rw [Real.mul_rpow (show 0 ≤ 2 * δ by linarith) hx₀.le]
      rw [mul_left_comm, heightPower_factorization hx₀]

private theorem heightPower_le_twiceCoordinate {δ x : ℝ} (hδ : 2 < δ) (hx : 2 ≤ x) :
    x ^ δ ≤ 2 * heightCoordinate δ x := by
  have hx₀ : 0 < x := by linarith
  have hExponent : 0 ≤ (2 * δ - 1) / 2 := by linarith
  have hSqrt : Real.sqrt x ≤ 2 * Real.sqrt (x - 1) := by
    calc
      Real.sqrt x ≤ Real.sqrt (4 * (x - 1)) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt (x - 1) := by
        rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ))]
  calc
    x ^ δ = Real.sqrt x * x ^ ((2 * δ - 1) / 2) := (heightPower_factorization hx₀).symm
    _ ≤ (2 * Real.sqrt (x - 1)) * (x + (2 * δ - 1)) ^ ((2 * δ - 1) / 2) :=
      mul_le_mul hSqrt (Real.rpow_le_rpow hx₀.le (by linarith) hExponent)
        (Real.rpow_nonneg hx₀.le _) (by positivity)
    _ = 2 * heightCoordinate δ x := by rw [heightCoordinate, mul_assoc]

/-- The height to the power `δ` is globally comparable to `1 + |y|`, with
positive comparison constants depending only on `δ`. -/
theorem profile_rpow_comparable (δ : ℝ) (hδ : 2 < δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ y : ℝ,
      c * (1 + |y|) ≤ (profile δ hδ y) ^ δ ∧
        (profile δ hδ y) ^ δ ≤ C * (1 + |y|) := by
  let A := (2 * δ) ^ ((2 * δ - 1) / 2)
  have hA : 0 < A := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨(A + 1)⁻¹, (2 : ℝ) ^ δ + 2, by positivity, by positivity, ?_⟩
  intro y
  let x := profile δ hδ y
  have hx : 1 ≤ x := one_le_profile δ hδ y
  have hδ₀ : 0 ≤ δ := by linarith
  have hCoord : heightCoordinate δ x = |y| := heightCoordinate_profile δ hδ y
  change (A + 1)⁻¹ * (1 + |y|) ≤ x ^ δ ∧ x ^ δ ≤ ((2 : ℝ) ^ δ + 2) * (1 + |y|)
  constructor
  · have hUpper : |y| ≤ A * x ^ δ := hCoord ▸ heightCoordinate_le hδ hx
    rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    linarith [Real.one_le_rpow hx hδ₀]
  · have hUpper : x ^ δ ≤ (2 : ℝ) ^ δ + 2 * |y| := by
      by_cases hSmall : x ≤ 2
      · exact (Real.rpow_le_rpow (by linarith) hSmall hδ₀).trans
          (le_add_of_nonneg_right (by positivity))
      · have hLarge : 2 ≤ x := (lt_of_not_ge hSmall).le
        have hBound := heightPower_le_twiceCoordinate hδ hLarge
        rw [hCoord] at hBound
        linarith [Real.rpow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) δ]
    exact hUpper.trans (by
      nlinarith [mul_nonneg (Real.rpow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) δ) (abs_nonneg y)])

/-- The growth estimate with the manuscript's weight ⟨y⟩ = √(1 + y²). -/
theorem profile_rpow_comparable_bracket (δ : ℝ) (hδ : 2 < δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ y : ℝ,
      c * Real.sqrt (1 + y ^ 2) ≤ (profile δ hδ y) ^ δ ∧
        (profile δ hδ y) ^ δ ≤ C * Real.sqrt (1 + y ^ 2) := by
  obtain ⟨c, C, hc, hC, hBounds⟩ := profile_rpow_comparable δ hδ
  refine ⟨c, 2 * C, hc, by positivity, ?_⟩
  intro y
  have hBracket_le : Real.sqrt (1 + y ^ 2) ≤ 1 + |y| := by
    calc
      _ ≤ Real.sqrt ((1 + |y|) ^ 2) := Real.sqrt_le_sqrt (by
        nlinarith [sq_abs y, abs_nonneg y])
      _ = _ := Real.sqrt_sq (by positivity)
  have hOne : 1 ≤ Real.sqrt (1 + y ^ 2) := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + y ^ 2 by nlinarith [sq_nonneg y])
  have hAbs : |y| ≤ Real.sqrt (1 + y ^ 2) := by
    simpa only [Real.sqrt_sq_eq_abs] using
      Real.sqrt_le_sqrt (show y ^ 2 ≤ 1 + y ^ 2 by linarith)
  refine ⟨(mul_le_mul_of_nonneg_left hBracket_le hc.le).trans (hBounds y).1, ?_⟩
  calc
    _ ≤ C * (1 + |y|) := (hBounds y).2
    _ ≤ C * (2 * Real.sqrt (1 + y ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hC.le
    _ = _ := by ring

end DropFormation.Manuscript.AppF
