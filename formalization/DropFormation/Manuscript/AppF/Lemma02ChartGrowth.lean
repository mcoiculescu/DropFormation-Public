import DropFormation.Manuscript.AppF.Prop01ProfileBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Profile growth in the normalized neck chart

The inverse slope lower bound transfers the scalar profile growth estimate
to the normalized label used by Lemma F.2.
-/

namespace DropFormation.Manuscript.AppF.Lemma02ChartGrowth

open Set Similarity
open scoped Interval

/-- Lower slope and the center normalization control the signed coordinate. -/
theorem signed_coordinate_le {S : ℝ → ℝ} {y : ℝ}
    (h0 : S 0 = 0) (hc : ContinuousOn S [[0,y]])
    (hd : ∀ z ∈ [[0,y]], DifferentiableAt ℝ S z ∧ (1/4 : ℝ) ≤ deriv S z) :
    |y| ≤ 4 * |S y| := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have hc' : ContinuousOn S (Icc y 0) := by simpa [uIcc_of_ge hy.le] using hc
    have hdiff : DifferentiableOn ℝ S (Ioo y 0) := by
      intro z hz
      have hz' : z ∈ [[(0 : ℝ),y]] := by simpa [uIcc_of_ge hy.le] using Ioo_subset_Icc_self hz
      exact (hd z hz').1.differentiableWithinAt
    obtain ⟨r, hr, hrEq⟩ := exists_deriv_eq_slope S hy hc' hdiff
    have hr' : r ∈ [[(0 : ℝ),y]] := by simpa [uIcc_of_ge hy.le] using Ioo_subset_Icc_self hr
    have hSlope := (hd r hr').2
    rw [hrEq, h0] at hSlope
    have hStep := (le_div_iff₀ (show 0 < 0-y by linarith)).1 hSlope
    rw [abs_of_neg hy]
    linarith [neg_le_abs (S y)]
  · simp [h0]
  · have hc' : ContinuousOn S (Icc 0 y) := by simpa [uIcc_of_le hy.le] using hc
    have hdiff : DifferentiableOn ℝ S (Ioo 0 y) := by
      intro z hz
      have hz' : z ∈ [[(0 : ℝ),y]] := by simpa [uIcc_of_le hy.le] using Ioo_subset_Icc_self hz
      exact (hd z hz').1.differentiableWithinAt
    obtain ⟨r, hr, hrEq⟩ := exists_deriv_eq_slope S hy hc' hdiff
    have hr' : r ∈ [[(0 : ℝ),y]] := by simpa [uIcc_of_le hy.le] using Ioo_subset_Icc_self hr
    have hSlope := (hd r hr').2
    rw [hrEq, h0, sub_zero, sub_zero] at hSlope
    have hStep := (le_div_iff₀ hy).1 hSlope
    rw [abs_of_pos hy]
    linarith [le_abs_self (S y)]

/-- The upper profile comparison used in the neck envelope. -/
theorem profile_height_of_signed_slope (δ : ℝ) (hδ : 2 < δ) :
    ∃ P > 0, ∀ (S : ℝ → ℝ) (y : ℝ),
      S 0 = 0 → ContinuousOn S [[0,y]] →
      (∀ z ∈ [[0,y]], DifferentiableAt ℝ S z ∧ (1/4 : ℝ) ≤ deriv S z) →
      (profile δ hδ y) ^ δ ≤ P * Real.sqrt (1 + (S y)^2) := by
  obtain ⟨_, C, _, hC, hGrowth⟩ := profile_rpow_comparable_bracket δ hδ
  refine ⟨4*C, mul_pos (by norm_num) hC, ?_⟩
  intro S y h0 hc hd
  have hBound := signed_coordinate_le h0 hc hd
  have hSquared : y^2 ≤ 16 * (S y)^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg y) hBound 2
    simpa only [sq_abs, mul_pow, show (4 : ℝ)^2 = 16 by norm_num] using h
  have hRoot : Real.sqrt (1+y^2) ≤ 4 * Real.sqrt (1+(S y)^2) := by
    calc
      _ ≤ Real.sqrt (16 * (1+(S y)^2)) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16),
          show (16 : ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
  exact (hGrowth y).2.trans <| by
    simpa only [mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left hRoot hC.le

end DropFormation.Manuscript.AppF.Lemma02ChartGrowth
