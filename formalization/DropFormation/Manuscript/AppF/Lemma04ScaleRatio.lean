import DropFormation.Manuscript.AppF.Lemma03

/-!
# Envelope ratios on the radius band
-/

namespace DropFormation.Manuscript.AppF.Lemma04ScaleRatio

open Set Lemma03

/-- The saturation at one preserves the factor `2 ^ ω` in both directions
on the radius band used in Lemma F.4. -/
theorem envelope_ratio_bounds {A ω ρ H : ℝ} (hA : 0 ≤ A) (hω : 0 ≤ ω)
    (hρ : 0 < ρ) (hBand : H / ρ ∈ Icc (1 / 2 : ℝ) 2) :
    ((2 : ℝ) ^ ω)⁻¹ * envelope A ω ρ ≤ envelope A ω H ∧
      envelope A ω H ≤ (2 : ℝ) ^ ω * envelope A ω ρ := by
  have hHalf := (le_div_iff₀ hρ).mp hBand.1
  have hDouble := (div_le_iff₀ hρ).mp hBand.2
  have hH : 0 ≤ H := by linarith only [hHalf, hρ]
  have hReverse : ρ ≤ 2 * H := by linarith only [hHalf]
  have hCompare (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ 2 * b) :
      envelope A ω a ≤ (2 : ℝ) ^ ω * envelope A ω b := by
    have hCap : min 1 a ≤ 2 * min 1 b := by
      rw [mul_min_of_nonneg (1 : ℝ) b (by norm_num : (0 : ℝ) ≤ 2)]
      exact le_min ((min_le_left _ _).trans (by norm_num)) ((min_le_right _ _).trans hab)
    unfold envelope
    calc
      A * (min 1 a) ^ ω ≤ A * (2 * min 1 b) ^ ω :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_min zero_le_one ha) hCap hω) hA
      _ = (2 : ℝ) ^ ω * (A * (min 1 b) ^ ω) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_min zero_le_one hb)]
        ring
  refine ⟨?_, hCompare H ρ hH hρ.le hDouble⟩
  rw [← div_eq_inv_mul, div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ω)]
  exact (hCompare ρ H hρ.le hH hReverse).trans_eq (mul_comm _ _)

end DropFormation.Manuscript.AppF.Lemma04ScaleRatio
