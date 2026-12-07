import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Height powers on the rescaled label line

The physical slope bound gives the polynomial envelope on the whole lift
and the unit relative height on every fixed compact label interval.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairHeightLimit

open Set

/-- The derivative estimate gains the factor `ε Hstar^(3-δ)` in the
rescaled terminal volume label. -/
theorem normalized_height_power_sub_le {H Hpower' : ℝ → ℝ} {Hstar s₁ y δ C ε : ℝ}
    (hStar : 0 < Hstar) (hH : ∀ s, 0 < H s)
    (hD : ∀ s, HasDerivAt (fun v => H v ^ δ) (Hpower' s) s)
    (hRate : ∀ s, |Hpower' s| ≤ C * ε) :
    let s := s₁ + Hstar ^ (3 : ℕ) * y
    |(H s / Hstar) ^ δ - (H s₁ / Hstar) ^ δ| ≤ C * (ε * Hstar ^ (3 - δ)) * |y| := by
  intro s
  have hDiff := (convex_uIcc (𝕜 := ℝ) s₁ s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v _ => (hD v).hasDerivWithinAt)
    (fun v _ => by simpa only [Real.norm_eq_abs] using hRate v)
    left_mem_uIcc right_mem_uIcc
  have hLength : |s - s₁| = Hstar ^ (3 : ℕ) * |y| := by
    dsimp only [s]
    rw [add_sub_cancel_left, abs_mul, abs_of_pos (pow_pos hStar _)]
  have hRaw : |H s ^ δ - H s₁ ^ δ| ≤ (C * ε) * (Hstar ^ (3 : ℕ) * |y|) := by
    simpa only [Real.norm_eq_abs, hLength] using hDiff
  have hPow := Real.rpow_pos_of_pos hStar δ
  rw [Real.div_rpow (hH s).le hStar.le, Real.div_rpow (hH s₁).le hStar.le, ← sub_div,
    abs_div, abs_of_pos hPow]
  calc
    _ ≤ (C * ε) * (Hstar ^ (3 : ℕ) * |y|) / Hstar ^ δ :=
      div_le_div_of_nonneg_right hRaw hPow.le
    _ = _ := by
      rw [Real.rpow_sub hStar, ← Real.rpow_natCast]
      ring

private theorem unitRatio_le_powerRatio {u δ : ℝ} (hu : 0 ≤ u) (hδ : 1 ≤ δ) :
    |u - 1| ≤ |u ^ δ - 1| := by
  rcases le_total u 1 with h | h
  · have hPow := Real.rpow_le_self_of_le_one hu h hδ
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr (hPow.trans h))]
    linarith only [hPow]
  · have hPow := Real.self_le_rpow_of_one_le h hδ
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (h.trans hPow))]
    linarith only [hPow]

/-- A positive lower bound on the first normalized height turns the
height-power estimate into a relative height estimate. -/
theorem relative_height_le_of_normalized_powers {Height first Hstar δ m E : ℝ}
    (hHeight : 0 < Height) (hFirst : 0 < first) (hStar : 0 < Hstar)
    (hδ : 1 ≤ δ) (hm : 0 < m) (hLower : m ≤ (first / Hstar) ^ δ)
    (hDifference : |(Height / Hstar) ^ δ - (first / Hstar) ^ δ| ≤ E) :
    |Height / first - 1| ≤ E / m := by
  have hFirstPow := Real.rpow_pos_of_pos (div_pos hFirst hStar) δ
  have hStarPow := Real.rpow_pos_of_pos hStar δ
  have hFpow := Real.rpow_pos_of_pos hFirst δ
  have hEq : (Height / first) ^ δ - 1 =
      ((Height / Hstar) ^ δ - (first / Hstar) ^ δ) / (first / Hstar) ^ δ := by
    rw [Real.div_rpow hHeight.le hFirst.le, Real.div_rpow hHeight.le hStar.le,
      Real.div_rpow hFirst.le hStar.le]
    field_simp [hStarPow.ne', hFpow.ne']
  calc
    _ ≤ |(Height / first) ^ δ - 1| := unitRatio_le_powerRatio (div_nonneg hHeight.le hFirst.le) hδ
    _ = |(Height / Hstar) ^ δ - (first / Hstar) ^ δ| / (first / Hstar) ^ δ := by
      rw [hEq, abs_div, abs_of_pos hFirstPow]
    _ ≤ E / (first / Hstar) ^ δ := div_le_div_of_nonneg_right hDifference hFirstPow.le
    _ ≤ E / m := div_le_div_of_nonneg_left ((abs_nonneg _).trans hDifference) hm hLower

end DropFormation.Manuscript.AppE.Lemma01PairHeightLimit
