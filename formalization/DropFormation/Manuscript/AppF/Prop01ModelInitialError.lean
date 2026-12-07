import DropFormation.Manuscript.AppF.Prop01ModelChartAgreement

/-!
# Relative physical closure error in the initial signed coordinate
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01Model

open Set Similarity
open DropFormation.Manuscript.S03.Prop01 (deltaZero two_lt_deltaZero deltaZero_bounds)
open DropFormation.Manuscript.S04.Prop02 (Chart)

/-- The initial weighted closure error becomes the signed-coordinate
relative forcing bound of Proposition 6.1. -/
theorem MatchesModelAtZero.relative_initial_forcing {C : Chart} {S m c₀ ε M cScale : ℝ}
    (data : MatchesModelAtZero C S m c₀)
    (neck : ModelLabelNeck m deltaZero two_lt_deltaZero c₀)
    (hS : 0 < S) (hm : 0 < m) (hε : 0 ≤ ε) (hM : 0 ≤ M) (hScale : 0 < cScale)
    (hInverse : cScale * ε ≤ S⁻¹)
    (hError : ∀ s ∈ C.neck, |C.E 0 s / C.H 0 s| ≤
      M * (ε * (min 1 (C.H 0 s)) ^ (3 - deltaZero)) ^ (2 : ℕ))
    {y : ℝ} (hy : y ∈ C.domain 0) :
    |C.E 0 (C.coordinate 0 y) / C.H 0 (C.coordinate 0 y)| ≤
      (M * cScale⁻¹ ^ (2 : ℕ)) * ((C.m 0) ^ 3 / C.l 0) ^ (2 : ℕ) *
        (profile deltaZero two_lt_deltaZero y) ^ (2 * (3 - deltaZero)) := by
  let ω := 3 - deltaZero
  let f := profile deltaZero two_lt_deltaZero y
  let v := modelNeckVelocity deltaZero S m
  let s := C.coordinate 0 y
  have hω : 0 ≤ ω := by dsimp only [ω]; linarith only [deltaZero_bounds.2]
  have hf : 0 < f := zero_lt_one.trans_le (one_le_profile deltaZero two_lt_deltaZero y)
  have hs : s ∈ C.neck := data.chart_range hS hm ▸ mem_image_of_mem _ hy
  have hHeight : C.H 0 s = m * f := by
    have hProfile := data.chart_inverse neck hS hm hy
    rw [Chart.normalizedHeight, data.mass] at hProfile
    simpa only [mul_comm] using (div_eq_iff hm.ne').mp hProfile
  have hV : (C.m 0) ^ 3 / C.l 0 = v := by
    calc
      _ = m ^ 3 / neckScale S m deltaZero := by rw [data.mass, data.scale]
      _ = v := rfl
  have hScale' : ε * m ^ ω ≤ cScale⁻¹ * v := by
    have hbase : ε ≤ cScale⁻¹ * S⁻¹ := by
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ hScale).mpr (by simpa only [mul_comm] using hInverse)
    change ε * m ^ ω ≤ cScale⁻¹ * modelNeckVelocity deltaZero S m
    rw [modelNeckVelocity_eq hm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbase (Real.rpow_nonneg hm.le _)
  have hWeight : ε * (min 1 (C.H 0 s)) ^ ω ≤ (cScale⁻¹ * v) * f ^ ω := by
    calc
      _ ≤ ε * (C.H 0 s) ^ ω := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (le_min zero_le_one (by rw [hHeight]; positivity)) (min_le_right _ _) hω) hε
      _ = (ε * m ^ ω) * f ^ ω := by rw [hHeight, Real.mul_rpow hm.le hf.le, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hScale' (Real.rpow_nonneg hf.le _)
  have hWeight₀ : 0 ≤ ε * (min 1 (C.H 0 s)) ^ ω := mul_nonneg hε
    (Real.rpow_nonneg (le_min zero_le_one (by rw [hHeight]; positivity)) _)
  have hExp : (f ^ ω) ^ (2 : ℕ) = f ^ (2 * ω) := by
    rw [← Real.rpow_natCast (f ^ ω) 2, ← Real.rpow_mul hf.le]
    congr 1
    norm_num [mul_comm]
  rw [hV]
  calc
    _ ≤ M * (ε * (min 1 (C.H 0 s)) ^ ω) ^ (2 : ℕ) := hError s hs
    _ ≤ M * ((cScale⁻¹ * v) * f ^ ω) ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hWeight₀ hWeight _) hM
    _ = _ := by rw [mul_pow, mul_pow, hExp]; ring

/-- The weighted relative closure estimate also supplies the quadratic error
used in the initial period identity. -/
theorem initial_relative_error_le_quadratic {h E M ε ω : ℝ}
    (hh : 0 < h) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hω : 0 ≤ ω)
    (hError : |E / h| ≤ M * (ε * (min 1 h) ^ ω) ^ (2 : ℕ)) :
    |E / h| ≤ M * ε ^ (2 : ℕ) := by
  have hBase : 0 ≤ min 1 h := le_min zero_le_one hh.le
  have hW : (min 1 h) ^ ω ≤ 1 := Real.rpow_le_one hBase (min_le_left _ _) hω
  have hεW : ε * (min 1 h) ^ ω ≤ ε := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hW hε
  exact hError.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hε (Real.rpow_nonneg hBase _)) hεW _) hM)

end DropFormation.Manuscript.AppF.Prop01Model
