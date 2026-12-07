import DropFormation.Manuscript.AppA.Lemma01Dilation
import DropFormation.Manuscript.AppC.Lemma02RadiusSlab
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Normalizing a radius slab for the uniform Korn argument
-/

open Set
open scoped ContDiff

namespace DropFormation.Manuscript.AppC.Lemma02RadiusSlab

open AppB.ScreenedPressureSlab Lemma02EnergyGeometry Lemma02RampCancellation

noncomputable def normalizedHeight (h : ℝ → ℝ) (c z : ℝ) : ℝ :=
  h (c + h c * z) / h c

theorem contDiff_normalizedHeight {n : ℕ∞ω} {h : ℝ → ℝ} (hh : ContDiff ℝ n h) (c : ℝ) :
    ContDiff ℝ n (normalizedHeight h c) :=
  (hh.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const _

theorem normalizedHeight_zero {h : ℝ → ℝ} {c : ℝ} (hc : h c ≠ 0) :
    normalizedHeight h c 0 = 1 := by simp [normalizedHeight, hc]

theorem deriv_normalizedHeight {h : ℝ → ℝ} {c : ℝ} (hc : h c ≠ 0)
    (hh : Differentiable ℝ h) :
    deriv (normalizedHeight h c) = fun z => deriv h (c + h c * z) := by
  funext z
  have hz : HasDerivAt (fun y : ℝ => c + h c * y) (h c) z :=
    (hasDerivAt_const_mul (h c)).const_add c
  have hd := (((hh (c + h c * z)).hasDerivAt.comp z hz).div_const (h c)).deriv
  change deriv (fun x => h (c + h c * x) / h c) z = _
  simpa only [Function.comp_def, mul_div_cancel_right₀ _ hc] using hd

theorem second_deriv_normalizedHeight {h : ℝ → ℝ} {c : ℝ} (hc : h c ≠ 0)
    (hh : Differentiable ℝ h) (hD : Differentiable ℝ (deriv h)) (z : ℝ) :
    deriv (deriv (normalizedHeight h c)) z = h c * deriv (deriv h) (c + h c * z) := by
  rw [deriv_normalizedHeight hc hh]
  have hz : HasDerivAt (fun y : ℝ => c + h c * y) (h c) z :=
    (hasDerivAt_const_mul (h c)).const_add c
  have hd := ((hD (c + h c * z)).hasDerivAt.comp z hz).deriv
  simpa only [Function.comp_def, mul_comm] using hd

/-- Normalizing the half-length and radius at the slab centre leaves uniform profile bounds. -/
theorem normalizedHeight_bounds {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    (hD : Differentiable ℝ (deriv h))
    (hRadius : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40)
    (hCurve : ∀ z, |h z * deriv (deriv h) z| ≤ 1 / 40) (c z : ℝ) :
    (9 / 11 : ℝ) ≤ normalizedHeight h c z ∧ normalizedHeight h c z ≤ 11 / 9 ∧
      |deriv (normalizedHeight h c) z| ≤ 1 / 40 ∧
        |deriv (deriv (normalizedHeight h c)) z| ≤ (11 / 9) / 40 := by
  let y := c + h c * z
  have hc : 0 < h c := by linarith only [(hRadius c).1]
  have hy : 0 < h y := by linarith only [(hRadius y).1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (9 / 11 : ℝ) ≤ h y / h c
    apply (le_div_iff₀ hc).mpr
    linarith only [(hRadius c).2, (hRadius y).1]
  · change h y / h c ≤ (11 / 9 : ℝ)
    apply (div_le_iff₀ hc).mpr
    linarith only [(hRadius c).1, (hRadius y).2]
  · rw [deriv_normalizedHeight hc.ne' hh]
    exact hSlope y
  · rw [second_deriv_normalizedHeight hc.ne' hh hD, abs_mul, abs_of_pos hc]
    have hδ := hCurve y
    rw [abs_mul, abs_of_pos hy] at hδ
    have hD₂ : |deriv (deriv h) y| ≤ ((1 / 40) / (9 / 10) : ℝ) := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 9 / 10)).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (hRadius y).1 (abs_nonneg _)).trans hδ
    calc
      _ ≤ (11 / 10 : ℝ) * ((1 / 40) / (9 / 10)) :=
        mul_le_mul (hRadius c).2 hD₂ (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num

theorem normalizedHeight_bounds_on_unitSlab {h : ℝ → ℝ} {c : ℝ}
    (hc : h c ≠ 0) (hh : Differentiable ℝ h)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40) {z : ℝ} (hz : |z| ≤ 1) :
    (39 / 40 : ℝ) ≤ normalizedHeight h c z ∧ normalizedHeight h c z ≤ 41 / 40 := by
  let H := normalizedHeight h c
  have hH : Differentiable ℝ H :=
    (hh.comp ((differentiable_const _).add ((differentiable_const _).mul differentiable_id))).div_const _
  have hD (y : ℝ) : ‖deriv H y‖ ≤ (1 / 40 : ℝ) := by
    rw [show deriv H = fun x => deriv h (c + h c * x) from deriv_normalizedHeight hc hh,
      Real.norm_eq_abs]
    exact hSlope _
  have hLip := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun y _ => hH y) (fun y _ => hD y) (mem_univ (0 : ℝ)) (mem_univ z)
  have hAbs : |H z - 1| ≤ (1 / 40 : ℝ) := by
    have hOne : H 0 = 1 := normalizedHeight_zero hc
    have hNorm : ‖z - 0‖ ≤ 1 := by simpa only [sub_zero, Real.norm_eq_abs] using hz
    have hScaled : (1 / 40 : ℝ) * ‖z - 0‖ ≤ 1 / 40 :=
      (mul_le_mul_of_nonneg_left hNorm (by norm_num)).trans_eq (mul_one _)
    simpa only [hOne, Real.norm_eq_abs] using hLip.trans hScaled
  obtain ⟨hLower, hUpper⟩ := abs_le.mp hAbs
  exact ⟨by linarith only [hLower], by linarith only [hUpper]⟩

/-- Translate the slab centre to zero and measure every length in units of its radius. -/
noncomputable def normalizePoint (h : ℝ → ℝ) (c : ℝ) (x : Cartesian) : Cartesian :=
  (h c)⁻¹ • (axialShift (-c) + x)

/-- The radius normalization gives the actual fixed-half-length graph slab. -/
theorem radiusSlab_eq_normalized_preimage {h : ℝ → ℝ} {c : ℝ} (hc : 0 < h c) :
    radiusSlab h c = normalizePoint h c ⁻¹' unitSlab (normalizedHeight h c) 1 := by
  rw [radiusSlab_eq_unitSlab_preimage]
  ext x
  let y := axialShift (-c) + x
  have hTrans : transversePart ((h c)⁻¹ • y) = (h c)⁻¹ • transversePart y := by
    ext i
    fin_cases i <;> rfl
  change (|y 2| < h c ∧ ‖transversePart y‖ < h (c + y 2)) ↔
      (|((h c)⁻¹ • y) 2| < 1 ∧
        ‖transversePart ((h c)⁻¹ • y)‖ < normalizedHeight h c (((h c)⁻¹ • y) 2))
  have hAxial : ((h c)⁻¹ • y) 2 = (h c)⁻¹ * y 2 := rfl
  rw [hAxial, hTrans, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), abs_mul,
    abs_of_pos (inv_pos.mpr hc), normalizedHeight,
    show h c * ((h c)⁻¹ * y 2) = y 2 by rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]]
  rw [mul_comm (h c)⁻¹ |y 2|, mul_comm (h c)⁻¹ ‖transversePart y‖, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_lt_iff₀ hc, one_mul, div_lt_div_iff_of_pos_right hc]

end DropFormation.Manuscript.AppC.Lemma02RadiusSlab

open Set

namespace DropFormation.Manuscript.AppC.Lemma02RadiusSlab

open AppA.Lemma01Dilation AppB.ScreenedPressureSlab Lemma02EnergyGeometry

/-- The local radius scaling agrees with Appendix A's affine change of variables. -/
theorem normalizedDomain_radiusSlab {h : ℝ → ℝ} {c : ℝ} (hc : 0 < h c) :
    normalizedDomain (axialShift c) (h c) hc.ne' (radiusSlab h c) =
      unitSlab (normalizedHeight h c) 1 := by
  let F := dilation (axialShift c) (h c) hc.ne'
  have hNorm : normalizePoint h c = F.symm := by
    funext x
    change (h c)⁻¹ • (axialShift (-c) + x) = (dilation (axialShift c) (h c) hc.ne').symm x
    rw [dilation_symm_apply]
    congr 1
    simp [axialShift, sub_eq_add_neg, add_comm]
  change F ⁻¹' radiusSlab h c = _
  rw [radiusSlab_eq_normalized_preimage hc, hNorm]
  ext x
  simp only [mem_preimage, F.symm_apply_apply]

end DropFormation.Manuscript.AppC.Lemma02RadiusSlab
