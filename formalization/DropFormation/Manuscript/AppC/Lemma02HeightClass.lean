import DropFormation.Manuscript.AppA.Lemma02HeightCompact
import DropFormation.Manuscript.AppC.Lemma02RadiusNormalization

/-!
# Radius-normalized heights in the compact Korn family
-/

open Set

namespace DropFormation.Manuscript.AppC.Lemma02RadiusSlab

open AppA.Lemma02HeightCompact

/-- Near the centre, the deviation of the normalized height from one is
controlled directly by the common slope. -/
theorem normalizedHeight_sub_one_abs_le {h : ℝ → ℝ} {c : ℝ} (hc : h c ≠ 0)
    (hh : Differentiable ℝ h) (hSlope : ∀ z, |deriv h z| ≤ 1 / 40) (z : ℝ) :
    |normalizedHeight h c z - 1| ≤ |z| / 40 := by
  let H := normalizedHeight h c
  have hH : Differentiable ℝ H :=
    (hh.comp ((differentiable_const _).add ((differentiable_const _).mul differentiable_id))).div_const _
  have hD (y : ℝ) : ‖deriv H y‖ ≤ (1 / 40 : ℝ) := by
    rw [show deriv H = fun x => deriv h (c + h c * x) from deriv_normalizedHeight hc hh, Real.norm_eq_abs]
    exact hSlope _
  have hLip := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun y _ => hH y) (fun y _ => hD y) (mem_univ (0 : ℝ)) (mem_univ z)
  have hOne : H 0 = 1 := normalizedHeight_zero hc
  change |H z - 1| ≤ |z| / 40
  calc
    _ ≤ (1 / 40 : ℝ) * |z| := by simpa only [hOne, Real.norm_eq_abs, sub_zero] using hLip
    _ = _ := by ring

theorem normalizedHeight_heightClass {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hRadius : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40)
    (hCurve : ∀ z, |h z * deriv (deriv h) z| ≤ 1 / 40) (c : ℝ) :
    HeightClass ((11 / 9 : ℝ) / 40) (normalizedHeight h c) := by
  have hc : 0 < h c := by linarith only [(hRadius c).1]
  have hDiff : Differentiable ℝ h := hh.differentiable (by norm_num)
  refine ⟨contDiff_normalizedHeight hh c, fun z hz => ?_⟩
  have hz' : |z| ≤ 2 := abs_le.mpr hz
  have hNear := (normalizedHeight_sub_one_abs_le hc.ne' hDiff hSlope z).trans
    (div_le_div_of_nonneg_right hz' (by norm_num : (0 : ℝ) ≤ 40))
  obtain ⟨hLower, hUpper⟩ := abs_le.mp hNear
  have hHigh := normalizedHeight_bounds hDiff hh.differentiable_deriv_two hRadius hSlope hCurve c z
  exact ⟨⟨by linarith only [hLower], by linarith only [hUpper]⟩, hHigh.2.2.1, hHigh.2.2.2⟩

end DropFormation.Manuscript.AppC.Lemma02RadiusSlab
