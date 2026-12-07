import DropFormation.Manuscript.AppA.Lemma02C1ChartWeak
import DropFormation.Manuscript.AppC.Lemma02RadiusNormalization

/-!
# Weak H¹ transport under the radius normalization
-/

open MeasureTheory Set

namespace DropFormation.Manuscript.AppC.Lemma02RadiusSlab

open AppA.Lemma01Dilation AppA.Lemma01Piola AppA.Lemma02C1ChartWeak AppA.Lemma02ChartMeasure
open AppA.Lemma03LocalMollify AppB.ScreenedPressureSlab
open Lemma02EnergyGeometry Lemma02RampCancellation

/-- Pull the weak velocity and gradient back to the physical slab in radius-one coordinates. -/
theorem weakH1_normalizedRadiusSlab {h : ℝ → ℝ} (hh : Continuous h) {c : ℝ} (hc : 0 < h c)
    {w : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hWeak : WeakDerivative volume (radiusSlab h c) w A)
    (hw : MemLp w 2 (volume.restrict (radiusSlab h c)))
    (hA : MemLp A 2 (volume.restrict (radiusSlab h c))) :
    let U := unitSlab (normalizedHeight h c) 1
    let F := dilation (axialShift c) (h c) hc.ne'
    WeakDerivative volume U (w ∘ F) (fun x => h c • A (F x)) ∧
      MemLp (w ∘ F) 2 (volume.restrict U) ∧
      MemLp (fun x => h c • A (F x)) 2 (volume.restrict U) := by
  intro U F
  let S := radiusSlab h c
  let ρ := h c
  have hOpen : IsOpen S := by
    change IsOpen (radiusSlab h c)
    rw [radiusSlab_eq_unitSlab_preimage]
    exact (isOpen_unitSlab (fun _ _ => (hh.comp (continuous_const.add continuous_id)).continuousAt)).preimage
      (continuous_const.add continuous_id)
  have hDom : F ⁻¹' S = U := normalizedDomain_radiusSlab hc
  have hF : ContDiff ℝ 1 F := (contDiff_dilation (axialShift c) ρ hc.ne').of_le (by simp)
  have hI : ContDiff ℝ 1 F.symm := (contDiff_dilation_symm (axialShift c) ρ hc.ne').of_le (by simp)
  have hDf (x : Cartesian) : fderiv ℝ F x = ρ • ContinuousLinearMap.id ℝ Cartesian :=
    (hasFDerivAt_dilation (axialShift c) ρ hc.ne' x).fderiv
  have hDeriv : chartDerivative F A = fun x => ρ • A (F x) := by
    funext x
    apply ContinuousLinearMap.ext
    intro e
    simp only [chartDerivative, hDf, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul]
  have hB (x : Cartesian) (_ : x ∈ F ⁻¹' S) :
      ‖fderiv ℝ F x‖ ≤ ρ * ‖ContinuousLinearMap.id ℝ Cartesian‖ := by
    rw [hDf, norm_smul, Real.norm_of_nonneg hc.le]
  have hJ (x : Cartesian) (_ : x ∈ S) : jacobian F.symm x ≤ (ρ⁻¹) ^ 3 := by
    rw [jacobian, (hasFDerivAt_dilation_symm (axialShift c) ρ hc.ne' x).fderiv]
    change |LinearMap.det (ρ⁻¹ • (LinearMap.id : Cartesian →ₗ[ℝ] Cartesian))| ≤ (ρ⁻¹) ^ 3
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos (inv_pos.mpr hc) 3)]
  have hWeak' := weakDerivative_chart F hF hI hOpen hWeak hw hA
  have hw' := (memLp_comp_chart F hI hOpen.measurableSet hJ hw).1
  have hA' := (memLp_chartDerivative F hF hI hOpen.measurableSet hB hJ hA).1
  rw [hDom, hDeriv] at hWeak' hA'
  rw [hDom] at hw'
  exact ⟨hWeak', hw', hA'⟩

end DropFormation.Manuscript.AppC.Lemma02RadiusSlab
