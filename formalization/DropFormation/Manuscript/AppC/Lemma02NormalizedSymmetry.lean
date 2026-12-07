import DropFormation.Manuscript.AppA.Lemma01PiolaDensity
import DropFormation.Manuscript.AppA.Lemma02SlabSymmetry
import DropFormation.Manuscript.AppC.Lemma02RadiusNormalization

/-!
# Symmetries of the radius-normalized tube velocity
-/

open Filter MeasureTheory Set

namespace DropFormation.Manuscript.AppC.Lemma02RadiusSlab

open AppA.Lemma01Dilation AppA.Lemma01PiolaDensity AppA.Lemma02SlabSymmetry
open AppB.Lemma01OrthogonalAction AppB.ScreenedPressureSlab
open Lemma02EnergyGeometry Lemma02RampCancellation

/-- The normalization preserves rotation equivariance and the absence of swirl. -/
theorem normalizedRadiusSlab_symmetric {h : ℝ → ℝ} (hh : Measurable h) {c : ℝ} (hc : 0 < h c)
    {w : Cartesian → Cartesian}
    (hRot : ∀ θ : ℝ, ∀ᵐ x ∂volume.restrict (radiusSlab h c),
      w (rotateCartesian θ x) = rotateCartesian θ (w x))
    (hNoSwirl : ∀ᵐ x ∂volume.restrict (radiusSlab h c), -x 1 * w x 0 + x 0 * w x 1 = 0) :
    SlabSymmetric (normalizedHeight h c) 1 (w ∘ dilation (axialShift c) (h c) hc.ne') := by
  let S := radiusSlab h c
  let F := dilation (axialShift c) (h c) hc.ne'
  let U := unitSlab (normalizedHeight h c) 1
  have hS : MeasurableSet S := measurableSet_rampSlab hh measurableSet_Ioo
  have hU : F ⁻¹' S = U := normalizedDomain_radiusSlab hc
  have hF : ContDiff ℝ 1 F := (contDiff_dilation (axialShift c) (h c) hc.ne').of_le (by simp)
  have hInv : ContDiff ℝ 1 F.symm := (contDiff_dilation_symm (axialShift c) (h c) hc.ne').of_le (by simp)
  have hPreimage : MeasurableSet (F ⁻¹' S) := F.continuous.measurable hS
  have hQP := quasiMeasurePreserving_chart F hF hInv hPreimage
  rw [Set.image_preimage_eq S F.surjective, hU] at hQP
  have hAxial (θ : ℝ) : rotateCartesian θ (axialShift c) = axialShift c := by
    ext i
    fin_cases i <;> simp [rotateCartesian, axialShift, PiLp.smul_apply]
  have hComm (θ : ℝ) (x : Cartesian) : F (rotateCartesian θ x) = rotateCartesian θ (F x) := by
    let R := rotation (θ : Real.Angle)
    have hR : R (axialShift c) = axialShift c := hAxial θ
    change h c • R x + axialShift c = R (h c • x + axialShift c)
    rw [map_add, map_smul, hR]
  constructor
  · intro θ
    filter_upwards [hQP.ae (hRot θ)] with x hx
    change w (F (rotateCartesian θ x)) = rotateCartesian θ (w (F x))
    rw [hComm]
    exact hx
  · filter_upwards [hQP.ae hNoSwirl] with x hx
    have hX₀ : (F x) 0 = h c * x 0 := by
      change (h c • x + axialShift c) 0 = _
      simp [axialShift, PiLp.add_apply, PiLp.smul_apply]
    have hX₁ : (F x) 1 = h c * x 1 := by
      change (h c • x + axialShift c) 1 = _
      simp [axialShift, PiLp.add_apply, PiLp.smul_apply]
    change -(F x) 1 * w (F x) 0 + (F x) 0 * w (F x) 1 = 0 at hx
    rw [hX₀, hX₁] at hx
    have hMul : h c * (-x 1 * w (F x) 0 + x 0 * w (F x) 1) = 0 := by
      linear_combination hx
    exact (mul_eq_zero.mp hMul).resolve_left hc.ne'

end DropFormation.Manuscript.AppC.Lemma02RadiusSlab
