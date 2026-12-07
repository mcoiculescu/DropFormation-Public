import DropFormation.Manuscript.AppB.Lemma01MeanSubtraction
import DropFormation.Manuscript.AppC.Lemma02KornScale

/-!
# Axial mean under radius normalization
-/

open MeasureTheory Set

namespace DropFormation.Manuscript.AppC.Lemma02RadiusSlab

open AppA.Lemma01Dilation AppB.Lemma01MeanSubtraction AppB.ScreenedPressureSlab
open Lemma02EnergyGeometry Lemma02RampCancellation

/-- The normalized axial mean equals the physical slab mean, since both the
axial integral and slab volume have the same dilation factor. -/
theorem slabAxialMean_normalizedRadiusSlab {h : ℝ → ℝ} (hh : Measurable h) {c : ℝ}
    (hc : 0 < h c) (w : Cartesian → Cartesian) :
    slabAxialMean (normalizedHeight h c) 1 (w ∘ dilation (axialShift c) (h c) hc.ne') =
      (∫ x in radiusSlab h c, w x 2) / volume.real (radiusSlab h c) := by
  let S := radiusSlab h c
  let U := unitSlab (normalizedHeight h c) 1
  let F := dilation (axialShift c) (h c) hc.ne'
  let k : ℝ := ((h c) ^ 3)⁻¹
  have hS : MeasurableSet S := measurableSet_rampSlab hh measurableSet_Ioo
  have hTransport (f : Cartesian → ℝ) : (∫ y in U, f (F y)) = k * ∫ x in S, f x := by
    change (∫ y in unitSlab (normalizedHeight h c) 1, f (F y)) = _
    rw [← normalizedDomain_radiusSlab hc]
    exact integral_dilation_on hS (axialShift c) hc f
  have hVolume : volume.real U = k * volume.real S := by
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using hTransport (fun _ => (1 : ℝ))
  change (∫ y in U, w (F y) 2) / volume.real U = (∫ x in S, w x 2) / volume.real S
  rw [hTransport (fun x => w x 2), hVolume]
  exact mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero _ hc.ne'))

end DropFormation.Manuscript.AppC.Lemma02RadiusSlab
