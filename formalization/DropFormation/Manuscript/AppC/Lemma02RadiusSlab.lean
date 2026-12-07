import DropFormation.Manuscript.AppB.ScreenedPressureSlab
import DropFormation.Manuscript.AppC.Lemma02EnergyGeometry

/-!
# Translation of the radius-sized slabs used on the ramps

Translation turns the two local slabs of Lemma C.2 into the unit pressure
slabs of Appendix B. Their fixed quarter-ball of star centres is preserved.
-/

open Set

namespace DropFormation.Manuscript.AppC.Lemma02RadiusSlab

open AppB.ScreenedPressureSlab Lemma02RampCancellation Lemma02EnergyGeometry

noncomputable def axialShift (c : ℝ) : Cartesian := c • EuclideanSpace.single 2 1

private theorem axial_of_shift (c : ℝ) (x : Cartesian) : (axialShift c + x) 2 = c + x 2 := by
  simp [axialShift, PiLp.add_apply, PiLp.smul_apply]

private theorem transverse_of_shift (c : ℝ) (x : Cartesian) :
    transversePart (axialShift c + x) = transversePart x := by
  ext i
  fin_cases i <;> simp [transversePart, axialShift, PiLp.add_apply, PiLp.smul_apply]

/-- The translated pressure slab has the actual radius at its centre as its half-length. -/
theorem radiusSlab_eq_unitSlab_preimage (h : ℝ → ℝ) (c : ℝ) :
    radiusSlab h c = (fun x => axialShift (-c) + x) ⁻¹'
      unitSlab (fun z => h (c + z)) (h c) := by
  ext x
  change (x 2 ∈ Ioo (c - h c) (c + h c) ∧ ‖transversePart x‖ < h (x 2)) ↔
    (|(axialShift (-c) + x) 2| < h c ∧
      ‖transversePart (axialShift (-c) + x)‖ < h (c + (axialShift (-c) + x) 2))
  rw [axial_of_shift, transverse_of_shift, abs_lt, show c + (-c + x 2) = x 2 by ring]
  constructor
  · rintro ⟨hx, hr⟩
    exact ⟨⟨by linarith only [hx.1], by linarith only [hx.2]⟩, hr⟩
  · rintro ⟨hx, hr⟩
    exact ⟨⟨by linarith only [hx.1], by linarith only [hx.2]⟩, hr⟩

theorem starConvex_radiusSlab {h : ℝ → ℝ} {c : ℝ} {y : Cartesian}
    (haLower : (1 / 2 : ℝ) ≤ h c) (haUpper : h c ≤ 3 / 2)
    (hLower : ∀ x ∈ Ioo (c - h c) (c + h c), (9 / 10 : ℝ) ≤ h x)
    (hh : ∀ x ∈ Ioo (c - h c) (c + h c), DifferentiableAt ℝ h x)
    (hSlope : ∀ x ∈ Ioo (c - h c) (c + h c), |deriv h x| ≤ (1 / 40 : ℝ))
    (hy : axialShift (-c) + y ∈ Metric.closedBall (0 : Cartesian) (1 / 4)) :
    StarConvex ℝ y (radiusSlab h c) := by
  let H (z : ℝ) := h (c + z)
  have hI (z : ℝ) (hz : z ∈ Ioo (-(h c)) (h c)) : c + z ∈ Ioo (c - h c) (c + h c) :=
    ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  have hDeriv (z : ℝ) (hz : z ∈ Ioo (-(h c)) (h c)) : HasDerivAt H (deriv h (c + z)) z := by
    have hc : HasDerivAt (fun x : ℝ => c + x) 1 z := (hasDerivAt_id z).const_add c
    exact ((hh (c + z) (hI z hz)).hasDerivAt.comp z hc).congr_deriv (mul_one _)
  have hStar : StarConvex ℝ (axialShift (-c) + y) (unitSlab H (h c)) :=
    starConvex_unitSlab_of_deriv haLower haUpper (fun z hz => hLower (c + z) (hI z hz))
      (fun z hz => (hDeriv z hz).differentiableAt)
      (fun z hz => by rw [(hDeriv z hz).deriv]; exact hSlope (c + z) (hI z hz)) hy
  rw [radiusSlab_eq_unitSlab_preimage]
  exact hStar.preimage_add_right

end DropFormation.Manuscript.AppC.Lemma02RadiusSlab
