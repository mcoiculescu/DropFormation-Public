import DropFormation.Manuscript.AppA.Lemma01Dilation
import DropFormation.Manuscript.AppC.Lemma02RadiusNormalization
import DropFormation.Manuscript.AppC.Lemma02Stress
import DropFormation.Manuscript.S08.ParameterDilation

/-!
# Scaling the local Korn velocity estimate
-/

open MeasureTheory Set

namespace DropFormation.Manuscript.AppC.Lemma02RadiusSlab

open AppA.Lemma01Dilation AppB.ScreenedPressureSlab Lemma02EnergyGeometry
open Lemma02Stress S08.ParameterDilation

/-- Integrating a pullback on the normalized domain multiplies the physical integral by the inverse volume scale. -/
theorem integral_dilation_on {Ω : Set Cartesian} (hΩ : MeasurableSet Ω)
    (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ) (f : Cartesian → ℝ) :
    (∫ y in normalizedDomain c ρ hρ.ne' Ω, f (dilation c ρ hρ.ne' y)) =
      (ρ ^ 3)⁻¹ * ∫ x in Ω, f x := by
  let F := dilation c ρ hρ.ne'
  let U := normalizedDomain c ρ hρ.ne' Ω
  have hU : MeasurableSet U := F.continuous.measurable hΩ
  have hInd : U.indicator (fun y => f (F y)) = fun y => Ω.indicator f (F y) := by
    funext y
    by_cases hy : F y ∈ Ω
    · exact (indicator_of_mem (show y ∈ U from hy) _).trans (indicator_of_mem hy _).symm
    · exact (indicator_of_notMem (show y ∉ U from hy) _).trans (indicator_of_notMem hy _).symm
  change (∫ y in U, f (F y)) = _
  rw [← integral_indicator hU, hInd, integral_comp_dilation c hρ (Ω.indicator f),
    integral_indicator hΩ, smul_eq_mul]

theorem strainDensity_smul (ρ : ℝ) (A : Cartesian →L[ℝ] Cartesian) :
    strainDensity (ρ • A) = ρ ^ 2 * strainDensity A := by
  simp only [strainDensity, gradientDensity, strain_smul, smul_apply, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, Finset.mul_sum]

/-- Dilating from the normalized local slab multiplies the squared velocity-to-strain
inequality by the square of the slab radius. -/
theorem normalized_Korn_velocity_to_physical {h : ℝ → ℝ} (hh : Measurable h) {c : ℝ}
    (hc : 0 < h c) {w : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    {m K : ℝ}
    (hNormalized :
      let F := dilation (axialShift c) (h c) hc.ne'
      (∫ y in unitSlab (normalizedHeight h c) 1, ‖w (F y) - m • EuclideanSpace.single 2 1‖ ^ 2) ≤
        K * (∫ y in unitSlab (normalizedHeight h c) 1, strainDensity (h c • A (F y)))) :
    (∫ x in radiusSlab h c, ‖w x - m • EuclideanSpace.single 2 1‖ ^ 2) ≤
      K * (h c) ^ 2 * (∫ x in radiusSlab h c, strainDensity (A x)) := by
  let S := radiusSlab h c
  let ρ := h c
  let F := dilation (axialShift c) ρ hc.ne'
  let U := unitSlab (normalizedHeight h c) 1
  let V (x : Cartesian) := ‖w x - m • EuclideanSpace.single 2 1‖ ^ 2
  let E (x : Cartesian) := strainDensity (A x)
  have hS : MeasurableSet S := Lemma02RampCancellation.measurableSet_rampSlab hh measurableSet_Ioo
  have hTransport (f : Cartesian → ℝ) : (∫ y in U, f (F y)) = (ρ ^ 3)⁻¹ * ∫ x in S, f x := by
    change (∫ y in unitSlab (normalizedHeight h c) 1, f (F y)) = _
    rw [← normalizedDomain_radiusSlab hc]
    exact integral_dilation_on hS (axialShift c) hc f
  have hTransportStrain : (∫ y in U, strainDensity (ρ • A (F y))) =
      ρ ^ 2 * ((ρ ^ 3)⁻¹ * ∫ x in S, E x) := by
    simp only [strainDensity_smul, integral_const_mul]
    change ρ ^ 2 * (∫ y in U, E (F y)) = _
    rw [hTransport E]
  change (∫ y in U, V (F y)) ≤ K * (∫ y in U, strainDensity (ρ • A (F y))) at hNormalized
  rw [hTransport V, hTransportStrain] at hNormalized
  have hScaled := mul_le_mul_of_nonneg_left hNormalized (pow_nonneg hc.le 3)
  have hCancel : ρ ^ 3 * (ρ ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hc.ne')
  change (∫ x in S, V x) ≤ K * ρ ^ 2 * ∫ x in S, E x
  calc
    _ = ρ ^ 3 * ((ρ ^ 3)⁻¹ * ∫ x in S, V x) := by rw [← mul_assoc, hCancel, one_mul]
    _ ≤ ρ ^ 3 * (K * (ρ ^ 2 * ((ρ ^ 3)⁻¹ * ∫ x in S, E x))) := hScaled
    _ = (ρ ^ 3 * (ρ ^ 3)⁻¹) * (K * ρ ^ 2 * ∫ x in S, E x) := by ring
    _ = _ := by rw [hCancel, one_mul]

end DropFormation.Manuscript.AppC.Lemma02RadiusSlab
