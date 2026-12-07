import DropFormation.Manuscript.AppC.Lemma02PhysicalKornGradient
import DropFormation.Manuscript.AppC.Lemma03KornSymmetry

/-!
# The physical Korn estimates for the infinite tube

The normalized slab Korn theorem applies to the actual local weak jets of
each energy representative. The same constant works on every translated
radius slab and therefore in the global bounds.
-/

namespace DropFormation.Manuscript.AppC.Lemma03KornAssembly

open MeasureTheory
open AppB.Lemma01MeanSubtraction (axialUnit)
open AppB.ScreenedPressureSlab (unitSlab)
open Lemma02EnergyGeometry Lemma02RadiusSlab Lemma02Stress
open Lemma03GlobalKorn Lemma03KornSymmetry
open scoped ENNReal

noncomputable section

theorem exists_physicalSlabKornEstimates : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (h : ℝ → ℝ) (hh : ContDiff ℝ 2 h) (hFinite : volume (unitSlab h 1) < ∞),
      (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) → (∀ z, |deriv h z| ≤ 1 / 40) →
      (∀ z, |h z * deriv (deriv h) z| ≤ 1 / 40) → SlabKornEstimates hh.continuous hFinite B := by
  obtain ⟨B, hB, hKorn⟩ := exists_uniform_physical_radiusSlab_Korn_bounds
  refine ⟨B, hB, fun h hh hFinite hHeight hSlope hCurve => ?_⟩
  have hInput (u : TubeRep h hh.continuous hFinite) (c : ℝ) :
      ∃ m : ℝ, IntegrableOn (fun x => ‖u.velocity x - m • axialUnit‖ ^ 2) (radiusSlab h c) ∧
        (∫ x in radiusSlab h c, ‖u.velocity x - m • axialUnit‖ ^ 2) ≤
          B * (∫ x in radiusSlab h c, strainDensity (u.gradient x)) ∧
        IntegrableOn (fun x => gradientDensity (u.gradient x)) (radiusSlab h c) ∧
        (∫ x in radiusSlab h c, gradientDensity (u.gradient x)) ≤
          B * (∫ x in radiusSlab h c, strainDensity (u.gradient x)) := by
    obtain ⟨hu, hA, hWeak, hRot, hNoSwirl⟩ := energyRep_radiusSlab_inputs (fun z => (hHeight z).2) u c
    exact hKorn h c hh hHeight hSlope hCurve u.velocity u.gradient hu hA hWeak hRot hNoSwirl
  refine ⟨fun u c => ?_, fun u c => ?_⟩
  · obtain ⟨m, hInt, hVel, _, _⟩ := hInput u c
    exact ⟨m, hInt, hVel⟩
  · obtain ⟨_, _, _, _, hGrad⟩ := hInput u c
    exact hGrad

end

end DropFormation.Manuscript.AppC.Lemma03KornAssembly
