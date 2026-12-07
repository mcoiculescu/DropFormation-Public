import DropFormation.Manuscript.AppC.Lemma03PhysicalCapillaryLoad
import DropFormation.Manuscript.AppC.Lemma03PhysicalWeakSolution

/-!
# The capillary perturbation energy estimate

The compact residual wall traction is the only load. Its axial resultant
vanishes and its square-integrable norm has the square-root support-length
bound, giving the power (3/2) in the energy estimate.
-/

namespace DropFormation.Manuscript.AppC.Lemma03CapillaryEnergy

open MeasureTheory Set
open AppA.Lemma02ZeroTrace (ScalarLp divergenceLp)
open AppA.Lemma03PhysicalGradient (cartesianFrobenius)
open AppB.ScreenedPressureSlab (unitSlab)
open Lemma03GlobalKorn Lemma03InvariantPressure Lemma03PhysicalCapillaryLoad
open Lemma03PhysicalEnergyExistence Lemma03PhysicalWallLoad Lemma03PhysicalWeakSolution
open Lemma03StrainHilbert (Columns columns)
open Lemma03StrainRange Lemma03SymmetricDivergenceLift
open Prop01GraphChange (graphTube)
open scoped ENNReal InnerProductSpace

noncomputable section

theorem exists_capillary_perturbation_energy : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {M δ : ℝ} (T : ℝ), 1 ≤ M → ∀ {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
      (hFinite : volume (unitSlab h 1) < ⊤),
      (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
    (∀ z, |deriv h z| ≤ 1 / 40) → (∀ z, |h z * deriv (deriv h) z| ≤ 1 / 40) →
    (∀ z, |h z - 1| ≤ δ ∧ |deriv h z| ≤ δ ∧ |deriv (deriv h) z| ≤ δ) →
    (∀ z ∉ Icc (-M) M, h z = 1) →
    ∃ u : TubeRep h hh.continuous hFinite, ∃ p : invariantScalars hh.continuous,
      divergenceLp (graphTube h) u.gradient = 0 ∧
      (∀ v : TubeRep h hh.continuous hFinite,
        2 * ⟪strainCoordinates (graphTube h) u.gradient, strainCoordinates (graphTube h) v.gradient⟫_ℝ -
          ⟪(p : ScalarLp (graphTube h)), divergenceLp (graphTube h) v.gradient⟫_ℝ =
          ∫ q, ⟪physicalCapillaryLoad T h q, radialTraceValue (wallJetOfRep v M) q⟫_ℝ
            ∂wallCutMeasure h (Icc (-M) M)) ∧
      (∫ q, physicalCapillaryLoad T h q 2 ∂wallCutMeasure h (Icc (-M) M)) = 0 ∧
      ‖strainCoordinates (graphTube h) u.gradient‖ ≤
        C * ((1 + M) * Real.sqrt (1 + M)) * (1 + |T|) * δ := by
  obtain ⟨A, hA, hSolve⟩ := exists_physical_weak_energy_solution
  let B := 6 * Real.sqrt (12 * Real.pi)
  let K := ‖columns‖ * ‖cartesianFrobenius.symm.toContinuousLinearMap‖
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K * A * B, by positivity, ?_⟩
  intro M δ T hM h hh hFinite hRadius hSlope hCurve hδ hFlat
  have hM₀ : 0 ≤ M := by linarith
  have hδ₀ : 0 ≤ δ := (abs_nonneg _).trans (hδ 0).1
  have hPos (z : ℝ) : 0 < h z := by linarith only [(hRadius z).1]
  have hL := memLp_physicalCapillaryLoad T hM₀ hh hRadius hSlope hδ
  let g : WallLp h M := hL.toLp (physicalCapillaryLoad T h)
  obtain ⟨u, p, hu, hWeak, hEnergy⟩ := hSolve hh hRadius hSlope hCurve hFinite hM 0 g 0 0
  have hForce := integral_physicalCapillaryLoad_axial_zero T hM₀ hh hPos hFlat
  refine ⟨u, p, hu, fun v => ?_, hForce, ?_⟩
  · have hPair : (∫ q, ⟪g q, radialTraceValue (wallJetOfRep v M) q⟫_ℝ
        ∂wallCutMeasure h (Icc (-M) M)) =
        ∫ q, ⟪physicalCapillaryLoad T h q, radialTraceValue (wallJetOfRep v M) q⟫_ℝ
          ∂wallCutMeasure h (Icc (-M) M) := by
      apply integral_congr_ae
      exact hL.coeFn_toLp.mono fun q hq => congrArg (fun w => ⟪w, radialTraceValue (wallJetOfRep v M) q⟫_ℝ) hq
    simpa only [inner_zero_left, zero_add, sub_zero, hPair] using hWeak v
  · have hGrad : ‖columns.compLpL 2 (volume.restrict (graphTube h)) u.gradient‖ ≤ A * ((1 + M) * ‖g‖) := by
      refine (le_add_of_nonneg_right (norm_nonneg p)).trans ?_
      simpa only [norm_zero, zero_add, add_zero] using hEnergy
    have hG : ‖g‖ ≤ B * Real.sqrt M * (1 + |T|) * δ :=
      norm_physicalCapillaryLoad_toLp_le T hM₀ hRadius hSlope hδ hL
    have hSqrt : Real.sqrt M ≤ Real.sqrt (1 + M) := Real.sqrt_le_sqrt (by linarith)
    have hG' : ‖g‖ ≤ B * Real.sqrt (1 + M) * (1 + |T|) * δ :=
      hG.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hSqrt hB) (by positivity)) hδ₀)
    calc
      _ ≤ K * ‖columns.compLpL 2 (volume.restrict (graphTube h)) u.gradient‖ :=
        norm_strainCoordinates_le_gradientCoordinates (graphTube h) u.gradient
      _ ≤ K * (A * ((1 + M) * ‖g‖)) := mul_le_mul_of_nonneg_left hGrad hK
      _ ≤ K * (A * ((1 + M) * (B * Real.sqrt (1 + M) * (1 + |T|) * δ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG' (by linarith)) hA) hK
      _ = _ := by ring

end

end DropFormation.Manuscript.AppC.Lemma03CapillaryEnergy
