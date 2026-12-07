import DropFormation.Manuscript.AppC.Lemma03KornAssembly
import DropFormation.Manuscript.AppC.Lemma03PhysicalEnergyExistence
import DropFormation.Manuscript.AppC.Lemma03PhysicalWallLoad

/-!
# The physical weak energy solution on the infinite tube

The bounded wall observation is the radial trace of the physical weak jet.
The uniform slab Korn estimate gives the actual gradient and bulk bounds,
so the mixed solve yields the gradient and pressure energy estimate.
-/

namespace DropFormation.Manuscript.AppC.Lemma03PhysicalWeakSolution

open MeasureTheory Set
open AppA.Lemma02ZeroTrace (ScalarLp divergenceLp)
open AppB.ScreenedPressureSlab (unitSlab)
open Lemma03GlobalKorn Lemma03InvariantPressure Lemma03KornAssembly
open Lemma03PhysicalEnergyExistence Lemma03PhysicalWallLoad
open Lemma03StrainHilbert (Columns columns)
open Lemma03StrainRange Lemma03VariationalInverse
open Prop01GraphChange (graphTube)
open scoped ENNReal InnerProductSpace

noncomputable section

set_option maxHeartbeats 800000 in
theorem exists_physical_weak_energy_solution : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h), (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
      (∀ z, |deriv h z| ≤ 1 / 40) → (∀ z, |h z * deriv (deriv h) z| ≤ 1 / 40) →
    ∀ (hFinite : volume (unitSlab h 1) < ∞) {M : ℝ}, 1 ≤ M →
    ∀ (F : VelocityLp (window h M)) (G : WallLp h M)
      (Ψ : Lp Columns 2 (volume.restrict (graphTube h))) (d : invariantScalars hh.continuous),
    ∃ u : TubeRep h hh.continuous hFinite, ∃ p : invariantScalars hh.continuous,
      divergenceLp (graphTube h) u.gradient = (d : ScalarLp (graphTube h)) ∧
      (∀ v : TubeRep h hh.continuous hFinite,
        2 * ⟪strainCoordinates (graphTube h) u.gradient, strainCoordinates (graphTube h) v.gradient⟫_ℝ -
          ⟪(p : ScalarLp (graphTube h)), divergenceLp (graphTube h) v.gradient⟫_ℝ =
            ⟪F, (memLp_window v M).toLp v.velocity⟫_ℝ +
              (∫ q, ⟪G q, radialTraceValue (wallJetOfRep v M) q⟫_ℝ ∂wallCutMeasure h (Icc (-M) M)) -
              ⟪Ψ, columns.compLpL 2 (volume.restrict (graphTube h)) v.gradient⟫_ℝ) ∧
      ‖columns.compLpL 2 (volume.restrict (graphTube h)) u.gradient‖ + ‖p‖ ≤
        C * ((1 + M) * (‖F‖ + ‖G‖) + ‖d‖ + ‖Ψ‖) := by
  obtain ⟨B, hB, hKorn⟩ := exists_physicalSlabKornEstimates
  obtain ⟨C, hC, hSolve⟩ := exists_uniform_physical_energy_solution_of_wallObservation hB
    (wallObservationConstant_nonneg B)
  refine ⟨C, hC, ?_⟩
  intro h hh hRadius hSlope hCurve hFinite M hM F G Ψ d
  have hh₁ : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hLo (z : ℝ) : (9 / 10 : ℝ) ≤ h z := (hRadius z).1
  have hUp (z : ℝ) : h z ≤ (11 / 10 : ℝ) := (hRadius z).2
  have hK := hKorn h hh hFinite hRadius hSlope hCurve
  obtain ⟨wall, hWall, hTrace⟩ := exists_wallMap_of_strain hh₁ hLo hUp hSlope hB hK M (by linarith)
  let wall' : TubeStrain h hh₁.continuous hFinite →L[ℝ] WallLp h M := wall
  have hWall' : ‖wall'‖ ≤ wallObservationConstant B * (1 + M) := hWall
  obtain ⟨u, p, hU, hWeak, hBound⟩ := hSolve hh₁ hRadius hSlope hFinite hK hM wall' hWall' F G Ψ d
  refine ⟨u, p, hU, fun v => ?_, hBound⟩
  have hWallPair : ⟪G, wall' (energyStrain v)⟫_ℝ =
      ∫ q, ⟪G q, radialTraceValue (wallJetOfRep v M) q⟫_ℝ ∂wallCutMeasure h (Icc (-M) M) := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    exact (hTrace v (energyStrain v) rfl).mono fun q hq => congrArg (fun w => ⟪G q, w⟫_ℝ) hq
  rw [← hWallPair]
  exact hWeak v

end

end DropFormation.Manuscript.AppC.Lemma03PhysicalWeakSolution
