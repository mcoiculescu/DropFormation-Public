import DropFormation.Manuscript.AppC.Lemma03BoundedMixedSolve
import DropFormation.Manuscript.AppC.Lemma03DivergenceInvariance
import DropFormation.Manuscript.AppC.Lemma03GlobalKorn
import DropFormation.Manuscript.AppC.Lemma03SymmetricDivergenceLift
import DropFormation.Manuscript.AppC.Prop01GraphSurfaceMeasure

/-!
# The energy estimate on the physical tube

Use the global Korn bounds and the invariant divergence lift on the
physical strain space. This assembly takes the bounded wall observation
as its remaining trace input and keeps all constants independent of the
height and the support length.
-/

namespace DropFormation.Manuscript.AppC.Lemma03PhysicalEnergyExistence

open MeasureTheory Set
open AppA.Lemma02ZeroTrace (ScalarLp divergenceLp)
open AppB.ScreenedPressureSlab (unitSlab)
open Lemma03BoundedMixedSolve Lemma03DivergenceInvariance Lemma03GlobalKorn
open Lemma03InvariantPressure Lemma03PhysicalStrainSpace Lemma03StrainRange
open Lemma03StrainHilbert (Columns columns)
open Lemma03SymmetricDivergenceLift Lemma03VariationalInverse
open Prop01GraphChange (graphTube)
open Prop01GraphSurfaceMeasure (graphWallMeasure)
open scoped ENNReal InnerProductSpace

noncomputable section

abbrev WallLp (h : ℝ → ℝ) (M : ℝ) :=
  Lp Cartesian 2 ((graphWallMeasure h).restrict {p : ℝ × ℝ | p.2 ∈ Icc (-M) M})

private theorem bound_algebra {A D E₀ P W M nF nG nΨ nd : ℝ}
    (h1M : 0 ≤ 1 + M) (hnF : 0 ≤ nF) (hnG : 0 ≤ nG) (hnΨ : 0 ≤ nΨ) (hnd : 0 ≤ nd)
    (hBodyP : A * W ≤ P) (hFluxP : A * D ≤ P) (hDivP : E₀ ≤ P) :
    A * (W * (1 + M) * (nF + nG) + D * nΨ) + E₀ * nd ≤
      P * ((1 + M) * (nF + nG) + nd + nΨ) := by
  calc
    _ = (A * W) * ((1 + M) * (nF + nG)) + (A * D) * nΨ + E₀ * nd := by ring
    _ ≤ P * ((1 + M) * (nF + nG)) + P * nΨ + P * nd :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right hBodyP (mul_nonneg h1M (add_nonneg hnF hnG)))
        (mul_le_mul_of_nonneg_right hFluxP hnΨ))
        (mul_le_mul_of_nonneg_right hDivP hnd)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem exists_uniform_physical_energy_solution_of_wallObservation {B Cwall : ℝ}
    (hB : 0 ≤ B) (hCwall : 0 ≤ Cwall) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h), (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
      (∀ z, |deriv h z| ≤ 1 / 40) →
    ∀ (hFinite : volume (unitSlab h 1) < ⊤), SlabKornEstimates hh.continuous hFinite B →
    ∀ {M : ℝ}, 1 ≤ M →
    ∀ (wall : TubeStrain h hh.continuous hFinite →L[ℝ] WallLp h M), ‖wall‖ ≤ Cwall * (1 + M) →
    ∀ (F : VelocityLp (window h M)) (G : WallLp h M)
      (Ψ : Lp Columns 2 (volume.restrict (graphTube h))) (d : invariantScalars hh.continuous),
    ∃ u : TubeRep h hh.continuous hFinite, ∃ p : invariantScalars hh.continuous,
      divergenceLp (graphTube h) u.gradient = (d : ScalarLp (graphTube h)) ∧
      (∀ v : TubeRep h hh.continuous hFinite,
        2 * ⟪strainCoordinates (graphTube h) u.gradient, strainCoordinates (graphTube h) v.gradient⟫_ℝ -
          ⟪(p : ScalarLp (graphTube h)), divergenceLp (graphTube h) v.gradient⟫_ℝ =
            ⟪F, (memLp_window v M).toLp v.velocity⟫_ℝ + ⟪G, wall (energyStrain v)⟫_ℝ -
              ⟪Ψ, columns.compLpL 2 (volume.restrict (graphTube h)) v.gradient⟫_ℝ) ∧
      ‖columns.compLpL 2 (volume.restrict (graphTube h)) u.gradient‖ + ‖p‖ ≤
        C * ((1 + M) * (‖F‖ + ‖G‖) + ‖d‖ + ‖Ψ‖) := by
  obtain ⟨K, hK, hLift⟩ := exists_uniform_invariantDivergenceLift
  let D := Real.sqrt (5 * B)
  let W := max (windowVelocityConstant B) Cwall
  let A := D / 2 + 2 * K
  let E₀ := 2 * D * K + 4 * K ^ 2
  let P := max (max (A * W) (A * D)) E₀
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hW : 0 ≤ W := hCwall.trans (le_max_right _ _)
  have hA : 0 ≤ A := add_nonneg (div_nonneg hD (by norm_num)) (mul_nonneg (by norm_num) hK)
  have hE₀ : 0 ≤ E₀ := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD) hK)
    (mul_nonneg (by norm_num) (sq_nonneg K))
  have hP : 0 ≤ P := hE₀.trans (le_max_right _ _)
  refine ⟨P, hP, ?_⟩
  intro h hh hRadius hSlope hFinite hKorn M hM wall hWall F G Ψ d
  let hc := hh.continuous
  have hLo (z : ℝ) : (9 / 10 : ℝ) ≤ h z := (hRadius z).1
  have hUp (z : ℝ) : h z ≤ (11 / 10 : ℝ) := (hRadius z).2
  have hClosed := isClosed_physical_strainSubmodule hLo hUp hB hKorn
  have hDiv := energyDivergence_mem_invariantScalars hc hFinite
  obtain ⟨J, hJ, hJnorm⟩ := hLift hh hRadius hSlope hFinite hDiv
  obtain ⟨gradient, hGrad, hGradRep, hBody⟩ := exists_gradient_and_body_maps hLo hUp hB hKorn
  obtain ⟨bulk, hBulknorm, hBulkRep⟩ := hBody M (by linarith)
  have hOne : 0 ≤ 1 + M := by linarith
  have hBulk' : ‖bulk‖ ≤ W * (1 + M) := hBulknorm.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hOne)
  have hWall' : ‖wall‖ ≤ W * (1 + M) := hWall.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hOne)
  obtain ⟨u, p, hU, hWeak, hBound⟩ := exists_bounded_invariant_energy_solution hc hClosed hDiv J hJ hJnorm
    bulk wall gradient hBulk' hWall' hGrad F G Ψ d
  refine ⟨u, p, hU, fun v => ?_, ?_⟩
  · have hv := hWeak v
    rw [hBulkRep v (energyStrain v) rfl, hGradRep v (energyStrain v) rfl] at hv
    exact hv
  · rw [hGradRep u (energyStrain u) rfl] at hBound
    have hBodyP : A * W ≤ P := (le_max_left _ _).trans (le_max_left _ _)
    have hFluxP : A * D ≤ P := (le_max_right _ _).trans (le_max_left _ _)
    have hDivP : E₀ ≤ P := le_max_right _ _
    exact hBound.trans (bound_algebra hOne (norm_nonneg F) (norm_nonneg G) (norm_nonneg Ψ)
      (norm_nonneg d) hBodyP hFluxP hDivP)

end

end DropFormation.Manuscript.AppC.Lemma03PhysicalEnergyExistence
