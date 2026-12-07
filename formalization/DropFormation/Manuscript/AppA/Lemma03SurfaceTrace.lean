import DropFormation.Manuscript.AppA.Lemma03GraphChart
import DropFormation.Manuscript.AppA.Lemma03TraceCompletion

/-!
The boundary Jacobian transports the collar trace to the graph surface
measure in Lemma A.3.
-/

open MeasureTheory
open scoped ENNReal

namespace DropFormation.Manuscript.AppA.Lemma03SurfaceTrace

open Lemma03GraphChart Lemma03TraceCompletion

variable {X F E : Type*} [MeasurableSpace X]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup E]
variable (μ : Measure X) (grad : X → E) {M : ℝ}
variable (hM : 0 ≤ M) (hgrad : ∀ x, ‖grad x‖ ≤ M)

/-- The same boundary function, measured with the graph surface density. -/
noncomputable def surfaceInclusion :
    Lp F 2 μ →L[ℝ] Lp F 2 (graphSurfaceMeasure μ grad) :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (graphSurfaceMeasure_le μ grad hM hgrad)

theorem surfaceInclusion_ae (v : Lp F 2 μ) :
    surfaceInclusion μ grad hM hgrad v =ᵐ[graphSurfaceMeasure μ grad] v :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (graphSurfaceMeasure_le μ grad hM hgrad) v

theorem surfaceInclusion_opNorm_le :
    ‖surfaceInclusion (F := F) μ grad hM hgrad‖ ≤ Real.sqrt (Real.sqrt (1 + M ^ 2)) := by
  calc
    _ ≤ Real.sqrt (1 + M ^ 2) ^ ((1 : ℝ) / 2) := by
      unfold surfaceInclusion
      have h := Lp.norm_LpToLpOfMeasureLeSMul_le (E := F) (p := 2)
        ENNReal.ofReal_ne_top (graphSurfaceMeasure_le μ grad hM hgrad)
      simpa only [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_div,
        ENNReal.toReal_one, ENNReal.toReal_ofNat] using h
    _ = _ := (Real.sqrt_eq_rpow _).symm

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [OpensMeasurableSpace X]
variable [CompleteSpace F] [IsFiniteMeasureOnCompacts μ] [SFinite μ] [SecondCountableTopology X]

/-- The bounded trace with the graph surface density in its target. -/
noncomputable def surfaceTrace {L : ℝ} (hL : 0 ≤ L) :
    collarCompletion (F := F) μ L →L[ℝ] Lp F 2 (graphSurfaceMeasure μ grad) :=
  (surfaceInclusion μ grad hM hgrad).comp (traceOnCompletion μ L hL)

theorem surfaceTrace_agrees {L : ℝ} (hL : 0 ≤ L) (v : regularFields (X := X) (F := F) L) :
    surfaceTrace μ grad hM hgrad hL (intoCompletion μ L v) =ᵐ[graphSurfaceMeasure μ grad]
      fun x => v.1.1 (x, 0) := by
  change surfaceInclusion μ grad hM hgrad (traceOnCompletion μ L hL (intoCompletion μ L v)) =ᵐ[_] _
  rw [traceOnCompletion_agrees]
  refine (surfaceInclusion_ae μ grad hM hgrad _).trans ?_
  apply (Measure.absolutelyContinuous_of_le_smul (graphSurfaceMeasure_le μ grad hM hgrad)).ae_eq
  exact regularTrace_ae μ L hL v

theorem surfaceTrace_sq_le {L : ℝ} (hL : 0 ≤ L) (u : collarCompletion (F := F) μ L) :
    ‖surfaceTrace μ grad hM hgrad hL u‖ ^ 2 ≤
      2 * Real.sqrt (1 + M ^ 2) * ‖u.1.1‖ * ‖u.1.2‖ := by
  let b := Real.sqrt (1 + M ^ 2)
  let T := traceOnCompletion μ L hL u
  have h₁ := (surfaceInclusion (F := F) μ grad hM hgrad).le_opNorm T
  have h₂ := mul_le_mul_of_nonneg_right
    (surfaceInclusion_opNorm_le (F := F) μ grad hM hgrad) (norm_nonneg T)
  have hBound : ‖surfaceTrace μ grad hM hgrad hL u‖ ≤ Real.sqrt b * ‖T‖ := h₁.trans h₂
  calc
    _ ≤ (Real.sqrt b * ‖T‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2 hBound
    _ = b * ‖T‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
    _ ≤ b * (2 * ‖u.1.1‖ * ‖u.1.2‖) :=
      mul_le_mul_of_nonneg_left (traceOnCompletion_sq_le μ L hL u) (Real.sqrt_nonneg _)
    _ = _ := by unfold b; ring

end DropFormation.Manuscript.AppA.Lemma03SurfaceTrace
