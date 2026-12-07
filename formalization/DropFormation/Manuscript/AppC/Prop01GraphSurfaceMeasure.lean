import DropFormation.Manuscript.AppA.Lemma03SurfaceTrace
import DropFormation.Manuscript.AppC.Prop01GraphBoundary

/-!
# Angular surface measures for the graph trace

The two wall traces use a common angular and axial parameter space. The
factor `h N / R` changes the reference wall measure to the graph measure.
-/

namespace DropFormation.Manuscript.AppC.Prop01GraphSurfaceMeasure

open MeasureTheory Set
open Prop01GraphBoundary
open scoped ENNReal

noncomputable section

def wallParameters : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))).prod volume

def graphWallMeasure (h : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  wallParameters.withDensity fun p => ENNReal.ofReal (wallDensity h p.1 p.2)

def referenceWallMeasure (R : ℝ) : Measure (ℝ × ℝ) := ENNReal.ofReal R • wallParameters

theorem graphWallMeasure_const {R : ℝ} (hR : 0 ≤ R) :
    graphWallMeasure (fun _ => R) = referenceWallMeasure R := by
  have hd (p : ℝ × ℝ) : wallDensity (fun _ => R) p.1 p.2 = R := by
    rw [wallDensity_eq hR p.1]
    simp [normalFactor]
  simp only [graphWallMeasure, referenceWallMeasure, hd, withDensity_const]

theorem graphWallMeasure_eq_withDensity_reference {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ}
    (hh : ∀ z, 0 ≤ h z) : graphWallMeasure h =
      (referenceWallMeasure R).withDensity fun p => ENNReal.ofReal (h p.2 * normalFactor h p.2 / R) := by
  rw [referenceWallMeasure, withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  unfold graphWallMeasure
  apply congrArg (fun f => wallParameters.withDensity f)
  funext p
  change ENNReal.ofReal (wallDensity h p.1 p.2) =
    ENNReal.ofReal R * ENNReal.ofReal (h p.2 * normalFactor h p.2 / R)
  rw [← ENNReal.ofReal_mul hR.le, wallDensity_eq (hh p.2) p.1, mul_comm R,
    div_mul_cancel₀ _ hR.ne']

/-- Upper control of the trace density in the reference angular measure. -/
theorem graphWallMeasure_le {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) {h : ℝ → ℝ}
    (hh : ∀ z, 0 ≤ h z) (hBound : ∀ z, h z * normalFactor h z / R ≤ C) :
    graphWallMeasure h ≤ ENNReal.ofReal C • referenceWallMeasure R := by
  rw [referenceWallMeasure, smul_smul, ← ENNReal.ofReal_mul hC, ← withDensity_const]
  exact withDensity_mono (Filter.Eventually.of_forall fun p => ENNReal.ofReal_le_ofReal (by
    rw [wallDensity_eq (hh p.2) p.1]
    exact (div_le_iff₀ hR).1 (hBound p.2)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Transfer an angular trace to the graph wall measure without changing its values. -/
def traceSurfaceInclusion {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) {h : ℝ → ℝ}
    (hh : ∀ z, 0 ≤ h z) (hBound : ∀ z, h z * normalFactor h z / R ≤ C) :
    Lp E 2 (referenceWallMeasure R) →L[ℝ] Lp E 2 (graphWallMeasure h) :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (graphWallMeasure_le hR hC hh hBound)

theorem traceSurfaceInclusion_ae {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) {h : ℝ → ℝ}
    (hh : ∀ z, 0 ≤ h z) (hBound : ∀ z, h z * normalFactor h z / R ≤ C)
    (v : Lp E 2 (referenceWallMeasure R)) :
    traceSurfaceInclusion hR hC hh hBound v =ᵐ[graphWallMeasure h] v :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (graphWallMeasure_le hR hC hh hBound) v

theorem traceSurfaceInclusion_opNorm_le {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) {h : ℝ → ℝ}
    (hh : ∀ z, 0 ≤ h z) (hBound : ∀ z, h z * normalFactor h z / R ≤ C) :
    ‖traceSurfaceInclusion (E := E) hR hC hh hBound‖ ≤ Real.sqrt C := by
  rw [Real.sqrt_eq_rpow]
  unfold traceSurfaceInclusion
  have h := Lp.norm_LpToLpOfMeasureLeSMul_le (E := E) (p := 2)
    ENNReal.ofReal_ne_top (graphWallMeasure_le hR hC hh hBound)
  simpa only [ENNReal.toReal_ofReal hC, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat] using h

end

end DropFormation.Manuscript.AppC.Prop01GraphSurfaceMeasure
