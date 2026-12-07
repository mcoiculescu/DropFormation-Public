import DropFormation.Manuscript.AppC.Prop01GraphSurfaceMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Weak lateral pairing under the graph pullback

For angular trace representatives the graph surface density transfers to
the traction. The identity applies to square-integrable traces through
the bounded change of surface measure.
-/

namespace DropFormation.Manuscript.AppC.Prop01GraphWeakWall

open Filter MeasureTheory
open Prop01GraphBoundary Prop01GraphSurfaceMeasure
open scoped ENNReal InnerProductSpace

noncomputable section

def physicalWallLoad (R e : ℝ) (h : ℝ → ℝ) (p : ℝ × ℝ) : Cartesian :=
  (-graphCurvature h p.2) • wallNormal h p.1 p.2 - stretchStress R e (wallNormal h p.1 p.2)

/-- Angular representatives that are equal almost everywhere on the graph
give the same physical and pulled wall pairing. -/
theorem integral_weakWallPairing_pullback {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ}
    (hc : ContDiff ℝ 1 h) (hh : ∀ z, 0 ≤ h z) (e : ℝ)
    {phys ref : ℝ × ℝ → Cartesian} (hTrace : phys =ᵐ[graphWallMeasure h] ref) :
    (∫ p, ⟪physicalWallLoad R e h p, phys p⟫_ℝ ∂graphWallMeasure h) =
      ∫ p, ⟪wallLoad R e h p.1 p.2, ref p⟫_ℝ ∂referenceWallMeasure R := by
  let c (p : ℝ × ℝ) := h p.2 * normalFactor h p.2 / R
  have hN : Continuous (normalFactor h) :=
    (continuous_const.add (hc.continuous_deriv_one.pow 2)).sqrt
  have hC : Continuous c := ((hc.continuous.mul hN).div_const R).comp continuous_snd
  have hd : Measurable (fun p => ENNReal.ofReal (c p)) := hC.measurable.ennreal_ofReal
  have hNonneg (p : ℝ × ℝ) : 0 ≤ c p := div_nonneg
    (mul_nonneg (hh p.2) (normalFactor_pos h p.2).le) hR.le
  calc
    _ = ∫ p, ⟪physicalWallLoad R e h p, ref p⟫_ℝ ∂graphWallMeasure h :=
      integral_congr_ae (hTrace.mono fun p hp => congrArg (fun v => ⟪physicalWallLoad R e h p, v⟫_ℝ) hp)
    _ = ∫ p, ENNReal.toReal (ENNReal.ofReal (c p)) • ⟪physicalWallLoad R e h p, ref p⟫_ℝ
        ∂referenceWallMeasure R := by
      rw [graphWallMeasure_eq_withDensity_reference hR hh]
      exact integral_withDensity_eq_integral_toReal_smul hd
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun p => by
        simp only [ENNReal.toReal_ofReal (hNonneg p), smul_eq_mul, wallLoad, real_inner_smul_left,
          physicalWallLoad, c]

theorem integral_weakWallPairing_traceInclusion {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    {h : ℝ → ℝ} (hc : ContDiff ℝ 1 h) (hh : ∀ z, 0 ≤ h z)
    (hBound : ∀ z, h z * normalFactor h z / R ≤ C) (e : ℝ)
    (v : Lp Cartesian 2 (referenceWallMeasure R)) :
    (∫ p, ⟪physicalWallLoad R e h p, traceSurfaceInclusion hR hC hh hBound v p⟫_ℝ
      ∂graphWallMeasure h) = ∫ p, ⟪wallLoad R e h p.1 p.2, v p⟫_ℝ ∂referenceWallMeasure R :=
  integral_weakWallPairing_pullback hR hc hh e (traceSurfaceInclusion_ae hR hC hh hBound v)

end

end DropFormation.Manuscript.AppC.Prop01GraphWeakWall
