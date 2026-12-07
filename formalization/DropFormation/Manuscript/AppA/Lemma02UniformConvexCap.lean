import DropFormation.Manuscript.AppA.Lemma02DivergenceAdapter
import DropFormation.Manuscript.AppA.Lemma02UniformChartKorn
import DropFormation.Manuscript.AppA.Lemma02WeakH1Closed
import DropFormation.Manuscript.AppB.Lemma01UniformPiola
import DropFormation.Manuscript.AppB.Lemma01UniformPiolaGraph

/-!
Uniform first Korn bounds on ambient chart images of a fixed convex cap.
The reference divergence inverse is transported using the same uniform
Piola bounds as the variable-radius slabs.
-/

namespace DropFormation.Manuscript.AppA.Lemma02UniformConvexCap

open Bornology MeasureTheory Set
open Lemma01DivergenceInverse Lemma01Piola Lemma01ZeroTraceGraph
open Lemma02DivergenceAdapter Lemma02UniformChartKorn Lemma02WeakH1Closed
open Lemma02WeakKorn Lemma02ZeroTrace
open AppB.Lemma01UniformPiola AppB.Lemma01UniformPiolaGraph

set_option maxHeartbeats 800000 in
/-- A single first Korn constant controls all images of the fixed convex
cap under ambient C² charts with common derivative bounds in both
directions on the two caps. -/
theorem exists_uniform_firstKorn_convexCap {U : Set Cartesian}
    (hU : IsOpen U) (hUb : IsBounded U) (hUne : U.Nonempty) (hConv : Convex ℝ U)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (F : Cartesian ≃ₜ Cartesian),
      ContDiff ℝ 2 F → ContDiff ℝ 2 F.symm →
      (∀ x ∈ U, ‖fderiv ℝ F x‖ ≤ R ∧ ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ R) →
      (∀ y ∈ F '' U, ‖fderiv ℝ F.symm y‖ ≤ R ∧ ‖fderiv ℝ (fderiv ℝ F.symm) y‖ ≤ R) →
      ∀ v : VelocityJets (F '' U), ‖v.val.1‖ + ‖v.val.2‖ ≤
        C * (‖strainLp (F '' U) v.val.2‖ + ‖v.val.1‖) := by
  let _ : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  have hK : IsCompact (closure U) := hUb.isCompact_closure
  obtain ⟨B, hB⟩ := exists_convex_meanZeroDivergenceLift hU hUb hUne hConv
  obtain ⟨_, _, M, hM, hCoefficients⟩ := exists_uniform_piola_coefficients R hR
  obtain ⟨P, hP, hSmooth⟩ := exists_uniform_pushVelocity_squaredH1 R hR
  let B₀ := Real.sqrt (3 * P) * (‖B‖ * Real.sqrt M)
  have hB₀ : 0 ≤ B₀ :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (norm_nonneg B) (Real.sqrt_nonneg _))
  obtain ⟨C, hC, hKorn⟩ := exists_uniform_weak_korn_chart hU hUb hUne hB₀ hR
  refine ⟨C, hC, ?_⟩
  intro F hF hI hForward hBackward v
  have hI₁ : ContDiff ℝ 1 F.symm := hI.of_le (by norm_num)
  have hImageBound : IsBounded (F '' U) :=
    (hK.image F.continuous).isBounded.subset (image_mono subset_closure)
  let _ : IsFiniteMeasure (volume.restrict (F '' U)) :=
    isFiniteMeasure_restrict.mpr hImageBound.measure_lt_top.ne
  have hUpper (x : Cartesian) (hx : x ∈ U) : jacobian F x ≤ M :=
    (hCoefficients F U hF hI hForward hBackward x hx).2.1
  have hPush := norm_pushVelocityGraph_le_of_smooth_bound F hF hI₁ hU.measurableSet hK hUne
    hP (hSmooth F hU.measurableSet hF hI hForward hBackward)
  obtain ⟨B', hSolution, hBound⟩ := exists_cutDomain_meanZeroDivergenceLift_bound F hF hI₁
    hU hUb hK hUne hImageBound hM hUpper hPush B hB
  have hLift : HasZeroTraceDivergenceLift (F '' U) B₀ :=
    hasZeroTraceDivergenceLift_of_restricted_inverse (F.isOpenMap U hU) hImageBound B' hSolution
      fun q => ((norm_jetGradient_le (B' q)).trans (B'.le_opNorm q)).trans
        (mul_le_mul_of_nonneg_right hBound (norm_nonneg _))
  simpa only [Lp.toLp_coeFn] using
    hKorn F hF hI hForward hBackward hLift v.property (Lp.memLp v.val.1) (Lp.memLp v.val.2)

end DropFormation.Manuscript.AppA.Lemma02UniformConvexCap
