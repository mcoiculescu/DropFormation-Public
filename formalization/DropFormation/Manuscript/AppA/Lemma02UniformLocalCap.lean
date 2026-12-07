import DropFormation.Manuscript.AppA.Lemma02DivergenceAdapter
import DropFormation.Manuscript.AppA.Lemma02FrobeniusKornNorm
import DropFormation.Manuscript.AppA.Lemma02LocalCapTest
import DropFormation.Manuscript.AppA.Lemma02LocalPiolaCommute
import DropFormation.Manuscript.AppA.Lemma02LocalPiolaUniform
import DropFormation.Manuscript.AppA.Lemma02RigidOrthogonality

/-!
A uniform first Korn constant on the images of a fixed convex cap under
local C² diffeomorphisms. The reference divergence inverse and the
integral-one test density are transported with the same geometric bounds.
-/

open Bornology MeasureTheory Set

namespace DropFormation.Manuscript.AppA.Lemma02UniformLocalCap

open Lemma01DivergenceInverse Lemma01LiftExtension Lemma01MeanZeroInverse
open Lemma01PiolaCommute Lemma01SmoothJetDensity Lemma01ZeroTraceGraph
open Lemma02DivergenceAdapter Lemma02FrobeniusKornNorm Lemma02LocalCapTest
open Lemma02LocalChartJacobian Lemma02LocalPiolaCommute Lemma02LocalPiolaGraph
open Lemma02LocalPiolaTest Lemma02LocalPiolaUniform Lemma02WeakH1Closed
open Lemma02RigidOrthogonality (strainProjection)
open Lemma02WeakKorn Lemma02ZeroTrace

set_option maxHeartbeats 1800000 in
/-- The local Piola transport preserves the zero-trace lift with a uniform bound. -/
theorem localChart_divergenceLift (F : OpenPartialHomeomorph Cartesian Cartesian)
    [IsFiniteMeasure (volume.restrict F.target)]
    {U : Set Cartesian} (hSource : F.source = U) (hFiniteSource : IsBounded U)
    (hF : ContDiffOn ℝ 2 F F.source) (hI : ContDiffOn ℝ 1 F.symm F.target)
    {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ x ∈ F.source, localJacobian F x ≤ M ∧ ‖localPiolaCoefficient F x‖ ≤ M ∧
      ‖fderiv ℝ (localPiolaCoefficient F) x‖ ≤ M ∧ ‖fderiv ℝ F.symm (F x)‖ ≤ M)
    (B : meanZeroL2 U hFiniteSource →L[ℝ] zeroTraceGraph U)
    (hB : ∀ q, restrictedDivergence U (B q) = (q : Lp ℝ 2 (volume.restrict U))) :
    HasZeroTraceDivergenceLift F.target
      (Real.sqrt (3 * (M ^ 3 + 2 * M ^ 5)) * (‖B‖ * Real.sqrt M)) := by
  subst U
  let P := localChartPullDensityLp F (hF.of_le (by norm_num)) F.image_source_eq_target hM
    (fun x hx => (hBound x hx).1)
  let T := localPushVelocityGraph F hF hI
  intro q hq
  have hp : P q ∈ meanZeroL2 F.source hFiniteSource := by
    apply (mem_meanZeroL2_iff hFiniteSource (P q)).2
    exact (integral_localChartPullDensityLp F (hF.of_le (by norm_num)) F.image_source_eq_target hM
      (fun x hx => (hBound x hx).1) q).trans hq
  let q₀ : meanZeroL2 F.source hFiniteSource := ⟨P q, hp⟩
  let w := T (B q₀)
  have hDiv : restrictedDivergence F.target w = q := by
    apply injective_localChartPullDensityLp F (hF.of_le (by norm_num)) F.image_source_eq_target hM
      (fun x hx => (hBound x hx).1)
    exact (localChartPullDensityLp_restrictedDivergence_pushVelocityGraph F hF hI hM hBound
      (B q₀)).trans (hB q₀)
  refine ⟨operatorGradientOn F.target w,
    operatorGradientOn_mem_closure_smoothTestGradients F.open_target w,
    (divergenceLp_operatorGradientOn_eq_restriction w).trans hDiv, ?_⟩
  have hP : ‖q₀‖ ≤ Real.sqrt M * ‖q‖ :=
    norm_localChartPullDensityLp_le F (hF.of_le (by norm_num)) F.image_source_eq_target hM
      (fun x hx => (hBound x hx).1) q
  have hT := norm_localPushVelocityGraph_le F hF hI hM hBound
  have hGrad : ‖operatorGradientOn F.target w‖ ≤ ‖gradientComponent F.target w‖ :=
    norm_operatorGradientOn_le F.target (w : SobolevJet)
  calc
    ‖operatorGradientOn F.target w‖ ≤ ‖w‖ := hGrad.trans (norm_jetGradient_le w)
    _ ≤ ‖T‖ * ‖B q₀‖ := T.le_opNorm _
    _ ≤ Real.sqrt (3 * (M ^ 3 + 2 * M ^ 5)) * (‖B‖ * (Real.sqrt M * ‖q‖)) :=
      mul_le_mul hT ((B.le_opNorm q₀).trans
        (mul_le_mul_of_nonneg_left hP (norm_nonneg B))) (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 1800000 in
/-- The constant is uniform for all local charts of one bounded open convex cap. -/
theorem exists_uniform_physical_firstKorn_localCap {U : Set Cartesian}
    (hU : IsOpen U) (hUb : IsBounded U) (hUne : U.Nonempty) (hConv : Convex ℝ U)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (F : OpenPartialHomeomorph Cartesian Cartesian),
      F.source = U → ContDiffOn ℝ 2 F F.source → ContDiffOn ℝ 2 F.symm F.target →
      (∀ x ∈ F.source, ‖fderiv ℝ F x‖ ≤ R ∧ ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ R) →
      (∀ y ∈ F.target, ‖fderiv ℝ F.symm y‖ ≤ R ∧ ‖fderiv ℝ (fderiv ℝ F.symm) y‖ ≤ R) →
      ∀ v : VelocityJets F.target,
        physicalH1Norm v ≤ C * (frobeniusL2Norm (strainProjection F.target v) + ‖v.val.1‖) := by
  obtain ⟨B, hB⟩ := exists_convex_meanZeroDivergenceLift hU hUb hUne hConv
  obtain ⟨M, hM, hCoeff⟩ := exists_uniform_localPiola_bounds R hR
  let K := Real.sqrt (3 * (M ^ 3 + 2 * M ^ 5)) * (‖B‖ * Real.sqrt M)
  have hK : 0 ≤ K :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (norm_nonneg B) (Real.sqrt_nonneg _))
  obtain ⟨C, hC, hKorn⟩ := exists_uniform_weak_korn_local_chart hU hUb hUne hK hR
  refine ⟨2 * C, mul_pos (by norm_num) hC, ?_⟩
  intro F hSource hF hI hForward hBackward v
  have hBound := hCoeff F hF hI hForward hBackward
  have hVolume := localChart_target_volume_le F (hF.of_le (by norm_num))
    (fun x hx => (hBound x hx).1)
  rw [hSource] at hVolume
  let _ : IsFiniteMeasure (volume.restrict F.target) := isFiniteMeasure_restrict.mpr
    ((hVolume.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hUb.measure_lt_top)).ne)
  have hLift : HasZeroTraceDivergenceLift F.target K :=
    localChart_divergenceLift F hSource hUb hF (hI.of_le (by norm_num)) hM hBound B hB
  have hEstimate : ‖v.val.1‖ + ‖v.val.2‖ ≤ C * (‖strainProjection F.target v‖ + ‖v.val.1‖) := by
    change ‖v.val.1‖ + ‖v.val.2‖ ≤ C * (‖strainLp F.target v.val.2‖ + ‖v.val.1‖)
    simpa only [Lp.toLp_coeFn] using
      hKorn F hSource hF hI hForward hBackward hLift v.property (Lp.memLp v.val.1) (Lp.memLp v.val.2)
  calc
    _ ≤ 2 * (‖v.val.1‖ + ‖v.val.2‖) := physicalH1Norm_le_two_mul_sum v
    _ ≤ 2 * (C * (‖strainProjection F.target v‖ + ‖v.val.1‖)) :=
      mul_le_mul_of_nonneg_left hEstimate (by norm_num)
    _ ≤ 2 * (C * (frobeniusL2Norm (strainProjection F.target v) + ‖v.val.1‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add (operatorL2Norm_le_frobeniusL2Norm _) le_rfl) hC.le) (by norm_num)
    _ = _ := (mul_assoc _ _ _).symm

end DropFormation.Manuscript.AppA.Lemma02UniformLocalCap
