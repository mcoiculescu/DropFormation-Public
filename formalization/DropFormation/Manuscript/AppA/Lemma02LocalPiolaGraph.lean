import DropFormation.Manuscript.AppA.Lemma01PiolaGraph
import DropFormation.Manuscript.AppA.Lemma02LocalPiolaBounds

/-!
The local Piola map on the completed zero-trace graph. Compactly
supported tests are transported first, and their norm bound passes to
the closure.
-/

open MeasureTheory Set

namespace DropFormation.Manuscript.AppA.Lemma02LocalPiolaGraph

open Lemma01PiolaGraph Lemma01ZeroTraceGraph
open Lemma02LocalChartJacobian Lemma02LocalPiolaBounds Lemma02LocalPiolaTest

noncomputable section

private theorem integrableOn_sq {E : Type*} [NormedAddCommGroup E]
    {u : Cartesian → E} {Ω : Set Cartesian} (hu : MemLp u 2 (volume.restrict Ω)) :
    IntegrableOn (fun x => ‖u x‖ ^ 2) Ω :=
  (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu

private theorem norm_testEmbedding_sq {Ω : Set Cartesian} (u : zeroTraceTestFields Ω) :
    ‖testEmbedding Ω u‖ ^ 2 = ∫ x in Ω, ‖(u : Cartesian → Cartesian) x‖ ^ 2 +
      ‖gradientEntries u x‖ ^ 2 := by
  change ‖testJet (u : Cartesian → Cartesian) u.property.1 u.property.2.1‖ ^ 2 = _
  rw [testJet_norm_sq]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hU : (u : Cartesian → Cartesian) x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (u.property.2.2 h)
  have hD : gradientEntries u x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
    hx ((tsupport_gradientEntries_subset u).trans u.property.2.2 h)
  simp only [hU, hD, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]

private def localPushTestJet (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hF : ContDiffOn ℝ 2 F F.source) (hI : ContDiffOn ℝ 1 F.symm F.target) :
    zeroTraceTestFields F.source →ₗ[ℝ] zeroTraceGraph F.target :=
  (testEmbedding F.target).comp (localPiolaPushTests F hF hI)

set_option maxHeartbeats 2000000 in
private theorem norm_localPushTestJet_le (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hF : ContDiffOn ℝ 2 F F.source) (hI : ContDiffOn ℝ 1 F.symm F.target)
    {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ x ∈ F.source, localJacobian F x ≤ M ∧ ‖localPiolaCoefficient F x‖ ≤ M ∧
      ‖fderiv ℝ (localPiolaCoefficient F) x‖ ≤ M ∧ ‖fderiv ℝ F.symm (F x)‖ ≤ M)
    (u : zeroTraceTestFields F.source) :
    ‖localPushTestJet F hF hI u‖ ≤ Real.sqrt (3 * (M ^ 3 + 2 * M ^ 5)) *
      ‖testEmbedding F.source u‖ := by
  let v := localPiolaPushTests F hF hI u
  let C := M ^ 3 + 2 * M ^ 5
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hC3 : 0 ≤ 3 * C := mul_nonneg (by norm_num) hC
  have hw : ContDiff ℝ 1 (u : Cartesian → Cartesian) := u.2.1
  have hv : ContDiff ℝ 1 (v : Cartesian → Cartesian) := v.2.1
  have hwK : HasCompactSupport (u : Cartesian → Cartesian) := u.2.2.1
  have hvK : HasCompactSupport (v : Cartesian → Cartesian) := v.2.2.1
  have hwValue : IntegrableOn (fun x => ‖(u : Cartesian → Cartesian) x‖ ^ 2) F.source :=
    integrableOn_sq (hw.continuous.memLp_of_hasCompactSupport hwK)
  have hwGrad : IntegrableOn (fun x => ‖fderiv ℝ (u : Cartesian → Cartesian) x‖ ^ 2) F.source :=
    integrableOn_sq ((hw.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hwK.fderiv ℝ))
  have hwFrob : IntegrableOn (fun x => ‖gradientEntries u x‖ ^ 2) F.source :=
    integrableOn_sq ((memLp_testGradient hw hwK).restrict F.source)
  have hvValue : IntegrableOn (fun x => ‖(v : Cartesian → Cartesian) x‖ ^ 2) F.target :=
    integrableOn_sq (hv.continuous.memLp_of_hasCompactSupport hvK)
  have hvGrad : IntegrableOn (fun x => ‖fderiv ℝ (v : Cartesian → Cartesian) x‖ ^ 2) F.target :=
    integrableOn_sq ((hv.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hvK.fderiv ℝ))
  have hvFrob : IntegrableOn (fun x => ‖gradientEntries v x‖ ^ 2) F.target :=
    integrableOn_sq ((memLp_testGradient hv hvK).restrict F.target)
  have hRef : (∫ x in F.source, ‖(u : Cartesian → Cartesian) x‖ ^ 2 +
        ‖fderiv ℝ (u : Cartesian → Cartesian) x‖ ^ 2) ≤
      ∫ x in F.source, ‖(u : Cartesian → Cartesian) x‖ ^ 2 + ‖gradientEntries u x‖ ^ 2 :=
    setIntegral_mono_on (hwValue.add hwGrad) (hwValue.add hwFrob) F.open_source.measurableSet
      fun x _ => add_le_add le_rfl (opNorm_fderiv_sq_le_gradientEntries_sq u x)
  have hTarget : (∫ x in F.target, ‖(v : Cartesian → Cartesian) x‖ ^ 2 +
        ‖gradientEntries v x‖ ^ 2) ≤
      3 * ∫ x in F.target, ‖(v : Cartesian → Cartesian) x‖ ^ 2 +
        ‖fderiv ℝ (v : Cartesian → Cartesian) x‖ ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hvValue.add hvFrob) ((hvValue.add hvGrad).const_mul 3)
      F.open_target.measurableSet fun x _ => ?_
    linarith only [gradientEntries_sq_le_three_opNorm_fderiv_sq v x,
      sq_nonneg ‖(v : Cartesian → Cartesian) x‖]
  change ‖testEmbedding F.target v‖ ≤ Real.sqrt (3 * C) * ‖testEmbedding F.source u‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  rw [mul_pow, Real.sq_sqrt hC3, norm_testEmbedding_sq, norm_testEmbedding_sq]
  calc
    _ ≤ 3 * (∫ x in F.target, ‖(v : Cartesian → Cartesian) x‖ ^ 2 +
          ‖fderiv ℝ (v : Cartesian → Cartesian) x‖ ^ 2) := hTarget
    _ ≤ 3 * (C * ∫ x in F.source, ‖(u : Cartesian → Cartesian) x‖ ^ 2 +
          ‖fderiv ℝ (u : Cartesian → Cartesian) x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (localPiolaPush_energy_le F hF hI hM hBound hw hwK u.2.2.2) (by norm_num)
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hRef hC3

/-- The local Piola transport on the completed zero-trace graph. -/
def localPushVelocityGraph (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hF : ContDiffOn ℝ 2 F F.source) (hI : ContDiffOn ℝ 1 F.symm F.target) :
    zeroTraceGraph F.source →L[ℝ] zeroTraceGraph F.target := by
  letI : CompleteSpace (zeroTraceGraph F.target) := (isClosed_zeroTraceGraph F.target).completeSpace_coe
  exact (localPushTestJet F hF hI).extendOfNorm (testEmbedding F.source)

theorem norm_localPushVelocityGraph_le (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hF : ContDiffOn ℝ 2 F F.source) (hI : ContDiffOn ℝ 1 F.symm F.target)
    {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ x ∈ F.source, localJacobian F x ≤ M ∧ ‖localPiolaCoefficient F x‖ ≤ M ∧
      ‖fderiv ℝ (localPiolaCoefficient F) x‖ ≤ M ∧ ‖fderiv ℝ F.symm (F x)‖ ≤ M) :
    ‖localPushVelocityGraph F hF hI‖ ≤ Real.sqrt (3 * (M ^ 3 + 2 * M ^ 5)) := by
  let _ : CompleteSpace (zeroTraceGraph F.target) := (isClosed_zeroTraceGraph F.target).completeSpace_coe
  exact LinearMap.opNorm_extendOfNorm_le (testEmbedding_dense F.source) (Real.sqrt_nonneg _)
    (norm_localPushTestJet_le F hF hI hM hBound)

theorem localPushVelocityGraph_testEmbedding (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hF : ContDiffOn ℝ 2 F F.source) (hI : ContDiffOn ℝ 1 F.symm F.target)
    {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ x ∈ F.source, localJacobian F x ≤ M ∧ ‖localPiolaCoefficient F x‖ ≤ M ∧
      ‖fderiv ℝ (localPiolaCoefficient F) x‖ ≤ M ∧ ‖fderiv ℝ F.symm (F x)‖ ≤ M)
    (u : zeroTraceTestFields F.source) :
    localPushVelocityGraph F hF hI (testEmbedding F.source u) =
      testEmbedding F.target (localPiolaPushTests F hF hI u) := by
  let _ : CompleteSpace (zeroTraceGraph F.target) := (isClosed_zeroTraceGraph F.target).completeSpace_coe
  exact LinearMap.extendOfNorm_eq (testEmbedding_dense F.source)
    ⟨_, norm_localPushTestJet_le F hF hI hM hBound⟩ u

end

end DropFormation.Manuscript.AppA.Lemma02LocalPiolaGraph
