import DropFormation.Manuscript.AppA.Lemma01PiolaCommute
import DropFormation.Manuscript.AppA.Lemma02LocalCapPullDensity
import DropFormation.Manuscript.AppA.Lemma02LocalPiolaGraph

/-!
# Divergence commutation for a local Piola chart

The inverse weak Piola identity identifies the scalar pullback of the
divergence of a transported test. Continuity and density extend the
identity to the completed zero-trace graph.
-/

open Filter Function MeasureTheory Set
open scoped InnerProductSpace Topology

namespace DropFormation.Manuscript.AppA.Lemma02LocalPiolaCommute

open Lemma01Piola (WeakDivergence)
open Lemma01PiolaCommute (restrictedDivergence restrictedDivergence_coeFn)
open Lemma01PiolaGraph (testEmbedding testEmbedding_dense)
open Lemma01PiolaWeakDivergence
open Lemma01ZeroTraceGraph
open Lemma02LocalCapPullDensity Lemma02LocalChartJacobian Lemma02LocalPiolaGraph Lemma02LocalPiolaTest

/-- The local scalar pullback with its domain identified as the chart image. -/
noncomputable def localChartPullDensityLp (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hF : ContDiffOn ℝ 1 F F.source) {V : Set Cartesian} (hImage : F '' F.source = V)
    {M : ℝ} (hM : 0 ≤ M) (hUpper : ∀ x ∈ F.source, localJacobian F x ≤ M) :
    Lp ℝ 2 (volume.restrict V) →L[ℝ] Lp ℝ 2 (volume.restrict F.source) := by
  subst V
  exact localPullDensityLp F.open_source hF F.injOn hM hUpper

theorem localChartPullDensityLp_coeFn (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hF : ContDiffOn ℝ 1 F F.source) {V : Set Cartesian} (hImage : F '' F.source = V)
    {M : ℝ} (hM : 0 ≤ M) (hUpper : ∀ x ∈ F.source, localJacobian F x ≤ M)
    (q : Lp ℝ 2 (volume.restrict V)) :
    ⇑(localChartPullDensityLp F hF hImage hM hUpper q) =ᵐ[volume.restrict F.source] localPullDensity F q := by
  subst V
  exact localPullDensityLp_coeFn F.open_source hF F.injOn hM hUpper q

theorem norm_localChartPullDensityLp_le (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hF : ContDiffOn ℝ 1 F F.source) {V : Set Cartesian} (hImage : F '' F.source = V)
    {M : ℝ} (hM : 0 ≤ M) (hUpper : ∀ x ∈ F.source, localJacobian F x ≤ M)
    (q : Lp ℝ 2 (volume.restrict V)) :
    ‖localChartPullDensityLp F hF hImage hM hUpper q‖ ≤ Real.sqrt M * ‖q‖ := by
  subst V
  exact norm_localPullDensityLp_le F.open_source hF F.injOn hM hUpper q

theorem integral_localChartPullDensityLp (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hF : ContDiffOn ℝ 1 F F.source) {V : Set Cartesian} (hImage : F '' F.source = V)
    {M : ℝ} (hM : 0 ≤ M) (hUpper : ∀ x ∈ F.source, localJacobian F x ≤ M)
    (q : Lp ℝ 2 (volume.restrict V)) :
    (∫ x in F.source, localChartPullDensityLp F hF hImage hM hUpper q x) = ∫ y in V, q y := by
  subst V
  exact integral_localPullDensityLp F.open_source hF F.injOn hM hUpper q

theorem injective_localChartPullDensityLp (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hF : ContDiffOn ℝ 1 F F.source) {V : Set Cartesian} (hImage : F '' F.source = V)
    {M : ℝ} (hM : 0 ≤ M) (hUpper : ∀ x ∈ F.source, localJacobian F x ≤ M) :
    Function.Injective (localChartPullDensityLp F hF hImage hM hUpper) := by
  subst V
  exact injective_localPullDensityLp F.open_source hF F.injOn hM hUpper

private theorem weakDivergence_congr {U : Set Cartesian}
    {u u' : Cartesian → Cartesian} {q q' : Cartesian → ℝ}
    (hu : u =ᵐ[volume.restrict U] u') (hq : q =ᵐ[volume.restrict U] q')
    (h : WeakDivergence U u q) : WeakDivergence U u' q' := by
  intro φ hφ hφK hφU
  have hLeft := integral_congr_ae (hu.mono fun x hx =>
    congrArg (fun z : Cartesian => ⟪z, gradient φ x⟫_ℝ) hx)
  have hRight := integral_congr_ae (hq.mono fun x hx => congrArg (· * φ x) hx)
  exact hLeft.symm.trans ((h φ hφ hφK hφU).trans (congrArg Neg.neg hRight))

private theorem testEmbedding_field_ae {U : Set Cartesian} (u : zeroTraceTestFields U) :
    ⇑((testEmbedding U u : zeroTraceGraph U) : SobolevJet).fst =ᵐ[volume] (u : Cartesian → Cartesian) := by
  rw [Lemma01PiolaGraph.testEmbedding_apply]
  exact (memLp_testField u.2.1 u.2.2.1).coeFn_toLp

private theorem fderiv_symm_comp (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hF : ContDiffOn ℝ 1 F F.source) (hI : ContDiffOn ℝ 1 F.symm F.target)
    {x : Cartesian} (hx : x ∈ F.source) :
    (fderiv ℝ F.symm (F x)).comp (fderiv ℝ F x) = ContinuousLinearMap.id ℝ Cartesian := by
  have hy := F.map_source hx
  have hForward := (((hF x hx).contDiffAt (F.open_source.mem_nhds hx)).differentiableAt
    one_ne_zero).hasFDerivAt
  have hInverse := (((hI (F x) hy).contDiffAt (F.open_target.mem_nhds hy)).differentiableAt
    one_ne_zero).hasFDerivAt
  have hIdentity : ((F.symm : Cartesian → Cartesian) ∘ F) =ᶠ[𝓝 x] id :=
    Filter.eventually_of_mem (F.open_source.mem_nhds hx) fun _ hz => F.left_inv hz
  exact ((hInverse.comp x hForward).congr_of_eventuallyEq hIdentity.symm).unique (hasFDerivAt_id x)

private theorem localPiolaPush_symm_push_eq (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hF : ContDiffOn ℝ 1 F F.source) (hI : ContDiffOn ℝ 1 F.symm F.target)
    (u : Cartesian → Cartesian) {x : Cartesian} (hx : x ∈ F.source) :
    localPiolaPush F.symm (localPiolaPush F u) x = u x := by
  calc
    _ = localPiolaCoefficient F.symm (F x) (localPiolaPush F u (F x)) := by
      simpa only [F.left_inv hx] using
        localPiolaPush_apply_image F.symm (localPiolaPush F u) (F.map_source hx)
    _ = _ := by
      rw [localPiolaPush_apply_image F u hx]
      simp only [localPiolaCoefficient, smul_apply, map_smul, smul_smul]
      rw [← mul_inv_rev, mul_comm (localJacobian F.symm (F x)), localJacobian_mul_symm F hF hI hx,
        inv_one, one_smul]
      exact congrArg (fun A : Cartesian →L[ℝ] Cartesian => A (u x)) (fderiv_symm_comp F hF hI hx)

/-- The scalar pullback of the divergence of each transported test jet is
the divergence of the original test jet. -/
theorem localChartPullDensityLp_restrictedDivergence_testEmbedding
    (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hF : ContDiffOn ℝ 2 F F.source) (hI : ContDiffOn ℝ 1 F.symm F.target)
    {M : ℝ} (hM : 0 ≤ M) (hUpper : ∀ x ∈ F.source, localJacobian F x ≤ M)
    (u : zeroTraceTestFields F.source) :
    localChartPullDensityLp F (hF.of_le (by norm_num)) F.image_source_eq_target hM hUpper
      (restrictedDivergence F.target (testEmbedding F.target (localPiolaPushTests F hF hI u))) =
      restrictedDivergence F.source (testEmbedding F.source u) := by
  let hF₁ : ContDiffOn ℝ 1 F F.source := hF.of_le (by norm_num)
  let u' := localPiolaPushTests F hF hI u
  let w := testEmbedding F.source u
  let W := testEmbedding F.target u'
  let q := restrictedDivergence F.target W
  let p := localPullDensity F q
  let P := localChartPullDensityLp F hF₁ F.image_source_eq_target hM hUpper
  have hP : ⇑(P q) =ᵐ[volume.restrict F.source] p :=
    localChartPullDensityLp_coeFn F hF₁ F.image_source_eq_target hM hUpper q
  have hp : MemLp p 2 (volume.restrict F.source) :=
    (memLp_congr_ae hP).1 (Lp.memLp (P q))
  have hImage : WeakDivergence F.target (W : SobolevJet).fst q :=
    weakDivergence_of_trace_ae_eq W (restrictedDivergence_coeFn W).symm
  have hField : ⇑(W : SobolevJet).fst =ᵐ[volume.restrict F.target] localPiolaPush F u :=
    (testEmbedding_field_ae u').restrict
  have hQ : (q : Cartesian → ℝ) =ᵐ[volume.restrict F.target] localPullDensity F.symm p := by
    apply ae_restrict_of_forall_mem F.open_target.measurableSet
    intro y hy
    have hJ : localJacobian F.symm y * localJacobian F (F.symm y) = 1 :=
      localJacobian_mul_symm F.symm hI (show ContDiffOn ℝ 1 F.symm.symm F.symm.target from hF₁) hy
    change q y = localJacobian F.symm y * (localJacobian F (F.symm y) * q (F (F.symm y)))
    rw [F.right_inv hy, ← mul_assoc, hJ, one_mul]
  have hInverse : WeakDivergence F.source (localPiolaPush F.symm (localPiolaPush F u)) p :=
    weakDivergence_localPiolaPush F.symm hI hF₁ (localPiolaPush F u) p
      (weakDivergence_congr hField hQ hImage)
  have hUndo : localPiolaPush F.symm (localPiolaPush F u) =ᵐ[volume.restrict F.source]
      (u : Cartesian → Cartesian) :=
    ae_restrict_of_forall_mem F.open_source.measurableSet fun _ hx =>
      localPiolaPush_symm_push_eq F hF₁ hI u hx
  have hRef : WeakDivergence F.source (w : SobolevJet).fst p :=
    weakDivergence_congr (hUndo.trans (testEmbedding_field_ae u).symm.restrict)
      Filter.EventuallyEq.rfl hInverse
  have hTrace := trace_ae_eq_of_weakDivergence F.open_source w hp hRef
  change P q = restrictedDivergence F.source w
  exact Lp.ext (hP.trans (((restrictedDivergence_coeFn w).trans hTrace).symm))

/-- Commutation of divergence with Piola transport on the completed graphs. -/
theorem localChartPullDensityLp_restrictedDivergence_pushVelocityGraph
    (F : OpenPartialHomeomorph Cartesian Cartesian)
    (hF : ContDiffOn ℝ 2 F F.source) (hI : ContDiffOn ℝ 1 F.symm F.target)
    {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ x ∈ F.source, localJacobian F x ≤ M ∧ ‖localPiolaCoefficient F x‖ ≤ M ∧
      ‖fderiv ℝ (localPiolaCoefficient F) x‖ ≤ M ∧ ‖fderiv ℝ F.symm (F x)‖ ≤ M)
    (w : zeroTraceGraph F.source) :
    localChartPullDensityLp F (hF.of_le (by norm_num)) F.image_source_eq_target hM
      (fun x hx => (hBound x hx).1)
      (restrictedDivergence F.target (localPushVelocityGraph F hF hI w)) = restrictedDivergence F.source w := by
  let P := localChartPullDensityLp F (hF.of_le (by norm_num)) F.image_source_eq_target hM
    (fun x hx => (hBound x hx).1)
  let T := localPushVelocityGraph F hF hI
  let L := P.comp ((restrictedDivergence F.target).comp T)
  change L w = restrictedDivergence F.source w
  refine (testEmbedding_dense F.source).induction_on w
    (isClosed_eq L.continuous (restrictedDivergence F.source).continuous) ?_
  intro u
  change P (restrictedDivergence F.target (localPushVelocityGraph F hF hI (testEmbedding F.source u))) =
    restrictedDivergence F.source (testEmbedding F.source u)
  rw [localPushVelocityGraph_testEmbedding F hF hI hM hBound u]
  exact localChartPullDensityLp_restrictedDivergence_testEmbedding F hF hI hM
    (fun x hx => (hBound x hx).1) u

end DropFormation.Manuscript.AppA.Lemma02LocalPiolaCommute
