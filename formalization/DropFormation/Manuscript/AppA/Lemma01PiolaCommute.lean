import DropFormation.Manuscript.AppA.Lemma01MeanZeroInverse
import DropFormation.Manuscript.AppA.Lemma01PiolaGraph
import DropFormation.Manuscript.AppA.Lemma01PiolaWeakDivergence

/-!
# Divergence and Piola transport on the completed graphs

On compactly supported C¹ fields the weak Piola identity identifies the
divergence of the transported field. Boundedness and density continue that
commuting identity to the closed Sobolev graphs.
-/

namespace DropFormation.Manuscript.AppA.Lemma01PiolaCommute

open Bornology Function MeasureTheory Set
open DropFormation.Manuscript.AppA.Lemma01JetIdentity
open DropFormation.Manuscript.AppA.Lemma01LiftExtension
open DropFormation.Manuscript.AppA.Lemma01LpRestriction
open DropFormation.Manuscript.AppA.Lemma01MeanZeroInverse
open DropFormation.Manuscript.AppA.Lemma01Piola
open DropFormation.Manuscript.AppA.Lemma01PiolaDensity
open DropFormation.Manuscript.AppA.Lemma01PiolaGraph
open DropFormation.Manuscript.AppA.Lemma01PiolaWeakDivergence
open DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph
open scoped InnerProductSpace

noncomputable section

/-- The divergence of a zero-trace graph restricted to its physical domain. -/
def restrictedDivergence (U : Set Cartesian) :
    zeroTraceGraph U →L[ℝ] Lp ℝ 2 (volume.restrict U) :=
  (restrictionLp U).comp (divergenceClass U)

theorem restrictedDivergence_coeFn {U : Set Cartesian} (w : zeroTraceGraph U) :
    ⇑(restrictedDivergence U w) =ᵐ[volume.restrict U]
      fun x ↦ gradientTrace ((w : SobolevJet).snd x) :=
  (restrictionLp_coeFn U (divergenceClass U w)).trans
    (ae_restrict_of_ae (coeFn_divergenceClass w))

private theorem weakDivergence_congr_field {U : Set Cartesian}
    {u v : Cartesian → Cartesian} {q : Cartesian → ℝ}
    (huv : u =ᵐ[volume.restrict U] v) (hu : WeakDivergence U u q) :
    WeakDivergence U v q := by
  intro ψ hψ hψK hψU
  have hEq := integral_congr_ae (huv.mono fun x hx ↦
    congrArg (fun z : Cartesian ↦ ⟪z, gradient ψ x⟫_ℝ) hx)
  exact hEq.symm.trans (hu ψ hψ hψK hψU)

private theorem fieldJet_coeFn {U : Set Cartesian} {u : Cartesian → Cartesian}
    (hu : ContDiff ℝ 1 u) (huK : HasCompactSupport u) (huU : tsupport u ⊆ U) :
    ⇑((compactFieldJet u hu huK huU : zeroTraceGraph U) : SobolevJet).fst =ᵐ[volume] u :=
  (memLp_testField hu huK).coeFn_toLp

private theorem traceJet_coeFn {U : Set Cartesian} {u : Cartesian → Cartesian}
    (hu : ContDiff ℝ 1 u) (huK : HasCompactSupport u) (huU : tsupport u ⊆ U) :
    (fun x ↦ gradientTrace (((compactFieldJet u hu huK huU : zeroTraceGraph U) : SobolevJet).snd x))
      =ᵐ[volume] fun x ↦ gradientTrace (gradientEntries u x) :=
  (memLp_testGradient hu huK).coeFn_toLp.mono fun _ h ↦ congrArg gradientTrace h

set_option maxHeartbeats 600000 in
private theorem pullDensityLp_restrictedDivergence_testJet (F : Cartesian ≃ₜ Cartesian)
    (hF : ContDiff ℝ 2 F) (hI : ContDiff ℝ 1 F.symm) {U : Set Cartesian}
    (hU : IsOpen U) {M : ℝ} (hM : 0 ≤ M) (hUpper : ∀ x ∈ U, jacobian F x ≤ M)
    {u : Cartesian → Cartesian} (hu : ContDiff ℝ 1 u)
    (huK : HasCompactSupport u) (huU : tsupport u ⊆ U) :
    pullDensityLp F (hF.of_le (by norm_num)) hI hU.measurableSet hM hUpper
      (restrictedDivergence (F '' U) (compactFieldJet (pushVelocity F u)
        (contDiff_pushVelocity F hF hI hu) (hasCompactSupport_pushVelocity F huK)
        ((tsupport_pushVelocity_subset F u).trans (image_mono huU)))) =
      restrictedDivergence U (compactFieldJet u hu huK huU) := by
  let hF₁ : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  let w := compactFieldJet u hu huK huU
  let v := pushVelocity F u
  let hv : ContDiff ℝ 1 v := contDiff_pushVelocity F hF hI hu
  let hvK : HasCompactSupport v := hasCompactSupport_pushVelocity F huK
  let hvU : tsupport v ⊆ F '' U := (tsupport_pushVelocity_subset F u).trans (image_mono huU)
  let V := compactFieldJet v hv hvK hvU
  let q := fun x ↦ gradientTrace (gradientEntries u x)
  let r := fun y ↦ (jacobian F (F.symm y))⁻¹ * q (F.symm y)
  have hR : pullDensity F r = q := by
    funext x
    simp only [pullDensity, r, Homeomorph.symm_apply_apply, ← mul_assoc,
      mul_inv_cancel₀ (jacobian_pos F hF₁ hI x).ne', one_mul]
  have hQ : Continuous q :=
    gradientTrace.continuous.comp (continuous_gradientEntries hu)
  have hQK : HasCompactSupport q :=
    (hasCompactSupport_gradientEntries huK).comp_left (map_zero gradientTrace)
  have hJ : Continuous (jacobian F) :=
    (ContinuousLinearMap.continuous_det.comp (hF₁.continuous_fderiv one_ne_zero)).abs
  have hr : Continuous r :=
    ((hJ.comp F.symm.continuous).inv₀ fun y ↦ (jacobian_pos F hF₁ hI (F.symm y)).ne').mul
      (hQ.comp F.symm.continuous)
  have hrK : HasCompactSupport r := (hQK.comp_homeomorph F.symm).mul_left
  have hWeakRef : WeakDivergence U u (pullDensity F r) := by
    rw [hR]
    exact weakDivergence_congr_field (ae_restrict_of_ae (fieldJet_coeFn hu huK huU))
      (weakDivergence_of_trace_ae_eq w (ae_restrict_of_ae (traceJet_coeFn hu huK huU)))
  have hWeakImage := weakDivergence_pushVelocity F hF₁ hI hU.measurableSet u r hWeakRef
  have hWeakV : WeakDivergence (F '' U) (V : SobolevJet).fst r :=
    weakDivergence_congr_field (ae_restrict_of_ae (fieldJet_coeFn hv hvK hvU).symm) hWeakImage
  have hr₂ : MemLp r 2 (volume.restrict (F '' U)) := hr.memLp_of_hasCompactSupport hrK
  have hTrace := trace_ae_eq_of_weakDivergence (F.isOpenMap U hU) V hr₂ hWeakV
  have hRep := (restrictedDivergence_coeFn V).trans hTrace
  have hPull := (quasiMeasurePreserving_chart F hF₁ hI hU.measurableSet).ae_eq_comp hRep
  apply Lp.ext
  refine (pullDensityLp_coeFn F hF₁ hI hU.measurableSet hM hUpper
    (restrictedDivergence (F '' U) V)).trans ?_
  have hRef : ⇑(restrictedDivergence U w) =ᵐ[volume.restrict U] q :=
    (restrictedDivergence_coeFn w).trans (ae_restrict_of_ae (traceJet_coeFn hu huK huU))
  filter_upwards [hPull, hRef] with x hx hqx
  change pullDensity F (restrictedDivergence (F '' U) V) x = restrictedDivergence U w x
  calc
    _ = pullDensity F r x := congrArg (jacobian F x * ·) hx
    _ = q x := congrFun hR x
    _ = _ := hqx.symm

/-- The two closed-graph divergence maps commute with Piola transport
and pullback of scalar densities. -/
theorem pullDensityLp_restrictedDivergence_pushVelocityGraph (F : Cartesian ≃ₜ Cartesian)
    (hF : ContDiff ℝ 2 F) (hI : ContDiff ℝ 1 F.symm) {U : Set Cartesian}
    (hU : IsOpen U) (hK : IsCompact (closure U)) (hne : U.Nonempty)
    {M : ℝ} (hM : 0 ≤ M) (hUpper : ∀ x ∈ U, jacobian F x ≤ M) (w : zeroTraceGraph U) :
    pullDensityLp F (hF.of_le (by norm_num)) hI hU.measurableSet hM hUpper
      (restrictedDivergence (F '' U) (pushVelocityGraph F hF hI U w)) =
      restrictedDivergence U w := by
  let P := (pullDensityLp F (hF.of_le (by norm_num)) hI hU.measurableSet hM hUpper).comp
    ((restrictedDivergence (F '' U)).comp (pushVelocityGraph F hF hI U))
  change P w = restrictedDivergence U w
  refine (Lemma01PiolaGraph.testEmbedding_dense U).induction_on w
    (isClosed_eq P.continuous (restrictedDivergence U).continuous) ?_
  intro u
  rw [Lemma01PiolaGraph.testEmbedding_apply U u]
  change pullDensityLp F (hF.of_le (by norm_num)) hI hU.measurableSet hM hUpper
    (restrictedDivergence (F '' U) (pushVelocityGraph F hF hI U
      (compactFieldJet u u.property.1 u.property.2.1 u.property.2.2))) = _
  rw [pushVelocityGraph_testJet F hF hI hU.measurableSet hK hne]
  exact pullDensityLp_restrictedDivergence_testJet F hF hI hU hM hUpper
    u.property.1 u.property.2.1 u.property.2.2

/-- Pullback of scalar densities by the Piola chart is injective. -/
theorem injective_pullDensityLp (F : Cartesian ≃ₜ Cartesian)
    (hF : ContDiff ℝ 1 F) (hI : ContDiff ℝ 1 F.symm)
    {U : Set Cartesian} (hU : MeasurableSet U) {M : ℝ} (hM : 0 ≤ M)
    (hUpper : ∀ x ∈ U, jacobian F x ≤ M) :
    Injective (pullDensityLp F hF hI hU hM hUpper) := by
  intro q r hEq
  have hq := pullDensityLp_coeFn F hF hI hU hM hUpper q
  have hr := pullDensityLp_coeFn F hF hI hU hM hUpper r
  rw [hEq] at hq
  have hComp : (fun x : Cartesian ↦ q (F x)) =ᵐ[volume.restrict U] fun x ↦ r (F x) := by
    filter_upwards [hq.symm.trans hr] with x hx
    exact mul_left_cancel₀ (jacobian_pos F hF hI x).ne' hx
  have hImage : MeasurableSet (F '' U) := F.measurableEmbedding.measurableSet_image.mpr hU
  have hPreImage : F.symm '' (F '' U) = U := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, hy⟩
      rw [F.symm_apply_apply] at hy
      exact hy ▸ hz
    · intro hx
      exact ⟨F x, ⟨x, hx, rfl⟩, F.symm_apply_apply x⟩
  have hQmp := quasiMeasurePreserving_chart F.symm hI hF hImage
  rw [hPreImage] at hQmp
  apply Lp.ext
  filter_upwards [hQmp.ae_eq_comp hComp] with x hx
  simpa only [Function.comp_apply, Homeomorph.apply_symm_apply] using hx

/-- The physical cut-domain inverse obtained by pulling back the
source, using the reference inverse, and pushing forward its velocity. -/
theorem exists_cutDomain_meanZeroDivergenceLift (F : Cartesian ≃ₜ Cartesian)
    (hF : ContDiff ℝ 2 F) (hI : ContDiff ℝ 1 F.symm) {U : Set Cartesian}
    (hU : IsOpen U) (hUb : IsBounded U) (hK : IsCompact (closure U)) (hne : U.Nonempty)
    (hVb : IsBounded (F '' U)) {M : ℝ} (hM : 0 ≤ M)
    (hUpper : ∀ x ∈ U, jacobian F x ≤ M)
    (B : meanZeroL2 U hUb →L[ℝ] zeroTraceGraph U)
    (hB : ∀ q, restrictedDivergence U (B q) = (q : Lp ℝ 2 (volume.restrict U))) :
    ∃ B' : meanZeroL2 (F '' U) hVb →L[ℝ] zeroTraceGraph (F '' U),
      ∀ q, restrictedDivergence (F '' U) (B' q) = (q : Lp ℝ 2 (volume.restrict (F '' U))) := by
  let hF₁ : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  let P := pullDensityLp F hF₁ hI hU.measurableSet hM hUpper
  let Q : meanZeroL2 (F '' U) hVb →L[ℝ] meanZeroL2 U hUb :=
    (P.comp (meanZeroL2 (F '' U) hVb).subtypeL).codRestrict (meanZeroL2 U hUb) fun q ↦
      (mem_meanZeroL2_iff hUb (P q)).2
        ((integral_pullDensityLp F hF₁ hI hU.measurableSet hM hUpper q).trans
          ((mem_meanZeroL2_iff hVb (q : Lp ℝ 2 (volume.restrict (F '' U)))).1 q.property))
  let T := pushVelocityGraph F hF hI U
  refine ⟨T.comp (B.comp Q), ?_⟩
  intro q
  apply injective_pullDensityLp F hF₁ hI hU.measurableSet hM hUpper
  change P (restrictedDivergence (F '' U) (T (B (Q q)))) = P q
  calc
    _ = restrictedDivergence U (B (Q q)) :=
      pullDensityLp_restrictedDivergence_pushVelocityGraph F hF hI hU hK hne hM hUpper (B (Q q))
    _ = (Q q : Lp ℝ 2 (volume.restrict U)) := hB (Q q)
    _ = P q := rfl

end

end DropFormation.Manuscript.AppA.Lemma01PiolaCommute
