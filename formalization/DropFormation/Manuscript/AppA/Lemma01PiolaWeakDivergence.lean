import DropFormation.Manuscript.AppA.Lemma01JetIdentity
import DropFormation.Manuscript.AppA.Lemma01PiolaDensity

/-!
# Local divergence tests for the completed Piola lift

The matrix trace of a zero-trace Sobolev jet is characterized by the
same compactly supported C¹ tests used in the Piola change of variables.
-/

namespace DropFormation.Manuscript.AppA.Lemma01PiolaWeakDivergence

open Function InnerProductSpace MeasureTheory Set
open DropFormation.Manuscript.AppA.Lemma01JetIdentity
open DropFormation.Manuscript.AppA.Lemma01Piola
open DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph
open scoped InnerProductSpace ContDiff

noncomputable section

private theorem setIntegral_jet_test {U : Set Cartesian}
    (w : zeroTraceGraph U) {ψ : Cartesian → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψK : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) :
    (∫ x in U, ψ x * gradientTrace ((w : SobolevJet).snd x)) =
      -(∫ x in U, ⟪(w : SobolevJet).fst x, gradient ψ x⟫_ℝ) := by
  let T := (toDual ℝ Cartesian).symm
  have hL (x : Cartesian) (hx : x ∉ U) : ψ x * gradientTrace ((w : SobolevJet).snd x) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun hx' ↦ hx (hψU hx')), zero_mul]
  have hR (x : Cartesian) (hx : x ∉ U) : ⟪(w : SobolevJet).fst x, gradient ψ x⟫_ℝ = 0 := by
    change ⟪(w : SobolevJet).fst x, T (fderiv ℝ ψ x)⟫_ℝ = 0
    rw [fderiv_of_notMem_tsupport ℝ (fun hx' ↦ hx (hψU hx')), map_zero, inner_zero_right]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hL,
    setIntegral_eq_integral_of_forall_compl_eq_zero hR]
  exact zeroTraceGraph_divergence_test w hψ hψK

/-- A trace equality on the cut domain gives the exact C¹ divergence
test used in the Piola formula. -/
theorem weakDivergence_of_trace_ae_eq {U : Set Cartesian} (w : zeroTraceGraph U)
    {q : Cartesian → ℝ}
    (hq : (fun x ↦ gradientTrace ((w : SobolevJet).snd x)) =ᵐ[volume.restrict U] q) :
    WeakDivergence U (w : SobolevJet).fst q := by
  intro ψ hψ hψK hψU
  have hTrace := setIntegral_jet_test w hψ hψK hψU
  have hEq : (∫ x in U, ψ x * gradientTrace ((w : SobolevJet).snd x)) =
      ∫ x in U, q x * ψ x := by
    apply integral_congr_ae
    filter_upwards [hq] with x hx
    change gradientTrace ((w : SobolevJet).snd x) = q x at hx
    simp only [hx, mul_comm]
  rw [hEq] at hTrace
  linarith only [hTrace]

/-- The weak C¹ divergence tests on an open set identify the trace of
the closed Sobolev jet almost everywhere on that set. -/
theorem trace_ae_eq_of_weakDivergence {U : Set Cartesian} (hU : IsOpen U)
    (w : zeroTraceGraph U) {q : Cartesian → ℝ} (hq : MemLp q 2 (volume.restrict U))
    (hDiv : WeakDivergence U (w : SobolevJet).fst q) :
    (fun x ↦ gradientTrace ((w : SobolevJet).snd x)) =ᵐ[volume.restrict U] q := by
  let T := fun x : Cartesian ↦ gradientTrace ((w : SobolevJet).snd x)
  let q₀ := U.indicator q
  have hT₂ : MemLp T 2 volume :=
    (Lp.memLp (w : SobolevJet).snd).continuousLinearMap_comp gradientTrace
  have hq₂ : MemLp q₀ 2 volume := (memLp_indicator_iff_restrict hU.measurableSet).2 hq
  have hLocal := ((hT₂.sub hq₂).locallyIntegrable (by norm_num)).locallyIntegrableOn (s := U)
  have hTests (ψ : Cartesian → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψK : HasCompactSupport ψ)
      (hψU : tsupport ψ ⊆ U) : (∫ x, ψ x • (T - q₀) x) = 0 := by
    have hψ₂ : MemLp ψ 2 (volume.restrict U) := hψ.continuous.memLp_of_hasCompactSupport hψK
    have hTInt : IntegrableOn (fun x ↦ ψ x * T x) U :=
      memLp_one_iff_integrable.1 ((hT₂.restrict U).smul hψ₂)
    have hQInt : IntegrableOn (fun x ↦ ψ x * q x) U :=
      memLp_one_iff_integrable.1 (hq.smul hψ₂)
    have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    have hQ (x : Cartesian) (hx : x ∈ U) : q₀ x = q x := indicator_of_mem hx q
    calc
      _ = ∫ x in U, ψ x • (T - q₀) x :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          change ψ x • (T - q₀) x = 0
          rw [image_eq_zero_of_notMem_tsupport (fun hx' ↦ hx (hψU hx')), zero_smul]).symm
      _ = ∫ x in U, ψ x * T x - ψ x * q x := by
        apply setIntegral_congr_fun hU.measurableSet
        intro x hx
        simp only [smul_eq_mul, Pi.sub_apply, hQ x hx, mul_sub]
      _ = 0 := by
        rw [integral_sub hTInt hQInt]
        change (∫ x in U, ψ x * gradientTrace ((w : SobolevJet).snd x)) -
          (∫ x in U, ψ x * q x) = 0
        rw [setIntegral_jet_test w hψ₁ hψK hψU, hDiv ψ hψ₁ hψK hψU, neg_neg]
        simp only [mul_comm, sub_self]
  have hZero : ∀ᵐ x ∂volume.restrict U, (T - q₀) x = 0 :=
    (ae_restrict_iff' hU.measurableSet).2
      (hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLocal hTests)
  filter_upwards [hZero, ae_restrict_mem hU.measurableSet] with x hx hxU
  exact sub_eq_zero.mp (by simpa only [Pi.sub_apply, q₀, indicator_of_mem hxU] using hx)

end

end DropFormation.Manuscript.AppA.Lemma01PiolaWeakDivergence
