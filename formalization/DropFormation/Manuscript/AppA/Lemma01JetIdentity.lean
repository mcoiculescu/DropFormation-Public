import DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Order.Filter.Finite

/-!
# The weak identity in the closed zero-trace graph

Each derivative test is a bounded linear functional of a Sobolev jet. It
vanishes on compactly supported classical jets and hence on their closure.
The resulting distributional identities make the derivative component
unique once the velocity is prescribed.
-/

namespace DropFormation.Manuscript.AppA.Lemma01JetIdentity

open Function InnerProductSpace MeasureTheory Set
open DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph
open scoped InnerProductSpace ContDiff

noncomputable section

private abbrev ScalarL2 := Lp ℝ 2 (volume : Measure Cartesian)
private abbrev FieldL2 := Lp Cartesian 2 (volume : Measure Cartesian)
private abbrev GradientL2 := Lp FrobeniusGradient 2 (volume : Measure Cartesian)

private def fieldProj : SobolevJet →L[ℝ] FieldL2 := WithLp.fstL 2 ℝ _ _
private def gradProj : SobolevJet →L[ℝ] GradientL2 := WithLp.sndL 2 ℝ _ _

private theorem coordinate_inner_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] ℝ) (w : Lp E 2 (volume : Measure Cartesian))
    {ψ : Cartesian → ℝ} (hψ : MemLp ψ 2 volume) :
    ⟪hψ.toLp ψ, (P.compLpL 2 volume) w⟫_ℝ = ∫ x : Cartesian, ψ x * P (w x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hψ.coeFn_toLp, P.coeFn_compLpL w] with x hx hP
  rw [hx, hP, Real.inner_apply]

private def testFunctional (i j : Fin 3) (ψ ψj : ScalarL2) : SobolevJet →L[ℝ] ℝ :=
  ((innerSL ℝ ψ).comp (((EuclideanSpace.proj (i, j)).compLpL 2 volume).comp gradProj)) +
    ((innerSL ℝ ψj).comp (((EuclideanSpace.proj i).compLpL 2 volume).comp fieldProj))

set_option maxHeartbeats 600000 in
private theorem testFunctional_apply (i j : Fin 3) {ψ ψj : Cartesian → ℝ}
    (hψ : MemLp ψ 2 volume) (hψj : MemLp ψj 2 volume) (w : SobolevJet) :
    testFunctional i j (hψ.toLp ψ) (hψj.toLp ψj) w =
      (∫ x : Cartesian, ψ x * w.snd x (i, j)) + ∫ x : Cartesian, ψj x * w.fst x i := by
  let P : FrobeniusGradient →L[ℝ] ℝ := EuclideanSpace.proj (i, j)
  let Q : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj i
  change ⟪hψ.toLp ψ, P.compLpL 2 volume w.snd⟫_ℝ +
      ⟪hψj.toLp ψj, Q.compLpL 2 volume w.fst⟫_ℝ = _
  exact congrArg₂ (· + ·) (coordinate_inner_eq_integral P w.snd hψ)
    (coordinate_inner_eq_integral Q w.fst hψj)

private theorem testClassicalField {u : Cartesian → Cartesian} (hu : ContDiff ℝ 1 u)
    {ψ : Cartesian → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψK : HasCompactSupport ψ) (i j : Fin 3) :
    (∫ x : Cartesian, ψ x * gradientEntries u x (i, j)) =
      -(∫ x : Cartesian, fderiv ℝ ψ x (EuclideanSpace.single j 1) * u x i) := by
  let e : Cartesian := EuclideanSpace.single j 1
  let P : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj i
  have hψD : Continuous (fun x ↦ fderiv ℝ ψ x e) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have huD : Continuous (fun x ↦ fderiv ℝ u x e) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hI₁ : Integrable (fun x ↦ fderiv ℝ ψ x e • u x) :=
    (hψD.smul hu.continuous).integrable_of_hasCompactSupport (hψK.fderiv_apply ℝ e).smul_right
  have hI₂ : Integrable (fun x ↦ ψ x • fderiv ℝ u x e) :=
    (hψ.continuous.smul huD).integrable_of_hasCompactSupport hψK.smul_right
  have hI₃ : Integrable (fun x ↦ ψ x • u x) :=
    (hψ.continuous.smul hu.continuous).integrable_of_hasCompactSupport hψK.smul_right
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hI₁ hI₂ hI₃
    (fun x _ ↦ hψ.differentiable_one x) (fun x _ ↦ hu.differentiable_one x)
  have hP := congrArg P h
  rw [map_neg, ← P.integral_comp_comm hI₂, ← P.integral_comp_comm hI₁] at hP
  simp only [map_smul, smul_eq_mul] at hP
  exact hP

set_option maxHeartbeats 600000 in
/-- Each entry of a closed-graph jet is the corresponding weak derivative
of its field component on the global Euclidean space. -/
theorem zeroTraceGraph_entry_test {Ω : Set Cartesian} (w : zeroTraceGraph Ω)
    {ψ : Cartesian → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψK : HasCompactSupport ψ) (i j : Fin 3) :
    (∫ x : Cartesian, ψ x * (w : SobolevJet).snd x (i, j)) =
      -(∫ x : Cartesian, fderiv ℝ ψ x (EuclideanSpace.single j 1) * (w : SobolevJet).fst x i) := by
  let ψj := fun x : Cartesian ↦ fderiv ℝ ψ x (EuclideanSpace.single j 1)
  have hψ₂ : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hψK
  have hψjC : Continuous ψj := (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hψj₂ : MemLp ψj 2 volume :=
    hψjC.memLp_of_hasCompactSupport (hψK.fderiv_apply ℝ _)
  let L := testFunctional i j (hψ₂.toLp ψ) (hψj₂.toLp ψj)
  have hRange : (LinearMap.range (testJetLinear Ω) : Set SobolevJet) ⊆ (L.ker : Set SobolevJet) := by
    rintro _ ⟨u, rfl⟩
    let v : Cartesian → Cartesian := u
    let hu : ContDiff ℝ 1 v := u.property.1
    let huK : HasCompactSupport v := u.property.2.1
    change testFunctional i j (hψ₂.toLp ψ) (hψj₂.toLp ψj) (testJet v hu huK) = 0
    rw [testFunctional_apply i j hψ₂ hψj₂, testJet_fst, testJet_snd]
    have hI₁ : (∫ x : Cartesian, ψ x * ((memLp_testGradient hu huK).toLp
        (gradientEntries v)) x (i, j)) = ∫ x : Cartesian, ψ x * gradientEntries v x (i, j) := by
      apply integral_congr_ae
      filter_upwards [(memLp_testGradient hu huK).coeFn_toLp] with x hx
      rw [hx]
    have hI₂ : (∫ x : Cartesian, ψj x * ((memLp_testField hu huK).toLp v) x i) =
        ∫ x : Cartesian, ψj x * v x i := by
      apply integral_congr_ae
      filter_upwards [(memLp_testField hu huK).coeFn_toLp] with x hx
      rw [hx]
    rw [hI₁, hI₂, testClassicalField hu hψ hψK i j]
    exact neg_add_cancel _
  have hZero : L w = 0 := closure_minimal hRange L.isClosed_ker w.property
  change testFunctional i j (hψ₂.toLp ψ) (hψj₂.toLp ψj) w = 0 at hZero
  rw [testFunctional_apply i j hψ₂ hψj₂] at hZero
  exact eq_neg_of_add_eq_zero_left hZero

/-- A zero-trace Sobolev jet is determined by its field component. -/
theorem zeroTraceGraph_fst_injective (Ω : Set Cartesian) :
    Injective (fun w : zeroTraceGraph Ω ↦ (w : SobolevJet).fst) := by
  intro a b hab
  change (a : SobolevJet).fst = (b : SobolevJet).fst at hab
  apply Subtype.ext
  apply WithLp.ofLp_injective
  apply Prod.ext hab
  apply Lp.ext
  have hEq (ij : Fin 3 × Fin 3) :
      (fun x : Cartesian ↦ (a : SobolevJet).snd x ij) =ᵐ[volume]
        (fun x : Cartesian ↦ (b : SobolevJet).snd x ij) := by
    let P : FrobeniusGradient →L[ℝ] ℝ := EuclideanSpace.proj ij
    have ha := (Lp.memLp (a : SobolevJet).snd).continuousLinearMap_comp P
    have hb := (Lp.memLp (b : SobolevJet).snd).continuousLinearMap_comp P
    refine ae_eq_of_integral_contDiff_smul_eq (ha.locallyIntegrable (by norm_num))
      (hb.locallyIntegrable (by norm_num)) ?_
    intro ψ hψ hψK
    simp only [smul_eq_mul]
    have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    rw [zeroTraceGraph_entry_test a hψ₁ hψK, zeroTraceGraph_entry_test b hψ₁ hψK, hab]
  filter_upwards [Filter.eventually_all.2 hEq] with x hx
  ext ij
  exact hx ij

/-- Continuous compactly supported vector tests determine the entire
zero-trace jet. -/
theorem zeroTraceGraph_eq_of_field_pairings {Ω : Set Cartesian} {a b : zeroTraceGraph Ω}
    (hPair : ∀ {v : Cartesian → Cartesian}, Continuous v → HasCompactSupport v →
      (∫ x : Cartesian, ⟪(a : SobolevJet).fst x, v x⟫_ℝ) =
        ∫ x : Cartesian, ⟪(b : SobolevJet).fst x, v x⟫_ℝ) :
    a = b := by
  apply zeroTraceGraph_fst_injective Ω
  apply Lp.ext
  have hEq (i : Fin 3) :
      (fun x : Cartesian ↦ (a : SobolevJet).fst x i) =ᵐ[volume]
        (fun x : Cartesian ↦ (b : SobolevJet).fst x i) := by
    let P : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj i
    let e : Cartesian := EuclideanSpace.single i 1
    have ha := (Lp.memLp (a : SobolevJet).fst).continuousLinearMap_comp P
    have hb := (Lp.memLp (b : SobolevJet).fst).continuousLinearMap_comp P
    refine ae_eq_of_integral_contDiff_smul_eq (ha.locallyIntegrable (by norm_num))
      (hb.locallyIntegrable (by norm_num)) ?_
    intro ψ hψ hψK
    let v := fun x : Cartesian ↦ ψ x • e
    have hv : Continuous v := hψ.continuous.smul continuous_const
    have hvK : HasCompactSupport v := hψK.smul_right
    have h := hPair hv hvK
    have hInner (z x : Cartesian) : ⟪z, v x⟫_ℝ = ψ x * z i := by
      simp [v, e, inner_smul_right, EuclideanSpace.inner_single_right]
    simpa only [hInner, smul_eq_mul] using h
  filter_upwards [Filter.eventually_all.2 hEq] with x hx
  ext i
  exact hx i

/-- The matrix trace on the Frobenius gradient component. -/
def gradientTrace : FrobeniusGradient →L[ℝ] ℝ :=
  ∑ i : Fin 3, (EuclideanSpace.proj (i, i) : FrobeniusGradient →L[ℝ] ℝ)

@[simp] theorem gradientTrace_apply (A : FrobeniusGradient) :
    gradientTrace A = ∑ i : Fin 3, A (i, i) := by
  simp [gradientTrace]

private theorem inner_gradient_eq_sum (ψ : Cartesian → ℝ) (x z : Cartesian) :
    ⟪z, gradient ψ x⟫_ℝ =
      ∑ i : Fin 3, fderiv ℝ ψ x (EuclideanSpace.single i 1) * z i := by
  have h (i : Fin 3) : gradient ψ x i = fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
    simpa only [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real] using
      (inner_gradient_left (f := ψ) (x := x) (y := EuclideanSpace.single i 1))
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪z i, gradient ψ x i⟫_ℝ = _
  rw [Real.inner_apply, h i, mul_comm]

set_option maxHeartbeats 600000 in
/-- The trace of the gradient entries is the distributional divergence
against a compactly supported C¹ scalar test. -/
theorem zeroTraceGraph_divergence_test {Ω : Set Cartesian} (w : zeroTraceGraph Ω)
    {ψ : Cartesian → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψK : HasCompactSupport ψ) :
    (∫ x : Cartesian, ψ x * gradientTrace ((w : SobolevJet).snd x)) =
      -(∫ x : Cartesian, ⟪(w : SobolevJet).fst x, gradient ψ x⟫_ℝ) := by
  let W := (w : SobolevJet)
  have hGrad := Lp.memLp W.snd
  have hVel := Lp.memLp W.fst
  let ψj := fun (i : Fin 3) (x : Cartesian) ↦ fderiv ℝ ψ x (EuclideanSpace.single i 1)
  have hψ₂ : MemLp ψ 2 volume := hψ.continuous.memLp_of_hasCompactSupport hψK
  have hA (i : Fin 3) : Integrable (fun x : Cartesian ↦ ψ x * W.snd x (i, i)) := by
    have hD := hGrad.continuousLinearMap_comp (EuclideanSpace.proj (i, i) : FrobeniusGradient →L[ℝ] ℝ)
    exact memLp_one_iff_integrable.mp (hD.smul hψ₂)
  have hV (i : Fin 3) : Integrable (fun x : Cartesian ↦ ψj i x * W.fst x i) := by
    have hψjC : Continuous (ψj i) := (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hψj₂ : MemLp (ψj i) 2 volume :=
      hψjC.memLp_of_hasCompactSupport (hψK.fderiv_apply ℝ _)
    have hF := hVel.continuousLinearMap_comp (EuclideanSpace.proj i : Cartesian →L[ℝ] ℝ)
    exact memLp_one_iff_integrable.mp (hF.smul hψj₂)
  change (∫ x : Cartesian, ψ x * gradientTrace (W.snd x)) = _
  calc
    _ = ∑ i : Fin 3, ∫ x : Cartesian, ψ x * W.snd x (i, i) := by
      simp only [gradientTrace_apply, Finset.mul_sum]
      exact integral_finsetSum Finset.univ fun i _ ↦ hA i
    _ = ∑ i : Fin 3, -(∫ x : Cartesian, ψj i x * W.fst x i) :=
      Finset.sum_congr rfl fun i _ ↦ zeroTraceGraph_entry_test w hψ hψK i i
    _ = -(∫ x : Cartesian, ⟪W.fst x, gradient ψ x⟫_ℝ) := by
      rw [Finset.sum_neg_distrib]
      simp only [inner_gradient_eq_sum]
      rw [integral_finsetSum Finset.univ (fun i _ ↦ hV i)]

/-- The global weak divergence identity determines the matrix trace of
the closed Sobolev jet almost everywhere. -/
theorem gradientTrace_eq_ae_of_divergence_test {Ω : Set Cartesian} (w : zeroTraceGraph Ω)
    {q : Cartesian → ℝ} (hq : MemLp q 2 volume)
    (hDiv : ∀ ψ : Cartesian → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x : Cartesian, ⟪(w : SobolevJet).fst x, gradient ψ x⟫_ℝ) = -(∫ x, q x * ψ x)) :
    (fun x : Cartesian ↦ gradientTrace ((w : SobolevJet).snd x)) =ᵐ[volume] q := by
  have hTr := (Lp.memLp (w : SobolevJet).snd).continuousLinearMap_comp gradientTrace
  refine ae_eq_of_integral_contDiff_smul_eq (hTr.locallyIntegrable (by norm_num))
    (hq.locallyIntegrable (by norm_num)) ?_
  intro ψ hψ hψK
  simp only [smul_eq_mul]
  rw [zeroTraceGraph_divergence_test w (hψ.of_le (by simp)) hψK, hDiv ψ hψ hψK, neg_neg]
  simp only [mul_comm]

end

end DropFormation.Manuscript.AppA.Lemma01JetIdentity
