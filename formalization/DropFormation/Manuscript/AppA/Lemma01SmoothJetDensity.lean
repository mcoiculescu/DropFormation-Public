import DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph
import DropFormation.Manuscript.AppA.Lemma02ZeroTrace
import DropFormation.Manuscript.AppA.Lemma03MollifierConvergence
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Smooth density in the zero-trace Sobolev graph

Mollification of a compactly supported C¹ field preserves support inside
the open domain for a sufficiently small kernel. Both the field and its
first derivative converge in the global L² norm. The support argument
extends the scalar construction in `Lemma02C1Test` to Cartesian fields.
-/

namespace DropFormation.Manuscript.AppA.Lemma01SmoothJetDensity

open Filter Function MeasureTheory Metric Set
open Lemma01ZeroTraceGraph Lemma03LocalMollify Lemma03MollifierConvergence Lemma03Translation
open Lemma02ZeroTrace
open scoped ContDiff Convolution ENNReal Pointwise Topology

noncomputable section

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

private theorem fderiv_mollify_cartesian {u : Cartesian → Cartesian} {K : Cartesian → ℝ}
    (hu : ContDiff ℝ 1 u) (huK : HasCompactSupport u)
    (hK : Continuous K) (hKK : HasCompactSupport K) :
    fderiv ℝ (mollify volume K u) = mollify volume K (fderiv ℝ u) := by
  let L : ℝ →L[ℝ] Cartesian →L[ℝ] Cartesian := ContinuousLinearMap.lsmul ℝ ℝ
  have hConv : mollify volume K u = K ⋆[L, volume] u :=
    funext fun _ ↦ convolution_lsmul_swap.symm
  have hL : L.precompR Cartesian =
      ContinuousLinearMap.lsmul ℝ ℝ (E := Cartesian →L[ℝ] Cartesian) := by
    ext c A
    rfl
  funext x
  rw [hConv, (huK.hasFDerivAt_convolution_right L
    (hK.integrable_of_hasCompactSupport hKK).locallyIntegrable hu x).fderiv, hL]
  exact convolution_lsmul_swap

private theorem tendsto_translate_error {F : Type*} [NormedAddCommGroup F]
    {f : Cartesian → F} (hf : MemLp f 2 volume) :
    Tendsto (fun t : Cartesian ↦ eLpNorm (fun x ↦ f (x - t) - f x) 2 volume)
      (𝓝 0) (𝓝 0) := by
  have hNeg : Tendsto (fun t : Cartesian ↦ -t) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using continuous_neg.tendsto (0 : Cartesian)
  simpa only [Function.comp_def, sub_eq_add_neg] using
    (tendsto_eLpNorm_translate_sub volume (by norm_num) hf).comp hNeg

/-- Approximate a C¹ compactly supported Cartesian field and its derivative
in global L² by a smooth field with support still inside the open domain. -/
theorem exists_smooth_field_approximation_c1 {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    {u : Cartesian → Cartesian} (hu : ContDiff ℝ 1 u) (huK : HasCompactSupport u)
    (huΩ : tsupport u ⊆ Ω) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ v : Cartesian → Cartesian, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ Ω ∧
      eLpNorm (v - u) 2 volume ≤ ε ∧
      eLpNorm (fderiv ℝ v - fderiv ℝ u) 2 volume ≤ ε := by
  have hu₂ := memLp_testField hu huK
  have hDu₂ : MemLp (fderiv ℝ u) 2 volume :=
    (hu.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (huK.fderiv ℝ)
  obtain ⟨ρ, hρ, hMargin⟩ := huK.exists_cthickening_subset_open hΩ huΩ
  have hTranslate := (ENNReal.tendsto_nhds_zero.1 (tendsto_translate_error hu₂) ε hε).and
    (ENNReal.tendsto_nhds_zero.1 (tendsto_translate_error hDu₂) ε hε)
  obtain ⟨δ, hδ, hSmall⟩ := Metric.eventually_nhds_iff_ball.1 hTranslate
  let r := min ρ δ
  have hr : 0 < r := lt_min hρ hδ
  let bump : ContDiffBump (0 : Cartesian) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let K := bump.normed volume
  let v := mollify volume K u
  have hKK : HasCompactSupport K := bump.hasCompactSupport_normed
  have hKball : support K ⊆ ball (0 : Cartesian) r := by
    simpa only [K, bump.support_normed_eq] using
      (Subset.rfl : ball (0 : Cartesian) r ⊆ ball 0 r)
  have hv : ContDiff ℝ ∞ v := contDiff_mollify volume bump.contDiff_normed hKK
    (hu₂.locallyIntegrable (by norm_num))
  have hvK : HasCompactSupport v :=
    huK.convolution (ContinuousLinearMap.lsmul ℝ ℝ).flip hKK
  have hvΩ : tsupport v ⊆ Ω := by
    apply (closure_minimal ?_ Metric.isClosed_cthickening).trans hMargin
    intro x hx
    have hsum : x ∈ support K + support u :=
      support_convolution_subset_swap (ContinuousLinearMap.lsmul ℝ ℝ).flip hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp hsum
    apply mem_cthickening_of_dist_le _ _ _ _ (subset_tsupport u hz)
    simpa only [dist_eq_norm, add_sub_cancel_right, sub_zero] using
      (mem_ball.1 (hKball hy)).le.trans (min_le_left ρ δ)
  have hKδ (x : Cartesian) (hx : x ∈ support K) : x ∈ ball 0 δ :=
    ball_subset_ball (min_le_right ρ δ) (hKball hx)
  refine ⟨v, hv, hvK, hvΩ, ?_, ?_⟩
  · exact eLpNorm_mollify_sub_le volume bump.continuous_normed hKK bump.nonneg_normed
      bump.integral_normed hu₂ (fun x hx ↦ (hSmall x (hKδ x hx)).1)
  · change eLpNorm (fderiv ℝ (mollify volume K u) - fderiv ℝ u) 2 volume ≤ ε
    rw [fderiv_mollify_cartesian hu huK bump.continuous_normed hKK]
    exact eLpNorm_mollify_sub_le volume bump.continuous_normed hKK bump.nonneg_normed
      bump.integral_normed hDu₂ (fun x hx ↦ (hSmall x (hKδ x hx)).2)

private def toFrobenius : (Cartesian →L[ℝ] Cartesian) →L[ℝ] FrobeniusGradient :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 × Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun ij : Fin 3 × Fin 3 ↦
      (EuclideanSpace.proj ij.1).comp
        (ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single ij.2 1)))

private theorem toFrobenius_fderiv (u : Cartesian → Cartesian) (x : Cartesian) :
    toFrobenius (fderiv ℝ u x) = gradientEntries u x := rfl

private theorem norm_sub_toLp_le {F : Type*} [NormedAddCommGroup F]
    {f g : Cartesian → F} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    {ε : ℝ} (hε : 0 ≤ ε) (h : eLpNorm (f - g) 2 volume ≤ ENNReal.ofReal ε) :
    ‖hf.toLp f - hg.toLp g‖ ≤ ε := by
  rw [← MemLp.toLp_sub, Lp.norm_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hε)

private theorem testJet_snd_eq_gradient_map {u : Cartesian → Cartesian}
    (hu : ContDiff ℝ 1 u) (huK : HasCompactSupport u) :
    let hDu : MemLp (fderiv ℝ u) 2 volume :=
      (hu.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (huK.fderiv ℝ)
    (testJet u hu huK).snd = (toFrobenius.compLpL 2 volume) (hDu.toLp (fderiv ℝ u)) := by
  intro hDu
  apply Lp.ext
  rw [testJet_snd]
  have hComp := toFrobenius.coeFn_compLpL (p := 2) (hDu.toLp (fderiv ℝ u))
  filter_upwards [(memLp_testGradient hu huK).coeFn_toLp, hComp, hDu.coeFn_toLp]
    with x hMatrix hMap hDerivative
  rw [hMatrix, hMap, hDerivative, toFrobenius_fderiv]

/-- Jets of the C∞ compactly supported fields in the open domain. -/
def smoothTestJets (Ω : Set Cartesian) : Set SobolevJet :=
  {w | ∃ (u : Cartesian → Cartesian) (hu : ContDiff ℝ ∞ u) (huK : HasCompactSupport u),
    tsupport u ⊆ Ω ∧ w = testJet u (hu.of_le (by simp)) huK}

private theorem testJet_mem_closure_smoothTestJets {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    {u : Cartesian → Cartesian} (hu : ContDiff ℝ 1 u) (huK : HasCompactSupport u)
    (huΩ : tsupport u ⊆ Ω) : testJet u hu huK ∈ closure (smoothTestJets Ω) := by
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  let C := ‖toFrobenius‖
  let η := ε / (2 * (1 + C))
  have hC : 0 ≤ C := norm_nonneg toFrobenius
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨v, hv, hvK, hvΩ, hField, hDeriv⟩ := exists_smooth_field_approximation_c1 hΩ hu huK huΩ
    (ε := ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  let hv₁ : ContDiff ℝ 1 v := hv.of_le (by simp)
  let z := testJet v hv₁ hvK - testJet u hu huK
  refine ⟨testJet v hv₁ hvK, ⟨v, hv, hvK, hvΩ, rfl⟩, ?_⟩
  have hF : ‖z.fst‖ ≤ η :=
    norm_sub_toLp_le (memLp_testField hv₁ hvK) (memLp_testField hu huK) hη.le hField
  have hD : ‖z.snd‖ ≤ C * η := by
    change ‖(testJet v hv₁ hvK).snd - (testJet u hu huK).snd‖ ≤ C * η
    rw [testJet_snd_eq_gradient_map hv₁ hvK, testJet_snd_eq_gradient_map hu huK, ← map_sub]
    change ‖toFrobenius.compLp _‖ ≤ C * η
    exact (toFrobenius.norm_compLp_le _).trans (mul_le_mul_of_nonneg_left
      (norm_sub_toLp_le
        ((hv₁.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hvK.fderiv ℝ))
        ((hu.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (huK.fderiv ℝ))
        hη.le hDeriv) hC)
  have hNorm : ‖z‖ ≤ (1 + C) * η := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have hF₂ := (sq_le_sq₀ (norm_nonneg _) hη.le).2 hF
    have hD₂ := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC hη.le)).2 hD
    nlinarith only [hF₂, hD₂, mul_nonneg hC (sq_nonneg η)]
  rw [dist_comm, dist_eq_norm]
  change ‖z‖ < ε
  refine hNorm.trans_lt ?_
  have hC₁ : 0 < 1 + C := by positivity
  have hProduct : (1 + C) * η = ε / 2 := by
    dsimp only [η]
    field_simp
  rw [hProduct]
  exact half_lt_self hε

/-- On an open domain, the zero-trace graph is the closure of its smooth
compactly supported test jets. -/
theorem zeroTraceGraph_eq_closure_smoothTestJets {Ω : Set Cartesian} (hΩ : IsOpen Ω) :
    (zeroTraceGraph Ω : Set SobolevJet) = closure (smoothTestJets Ω) := by
  apply Subset.antisymm
  · change closure (LinearMap.range (testJetLinear Ω) : Set SobolevJet) ⊆ _
    apply closure_minimal ?_ isClosed_closure
    rintro _ ⟨u, rfl⟩
    exact testJet_mem_closure_smoothTestJets hΩ u.property.1 u.property.2.1 u.property.2.2
  · apply closure_minimal ?_ (isClosed_zeroTraceGraph Ω)
    rintro _ ⟨u, hu, huK, huΩ, rfl⟩
    exact testJet_mem_zeroTraceGraph (hu.of_le (by simp)) huK huΩ

private def entriesOperator (A : FrobeniusGradient) : Cartesian →L[ℝ] Cartesian :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 ↦ ∑ j : Fin 3,
      A (i, j) • (EuclideanSpace.proj j : Cartesian →L[ℝ] ℝ))

private theorem entriesOperator_apply (A : FrobeniusGradient) (v : Cartesian) (i : Fin 3) :
    entriesOperator A v i = ∑ j : Fin 3, A (i, j) * v j := by
  change (∑ j : Fin 3, A (i, j) • (EuclideanSpace.proj j : Cartesian →L[ℝ] ℝ)) v = _
  simp only [sum_apply, smul_apply, smul_eq_mul]
  rfl

private theorem entriesOperator_single (A : FrobeniusGradient) (i j : Fin 3) :
    entriesOperator A (EuclideanSpace.single j 1) i = A (i, j) := by
  rw [entriesOperator_apply]
  simp [PiLp.single_apply, mul_ite]

private theorem norm_entriesOperator_le (A : FrobeniusGradient) : ‖entriesOperator A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq (entriesOperator A v),
    EuclideanSpace.real_norm_sq_eq A, EuclideanSpace.real_norm_sq_eq v, Fintype.sum_prod_type,
    Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [entriesOperator_apply]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private def entriesOperatorLinear : FrobeniusGradient →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
  LinearMap.mkContinuous
    { toFun := entriesOperator
      map_add' := by
        intro A B
        apply ContinuousLinearMap.ext
        intro v
        ext i
        simp only [entriesOperator_apply, add_apply, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c A
        apply ContinuousLinearMap.ext
        intro v
        ext i
        simp only [entriesOperator_apply, smul_apply, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_assoc, Finset.mul_sum] }
    1 fun A ↦ by
      change ‖entriesOperator A‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact norm_entriesOperator_le A

private theorem norm_entriesOperatorLinear_le_one : ‖entriesOperatorLinear‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
  exact (norm_entriesOperator_le A).trans_eq (one_mul _).symm

private theorem entriesOperator_toFrobenius (A : Cartesian →L[ℝ] Cartesian) :
    entriesOperator (toFrobenius A) = A := by
  apply ContinuousLinearMap.ext
  intro v
  have hBasis : (∑ j : Fin 3, v j • EuclideanSpace.single j 1) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  rw [← hBasis, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  ext i
  exact entriesOperator_single (toFrobenius A) i j

/-- Restrict the gradient of a global jet to the domain and represent it
by the corresponding continuous linear operator at each point. -/
def operatorGradientOn (Ω : Set Cartesian) : SobolevJet →L[ℝ] GradientLp Ω :=
  (entriesOperatorLinear.compLpL 2 (volume.restrict Ω)).comp
    ((LpToLpRestrictCLM Cartesian FrobeniusGradient ℝ volume 2 Ω).comp (WithLp.sndL 2 ℝ _ _))

private theorem operatorGradientOn_ae (Ω : Set Cartesian) (w : SobolevJet) :
    ⇑(operatorGradientOn Ω w) =ᵐ[volume.restrict Ω] fun x ↦ entriesOperator (w.snd x) := by
  let g := LpToLpRestrictCLM Cartesian FrobeniusGradient ℝ volume 2 Ω w.snd
  have hRestrict := LpToLpRestrictCLM_coeFn ℝ Ω w.snd
  have hMatrix := entriesOperatorLinear.coeFn_compLpL (p := 2) g
  filter_upwards [hRestrict, hMatrix] with x hx hmx
  change (entriesOperatorLinear.compLpL 2 (volume.restrict Ω) g) x = _
  exact hmx.trans (congrArg entriesOperator hx)

/-- The restricted operator-norm L² gradient is bounded by the global
Frobenius L² gradient. -/
theorem norm_operatorGradientOn_le (Ω : Set Cartesian) (w : SobolevJet) :
    ‖operatorGradientOn Ω w‖ ≤ ‖w.snd‖ := by
  let g := LpToLpRestrictCLM Cartesian FrobeniusGradient ℝ volume 2 Ω w.snd
  change ‖entriesOperatorLinear.compLp g‖ ≤ _
  calc
    _ ≤ ‖entriesOperatorLinear‖ * ‖g‖ := entriesOperatorLinear.norm_compLp_le _
    _ ≤ ‖g‖ := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right norm_entriesOperatorLinear_le_one (norm_nonneg g)
    _ ≤ _ := norm_Lp_toLp_restrict_le Ω w.snd

theorem operatorGradientOn_entry_ae (Ω : Set Cartesian) (w : SobolevJet) (i j : Fin 3) :
    (fun x ↦ operatorGradientOn Ω w x (EuclideanSpace.single j 1) i) =ᵐ[volume.restrict Ω]
      fun x ↦ w.snd x (i, j) := by
  filter_upwards [operatorGradientOn_ae Ω w] with x hx
  rw [hx, entriesOperator_single]

theorem divergenceLp_operatorGradientOn_ae (Ω : Set Cartesian) (w : SobolevJet) :
    ⇑(divergenceLp Ω (operatorGradientOn Ω w)) =ᵐ[volume.restrict Ω]
      fun x ↦ ∑ i : Fin 3, w.snd x (i, i) := by
  have hEntries := ae_all_iff.2 (fun i : Fin 3 ↦ operatorGradientOn_entry_ae Ω w i i)
  filter_upwards [divergenceLp_ae Ω (operatorGradientOn Ω w), hEntries] with x hx hi
  rw [hx, divergenceOf]
  exact Finset.sum_congr rfl fun i _ ↦ hi i

/-- The restricted derivative of a zero-trace jet lies in the L²
closure of the smooth test gradients used in the weak Korn estimate. -/
theorem operatorGradientOn_mem_closure_smoothTestGradients {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    (w : zeroTraceGraph Ω) :
    operatorGradientOn Ω w ∈ closure (smoothTestGradients Ω) := by
  have hImage : smoothTestJets Ω ⊆ (operatorGradientOn Ω) ⁻¹' closure (smoothTestGradients Ω) := by
    rintro _ ⟨u, hu, huK, huΩ, rfl⟩
    apply subset_closure
    refine ⟨u, hu, huK, huΩ, ?_⟩
    apply Lp.ext
    refine (operatorGradientOn_ae Ω _).trans ?_
    refine Filter.EventuallyEq.trans ?_ (MemLp.coeFn_toLp _).symm
    have hMatrix := ae_restrict_of_ae (s := Ω)
      (memLp_testGradient (hu.of_le (by simp)) huK).coeFn_toLp
    filter_upwards [hMatrix] with x hx
    rw [testJet_snd, hx, ← toFrobenius_fderiv, entriesOperator_toFrobenius]
  have hw : (w : SobolevJet) ∈ closure (smoothTestJets Ω) := by
    rw [← zeroTraceGraph_eq_closure_smoothTestJets hΩ]
    exact w.property
  exact closure_minimal hImage (isClosed_closure.preimage (operatorGradientOn Ω).continuous) hw

end

end DropFormation.Manuscript.AppA.Lemma01SmoothJetDensity
