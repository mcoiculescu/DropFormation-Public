import DropFormation.Manuscript.AppC.Lemma04AngularHolderMapping
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Real-valued representatives of line multipliers

A bounded real input stays real under a Fourier multiplier whose symbol is
Hermitian. The reflection and conjugation of the frequency test commute
with multiplying it by the symbol.
-/

namespace DropFormation.Manuscript.AppC.Lemma04RealMultiplier

open MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform RealInnerProductSpace SchwartzMap
open DropFormation.Manuscript.AppD.Lemma01Convolution (LInf)
open DropFormation.Manuscript.AppC.Lemma04DyadicMultiplier (lineMultiplier)
open DropFormation.Manuscript.AppC.Lemma04HolderInput (realProfileLInf realProfileLInf_ae)

noncomputable section

private def conjReflectTest (φ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (LinearIsometryEquiv.neg ℝ (E := ℝ)) φ).postcompCLM
      (Complex.conjCLE : ℂ →L[ℝ] ℂ)

private theorem conjReflectTest_apply (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    conjReflectTest φ x = conj (φ (-x)) := rfl

private theorem fourier_conjReflectTest (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (𝓕 (conjReflectTest φ)) x = conj ((𝓕 φ) x) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  change 𝓕 ((fun ξ => conj (φ ξ)) ∘ (LinearIsometryEquiv.neg ℝ (E := ℝ))) x = _
  rw [Real.fourier_comp_linearIsometry]
  change 𝓕 (fun ξ => conj (φ ξ)) (-x) = _
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  congr 1
  funext ξ
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, inner_neg_right, mul_neg,
    Complex.ofReal_neg, neg_mul, map_neg, neg_neg, Complex.conj_ofReal, Complex.conj_I]

private theorem conjReflectTest_mul {m : ℝ → ℂ} (hm : m.HasTemperateGrowth)
    (hSymm : ∀ ξ, conj (m (-ξ)) = m ξ) (φ : 𝓢(ℝ, ℂ)) :
    conjReflectTest (SchwartzMap.smulLeftCLM ℂ m φ) =
      SchwartzMap.smulLeftCLM ℂ m (conjReflectTest φ) := by
  ext1 ξ
  rw [conjReflectTest_apply, SchwartzMap.smulLeftCLM_apply_apply hm,
    SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul, smul_eq_mul, map_mul, hSymm,
    conjReflectTest_apply]

private theorem fourier_pair_of_rep {v : ℝ → ℂ} {g : LInf}
    (hg : (g : ℝ → ℂ) =ᵐ[volume] v) (φ : 𝓢(ℝ, ℂ)) :
    (𝓕 (Lp.toTemperedDistribution g)) φ = ∫ x : ℝ, (𝓕 φ) x * v x := by
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [hg] with x hx
  rw [smul_eq_mul, hx]

private theorem conj_pair (v : ℝ → ℂ) (φ : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, (𝓕 φ) x * conj (v x)) =
      conj (∫ x : ℝ, (𝓕 (conjReflectTest φ)) x * v x) := by
  rw [← integral_conj]
  congr 1
  funext x
  simp only [fourier_conjReflectTest, map_mul, Complex.conj_conj]

/-- A continuous bounded representative of a Hermitian multiplier on a
real bounded profile is real-valued at every point. -/
theorem im_eq_zero_of_lineMultiplier_realProfile {m : ℝ → ℂ} (hm : m.HasTemperateGrowth)
    (hSymm : ∀ ξ, conj (m (-ξ)) = m ξ)
    {f : ℝ → ℝ} {H : ℝ} (hf : Continuous f) (hbound : ∀ x, |f x| ≤ H)
    {u : ℝ → ℂ} (hu : Continuous u) (hmem : MemLp u ∞ volume)
    (hU : Lp.toTemperedDistribution (hmem.toLp u) =
      lineMultiplier m (Lp.toTemperedDistribution (realProfileLInf hf hbound))) :
    ∀ x : ℝ, (u x).im = 0 := by
  let v : ℝ → ℂ := fun x => conj (u x)
  have hv : MemLp v ∞ volume := hmem.star
  have hPair (φ : 𝓢(ℝ, ℂ)) :
      (∫ x : ℝ, (𝓕 φ) x * u x) =
        ∫ x : ℝ, (𝓕 (SchwartzMap.smulLeftCLM ℂ m φ)) x * (f x : ℂ) := by
    rw [← fourier_pair_of_rep hmem.coeFn_toLp, hU, lineMultiplier,
      FourierTransform.fourier_fourierInv_eq, TemperedDistribution.smulLeftCLM_apply_apply]
    exact fourier_pair_of_rep (realProfileLInf_ae hf hbound) _
  have hTD : Lp.toTemperedDistribution (hmem.toLp u) =
      Lp.toTemperedDistribution (hv.toLp v) := by
    apply (FourierTransform.fourierEquiv ℂ (𝓢'(ℝ, ℂ))).injective
    ext1 φ
    rw [FourierTransform.fourierEquiv_apply, FourierTransform.fourierEquiv_apply,
      fourier_pair_of_rep hmem.coeFn_toLp, fourier_pair_of_rep hv.coeFn_toLp]
    change (∫ x : ℝ, (𝓕 φ) x * u x) = ∫ x : ℝ, (𝓕 φ) x * conj (u x)
    symm
    rw [conj_pair u φ, hPair (conjReflectTest φ), ← conjReflectTest_mul hm hSymm φ,
      ← conj_pair (fun x => (f x : ℂ)) (SchwartzMap.smulLeftCLM ℂ m φ)]
    simp only [Complex.conj_ofReal]
    exact (hPair φ).symm
  have hLp : hmem.toLp u = hv.toLp v :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure ℝ)) (p := ∞)) hTD
  have hEqual : u = v := by
    refine Measure.eq_of_ae_eq (hmem.coeFn_toLp.symm.trans ?_) hu (Complex.continuous_conj.comp hu)
    rw [hLp]
    exact hv.coeFn_toLp
  intro x
  exact Complex.conj_eq_iff_im.mp (congrFun hEqual x).symm

open DropFormation.Manuscript.AppC.Lemma04OffZeroKernel (cylinderWeighted)
open DropFormation.Manuscript.AppC.Lemma04Strip

theorem cylinderWeighted_unweighted_hermitian {R e : ℝ} (hR : R ≠ 0) (ξ : ℝ) :
    conj (cylinderWeighted R e 0 (-ξ)) = cylinderWeighted R e 0 ξ := by
  simp only [cylinderWeighted, pow_zero, one_mul, Complex.ofReal_neg, cylinderMultiplier_neg]
  by_cases hξ : ξ = 0
  · subst ξ
    have h : cylinderMultiplier R e 0 = ((R⁻¹ / 6 + e / 2 : ℝ) : ℂ) := by
      simp only [cylinderMultiplier_zero, Complex.ofReal_add, Complex.ofReal_div,
        Complex.ofReal_inv, Complex.ofReal_ofNat]
    rw [Complex.ofReal_zero, h, Complex.conj_ofReal]
  · rw [cylinderMultiplier_ofReal hR hξ, Complex.conj_ofReal]

theorem hermitian_mul_argument {m : ℝ → ℂ} (hSymm : ∀ x, conj (m (-x)) = m x)
    (a ξ : ℝ) : conj (m (a * (-ξ))) = m (a * ξ) := by
  rw [mul_neg, hSymm]

/-- The angular derivative needs the factor `I` to preserve real data. -/
theorem hermitian_I_mul_deriv_mul_argument {m : ℝ → ℂ}
    (hSymm : ∀ x, conj (m (-x)) = m x) (a ξ : ℝ) :
    conj (Complex.I * deriv m (a * (-ξ))) = Complex.I * deriv m (a * ξ) := by
  have h := congrArg (fun f : ℝ → ℂ => deriv f (a * ξ)) (funext hSymm)
  change deriv (fun x => star (m (-x))) (a * ξ) = deriv m (a * ξ) at h
  rw [deriv.star, deriv_comp_neg, star_neg] at h
  change -conj (deriv m (-(a * ξ))) = deriv m (a * ξ) at h
  rw [mul_neg, map_mul, Complex.conj_I, neg_mul, ← mul_neg, h]

open Lemma04AngularHolderMapping Lemma04AngularKernelBounds

private theorem exists_real_holder_rep_of_complex {m : ℝ → ℂ} (hm : m.HasTemperateGrowth)
    (hSymm : ∀ ξ, conj (m (-ξ)) = m ξ)
    {f : ℝ → ℝ} {H : ℝ} (hf : Continuous f) (hbound : ∀ x, |f x| ≤ H)
    {u : ℝ → ℂ} (hu : Continuous u) (hmem : MemLp u ∞ volume)
    (hU : Lp.toTemperedDistribution (hmem.toLp u) =
      lineMultiplier m (Lp.toTemperedDistribution (realProfileLInf hf hbound)))
    {α B : ℝ} (hsup : ∀ x, ‖u x‖ ≤ B)
    (hHol : ∀ x y : ℝ, ‖u x - u y‖ ≤ B * |x - y| ^ α) :
    ∃ v : ℝ → ℝ, ∃ hv : Continuous v, ∃ hvBound : ∀ x, |v x| ≤ B,
        Lp.toTemperedDistribution (realProfileLInf hv hvBound) =
          lineMultiplier m (Lp.toTemperedDistribution (realProfileLInf hf hbound)) ∧
        ∀ x y : ℝ, |v x - v y| ≤ B * |x - y| ^ α := by
  let v : ℝ → ℝ := fun x => (u x).re
  have hv : Continuous v := Complex.continuous_re.comp hu
  have him := im_eq_zero_of_lineMultiplier_realProfile hm hSymm hf hbound hu hmem hU
  have heq (x : ℝ) : (v x : ℂ) = u x := by
    apply Complex.ext
    · simp [v]
    · simp [him x]
  have hvBound (x : ℝ) : |v x| ≤ B := by
    simpa only [← heq x, Complex.norm_real, Real.norm_eq_abs] using hsup x
  refine ⟨v, hv, hvBound, ?_, fun x y => ?_⟩
  · have hval : realProfileLInf hv hvBound = hmem.toLp u := by
      apply Lp.ext
      have heqAE : (fun x => (v x : ℂ)) =ᵐ[volume] u := Filter.Eventually.of_forall heq
      exact (realProfileLInf_ae hv hvBound).trans (heqAE.trans hmem.coeFn_toLp.symm)
    rw [hval, hU]
  · simpa only [← heq x, ← heq y, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      using hHol x y

/-- The exact angular cylinder operator has a real bounded Hölder output. -/
theorem cylinderAngular_orderOne_real_holder {K α : ℝ} (hK : 0 ≤ K)
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      ∀ {H : ℝ} {f : ℝ → ℝ}, 0 ≤ H → ∀ hf : ContDiff ℝ 1 f,
      ∀ hbound : ∀ x, |f x| ≤ H,
      (∀ x y : ℝ, |deriv f x - deriv f y| ≤ H * |x - y| ^ α) →
      ∃ v : ℝ → ℝ, ∃ hv : Continuous v, ∃ hvBound : ∀ x, |v x| ≤ C * H,
        Lp.toTemperedDistribution (realProfileLInf hv hvBound) =
          lineMultiplier (cylinderAngularSymbol R e)
            (Lp.toTemperedDistribution (realProfileLInf hf.continuous hbound)) ∧
        ∀ x y : ℝ, |v x - v y| ≤ C * H * |x - y| ^ α := by
  obtain ⟨C, hC, hMap⟩ := cylinderAngular_orderOne_holder hK hα hα₁
  refine ⟨C, hC, fun R hR e he H f hH hf hbound hHol => ?_⟩
  obtain ⟨u, hmem, hU, hu, hsup, hHol'⟩ := hMap R hR e he hH hf hbound hHol
  have hR₀ : R ≠ 0 := ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hR.1)
  exact exists_real_holder_rep_of_complex (cylinderAngularSymbol_temperate hK hR he)
    (hermitian_mul_argument (cylinderWeighted_unweighted_hermitian hR₀) _) hf.continuous hbound
    hu hmem hU hsup hHol'

/-- The angular weighted kernel preserves real bounded Hölder data. -/
theorem cylinderAngular_orderZero_real_holder {K α : ℝ} (hK : 0 ≤ K)
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      ∀ {H : ℝ} {f : ℝ → ℝ}, 0 ≤ H → ∀ hf : Continuous f,
      ∀ hbound : ∀ x, |f x| ≤ H,
      (∀ x y : ℝ, |f x - f y| ≤ H * |x - y| ^ α) →
      ∃ v : ℝ → ℝ, ∃ hv : Continuous v, ∃ hvBound : ∀ x, |v x| ≤ C * H,
        Lp.toTemperedDistribution (realProfileLInf hv hvBound) =
          lineMultiplier (cylinderAngularLinearSymbol R e)
            (Lp.toTemperedDistribution (realProfileLInf hf hbound)) ∧
        ∀ x y : ℝ, |v x - v y| ≤ C * H * |x - y| ^ α := by
  obtain ⟨C, hC, hMap⟩ := cylinderAngular_orderZero_holder hK hα hα₁
  refine ⟨C, hC, fun R hR e he H f hH hf hbound hHol => ?_⟩
  obtain ⟨u, hmem, hU, hu, hsup, hHol'⟩ := hMap R hR e he hH hf hbound hHol
  have hR₀ : R ≠ 0 := ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hR.1)
  exact exists_real_holder_rep_of_complex (cylinderAngularLinearSymbol_temperate hK hR he)
    (hermitian_I_mul_deriv_mul_argument (cylinderWeighted_unweighted_hermitian hR₀) _) hf hbound
    hu hmem hU hsup hHol'

end

end DropFormation.Manuscript.AppC.Lemma04RealMultiplier
