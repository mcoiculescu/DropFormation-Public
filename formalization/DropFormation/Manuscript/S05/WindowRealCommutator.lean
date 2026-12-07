import DropFormation.Manuscript.AppC.Lemma04CommutatorHolder
import DropFormation.Manuscript.AppC.Lemma04RealMultiplier
import DropFormation.Manuscript.AppC.Lemma04SeparatedCommutator
import DropFormation.Manuscript.AppC.Lemma05DistributionDilation
import Mathlib.Tactic.Ring

/-!
# Real bounded representatives of the cutoff commutator

The angular cylinder symbol is Hermitian and the spatial cutoff is real.
The commutator therefore pairs with the real part of its bounded
representative, with the same Hölder and separation estimates.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.S05.WindowRealCommutator

open MeasureTheory Set
open scoped ComplexConjugate FourierTransform SchwartzMap
open AppC.Lemma04AngularKernelBounds AppC.Lemma04CommutatorExtension
open AppC.Lemma04DyadicMultiplier AppC.Lemma04HolderInput
open AppC.Lemma04RealMultiplier AppC.Lemma04SchwartzApproximation AppC.Lemma04SeparatedConvolution
open AppC.Lemma05DistributionDilation

noncomputable section

private def conjugateTest (φ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  φ.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)

private theorem conjugateTest_apply (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    conjugateTest φ x = conj (φ x) := rfl

private def conjugateReflectTest (φ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  conjugateTest (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (LinearIsometryEquiv.neg ℝ (E := ℝ)) φ)

private theorem conjugateReflectTest_apply (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    conjugateReflectTest φ x = conj (φ (-x)) := rfl

private theorem fourier_conjugateReflectTest (φ : 𝓢(ℝ, ℂ)) :
    𝓕 (conjugateReflectTest φ) = conjugateTest (𝓕 φ) := by
  apply SchwartzMap.ext
  intro x
  rw [conjugateTest_apply, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  change 𝓕 ((fun ξ => conj (φ ξ)) ∘ (LinearIsometryEquiv.neg ℝ (E := ℝ))) x = _
  rw [Real.fourier_comp_linearIsometry]
  change 𝓕 (fun ξ => conj (φ ξ)) (-x) = _
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  congr 1
  funext ξ
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, inner_neg_right, mul_neg,
    Complex.ofReal_neg, neg_mul, map_neg, neg_neg, Complex.conj_ofReal, Complex.conj_I]

private theorem fourierInv_conjugateTest (φ : 𝓢(ℝ, ℂ)) :
    𝓕⁻ (conjugateTest φ) = conjugateReflectTest (𝓕⁻ φ) := by
  apply (FourierTransform.fourierEquiv ℂ (𝓢(ℝ, ℂ))).injective
  simp only [FourierTransform.fourierEquiv_apply, FourierTransform.fourier_fourierInv_eq,
    fourier_conjugateReflectTest]

private theorem conjugateReflectTest_mul {m : ℝ → ℂ} (hm : m.HasTemperateGrowth)
    (hSymm : ∀ ξ, conj (m (-ξ)) = m ξ) (φ : 𝓢(ℝ, ℂ)) :
    conjugateReflectTest (SchwartzMap.smulLeftCLM ℂ m φ) =
      SchwartzMap.smulLeftCLM ℂ m (conjugateReflectTest φ) := by
  apply SchwartzMap.ext
  intro ξ
  rw [conjugateReflectTest_apply, SchwartzMap.smulLeftCLM_apply_apply hm,
    SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul, smul_eq_mul, map_mul, hSymm,
    conjugateReflectTest_apply]

private def HasRealPairing (U : 𝓢'(ℝ, ℂ)) : Prop :=
  ∀ φ : 𝓢(ℝ, ℂ), U (conjugateTest φ) = conj (U φ)

private theorem lineMultiplier_hasRealPairing {m : ℝ → ℂ} (hm : m.HasTemperateGrowth)
    (hSymm : ∀ ξ, conj (m (-ξ)) = m ξ) {U : 𝓢'(ℝ, ℂ)} (hU : HasRealPairing U) :
    HasRealPairing (lineMultiplier m U) := by
  intro φ
  simp only [lineMultiplier, TemperedDistribution.fourierInv_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.fourier_apply,
    fourierInv_conjugateTest, ← conjugateReflectTest_mul hm hSymm, fourier_conjugateReflectTest]
  exact hU _

private theorem realCutoff_hasRealPairing (χ : 𝓢(ℝ, ℝ)) {U : 𝓢'(ℝ, ℂ)}
    (hU : HasRealPairing U) :
    HasRealPairing (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ => (χ x : ℂ)) U) := by
  let χC := fun x : ℝ => (χ x : ℂ)
  have hχ : χC.HasTemperateGrowth := (complexSchwartz χ).hasTemperateGrowth
  intro φ
  have hTest : SchwartzMap.smulLeftCLM ℂ χC (conjugateTest φ) =
      conjugateTest (SchwartzMap.smulLeftCLM ℂ χC φ) := by
    apply SchwartzMap.ext
    intro x
    simp only [SchwartzMap.smulLeftCLM_apply_apply hχ, conjugateTest_apply, χC,
      smul_eq_mul, map_mul, Complex.conj_ofReal]
  change TemperedDistribution.smulLeftCLM ℂ χC U (conjugateTest φ) =
    conj (TemperedDistribution.smulLeftCLM ℂ χC U φ)
  rw [TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.smulLeftCLM_apply_apply, hTest]
  exact hU _

private theorem realProfile_pairing {f : ℝ → ℝ} {B : ℝ} (hf : Continuous f)
    (hB : ∀ x : ℝ, |f x| ≤ B) (φ : 𝓢(ℝ, ℂ)) :
    (Lp.toTemperedDistribution (realProfileLInf hf hB)) φ = ∫ x : ℝ, φ x * (f x : ℂ) := by
  rw [Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [realProfileLInf_ae hf hB] with x hx
  rw [smul_eq_mul, hx]

private theorem realProfile_hasRealPairing {f : ℝ → ℝ} {B : ℝ} (hf : Continuous f)
    (hB : ∀ x : ℝ, |f x| ≤ B) : HasRealPairing (Lp.toTemperedDistribution (realProfileLInf hf hB)) := by
  intro φ
  simp only [realProfile_pairing, ← integral_conj, conjugateTest_apply, map_mul, Complex.conj_ofReal]

private theorem cylinderAngularCommutator_real_pairing {K R e : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (χ : 𝓢(ℝ, ℝ))
    {f : ℝ → ℝ} {B : ℝ} (hf : Continuous f) (hB : ∀ x : ℝ, |f x| ≤ B) :
    HasRealPairing (cylinderAngularCommutator R e χ (Lp.toTemperedDistribution (realProfileLInf hf hB))) := by
  have hR₀ : R ≠ 0 := ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hR.1)
  have hm := cylinderAngularSymbol_temperate hK hR he
  have hSym : ∀ ξ, conj (cylinderAngularSymbol R e (-ξ)) = cylinderAngularSymbol R e ξ :=
    hermitian_mul_argument (cylinderWeighted_unweighted_hermitian (e := e) hR₀) (2 * Real.pi)
  have hU := realProfile_hasRealPairing hf hB
  have hLeft := realCutoff_hasRealPairing χ (lineMultiplier_hasRealPairing hm hSym hU)
  have hRight := lineMultiplier_hasRealPairing hm hSym (realCutoff_hasRealPairing χ hU)
  intro φ
  simp only [cylinderAngularCommutator, sub_apply, map_sub]
  exact congrArg₂ (· - ·) (hLeft φ) (hRight φ)

private theorem real_part_pairs_of_real_pairing (U : 𝓢'(ℝ, ℂ)) (v : ℝ → ℂ) {B : ℝ}
    (hv : Continuous v) (hB : ∀ x : ℝ, ‖v x‖ ≤ B)
    (hPair : ∀ φ : 𝓢(ℝ, ℂ), U φ = ∫ x : ℝ, φ x * v x) (hUReal : HasRealPairing U)
    (φ : 𝓢(ℝ, ℂ)) : U φ = ∫ x : ℝ, φ x * ((v x).re : ℂ) := by
  have hConjPair : U φ = ∫ x : ℝ, φ x * conj (v x) := by
    calc
      U φ = conj (U (conjugateTest φ)) := by rw [hUReal φ, Complex.conj_conj]
      _ = _ := by
        rw [hPair, ← integral_conj]
        congr 1
        funext x
        simp only [conjugateTest_apply, map_mul, Complex.conj_conj]
  have hInt {g : ℝ → ℂ} (hg : Continuous g) (hgB : ∀ x : ℝ, ‖g x‖ ≤ B) :
      Integrable (fun x : ℝ => φ x * g x) := by
    refine (φ.integrable.norm.mul_const B).mono'
      (φ.continuous.mul hg).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hgB x) (norm_nonneg _)
  have hConjInt := hInt (g := fun x => conj (v x)) (Complex.continuous_conj.comp hv)
    (fun x => by simpa only [Complex.norm_conj] using hB x)
  calc
    U φ = (2 : ℂ)⁻¹ * (U φ + U φ) := by ring
    _ = (2 : ℂ)⁻¹ * ((∫ x : ℝ, φ x * v x) + ∫ x : ℝ, φ x * conj (v x)) := by
      rw [← hPair φ, ← hConjPair]
    _ = ∫ x : ℝ, (2 : ℂ)⁻¹ * (φ x * v x + φ x * conj (v x)) := by
      rw [integral_const_mul, integral_add (hInt hv hB) hConjInt]
    _ = _ := by
      congr 1
      funext x
      rw [Complex.re_eq_add_conj]
      ring

/-- The cylinder commutator on a real profile has a real Hölder representative
with the same sharp cutoff and input bounds as the complex pairing. -/
theorem cylinderAngularCommutator_real_holder {K α : ℝ} (hK : 0 ≤ K)
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      ∀ (χ : 𝓢(ℝ, ℝ)) {J H : ℝ} {f : ℝ → ℝ}, 0 ≤ J → 0 ≤ H → ∀ hf : Continuous f,
      ∀ hbound : ∀ x, |f x| ≤ H,
      (∀ x y : ℝ, |f x - f y| ≤ H * |x - y| ^ α) →
      (∀ x, |deriv χ x| ≤ J) → (∀ x, |deriv (deriv χ) x| ≤ J) →
      (∀ x, |deriv (deriv (deriv χ)) x| ≤ J) →
      ∃ v : ℝ → ℝ, Continuous v ∧ (∀ x, |v x| ≤ C * J * H) ∧
        (∀ x y : ℝ, |v x - v y| ≤ C * J * H * |x - y| ^ α) ∧
        ∀ φ : 𝓢(ℝ, ℂ),
          cylinderAngularCommutator R e χ
              (Lp.toTemperedDistribution (realProfileLInf hf hbound)) φ =
            ∫ x : ℝ, φ x * (v x : ℂ) := by
  obtain ⟨C, hC, hEstimate⟩ := cylinderAngularCommutator_holder hK hα hα₁
  refine ⟨C, hC, ?_⟩
  intro R hR e he χ J H f hJ hH hf hbound hHolder hχ₁ hχ₂ hχ₃
  obtain ⟨w, hw, hSup, hInc, hPair⟩ :=
    hEstimate R hR e he χ hJ hH hf hbound hHolder hχ₁ hχ₂ hχ₃
  refine ⟨fun x => (w x).re, Complex.continuous_re.comp hw, ?_, ?_, ?_⟩
  · exact fun x => (Complex.abs_re_le_norm (w x)).trans (hSup x)
  · intro x y
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm (w x - w y)).trans (hInc x y)
  · exact real_part_pairs_of_real_pairing
      (cylinderAngularCommutator R e χ
        (Lp.toTemperedDistribution (realProfileLInf hf hbound)))
      w hw hSup hPair (cylinderAngularCommutator_real_pairing hK hR he χ hf hbound)

/-- The real part of the explicit separated-support profile represents the
cylinder commutator and retains its uniform exponential Hölder estimate. -/
theorem cylinderAngularCommutator_separated_real_holder {K α : ℝ} (hK : 0 ≤ K)
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ c > 0, ∃ C > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      ∀ {d J B : ℝ}, 0 < d → 0 ≤ J → 0 ≤ B →
      ∀ (χ : 𝓢(ℝ, ℝ)) {f : ℝ → ℝ} (hf : Continuous f)
        (hB : ∀ y, |f y| ≤ B),
        (∀ x, |χ x| ≤ J) → (∀ x, |deriv χ x| ≤ J) →
        (∀ x ∈ tsupport (χ : ℝ → ℝ), ∀ y, |x - y| < d → f y = 0) →
      let v := fun x : ℝ => (angularSeparatedProfile R e d χ f x).re
      let M := C * J * (1 + d⁻¹ ^ 2) * Real.exp (-c * d) * B
      Continuous v ∧ (∀ x, |v x| ≤ M) ∧ (∀ x y, |v x - v y| ≤ M * |x - y| ^ α) ∧
        ∀ φ : 𝓢(ℝ, ℂ), cylinderAngularCommutator R e χ
          (Lp.toTemperedDistribution (realProfileLInf hf hB)) φ =
            ∫ x : ℝ, φ x * (v x : ℂ) := by
  obtain ⟨c, hc, C, hC, hEstimate⟩ := cylinderAngularCommutator_separated_holder hK hα hα₁
  refine ⟨c, hc, C, hC, ?_⟩
  intro R hR e he d J B hd hJ hB₀ χ f hf hB hχ hχ' hgap
  let w := angularSeparatedProfile R e d χ f
  obtain ⟨hw, hSup, hInc, hPair⟩ := hEstimate R hR e he hd hJ hB₀ χ hf hB hχ hχ' hgap
  refine ⟨Complex.continuous_re.comp hw, ?_, ?_, ?_⟩
  · exact fun x => (Complex.abs_re_le_norm (w x)).trans (hSup x)
  · intro x y
    change |(w x).re - (w y).re| ≤ _
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm (w x - w y)).trans (hInc x y)
  · exact real_part_pairs_of_real_pairing
      (cylinderAngularCommutator R e χ
        (Lp.toTemperedDistribution (realProfileLInf hf hB)))
      w hw hSup hPair (cylinderAngularCommutator_real_pairing hK hR he χ hf hB)

/-- The physical commutator representative is evaluated at `a*x` in the dilated equation. -/
theorem dilatedCylinderCommutator_pairing {K R e a B : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (ha : 0 < a) (χ : 𝓢(ℝ, ℝ))
    {f v : ℝ → ℝ} (hf : Continuous f) (hB : ∀ x : ℝ, |f x| ≤ B)
    (hPair : ∀ φ : 𝓢(ℝ, ℂ),
      cylinderAngularCommutator R e (dilateCutoff a ha χ)
        (Lp.toTemperedDistribution (realProfileLInf hf hB)) φ =
        ∫ x : ℝ, φ x * (v x : ℂ)) (φ : 𝓢(ℝ, ℂ)) :
    dilatedCylinderCommutator R e a χ
      (Lp.toTemperedDistribution (realProfileLInf (f := fun x => f (a * x))
        (hf.comp (continuous_const.mul continuous_id)) (fun x => hB (a * x)))) φ =
      ∫ x : ℝ, φ x * (v (a * x) : ℂ) := by
  rw [← dilateDistribution_realProfile a ha hf hB,
    ← dilateDistribution_cylinderAngularCommutator hK hR he a ha χ]
  exact dilateDistribution_pairing a ha hPair φ

end

end DropFormation.Manuscript.S05.WindowRealCommutator
