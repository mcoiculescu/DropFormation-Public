import DropFormation.Definitions.Geometry
import DropFormation.Manuscript.S07.Lemma03FrozenKernel
import DropFormation.Manuscript.S07.Lemma03Convolution
import DropFormation.Manuscript.S07.Lemma03DyadicHolder
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Bernstein estimates for periodic dyadic blocks

The derivative of a trigonometric polynomial on a frequency band is
convolution by the differentiated band kernel. A dilation takes out the
power of the frequency scale, and periodization preserves the resulting
uniform integral bound.
-/

open MeasureTheory
open scoped BigOperators ContDiff FourierTransform

namespace DropFormation.Manuscript.S07.Lemma03Bernstein

variable {L : ℝ}

/-- The complex multiplier for one derivative at a physical Fourier frequency. -/
noncomputable def derivativeFrequency (ξ : ℝ) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)

private theorem hasDerivAt_mode (k : ℤ) (x : ℝ) :
    HasDerivAt (fun z : ℝ => fourier k (z : AddCircle L))
      (derivativeFrequency ((k : ℝ) / L) * fourier k (x : AddCircle L)) x := by
  simpa only [derivativeFrequency, Complex.ofReal_div, Complex.ofReal_intCast, mul_div_assoc]
    using hasDerivAt_fourier L k x

private theorem contDiff_mode (k : ℤ) :
    ContDiff ℝ ∞ (fun z : ℝ => fourier k (z : AddCircle L)) := by
  simp_rw [fourier_coe_apply]
  have harg : ContDiff ℝ ∞ (fun z : ℝ =>
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (z : ℂ) / (L : ℂ)) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).div_const _
  exact (Complex.contDiff_exp : ContDiff ℝ ∞ Complex.exp).comp harg

private theorem iteratedDeriv_const_mul_mode (k : ℤ) (a : ℂ) (r : ℕ) :
    iteratedDeriv r (fun z : ℝ => a * fourier k (z : AddCircle L)) =
      fun x : ℝ => a * derivativeFrequency ((k : ℝ) / L) ^ r * fourier k (x : AddCircle L) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [((hasDerivAt_mode (L := L) k x).const_mul
      (a * derivativeFrequency ((k : ℝ) / L) ^ r)).deriv, pow_succ]
    ring

/-- A trigonometric polynomial on the circle of period `L`. -/
noncomputable def trigPolynomial (L : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) : C(AddCircle L, ℂ) :=
  ∑ k ∈ S, a k • fourier k

theorem trigPolynomial_apply (S : Finset ℤ) (a : ℤ → ℂ) (x : AddCircle L) :
    trigPolynomial L S a x = ∑ k ∈ S, a k * fourier k x := by
  change ContinuousMap.evalCLM ℂ x (∑ k ∈ S, a k • fourier k) = _
  rw [map_sum]
  rfl

/-- Every trigonometric polynomial is smooth on the lifted real line. -/
theorem contDiff_lift_trigPolynomial (S : Finset ℤ) (a : ℤ → ℂ) :
    ContDiff ℝ ∞ (liftCircle L (trigPolynomial L S a)) := by
  have h : liftCircle L (trigPolynomial L S a) =
      fun z : ℝ => ∑ k ∈ S, a k * fourier k (z : AddCircle L) :=
    funext fun z => trigPolynomial_apply S a (z : AddCircle L)
  rw [h]
  exact ContDiff.sum (fun k _ => contDiff_const.mul (contDiff_mode k))

/-- Fourier modes can be differentiated term by term in a finite sum. -/
theorem iteratedDeriv_lift_trigPolynomial (S : Finset ℤ) (a : ℤ → ℂ) (r : ℕ) (x : ℝ) :
    iteratedDeriv r (liftCircle L (trigPolynomial L S a)) x =
      ∑ k ∈ S, a k * derivativeFrequency ((k : ℝ) / L) ^ r * fourier k (x : AddCircle L) := by
  have hp : liftCircle L (trigPolynomial L S a) =
      fun z : ℝ => ∑ k ∈ S, a k * fourier k (z : AddCircle L) :=
    funext fun z => trigPolynomial_apply S a (z : AddCircle L)
  rw [hp]
  have hSmooth (k : ℤ) (_ : k ∈ S) :
      ContDiffAt ℝ r (fun z : ℝ => a k * fourier k (z : AddCircle L)) x :=
    ((contDiff_const.mul (contDiff_mode (L := L) k)).of_le (by simp)).contDiffAt
  rw [iteratedDeriv_fun_sum hSmooth]
  apply Finset.sum_congr rfl
  intro k _
  rw [iteratedDeriv_const_mul_mode]

private theorem fourier_sub_argument (k : ℤ) (x y : AddCircle L) :
    fourier k (x - y) = fourier k x * fourier (-k) y := by
  simp only [fourier_apply, sub_eq_add_neg, zsmul_add, zsmul_neg, neg_smul,
    AddCircle.toCircle_add, Circle.coe_mul]

private theorem conv_trigPolynomial [Fact (0 < L)] (K : C(AddCircle L, ℂ)) (S : Finset ℤ) (a : ℤ → ℂ)
    (x : AddCircle L) :
    (∫ y : AddCircle L, K y * trigPolynomial L S a (x - y) ∂AddCircle.haarAddCircle) =
      ∑ k ∈ S, fourierCoeff K k * a k * fourier k x := by
  simp_rw [trigPolynomial_apply, Finset.mul_sum]
  have hInt (k : ℤ) (_ : k ∈ S) :
      Integrable (fun y : AddCircle L => K y * (a k * fourier k (x - y)))
        AddCircle.haarAddCircle := by
    have hc : Continuous (fun y : AddCircle L => K y * (a k * fourier k (x - y))) :=
      K.continuous.mul (continuous_const.mul
        ((fourier k).continuous.comp (continuous_const.sub continuous_id)))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum S hInt]
  apply Finset.sum_congr rfl
  intro k _
  rw [show fourierCoeff K k * a k * fourier k x =
    (∫ y : AddCircle L, fourier (-k) y * K y ∂AddCircle.haarAddCircle) *
      (a k * fourier k x) by simp only [fourierCoeff, smul_eq_mul, mul_assoc],
    ← integral_mul_const]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    change K y * (a k * fourier k (x - y)) = fourier (-k) y * K y * (a k * fourier k x)
    rw [fourier_sub_argument]
    ring

private theorem derivativeFrequency_hasTemperateGrowth :
    derivativeFrequency.HasTemperateGrowth := by
  unfold derivativeFrequency
  exact (Function.HasTemperateGrowth.const (2 * (Real.pi : ℂ) * Complex.I)).fun_mul
    Complex.hasTemperateGrowth_ofReal

/-- Differentiation symbol at unit frequency scale. -/
noncomputable def normalizedDerivativeSymbol (χ : SchwartzMap ℝ ℂ) (r : ℕ) :
    SchwartzMap ℝ ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun ξ : ℝ => derivativeFrequency ξ ^ r) χ

private theorem normalizedDerivativeSymbol_apply (χ : SchwartzMap ℝ ℂ) (r : ℕ) (ξ : ℝ) :
    normalizedDerivativeSymbol χ r ξ = derivativeFrequency ξ ^ r * χ ξ := by
  exact SchwartzMap.smulLeftCLM_apply_apply
    (derivativeFrequency_hasTemperateGrowth.fun_pow r) χ ξ

private noncomputable def dilate (m : SchwartzMap ℝ ℂ) (N : ℝ) (hN : 0 < N) :
    SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 N⁻¹ (inv_ne_zero hN.ne'))) m

private theorem dilate_apply (m : SchwartzMap ℝ ℂ) (N : ℝ) (hN : 0 < N) (ξ : ℝ) :
    dilate m N hN ξ = m (N⁻¹ * ξ) := by
  simp [dilate, mul_comm]

/-- Kernel for the derivative multiplier after taking out the factor `N ^ r`. -/
noncomputable def derivativeKernel (L : ℝ) [Fact (0 < L)] (χ : SchwartzMap ℝ ℂ)
    (r : ℕ) (N : ℝ) (hN : 0 < N) : C(AddCircle L, ℂ) :=
  Lemma03PeriodizedKernel.periodizedKernel L (𝓕⁻ (dilate (normalizedDerivativeSymbol χ r) N hN))

private theorem derivativeKernel_L1_le [Fact (0 < L)] (χ : SchwartzMap ℝ ℂ) (r : ℕ) (N : ℝ) (hN : 0 < N) :
    (∫ y : AddCircle L, ‖derivativeKernel L χ r N hN y‖ ∂AddCircle.haarAddCircle) ≤
      ∫ y : ℝ, ‖(𝓕⁻ (normalizedDerivativeSymbol χ r)) y‖ := by
  unfold derivativeKernel
  refine (Lemma03PeriodizedKernel.periodizedKernel_L1_le L _).trans ?_
  apply le_of_eq
  simp only [SchwartzMap.fourierInv_coe]
  rw [show ((dilate (normalizedDerivativeSymbol χ r) N hN) : ℝ → ℂ) =
        (fun ξ : ℝ => normalizedDerivativeSymbol χ r (N⁻¹ * ξ))
      from funext (dilate_apply _ N hN),
    AppD.Lemma01FourierScaling.integral_norm_inverseFourier_dilate _ (inv_pos.mpr hN)]

private theorem scaled_derivativeKernel_coeff [Fact (0 < L)] (χ : SchwartzMap ℝ ℂ) (r : ℕ)
    (N : ℝ) (hN : 0 < N) (k : ℤ) (hχ : χ ((k : ℝ) / L / N) = 1) :
    (N : ℂ) ^ r * fourierCoeff (derivativeKernel L χ r N hN) k =
      derivativeFrequency ((k : ℝ) / L) ^ r := by
  rw [derivativeKernel, Lemma03PeriodizedKernel.fourierCoeff_periodizedInverse, dilate_apply,
    mul_comm N⁻¹, ← div_eq_mul_inv, normalizedDerivativeSymbol_apply, hχ, mul_one, ← mul_pow]
  congr 1
  unfold derivativeFrequency
  push_cast
  have hL : 0 < L := Fact.out
  field_simp [show (N : ℂ) ≠ 0 by exact_mod_cast hN.ne',
    show (L : ℂ) ≠ 0 by exact_mod_cast hL.ne']

/-- A polynomial whose frequencies lie in the plateau of the cutoff can be
differentiated by convolution with the scaled periodized inverse kernel. -/
theorem iteratedDeriv_trigPolynomial_eq_convolution [Fact (0 < L)] (χ : SchwartzMap ℝ ℂ)
    (S : Finset ℤ) (a : ℤ → ℂ) (r : ℕ) (N : ℝ) (hN : 0 < N)
    (hχ : ∀ k ∈ S, a k ≠ 0 → χ ((k : ℝ) / L / N) = 1) (x : ℝ) :
    iteratedDeriv r (liftCircle L (trigPolynomial L S a)) x =
      N ^ r • (∫ y : AddCircle L, derivativeKernel L χ r N hN y *
        trigPolynomial L S a ((x : AddCircle L) - y) ∂AddCircle.haarAddCircle) := by
  rw [iteratedDeriv_lift_trigPolynomial, conv_trigPolynomial, Complex.real_smul,
    Complex.ofReal_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases ha : a k = 0
  · simp [ha]
  · rw [← scaled_derivativeKernel_coeff χ r N hN k (hχ k hk ha)]
    ring

/-- Bernstein's inequality with the normalized symbol's inverse kernel norm
as a constant, uniformly in the positive period and the frequency scale. -/
theorem norm_iteratedDeriv_trigPolynomial_le [Fact (0 < L)] (χ : SchwartzMap ℝ ℂ) (S : Finset ℤ)
    (a : ℤ → ℂ) (r : ℕ) (N : ℝ) (hN : 0 < N)
    (hχ : ∀ k ∈ S, a k ≠ 0 → χ ((k : ℝ) / L / N) = 1) (x : ℝ) :
    ‖iteratedDeriv r (liftCircle L (trigPolynomial L S a)) x‖ ≤
      N ^ r * ((∫ y : ℝ, ‖(𝓕⁻ (normalizedDerivativeSymbol χ r)) y‖) *
        ‖trigPolynomial L S a‖) := by
  let K := derivativeKernel L χ r N hN
  let P := trigPolynomial L S a
  have hK : Integrable K AddCircle.haarAddCircle :=
    K.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [iteratedDeriv_trigPolynomial_eq_convolution χ S a r N hN hχ, norm_smul,
    Real.norm_of_nonneg (pow_nonneg hN.le _)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hN.le _)
  change ‖Lemma03Convolution.haarConvolution K P ((x : AddCircle L))‖ ≤ _
  calc
    _ ≤ ‖P‖ * ∫ y : AddCircle L, ‖K y‖ ∂AddCircle.haarAddCircle :=
      Lemma03Convolution.norm_haarConvolution_le hK P.norm_coe_le_norm _
    _ ≤ _ := by
      rw [mul_comm ‖P‖]
      exact mul_le_mul_of_nonneg_right
        (derivativeKernel_L1_le (L := L) χ r N hN) (norm_nonneg _)

/-- Bernstein's inequality on a high annulus of physical frequencies. -/
theorem norm_iteratedDeriv_highAnnulus_le (r : ℕ) :
    ∃ C > 0, ∀ (L : ℝ) [Fact (0 < L)] (S : Finset ℤ) (a : ℤ → ℂ) (N : ℝ),
      0 < N →
      (∀ k ∈ S, a k ≠ 0 → |(k : ℝ) / L / N| ∈ Set.Icc (1 : ℝ) 4) →
      ∀ x : ℝ, ‖iteratedDeriv r (liftCircle L (trigPolynomial L S a)) x‖ ≤
        C * N ^ r * ‖trigPolynomial L S a‖ := by
  let χ := Lemma03FrozenKernel.annularSymbol 0
  let B := ∫ y : ℝ, ‖(𝓕⁻ (normalizedDerivativeSymbol χ r)) y‖
  have hB : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  refine ⟨1 + B, by positivity, ?_⟩
  intro L hL S a N hN hS x
  have hχ (k : ℤ) (hk : k ∈ S) (ha : a k ≠ 0) : χ ((k : ℝ) / L / N) = 1 := by
    simp [χ, Lemma03FrozenKernel.annularSymbol_apply,
      Lemma03DyadicCutoff.enlarged_eq_one (hS k hk ha)]
  calc
    _ ≤ N ^ r * (B * ‖trigPolynomial L S a‖) :=
      norm_iteratedDeriv_trigPolynomial_le χ S a r N hN hχ x
    _ = B * N ^ r * ‖trigPolynomial L S a‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hN.le _)) (norm_nonneg _)

/-- Bernstein's inequality on the low band of physical frequencies. -/
theorem norm_iteratedDeriv_lowBand_le (r : ℕ) :
    ∃ C > 0, ∀ (L : ℝ) [Fact (0 < L)] (S : Finset ℤ) (a : ℤ → ℂ),
      (∀ k ∈ S, a k ≠ 0 → |(k : ℝ) / L| ≤ 2) →
      ∀ x : ℝ, ‖iteratedDeriv r (liftCircle L (trigPolynomial L S a)) x‖ ≤
        C * ‖trigPolynomial L S a‖ := by
  let χ := dilate Lemma03DyadicHolder.lowSymbol 2 (by norm_num)
  let B := ∫ y : ℝ, ‖(𝓕⁻ (normalizedDerivativeSymbol χ r)) y‖
  have hB : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  refine ⟨1 + B, by positivity, ?_⟩
  intro L hL S a hS x
  have hχ (k : ℤ) (hk : k ∈ S) (ha : a k ≠ 0) : χ ((k : ℝ) / L / 1) = 1 := by
    dsimp only [χ]
    rw [dilate_apply, div_one, Lemma03DyadicHolder.lowSymbol_apply]
    have h : |(2 : ℝ)⁻¹ * ((k : ℝ) / L)| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)]
      linarith [hS k hk ha]
    rw [Lemma03DyadicCutoff.low_eq_one h, Complex.ofReal_one]
  have h :=
    norm_iteratedDeriv_trigPolynomial_le χ S a r 1 zero_lt_one hχ x
  rw [one_pow, one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end DropFormation.Manuscript.S07.Lemma03Bernstein
