import DropFormation.Manuscript.AppC.Lemma04AngularKernelBounds
import DropFormation.Manuscript.AppC.Lemma04WeightedKernel

/-!
# Quadratic weight of the physical angular cylinder kernel

Frequency differentiation represents the quadratic spatial weight on every
Schwartz test. The angular dilation transfers the integral bound.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma04OffZeroKernel

open MeasureTheory Set Filter
open scoped ContDiff FourierTransform SchwartzMap
open DropFormation.Manuscript.AppC.Lemma04AngularKernelBounds
open DropFormation.Manuscript.AppD.Lemma01FourierScaling

noncomputable section

private abbrev scale : ℝ := 2 * Real.pi
private theorem scale_pos : 0 < scale := mul_pos (by norm_num) Real.pi_pos
private abbrev factor : ℂ := (-(2 * (Real.pi : ℂ) * Complex.I)) ^ 2

private theorem factor_ne : factor ≠ 0 :=
  pow_ne_zero _ (neg_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero))

/-- The continuous representative of the physical angular kernel multiplied by
the square of the spatial coordinate. -/
def cylinderAngularQuadraticKernel (R e : ℝ) (x : ℝ) : ℂ :=
  𝓕⁻ (iteratedDeriv 2 (cylinderAngularSymbol R e)) x / factor

private theorem angular_second_derivative {K R e : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) :
    iteratedDeriv 2 (cylinderAngularSymbol R e) =
      fun ξ : ℝ => scale ^ 2 • iteratedDeriv 2 (cylinderWeighted R e 0) (scale * ξ) :=
  iteratedDeriv_comp_const_smul
    ((cylinderWeighted_temperate hK hR he 0).1.of_le (by simp)) scale

private theorem integrable_angular_second_derivative {K R e : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) :
    Integrable (iteratedDeriv 2 (cylinderAngularSymbol R e)) := by
  rw [angular_second_derivative hK hR he]
  have hi : Integrable (iteratedDeriv 2 (cylinderWeighted R e 0)) :=
    integrable_iteratedDeriv_cylinderWeighted hK hR he 0
  exact ((integrable_comp_mul_left_iff _ scale_pos.ne').mpr hi).smul (scale ^ 2 : ℝ)

private theorem inverse_const_mul (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ (fun y : ℝ => c * f y) x = c * 𝓕⁻ f x := by
  simp only [Real.fourierInv_eq', smul_eq_mul, ← integral_const_mul]
  congr 1
  funext y
  ring

theorem cylinderAngularQuadraticKernel_eq_dilate {K R e : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (x : ℝ) :
    cylinderAngularQuadraticKernel R e x =
      ((2 * Real.pi : ℝ) : ℂ) * cylinderQuadraticKernel R e (x / (2 * Real.pi)) := by
  unfold cylinderAngularQuadraticKernel
  rw [angular_second_derivative hK hR he]
  simp only [Complex.real_smul, inverse_const_mul,
    inverseFourier_dilate (iteratedDeriv 2 (cylinderWeighted R e 0)) scale_pos,
    Complex.ofReal_pow, Complex.ofReal_inv]
  change (scale : ℂ) ^ 2 * ((scale : ℂ)⁻¹ * cylinderWeightedInverse R e 0 (x / scale)) / factor =
    (scale : ℂ) * (cylinderWeightedInverse R e 0 (x / scale) / factor)
  have hs : (scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr scale_pos.ne'
  field_simp [hs, factor_ne]

/-- Multiplication of the physical angular inverse distribution by (x^2)
is represented by the ordinary quadratic kernel on all Schwartz tests. -/
theorem cylinderAngularQuadraticKernel_represents {K R e : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (φ : 𝓢(ℝ, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ) ^ 2)
      (𝓕⁻ (regularDistribution (cylinderAngularSymbol R e)
        (cylinderAngularSymbol_temperate hK hR he))) φ =
      ∫ x : ℝ, cylinderAngularQuadraticKernel R e x * φ x := by
  have hpoly : (fun x : ℝ => (x : ℂ) ^ 2).HasTemperateGrowth := by fun_prop
  have hw : inverseWeight ^ 2 = factor • (fun x : ℝ => (x : ℂ) ^ 2) := by
    funext x
    simp only [Pi.pow_apply, inverseWeight, Pi.smul_apply, smul_eq_mul, mul_pow]
  have h := weighted_inverseDistribution_apply (cylinderAngularSymbol_temperate hK hR he) 2
    (integrable_angular_second_derivative hK hR he) φ
  rw [hw, TemperedDistribution.smulLeftCLM_smul hpoly] at h
  change factor *
    (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ) ^ 2)
      (𝓕⁻ (regularDistribution (cylinderAngularSymbol R e)
        (cylinderAngularSymbol_temperate hK hR he)))) φ =
    ∫ x : ℝ, 𝓕⁻ (iteratedDeriv 2 (cylinderAngularSymbol R e)) x * φ x at h
  apply mul_left_cancel₀ factor_ne
  rw [h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold cylinderAngularQuadraticKernel
  field_simp [factor_ne]

theorem cylinderAngularQuadraticKernel_uniform_L1 {K : ℝ} (hK : 0 ≤ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      Integrable (cylinderAngularQuadraticKernel R e) ∧
        (∫ x : ℝ, ‖cylinderAngularQuadraticKernel R e x‖) ≤ M := by
  obtain ⟨M, hM, hb⟩ := cylinderQuadraticKernel_uniform_L1 hK
  refine ⟨scale ^ 2 * M, by positivity, fun R hR e he => ?_⟩
  obtain ⟨hi, hnorm⟩ := hb R hR e he
  have hcomp : cylinderAngularQuadraticKernel R e =
      fun x : ℝ => (scale : ℂ) * cylinderQuadraticKernel R e (scale⁻¹ * x) := by
    funext x
    rw [cylinderAngularQuadraticKernel_eq_dilate hK hR he]
    rw [div_eq_mul_inv, mul_comm x]
  rw [hcomp]
  refine ⟨((integrable_comp_mul_left_iff _ (inv_ne_zero scale_pos.ne')).mpr hi).const_mul _, ?_⟩
  simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos scale_pos]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => ‖cylinderQuadraticKernel R e x‖),
    inv_inv, abs_of_pos scale_pos, smul_eq_mul, ← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)

end

end DropFormation.Manuscript.AppC.Lemma04OffZeroKernel
