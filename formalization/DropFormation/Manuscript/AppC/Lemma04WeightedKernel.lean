import DropFormation.Manuscript.AppC.Lemma04KernelRealization
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The integrable quadratic weight of the cylinder kernel

The Fourier differentiation identity identifies the weighted kernel on
all Schwartz tests. The off-zero estimate gives its uniform integral norm.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma04OffZeroKernel

open MeasureTheory Set Filter
open scoped FourierTransform RealInnerProductSpace SchwartzMap

noncomputable section

private def quadraticFourierFactor : ℂ := (-(2 * (Real.pi : ℂ) * Complex.I)) ^ 2

private theorem quadraticFourierFactor_ne_zero : quadraticFourierFactor ≠ 0 := by
  unfold quadraticFourierFactor
  exact pow_ne_zero _ (neg_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero))

/-- The continuous representative of the fixed-force kernel multiplied by
the square of the spatial variable. -/
def cylinderQuadraticKernel (R e : ℝ) (x : ℝ) : ℂ :=
  cylinderWeightedInverse R e 0 x / quadraticFourierFactor

private theorem inverseWeight_sq :
    inverseWeight ^ 2 = quadraticFourierFactor • (fun x : ℝ => (x : ℂ) ^ 2) := by
  funext x
  simp only [Pi.pow_apply, inverseWeight, quadraticFourierFactor, Pi.smul_apply, smul_eq_mul]
  ring

/-- The kernel multiplied by the spatial variable is the inverse multiplier
of the frequency derivative divided by (-2pi i). -/
theorem cylinderLinearKernel_eq_frequencyDerivative {K R e : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) :
    let m := cylinderWeighted R e 0
    let hm := cylinderWeighted_temperate hK hR he 0
    let c : ℂ := -(2 * (Real.pi : ℂ) * Complex.I)
    TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ))
      (𝓕⁻ (regularDistribution m hm)) =
      c⁻¹ • 𝓕⁻ (regularDistribution (deriv m)
        (by simpa only [iteratedDeriv_one] using iteratedDeriv_temperate hm 1)) := by
  let m := cylinderWeighted R e 0
  let hm := cylinderWeighted_temperate hK hR he 0
  let c : ℂ := -(2 * (Real.pi : ℂ) * Complex.I)
  have hc : c ≠ 0 := fun h => quadraticFourierFactor_ne_zero (by
    change c ^ 2 = 0
    rw [h, zero_pow two_ne_zero])
  have hfun : inverseWeight = c • (fun x : ℝ => (x : ℂ)) := rfl
  have hid : (fun x : ℝ => (x : ℂ)).HasTemperateGrowth := by fun_prop
  have h := fourierInv_regularDistribution_iteratedDeriv hm 1
  rw [pow_one, hfun, TemperedDistribution.smulLeftCLM_smul hid] at h
  simp only [iteratedDeriv_one] at h
  change _ = c⁻¹ • 𝓕⁻ (regularDistribution (deriv m) _)
  rw [h, smul_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem cylinderQuadraticKernel_eq_off_zero (R e : ℝ) {x : ℝ} (hx : x ≠ 0) :
    cylinderQuadraticKernel R e x = (x : ℂ) ^ 2 * cylinderOffZero R e 0 x := by
  change cylinderWeightedInverse R e 0 x / quadraticFourierFactor =
    (x : ℂ) ^ 2 * (cylinderWeightedInverse R e 0 x / inverseWeight x ^ 2)
  have h := congrFun inverseWeight_sq x
  change inverseWeight x ^ 2 = quadraticFourierFactor * (x : ℂ) ^ 2 at h
  rw [h]
  field_simp [quadraticFourierFactor_ne_zero, Complex.ofReal_ne_zero.mpr hx]

theorem continuous_cylinderQuadraticKernel {K R e : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) :
    Continuous (cylinderQuadraticKernel R e) := by
  apply Continuous.div_const
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (-(innerSL ℝ)).continuous₂ (integrable_iteratedDeriv_cylinderWeighted hK hR he 0)

/-- On arbitrary Schwartz tests, including those meeting the origin,
the quadratic weight times the actual inverse multiplier is represented
by the ordinary weighted kernel. -/
theorem cylinderQuadraticKernel_represents {K R e : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (φ : 𝓢(ℝ, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ) ^ 2)
      (𝓕⁻ (regularDistribution (cylinderWeighted R e 0)
        (cylinderWeighted_temperate hK hR he 0))) φ =
      ∫ x : ℝ, cylinderQuadraticKernel R e x * φ x := by
  have hpoly : (fun x : ℝ => (x : ℂ) ^ 2).HasTemperateGrowth := by fun_prop
  have h := weighted_inverseDistribution_apply (cylinderWeighted_temperate hK hR he 0) 2
    (integrable_iteratedDeriv_cylinderWeighted hK hR he 0) φ
  rw [inverseWeight_sq, TemperedDistribution.smulLeftCLM_smul hpoly] at h
  change quadraticFourierFactor *
    (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ) ^ 2)
      (𝓕⁻ (regularDistribution (cylinderWeighted R e 0)
        (cylinderWeighted_temperate hK hR he 0)))) φ =
    ∫ x : ℝ, cylinderWeightedInverse R e 0 x * φ x at h
  apply mul_left_cancel₀ quadraticFourierFactor_ne_zero
  rw [h, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold cylinderQuadraticKernel
  field_simp [quadraticFourierFactor_ne_zero]

private theorem integrable_exponential_envelope {d : ℝ} (hd : 0 < d) :
    Integrable (fun x : ℝ => Real.exp (-d * |x|)) volume := by
  have hneg : IntegrableOn (fun x : ℝ => Real.exp (-d * |x|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic hd 0).congr_fun
      (fun _ hx => by rw [abs_of_nonpos (mem_Iic.mp hx), neg_mul_neg]) measurableSet_Iic
  have hpos : IntegrableOn (fun x : ℝ => Real.exp (-d * |x|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) 0).congr_fun
      (fun _ hx => by rw [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
  simpa only [Iic_union_Ioi, integrableOn_univ] using hneg.union hpos

/-- The weighted remainder kernel has uniformly bounded integral norm. -/
theorem cylinderQuadraticKernel_uniform_L1 {K : ℝ} (hK : 0 ≤ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      Integrable (cylinderQuadraticKernel R e) ∧
        (∫ x : ℝ, ‖cylinderQuadraticKernel R e x‖) ≤ M := by
  obtain ⟨d, hd, h⟩ := cylinderOffZero_decay hK
  obtain ⟨C, hC⟩ := h 0
  let D := max 0 C
  let envelope := fun x : ℝ => D * Real.exp (-d * |x|)
  have hD : 0 ≤ D := le_max_left _ _
  have hm : Integrable envelope := (integrable_exponential_envelope hd).const_mul D
  refine ⟨∫ x : ℝ, envelope x, integral_nonneg (fun _ => by dsimp [envelope]; positivity),
    fun R hR e he => ?_⟩
  have hbound : ∀ᵐ x : ℝ ∂volume, ‖cylinderQuadraticKernel R e x‖ ≤ envelope x := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
    rw [cylinderQuadraticKernel_eq_off_zero R e hx, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hCD : C ≤ D := le_max_right 0 C
    have hC' : ‖cylinderOffZero R e 0 x‖ ≤ D * Real.exp (-d * |x|) / |x| ^ 2 :=
      (hC R hR e he x hx).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCD (Real.exp_nonneg _))
        (by positivity))
    refine (mul_le_mul_of_nonneg_left hC' (by positivity)).trans_eq ?_
    dsimp [envelope]
    field_simp [abs_ne_zero.mpr hx]
  have hi := hm.mono' (continuous_cylinderQuadraticKernel hK hR he).aestronglyMeasurable hbound
  exact ⟨hi, integral_mono_ae hi.norm hm hbound⟩

end

end DropFormation.Manuscript.AppC.Lemma04OffZeroKernel
