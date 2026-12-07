import DropFormation.Manuscript.AppC.Lemma04KernelRealization
import DropFormation.Manuscript.AppD.Lemma01SymbolDerivativeBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The symmetric frozen kernel in Lemma E.1

The symmetric increment cancels the singularity of the kernel at zero.
Two frequency derivatives recover the inverse transform of the second
derivative of the multiplier. Fourier inversion then fixes the symbol,
including its value at zero and the angular frequency normalization.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppE.Lemma01PairKernelSymbol

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform RealInnerProductSpace Topology
open DropFormation.Manuscript.AppC.Lemma04OffZeroKernel
open DropFormation.Manuscript.AppC.Lemma04Strip
open DropFormation.Manuscript.AppD.Lemma01FrequencyBounds

noncomputable section

private def frequencyFactor (w : ℝ) : ℝ := 2 * Real.pi * w

private def cosineIncrement (b x : ℝ) : ℝ := (1 - Real.cos (b * x)) / b ^ 2

private def cosineSlope (b x : ℝ) : ℝ := Real.sin (b * x) / b

private theorem abs_cosineIncrement_le (b x : ℝ) :
    |cosineIncrement b x| ≤ x ^ 2 := by
  unfold cosineIncrement
  by_cases hb : b = 0
  · simpa [hb] using sq_nonneg x
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)),
    div_le_iff₀ (sq_pos_of_ne_zero hb)]
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := b * x), sq_nonneg (b * x)]

private theorem abs_cosineSlope_le (b x : ℝ) : |cosineSlope b x| ≤ |x| := by
  unfold cosineSlope
  by_cases hb : b = 0
  · simp [hb]
  rw [abs_div, div_le_iff₀ (abs_pos.mpr hb), mul_comm |x|, ← abs_mul]
  exact Real.abs_sin_le_abs

private theorem cosineIncrement_hasDerivAt (b x : ℝ) :
    HasDerivAt (cosineIncrement b) (cosineSlope b x) x := by
  have hc := (Real.hasDerivAt_cos (b * x)).comp x ((hasDerivAt_id x).const_mul b)
  have hd := ((hasDerivAt_const x (1 : ℝ)).sub hc).div_const (b ^ 2)
  apply hd.congr_deriv
  change (0 - -Real.sin (b * x) * (b * 1)) / b ^ 2 = Real.sin (b * x) / b
  by_cases hb : b = 0
  · simp [hb]
  field_simp [hb]
  ring

private theorem cosineSlope_hasDerivAt {b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    HasDerivAt (cosineSlope b) (Real.cos (b * x)) x := by
  have hd := ((Real.hasDerivAt_sin (b * x)).comp x
    ((hasDerivAt_id x).const_mul b)).div_const b
  refine hd.congr_deriv ?_
  change Real.cos (b * x) * (b * 1) / b = Real.cos (b * x)
  rw [mul_one, mul_div_cancel_right₀ _ hb]

private theorem frequencyFactor_ne_zero {w : ℝ} (hw : w ≠ 0) :
    frequencyFactor w ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hw

private theorem inverseWeight_sq (w : ℝ) :
    inverseWeight w ^ 2 = ((-((frequencyFactor w) ^ 2) : ℝ) : ℂ) := by
  simp only [frequencyFactor, inverseWeight, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_ofNat, neg_sq, mul_pow, Complex.I_sq]
  ring

private theorem increment_eq (g : ℝ → ℂ) (x w : ℝ) :
    cosineIncrement (frequencyFactor w) x • g w =
      g w / inverseWeight w ^ 2 * ((Real.cos (frequencyFactor w * x) : ℂ) - 1) := by
  rw [inverseWeight_sq, Complex.real_smul]
  simp only [cosineIncrement, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_neg, Complex.ofReal_pow]
  ring

private theorem integral_cosine (g : ℝ → ℂ) (hg : Integrable g) (x : ℝ) :
    (∫ w, Real.cos (frequencyFactor w * x) • g w) =
      (𝓕 g x + 𝓕 g (-x)) / 2 := by
  let B : ℝ → ℝ → ℂ := fun u w =>
    Complex.exp ((↑(-2 * Real.pi * inner ℝ w u) : ℂ) * Complex.I) * g w
  have hB (u : ℝ) : Integrable (B u) := by
    refine hg.mono (AEStronglyMeasurable.mul ?_ hg.aestronglyMeasurable)
      (Eventually.of_forall fun w => ?_)
    · exact (show Continuous (fun w : ℝ =>
          Complex.exp ((↑(-2 * Real.pi * inner ℝ w u) : ℂ) * Complex.I)) by
          fun_prop).aestronglyMeasurable
    · dsimp only [B]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hB_eq (u : ℝ) : (∫ w, B u w) = 𝓕 g u := by
    simp only [Real.fourier_eq', B, smul_eq_mul]
  have hpoint (w : ℝ) : (Real.cos (frequencyFactor w * x)) • g w =
      (2 : ℂ)⁻¹ * (B x w + B (-x) w) := by
    have hneg : -2 * Real.pi * inner ℝ w x = -(frequencyFactor w * x) := by
      simp only [frequencyFactor, Real.inner_apply]
      ring
    have hpos : -2 * Real.pi * inner ℝ w (-x) = frequencyFactor w * x := by
      simp only [frequencyFactor, Real.inner_apply]
      ring
    rw [Complex.real_smul, Complex.ofReal_cos]
    simp only [B, hneg, hpos, Complex.ofReal_neg, Complex.cos]
    ring
  simp_rw [hpoint, integral_const_mul, integral_add (hB x) (hB (-x)), hB_eq]
  ring

private theorem deriv_odd_of_even (m : ℝ → ℂ) (hm : Function.Even m) (x : ℝ) :
    deriv m (-x) = -deriv m x := by
  have h := deriv_comp_neg m x
  rw [show (fun y => m (-y)) = m from funext hm] at h
  rw [h, neg_neg]

private theorem deriv_deriv_even (m : ℝ → ℂ) (hm : Function.Even m) :
    Function.Even (deriv (deriv m)) := by
  intro x
  have h := deriv_comp_neg (deriv m) x
  rw [show (fun y => deriv m (-y)) = -(deriv m) from
    funext (deriv_odd_of_even m hm), deriv.neg'] at h
  exact neg_injective h.symm

/-- The even second difference of an inverse Fourier kernel recovers the
even multiplier with its constant part removed. -/
theorem symmetricKernelMoment (m : ℝ → ℂ) (hm : ContDiff ℝ 3 m) (he : Function.Even m)
    (hm'' : Integrable (deriv (deriv m))) (hg : Integrable (𝓕⁻ (deriv (deriv m)))) (x : ℝ) :
    Integrable (fun w => 𝓕⁻ (deriv (deriv m)) w / inverseWeight w ^ 2 *
      ((Real.cos (2 * Real.pi * w * x) : ℂ) - 1)) ∧
    (∫ w, 𝓕⁻ (deriv (deriv m)) w / inverseWeight w ^ 2 *
      ((Real.cos (2 * Real.pi * w * x) : ℂ) - 1)) = m x - m 0 := by
  let g : ℝ → ℂ := 𝓕⁻ (deriv (deriv m))
  let F : ℝ → ℝ → ℂ := fun u w => cosineIncrement (frequencyFactor w) u • g w
  let F' : ℝ → ℝ → ℂ := fun u w => cosineSlope (frequencyFactor w) u • g w
  let F'' : ℝ → ℝ → ℂ := fun u w => Real.cos (frequencyFactor w * u) • g w
  have hg' : Integrable g := hg
  have hFmeas (u : ℝ) : AEStronglyMeasurable (F u) :=
    (show Measurable (fun w => cosineIncrement (frequencyFactor w) u) by
      unfold cosineIncrement frequencyFactor
      fun_prop).aestronglyMeasurable.smul hg'.aestronglyMeasurable
  have hF'meas (u : ℝ) : AEStronglyMeasurable (F' u) :=
    (show Measurable (fun w => cosineSlope (frequencyFactor w) u) by
      unfold cosineSlope frequencyFactor
      fun_prop).aestronglyMeasurable.smul hg'.aestronglyMeasurable
  have hF''meas (u : ℝ) : AEStronglyMeasurable (F'' u) :=
    (show Continuous (fun w => Real.cos (frequencyFactor w * u)) by
      unfold frequencyFactor
      fun_prop).aestronglyMeasurable.smul hg'.aestronglyMeasurable
  have hF (u : ℝ) : Integrable (F u) := by
    refine (hg'.norm.const_mul (u ^ 2)).mono' (hFmeas u) (Eventually.of_forall fun w => ?_)
    simp only [F, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_cosineIncrement_le _ _) (norm_nonneg _)
  have hF' (u : ℝ) : Integrable (F' u) := by
    refine (hg'.norm.const_mul |u|).mono' (hF'meas u) (Eventually.of_forall fun w => ?_)
    simp only [F', norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_cosineSlope_le _ _) (norm_nonneg _)
  have hfirst (u : ℝ) : HasDerivAt (fun v => ∫ w, F v w) (∫ w, F' u w) u := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := fun w => (|u| + 1) * ‖g w‖)
      (Metric.ball_mem_nhds u (by norm_num : (0 : ℝ) < 1))
      (Eventually.of_forall hFmeas) (hF u) (hF'meas u) ?_
      (hg'.norm.const_mul (|u| + 1)) ?_).2
    · exact Eventually.of_forall fun w v hv => by
        have hdist : |v - u| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hv
        have hb : |v| ≤ |u| + 1 := by
          calc
            |v| = |(v - u) + u| := by rw [sub_add_cancel]
            _ ≤ |v - u| + |u| := abs_add_le _ _
            _ ≤ |u| + 1 := by linarith
        simp only [F', norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((abs_cosineSlope_le _ _).trans hb) (norm_nonneg _)
    · exact Eventually.of_forall fun w v _ =>
        (cosineIncrement_hasDerivAt (frequencyFactor w) v).smul_const (g w)
  have hsecond (u : ℝ) : HasDerivAt (fun v => ∫ w, F' v w) (∫ w, F'' u w) u := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F') (F' := F'') (bound := fun w => ‖g w‖)
      (Metric.ball_mem_nhds u (by norm_num : (0 : ℝ) < 1))
      (Eventually.of_forall hF'meas) (hF' u) (hF''meas u) ?_ hg'.norm ?_).2
    · exact Eventually.of_forall fun w v _ => by
        simp only [F'', norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg _)).trans_eq
          (one_mul _)
    · filter_upwards [volume.ae_ne (0 : ℝ)] with w hw
      exact fun v _ => (cosineSlope_hasDerivAt (frequencyFactor_ne_zero hw) v).smul_const (g w)
  have hm₁ : ContDiff ℝ 2 (deriv m) := hm.deriv'
  have hm₂ : ContDiff ℝ 1 (deriv (deriv m)) := hm₁.deriv'
  have heven₂ : (fun y => deriv (deriv m) (-y)) = deriv (deriv m) :=
    funext (deriv_deriv_even m he)
  have hgFourier : Integrable (𝓕 (deriv (deriv m))) := by
    simpa only [Real.fourierInv_eq_fourier_comp_neg, heven₂] using hg
  have hinv : 𝓕 g = deriv (deriv m) := hm₂.continuous.fourier_fourierInv_eq hm'' hgFourier
  have hF'' (u : ℝ) : (∫ w, F'' u w) = deriv (deriv m) u := by
    change (∫ w, Real.cos (frequencyFactor w * u) • g w) = _
    rw [integral_cosine g hg' u, hinv, deriv_deriv_even m he u]
    ring
  have hzero : deriv m 0 = 0 := by
    have h := deriv_odd_of_even m he 0
    rw [neg_zero] at h
    linear_combination (1 / 2 : ℂ) * h
  have hslope (u : ℝ) : (∫ w, F' u w) = deriv m u := by
    have hderiv (v : ℝ) : HasDerivAt (fun t => (∫ w, F' t w) - deriv m t) 0 v := by
      simpa only [hF'' v, sub_self] using
        (hsecond v).fun_sub ((hm₁.differentiable (by norm_num) v).hasDerivAt)
    have hconst := is_const_of_deriv_eq_zero
      (fun v => (hderiv v).differentiableAt) (fun v => (hderiv v).deriv) u 0
    exact sub_eq_zero.mp (hconst.trans (by simp [F', cosineSlope, hzero]))
  have hvalue (u : ℝ) : (∫ w, F u w) = m u - m 0 := by
    have hderiv (v : ℝ) : HasDerivAt (fun t => m t - ∫ w, F t w) 0 v := by
      simpa only [hslope v, sub_self] using
        ((hm.differentiable (by norm_num) v).hasDerivAt).fun_sub (hfirst v)
    have hconst := is_const_of_deriv_eq_zero
      (fun v => (hderiv v).differentiableAt) (fun v => (hderiv v).deriv) u 0
    have h := hconst.trans (show m 0 - (∫ w, F 0 w) = m 0 by simp [F, cosineIncrement])
    linear_combination -h
  have h1 := hF x
  have h2 := hvalue x
  simp only [F, increment_eq] at h1 h2
  simp only [frequencyFactor, g] at h1 h2
  exact ⟨h1, h2⟩

-- The same exponential envelope as in `Lemma01NormalizedKernel`.
private theorem integrable_exp_neg_mul_abs {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : ℝ => Real.exp (-b * |y|)) := by
  have hleft : IntegrableOn (fun y : ℝ => Real.exp (-b * |y|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic hb 0).congr_fun
      (fun _ hy => by rw [abs_of_nonpos (mem_Iic.mp hy), neg_mul_neg]) measurableSet_Iic
  have hright : IntegrableOn (fun y : ℝ => Real.exp (-b * |y|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).congr_fun
      (fun _ hy => by rw [abs_of_pos (mem_Ioi.mp hy)]) measurableSet_Ioi
  simpa only [Iic_union_Ioi, integrableOn_univ] using hleft.union hright

private theorem cylinderWeightedInverse_integrable {R e K : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (j : ℕ) :
    Integrable (cylinderWeightedInverse R e j) := by
  have hdiff := integrable_iteratedDeriv_cylinderWeighted hK hR he j
  have hFourier : Continuous (𝓕 (iteratedDeriv (j + 2) (cylinderWeighted R e j))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hdiff
  have hinverse : Continuous (cylinderWeightedInverse R e j) := by
    unfold cylinderWeightedInverse
    simp_rw [Real.fourierInv_eq_fourier_neg]
    exact hFourier.comp continuous_neg
  obtain ⟨d, hd, hDecay⟩ := cylinderMultiplier_weighted_fourier_tail hK
  obtain ⟨C, hC⟩ := hDecay j
  have hb : 0 < d * (2 * Real.pi) := by positivity
  refine ((integrable_exp_neg_mul_abs hb).mul_const C).mono' hinverse.aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  have hExp (k : ℝ) :
      (↑(2 * Real.pi * inner ℝ k w) : ℂ) * Complex.I =
        Complex.I * (↑(2 * Real.pi * w) : ℂ) * (k : ℂ) := by
    rw [Real.inner_apply]
    push_cast
    ring
  unfold cylinderWeightedInverse
  rw [Real.fourierInv_eq', iteratedDeriv_cylinderWeighted hK hR he j (j + 2)]
  simp only [hExp, smul_eq_mul]
  have h := hC R hR e he (2 * Real.pi * w)
  rwa [abs_mul, abs_of_nonneg (show 0 ≤ 2 * Real.pi by positivity),
    show -d * (2 * Real.pi * |w|) = -(d * (2 * Real.pi)) * |w| by ring] at h

/-- The exact kernel of Appendix C realizes the constant-subtracted
cylindrical symbol on a symmetric Fourier increment. -/
theorem cylinderOffZero_cosineMoment {R e K : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (x : ℝ) :
    Integrable (fun w => cylinderOffZero R e 0 w *
      ((Real.cos (2 * Real.pi * w * x) : ℂ) - 1)) ∧
    (∫ w, cylinderOffZero R e 0 w * ((Real.cos (2 * Real.pi * w * x) : ℂ) - 1)) =
      cylinderWeighted R e 0 x - cylinderWeighted R e 0 0 := by
  let m := cylinderWeighted R e 0
  have hm : ContDiff ℝ 3 m := (cylinderWeighted_temperate hK hR he 0).1.of_le (by simp)
  have heven : Function.Even m := by
    intro u
    simp [m, cylinderWeighted, cylinderMultiplier_neg]
  have hm'' : Integrable (deriv (deriv m)) := by
    simpa only [show (0 + 2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_zero]
      using integrable_iteratedDeriv_cylinderWeighted hK hR he 0
  have hg_eq : cylinderWeightedInverse R e 0 = 𝓕⁻ (deriv (deriv m)) := by
    funext w
    simp only [cylinderWeightedInverse, m, show (0 + 2 : ℕ) = 1 + 1 by rfl,
      iteratedDeriv_succ, iteratedDeriv_zero]
  have hg : Integrable (𝓕⁻ (deriv (deriv m))) :=
    hg_eq ▸ cylinderWeightedInverse_integrable hK hR he 0
  have hres := symmetricKernelMoment m hm heven hm'' hg x
  rw [← hg_eq] at hres
  simpa only [m, cylinderOffZero] using hres

/-- The factor six and the strain coefficient give exactly the phase of
Appendix D, with the negative sign of the evolution generator. -/
theorem cylinderWeighted_sub_zero_eq_neg_psi (θ x : ℝ) :
    (6 : ℂ) * (cylinderWeighted 1 ((θ - 1) / 3) 0 x -
      cylinderWeighted 1 ((θ - 1) / 3) 0 0) = -(extendedCylinderPsi θ x : ℂ) := by
  by_cases hx : x = 0
  · simp [hx, extendedCylinderPsi_zero]
  simp only [cylinderWeighted, pow_zero, one_mul, Complex.ofReal_zero]
  rw [cylinderMultiplier_zero]
  unfold cylinderMultiplier extendedCylinderPsi
  simp only [Complex.ofReal_one, inv_one, one_mul, extendedOmega_ofReal hx, extendedBe_ofReal hx,
    Complex.ofReal_re]
  push_cast
  ring

/-- Differentiating `θ/b - 1 + 6 V(b)` at the cylinder gives the same signed generator. -/
theorem fixedForceClosureMultiplier_eq_neg_psi (θ x : ℝ) :
    (6 : ℂ) * cylinderWeighted 1 ((θ - 1) / 3) 0 x - (θ : ℂ) =
      -(extendedCylinderPsi θ x : ℂ) := by
  have hZero : (6 : ℂ) * cylinderWeighted 1 ((θ - 1) / 3) 0 0 = (θ : ℂ) := by
    simp only [cylinderWeighted, pow_zero, one_mul, Complex.ofReal_zero, cylinderMultiplier_zero,
      Complex.ofReal_one, inv_one]
    push_cast
    ring
  rw [← hZero, ← mul_sub]
  exact cylinderWeighted_sub_zero_eq_neg_psi θ x

/-- Kernel for the generator when the frozen reference radius is one.
The integration variable uses ordinary Fourier normalization. -/
def normalizedKernel (θ w : ℝ) : ℂ := (6 : ℂ) * cylinderOffZero 1 ((θ - 1) / 3) 0 w

/-- The symmetric increment with displacement `2π w` has symbol `-Ψθ` at
angular frequency `x`. The radius scaling is obtained by evaluating at `r*x`. -/
theorem normalizedKernel_cosineMoment {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (3 / 2)) (x : ℝ) :
    Integrable (fun w => normalizedKernel θ w * ((Real.cos (2 * Real.pi * w * x) : ℂ) - 1)) ∧
    (∫ w, normalizedKernel θ w * ((Real.cos (2 * Real.pi * w * x) : ℂ) - 1)) =
      -(extendedCylinderPsi θ x : ℂ) := by
  have he : |(θ - 1) / 3| ≤ (1 : ℝ) := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  obtain ⟨hint, hmoment⟩ := cylinderOffZero_cosineMoment (by norm_num : (0 : ℝ) ≤ 1)
    (by constructor <;> norm_num : (1 : ℝ) ∈ Icc (1 / 2) 2) he x
  constructor
  · simpa only [normalizedKernel, mul_assoc] using hint.const_mul (6 : ℂ)
  · simp only [normalizedKernel]
    rw [show (fun w => (6 : ℂ) * cylinderOffZero 1 ((θ - 1) / 3) 0 w *
          ((Real.cos (2 * Real.pi * w * x) : ℂ) - 1)) =
        fun w => (6 : ℂ) * (cylinderOffZero 1 ((θ - 1) / 3) 0 w *
          ((Real.cos (2 * Real.pi * w * x) : ℂ) - 1)) from funext fun w => mul_assoc _ _ _,
      integral_const_mul, hmoment]
    exact cylinderWeighted_sub_zero_eq_neg_psi θ x

/-- The real kernel with the ordinary Fourier displacement variable. -/
def normalizedKernelReal (θ w : ℝ) : ℝ := (normalizedKernel θ w).re

theorem normalizedKernelReal_cosineMoment {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (3 / 2)) (x : ℝ) :
    Integrable (fun w => normalizedKernelReal θ w * (Real.cos (2 * Real.pi * w * x) - 1)) ∧
    (∫ w, normalizedKernelReal θ w * (Real.cos (2 * Real.pi * w * x) - 1)) =
      -extendedCylinderPsi θ x := by
  obtain ⟨hint, hmoment⟩ := normalizedKernel_cosineMoment hθ x
  have hreal (w : ℝ) :
      (normalizedKernel θ w * ((Real.cos (2 * Real.pi * w * x) : ℂ) - 1)).re =
        normalizedKernelReal θ w * (Real.cos (2 * Real.pi * w * x) - 1) := by
    simp only [normalizedKernelReal, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, sub_zero,
      mul_zero]
  have hintr : Integrable (fun w =>
      (normalizedKernel θ w * ((Real.cos (2 * Real.pi * w * x) : ℂ) - 1)).re) := hint.re
  refine ⟨by simpa only [hreal] using hintr, ?_⟩
  simp_rw [← hreal]
  change (∫ w, Complex.reCLM (normalizedKernel θ w * ((Real.cos (2 * Real.pi * w * x) : ℂ) - 1))) = _
  rw [Complex.reCLM.integral_comp_comm hint, hmoment]
  simp only [Complex.reCLM_apply, Complex.neg_re, Complex.ofReal_re]

/-- Taking real parts preserves the uniform envelope of the Appendix C kernel. -/
theorem normalizedKernelReal_decay :
    ∃ d > 0, ∃ C ≥ 0, ∀ θ ∈ Icc (0 : ℝ) (3 / 2), ∀ w : ℝ, w ≠ 0 →
      |normalizedKernelReal θ w| ≤ C * Real.exp (-d * |w|) / |w| ^ 2 := by
  obtain ⟨d, hd, hK⟩ := cylinderOffZero_decay (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨C, hC⟩ := hK 0
  refine ⟨d, hd, 6 * max C 0, by positivity, fun θ hθ w hw => ?_⟩
  have he : |(θ - 1) / 3| ≤ (1 : ℝ) := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hbound := hC 1 (by constructor <;> norm_num) ((θ - 1) / 3) he w hw
  calc
    |normalizedKernelReal θ w| ≤ ‖normalizedKernel θ w‖ := Complex.abs_re_le_norm _
    _ = 6 * ‖cylinderOffZero 1 ((θ - 1) / 3) 0 w‖ := by
      rw [normalizedKernel, norm_mul, Complex.norm_ofNat]
    _ ≤ 6 * (max C 0 * Real.exp (-d * |w|) / |w| ^ 2) := by
      apply mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact hbound.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_nonneg _)) (sq_nonneg _))
    _ = 6 * max C 0 * Real.exp (-d * |w|) / |w| ^ 2 := by simp only [mul_div_assoc, mul_assoc]

/-- The real kernel in the manuscript's spatial coordinate. The factor is
the Jacobian for changing the displacement from `2π w` to `w`. -/
def angularKernel (θ w : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * normalizedKernelReal θ ((2 * Real.pi)⁻¹ * w)

/-- The kernel in physical displacement has the exact angular symbol. -/
theorem angularKernel_cosineMoment {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (3 / 2)) (x : ℝ) :
    Integrable (fun w => angularKernel θ w * (Real.cos (w * x) - 1)) ∧
    (∫ w, angularKernel θ w * (Real.cos (w * x) - 1)) = -extendedCylinderPsi θ x := by
  let A : ℝ := 2 * Real.pi
  have hA : 0 < A := by dsimp [A]; positivity
  let g : ℝ → ℝ := fun w => normalizedKernelReal θ w * (Real.cos (2 * Real.pi * w * x) - 1)
  obtain ⟨hG, hmG⟩ := normalizedKernelReal_cosineMoment hθ x
  have hpoint (w : ℝ) : angularKernel θ w * (Real.cos (w * x) - 1) =
      A⁻¹ * g (A⁻¹ * w) := by
    have hphase : 2 * Real.pi * (A⁻¹ * w) * x = w * x := by
      change A * (A⁻¹ * w) * x = w * x
      rw [← mul_assoc A, mul_inv_cancel₀ hA.ne', one_mul]
    simp only [angularKernel, g, hphase]
    exact mul_assoc _ _ _
  simp_rw [hpoint]
  refine ⟨(hG.comp_mul_left' (inv_ne_zero hA.ne')).const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_inv_mul_left, abs_of_pos hA, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul, hmG]

/-- The inverse-square and exponential estimates persist in the angular
spatial coordinate, uniformly over every admissible tension ratio. -/
theorem angularKernel_decay :
    ∃ d > 0, ∃ C ≥ 0, ∀ θ ∈ Icc (0 : ℝ) (3 / 2), ∀ w : ℝ, w ≠ 0 →
      |angularKernel θ w| ≤ C * Real.exp (-d * |w|) / |w| ^ 2 := by
  let A : ℝ := 2 * Real.pi
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨d, hd, C, hC, hK⟩ := normalizedKernelReal_decay
  refine ⟨d / A, div_pos hd hA, A * C, by positivity, fun θ hθ w hw => ?_⟩
  have hbound := hK θ hθ (A⁻¹ * w) (mul_ne_zero (inv_ne_zero hA.ne') hw)
  have habs : |A⁻¹ * w| = A⁻¹ * |w| := by rw [abs_mul, abs_of_pos (inv_pos.mpr hA)]
  change |A⁻¹ * normalizedKernelReal θ (A⁻¹ * w)| ≤ _
  rw [abs_mul, abs_of_pos (inv_pos.mpr hA)]
  calc
    A⁻¹ * |normalizedKernelReal θ (A⁻¹ * w)| ≤
        A⁻¹ * (C * Real.exp (-d * |A⁻¹ * w|) / |A⁻¹ * w| ^ 2) :=
      mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hA.le)
    _ = A * C * Real.exp (-(d / A) * |w|) / |w| ^ 2 := by
      rw [habs, show -d * (A⁻¹ * |w|) = -(d / A) * |w| by rw [div_eq_mul_inv]; ring]
      field_simp [hA.ne', abs_ne_zero.mpr hw]

/-- The dependence on the frozen tension ratio is affine before and after
rescaling. This follows from the exact strain term in the Appendix C symbol. -/
theorem angularKernel_affine (θ w : ℝ) :
    angularKernel θ w = angularKernel 0 w + θ * (angularKernel 1 w - angularKernel 0 w) := by
  let m : ℝ → ℝ → ℂ := fun q => cylinderWeighted 1 ((q - 1) / 3) 0
  let m₂ : ℝ → ℝ → ℂ := fun q => iteratedDeriv (0 + 2) (m q)
  have hR : (1 : ℝ) ∈ Icc (1 / 2) 2 := by constructor <;> norm_num
  have hcont (q : ℝ) : ContDiff ℝ 2 (m q) :=
    (cylinderWeighted_temperate (e := (q - 1) / 3) (abs_nonneg ((q - 1) / 3)) hR le_rfl 0).1.of_le
      (by simp)
  have hdiff (q : ℝ) : Differentiable ℝ (m q) := (hcont q).differentiable (by norm_num)
  have hdiff' (q : ℝ) : Differentiable ℝ (deriv (m q)) := by
    have h : ContDiff ℝ 1 (deriv (m q)) := (hcont q).deriv'
    exact h.differentiable (by norm_num)
  have hm (q : ℝ) : m q = fun u => m 0 u + (q : ℂ) * (m 1 u - m 0 u) := by
    funext u
    simp only [m, cylinderWeighted, pow_zero, one_mul, cylinderMultiplier]
    push_cast
    ring
  have hm' (q : ℝ) : deriv (m q) = fun u =>
      deriv (m 0) u + (q : ℂ) * (deriv (m 1) u - deriv (m 0) u) := by
    funext u
    have hzero := (hdiff 0 u).hasDerivAt
    have hone := (hdiff 1 u).hasDerivAt
    rw [hm q]
    exact (hzero.add ((hone.sub hzero).const_mul (q : ℂ))).deriv
  have hm₂ (q u : ℝ) : m₂ q u = m₂ 0 u + (q : ℂ) * (m₂ 1 u - m₂ 0 u) := by
    simp only [m₂, show (0 + 2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_zero]
    have hzero := (hdiff' 0 u).hasDerivAt
    have hone := (hdiff' 1 u).hasDerivAt
    rw [hm' q]
    exact (hzero.add ((hone.sub hzero).const_mul (q : ℂ))).deriv
  have hg (q : ℝ) : Integrable (m₂ q) :=
    integrable_iteratedDeriv_cylinderWeighted (e := (q - 1) / 3)
      (abs_nonneg ((q - 1) / 3)) hR le_rfl 0
  have hInverse (v : ℝ) : 𝓕⁻ (m₂ θ) v =
      𝓕⁻ (m₂ 0) v + (θ : ℂ) * (𝓕⁻ (m₂ 1) v - 𝓕⁻ (m₂ 0) v) := by
    let G : ℝ → ℝ → ℂ := fun q u => 𝐞 (inner ℝ u v) • m₂ q u
    have hG (q : ℝ) : Integrable (G q) := by
      simpa only [G, inner_neg_right, neg_neg] using
        (Real.fourierIntegral_convergent_iff (f := m₂ q) (-v)).2 (hg q)
    simp only [Real.fourierInv_eq]
    change (∫ u, G θ u) = (∫ u, G 0 u) + (θ : ℂ) * ((∫ u, G 1 u) - ∫ u, G 0 u)
    have hpoint (u : ℝ) : G θ u = G 0 u + (θ : ℂ) * (G 1 u - G 0 u) := by
      dsimp only [G]
      simp only [hm₂ θ u, Circle.smul_def, smul_eq_mul]
      ring
    have hSub : Integrable (fun u => (θ : ℂ) * (G 1 u - G 0 u)) :=
      ((hG 1).sub (hG 0)).const_mul (θ : ℂ)
    simp_rw [hpoint]
    rw [integral_add (hG 0) hSub, integral_const_mul, integral_sub (hG 1) (hG 0)]
  have hOff (v : ℝ) : cylinderOffZero 1 ((θ - 1) / 3) 0 v =
      cylinderOffZero 1 ((0 - 1) / 3) 0 v + (θ : ℂ) *
        (cylinderOffZero 1 ((1 - 1) / 3) 0 v - cylinderOffZero 1 ((0 - 1) / 3) 0 v) := by
    change 𝓕⁻ (m₂ θ) v / inverseWeight v ^ (0 + 2) =
      𝓕⁻ (m₂ 0) v / inverseWeight v ^ (0 + 2) + (θ : ℂ) *
        (𝓕⁻ (m₂ 1) v / inverseWeight v ^ (0 + 2) - 𝓕⁻ (m₂ 0) v / inverseWeight v ^ (0 + 2))
    rw [hInverse]
    simp only [div_eq_mul_inv]
    ring
  have hReal (v : ℝ) : normalizedKernelReal θ v =
      normalizedKernelReal 0 v + θ * (normalizedKernelReal 1 v - normalizedKernelReal 0 v) := by
    simp only [normalizedKernelReal, normalizedKernel, hOff v, Complex.add_re,
      Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  simp only [angularKernel, hReal]
  ring

end

end DropFormation.Manuscript.AppE.Lemma01PairKernelSymbol
