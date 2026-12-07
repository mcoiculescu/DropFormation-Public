import DropFormation.Manuscript.AppE.Lemma01PairKernelSymbol
import DropFormation.Manuscript.AppE.Lemma01PairKernelLimit
import DropFormation.Manuscript.AppD.Lemma01ConvolutionPairing

/-!
# Fourier tests for the limiting pair kernel in Lemma E.1

Moving the spatial operator to a Fourier test uses the exact cosine moment
of the kernel in the physical displacement variable. The factor of `2π`
comes from the Fourier transform of the test.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppE.Lemma01PairKernelWeakTest

open Filter MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace SchwartzMap
open DropFormation.Manuscript.AppC.Lemma04OffZeroKernel
open DropFormation.Manuscript.AppD.Lemma01FrequencyBounds
open DropFormation.Manuscript.AppE.Lemma01PairKernelLimit
open DropFormation.Manuscript.AppE.Lemma01PairKernelSymbol

noncomputable section

/-- The symmetric second increment with displacement `z`. -/
def symmetricIncrement (f : ℝ → ℂ) (z x : ℝ) : ℂ :=
  (f (x + z) + f (x - z) - 2 * f x) / 2

/-- The limiting symmetric convolution at radius `r`. -/
def frozenConvolution (θ r : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ w, (angularKernel θ w : ℂ) * symmetricIncrement f (r * w) x

theorem measurable_angularKernel (θ : ℝ) : Measurable (angularKernel θ) := by
  let e : ℝ := (θ - 1) / 3
  have hR : (1 : ℝ) ∈ Icc (1 / 2) 2 := by constructor <;> norm_num
  have hdiff := integrable_iteratedDeriv_cylinderWeighted (e := e) (abs_nonneg e) hR le_rfl 0
  have hFourier : Continuous (𝓕 (iteratedDeriv (0 + 2) (cylinderWeighted 1 e 0))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hdiff
  have hInv : Continuous (cylinderWeightedInverse 1 e 0) := by
    unfold cylinderWeightedInverse
    simp_rw [Real.fourierInv_eq_fourier_neg]
    exact hFourier.comp continuous_neg
  have hK : Measurable (cylinderOffZero 1 e 0) := by
    unfold cylinderOffZero
    exact hInv.measurable.div (by unfold inverseWeight; fun_prop)
  have hRe : Measurable (normalizedKernelReal θ) := by
    unfold normalizedKernelReal normalizedKernel
    exact Complex.continuous_re.measurable.comp (measurable_const.mul hK)
  unfold angularKernel
  exact measurable_const.mul (hRe.comp (measurable_const.mul measurable_id))

-- This is the forward Fourier phase used in `Lemma01ConvolutionPairing`.
private def phase (x ξ : ℝ) : ℂ := Complex.exp ((↑(-2 * Real.pi * ξ * x) : ℂ) * Complex.I)

private theorem continuous_phase (x : ℝ) : Continuous (phase x) := by
  unfold phase
  fun_prop

private theorem norm_phase (x ξ : ℝ) : ‖phase x ξ‖ = 1 := by
  simp only [phase, Complex.norm_exp_ofReal_mul_I]

private theorem phase_add_left (x y ξ : ℝ) : phase (x + y) ξ = phase x ξ * phase y ξ := by
  unfold phase
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  exact congrArg (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) (by ring)

private theorem fourier_phase (f : ℝ → ℂ) (x : ℝ) : 𝓕 f x = ∫ ξ, phase x ξ * f ξ := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with ξ
  rw [smul_eq_mul, phase, Real.inner_apply]
  exact congrArg (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * f ξ) (by ring)

private theorem symmetricIncrement_phase (r w x ξ : ℝ) :
    symmetricIncrement (fun y => phase y ξ) (r * w) x =
      phase x ξ * ((Real.cos (w * ((2 * Real.pi * r) * ξ)) : ℂ) - 1) := by
  let b : ℝ := w * ((2 * Real.pi * r) * ξ)
  have hp : phase (r * w) ξ = Complex.exp ((↑(-b) : ℂ) * Complex.I) := by
    unfold phase
    exact congrArg (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) (by dsimp only [b]; ring)
  have hm : phase (-(r * w)) ξ = Complex.exp ((b : ℂ) * Complex.I) := by
    unfold phase
    exact congrArg (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) (by dsimp only [b]; ring)
  unfold symmetricIncrement
  dsimp only
  rw [phase_add_left x (r * w) ξ, sub_eq_add_neg x (r * w), phase_add_left x (-(r * w)) ξ,
    hp, hm, Complex.ofReal_cos, Complex.cos]
  simp only [Complex.ofReal_neg, b]
  ring

private theorem abs_cos_sub_one_le_sq (u : ℝ) : |Real.cos u - 1| ≤ u ^ 2 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one u))]
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := u), sq_nonneg u]

/-- The frozen kernel acts on the Fourier transform of a Schwartz test by
the exact negative generator. The spatial kernel integral is absolutely
convergent at each test point. -/
theorem frozenConvolution_fourierTest {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (3 / 2))
    (r x : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    Integrable (fun w => (angularKernel θ w : ℂ) *
      symmetricIncrement (𝓕 (φ : ℝ → ℂ)) (r * w) x) ∧
    frozenConvolution θ r (𝓕 (φ : ℝ → ℂ)) x =
      -𝓕 (fun ξ : ℝ => (extendedCylinderPsi θ (2 * Real.pi * r * ξ) : ℂ) * φ ξ) x := by
  let a : ℝ := 2 * Real.pi * r
  let G : ℝ × ℝ → ℂ := fun p => (phase x p.2 * φ p.2) *
    ((angularKernel θ p.1 * (Real.cos (p.1 * (a * p.2)) - 1) : ℝ) : ℂ)
  have hKir : Measurable (angularKernel θ) := measurable_angularKernel θ
  have hGmeas : AEStronglyMeasurable G ((volume : Measure ℝ).prod volume) := by
    have hCos : Measurable (fun p : ℝ × ℝ => Real.cos (p.1 * (a * p.2)) - 1) := by fun_prop
    exact (((continuous_phase x).mul φ.continuous).comp continuous_snd).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.measurable.comp ((hKir.comp measurable_fst).mul hCos)).aestronglyMeasurable
  obtain ⟨d, hd, C, hC, hKernel⟩ := angularKernel_decay
  let B : ℝ → ℝ := fun w => C * a ^ 2 * Real.exp (-d * |w|)
  let P : ℝ → ℝ := fun ξ => |ξ| ^ 2 * ‖φ ξ‖
  have hB : Integrable B := by
    convert integrable_symmetricKernelEnvelope (C * a ^ 2 / 2) d 0 hd using 1
    ext w
    simp only [B, pow_zero]
    ring
  have hP : Integrable P := by
    simpa only [P, Real.norm_eq_abs] using φ.integrable_pow_mul volume 2
  have hG : Integrable G ((volume : Measure ℝ).prod volume) := by
    refine (hB.mul_prod hP).mono' hGmeas (Eventually.of_forall fun ⟨w, ξ⟩ => ?_)
    simp only [G, norm_mul, norm_phase, one_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hw : w = 0
    · subst w
      simp only [zero_mul, Real.cos_zero, sub_self, abs_zero, mul_zero]
      unfold B P
      positivity
    calc
      ‖φ ξ‖ * (|angularKernel θ w| * |Real.cos (w * (a * ξ)) - 1|) ≤
          ‖φ ξ‖ * ((C * Real.exp (-d * |w|) / |w| ^ 2) * ((w * (a * ξ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (hKernel θ hθ w hw) (abs_cos_sub_one_le_sq _)
            (abs_nonneg _) (by positivity)) (norm_nonneg _)
      _ = B w * P ξ := by
        unfold B P
        rw [sq_abs, sq_abs]
        field_simp [hw]
  let A : ℝ → ℝ → ℂ := fun y ξ => phase y ξ * φ ξ
  have hA (y : ℝ) : Integrable (A y) := by
    refine φ.integrable.mono ((continuous_phase y).mul φ.continuous).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    simp only [A, norm_mul, norm_phase, one_mul, le_rfl]
  have hleft (w : ℝ) : (angularKernel θ w : ℂ) *
      symmetricIncrement (𝓕 (φ : ℝ → ℂ)) (r * w) x = ∫ ξ, G (w, ξ) := by
    have hpoint (ξ : ℝ) : G (w, ξ) = (angularKernel θ w : ℂ) / 2 *
        (A (x + r * w) ξ + A (x - r * w) ξ - 2 * A x ξ) := by
      calc
        G (w, ξ) = (angularKernel θ w : ℂ) *
            ((phase x ξ * ((Real.cos (w * (a * ξ)) : ℂ) - 1)) * φ ξ) := by
          simp only [G, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
          ring
        _ = _ := by
          rw [← symmetricIncrement_phase r w x ξ]
          simp only [A, symmetricIncrement]
          ring
    have hA12 : Integrable (fun ξ => A (x + r * w) ξ + A (x - r * w) ξ) :=
      (hA (x + r * w)).add (hA (x - r * w))
    have hA2 : Integrable (fun ξ => 2 * A x ξ) := (hA x).const_mul 2
    rw [integral_congr_ae (Eventually.of_forall hpoint), integral_const_mul,
      integral_sub hA12 hA2, integral_add (hA (x + r * w)) (hA (x - r * w)), integral_const_mul]
    simp only [symmetricIncrement, fourier_phase, A]
    ring
  refine ⟨by simpa only [← hleft] using hG.integral_prod_left, ?_⟩
  calc
    frozenConvolution θ r (𝓕 (φ : ℝ → ℂ)) x = ∫ w, ∫ ξ, G (w, ξ) := by
      simp only [frozenConvolution, hleft]
    _ = ∫ ξ, ∫ w, G (w, ξ) := integral_integral_swap hG
    _ = _ := by
      rw [fourier_phase, ← integral_neg]
      apply integral_congr_ae
      filter_upwards with ξ
      change (∫ w, (phase x ξ * φ ξ) *
        ((angularKernel θ w * (Real.cos (w * (a * ξ)) - 1) : ℝ) : ℂ)) = _
      rw [integral_const_mul, integral_complex_ofReal, (angularKernel_cosineMoment hθ (a * ξ)).2,
        Complex.ofReal_neg]
      ring

private theorem integral_translate_mul_comm (f g : ℝ → ℂ) (z : ℝ) :
    (∫ x, f (x + z) * g x) = ∫ x, g (x + -z) * f x := by
  calc
    _ = ∫ x, f ((x + -z) + z) * g (x + -z) :=
      (integral_add_right_eq_self (fun x : ℝ => f (x + z) * g x) (-z) (μ := volume)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [add_assoc, neg_add_cancel, add_zero, mul_comm]

private theorem integral_symmetricIncrement_mul (f g : ℝ → ℂ) (z : ℝ)
    (h : ∀ b : ℝ, Integrable (fun x => f (x + b) * g x)) :
    (∫ x, symmetricIncrement f z x * g x) = (2 : ℂ)⁻¹ *
      ((∫ x, f (x + z) * g x) + (∫ x, f (x + -z) * g x) - 2 * ∫ x, f x * g x) := by
  have hzero : Integrable (fun x => f x * g x) := by simpa only [add_zero] using h 0
  have hpoint (x : ℝ) : symmetricIncrement f z x * g x =
      (2 : ℂ)⁻¹ * (f (x + z) * g x + f (x + -z) * g x - 2 * (f x * g x)) := by
    simp only [symmetricIncrement, sub_eq_add_neg, div_eq_mul_inv]
    ring
  have h12 : Integrable (fun x => f (x + z) * g x + f (x + -z) * g x) := (h z).add (h (-z))
  have h2 : Integrable (fun x => 2 * (f x * g x)) := hzero.const_mul 2
  rw [integral_congr_ae (Eventually.of_forall hpoint), integral_const_mul,
    integral_sub h12 h2, integral_add (h z) (h (-z)), integral_const_mul]

/-- The symmetric spatial kernel can be moved across a bilinear pairing.
The integrability hypotheses apply to the complete symmetric differences,
so this also applies when the kernel alone has a nonintegrable singularity. -/
theorem integral_frozenConvolution_comm {θ r : ℝ} {f g : ℝ → ℂ}
    (hfg : ∀ z : ℝ, Integrable (fun x => f (x + z) * g x))
    (hgf : ∀ z : ℝ, Integrable (fun x => g (x + z) * f x))
    (hLeft : Integrable (fun p : ℝ × ℝ =>
      (angularKernel θ p.1 : ℂ) * symmetricIncrement f (r * p.1) p.2 * g p.2)
      ((volume : Measure ℝ).prod volume))
    (hRight : Integrable (fun p : ℝ × ℝ =>
      (angularKernel θ p.1 : ℂ) * symmetricIncrement g (r * p.1) p.2 * f p.2)
      ((volume : Measure ℝ).prod volume)) :
    (∫ x, frozenConvolution θ r f x * g x) = ∫ x, f x * frozenConvolution θ r g x := by
  let G : ℝ × ℝ → ℂ := fun p =>
    (angularKernel θ p.1 : ℂ) * symmetricIncrement f (r * p.1) p.2 * g p.2
  let J : ℝ × ℝ → ℂ := fun p =>
    (angularKernel θ p.1 : ℂ) * symmetricIncrement g (r * p.1) p.2 * f p.2
  have hG : Integrable G ((volume : Measure ℝ).prod volume) := hLeft
  have hJ : Integrable J ((volume : Measure ℝ).prod volume) := hRight
  have hzero : (∫ x, f x * g x) = ∫ x, g x * f x := by simp only [mul_comm]
  have hsym (z : ℝ) : (∫ x, symmetricIncrement f z x * g x) =
      ∫ x, symmetricIncrement g z x * f x := by
    rw [integral_symmetricIncrement_mul f g z hfg, integral_symmetricIncrement_mul g f z hgf,
      integral_translate_mul_comm f g z, integral_translate_mul_comm f g (-z), neg_neg, hzero]
    ring
  calc
    _ = ∫ x, ∫ w, G (w, x) := by simp only [frozenConvolution, G, integral_mul_const]
    _ = ∫ w, ∫ x, G (w, x) := (integral_integral_swap hG).symm
    _ = ∫ w, ∫ x, J (w, x) := by
      apply integral_congr_ae
      filter_upwards with w
      simp only [G, J, mul_assoc, integral_const_mul, hsym]
    _ = ∫ x, ∫ w, J (w, x) := integral_integral_swap hJ
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      change (∫ w, (angularKernel θ w : ℂ) * symmetricIncrement g (r * w) x * f x) =
        f x * (∫ w, (angularKernel θ w : ℂ) * symmetricIncrement g (r * w) x)
      rw [integral_mul_const, mul_comm]

end

end DropFormation.Manuscript.AppE.Lemma01PairKernelWeakTest
