import DropFormation.Manuscript.AppE.Lemma01PairKernelWeakTest
import DropFormation.Manuscript.AppD.Lemma01FrequencyTestInjective
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The spatial test norm for the frozen operator in Lemma E.1

An integrated Taylor remainder controls small displacements in the kernel.
Translation invariance controls large displacements. The resulting estimate
depends on the integrals of the test and its second derivative.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppE.Lemma01PairKernelTestCutoff

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap Topology
open DropFormation.Manuscript.AppE.Lemma01PairKernelLimit
open DropFormation.Manuscript.AppE.Lemma01PairKernelSymbol
open DropFormation.Manuscript.AppE.Lemma01PairKernelWeakTest

noncomputable section

private theorem integrable_translate {f : ℝ → ℂ} (hf : Integrable f) (a : ℝ) :
    Integrable (fun x => f (x + a)) := by
  exact (measurePreserving_add_right (volume : Measure ℝ) a).integrable_comp_of_integrable hf

private theorem integral_norm_translate (f : ℝ → ℂ) (a : ℝ) :
    (∫ x, ‖f (x + a)‖) = ∫ x, ‖f x‖ :=
  integral_add_right_eq_self (fun x => ‖f x‖) a (μ := volume)

private theorem taylorRemainder {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (x z : ℝ) :
    f (x + z) - f x - z • deriv f x =
      z ^ 2 • ∫ t in (0 : ℝ)..1, (1 - t) • deriv (deriv f) (x + z * t) := by
  let F : ℝ → ℂ := fun t => f (x + z * t) + (1 - t) • (z • deriv f (x + z * t))
  have hf' : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hf'' : Continuous (deriv (deriv f)) := (show ContDiff ℝ 0 (deriv (deriv f)) from hf'.deriv').continuous
  have hderiv (t : ℝ) : HasDerivAt F
      (z ^ 2 • ((1 - t) • deriv (deriv f) (x + z * t))) t := by
    have hline : HasDerivAt (fun u : ℝ => x + z * u) z t := by
      simpa only [id_eq, mul_one, zero_add] using
        (hasDerivAt_const t x).fun_add ((hasDerivAt_id t).const_mul z)
    have h₁ := ((hf.differentiable (by norm_num) (x + z * t)).hasDerivAt).scomp t hline
    have h₂ := ((hf'.differentiable (by norm_num) (x + z * t)).hasDerivAt).scomp t hline
    have hweight : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
      simpa only [id_eq, zero_sub] using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    refine (h₁.add (hweight.smul (h₂.const_smul z))).congr_deriv ?_
    simp only [Pi.smul_apply, Function.comp_apply, neg_one_smul]
    rw [add_left_comm, add_neg_cancel, add_zero]
    simp only [smul_smul, pow_two]
    congr 1
    ring
  have hcont : Continuous (fun t : ℝ => z ^ 2 • ((1 - t) • deriv (deriv f) (x + z * t))) :=
    continuous_const.fun_smul ((continuous_const.fun_sub continuous_id').fun_smul
      (hf''.comp (continuous_const.fun_add (continuous_const.fun_mul continuous_id'))))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv t) (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul] at h
  simpa only [F, mul_one, mul_zero, add_zero, sub_self, zero_smul, sub_zero,
    one_smul, sub_add_eq_sub_sub] using h.symm

private def derivativeAverage (f : ℝ → ℂ) (z x : ℝ) : ℝ :=
  ∫ t in Ioc (0 : ℝ) 1, ‖f (x + z * t)‖

private theorem derivativeAverage_integrable {f : ℝ → ℂ} (hf : Continuous f) (hfi : Integrable f)
    (z : ℝ) : Integrable (derivativeAverage f z) ∧
      (∫ x, derivativeAverage f z x) = ∫ x, ‖f x‖ := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  let G : ℝ × ℝ → ℝ := fun p => ‖f (p.1 + z * p.2)‖
  have hGmeas : AEStronglyMeasurable G ((volume : Measure ℝ).prod ν) :=
    ((hf.comp (by fun_prop : Continuous (fun p : ℝ × ℝ => p.1 + z * p.2))).norm).aestronglyMeasurable
  have hnorm (t : ℝ) : (∫ x, ‖G (x, t)‖) = ∫ x, ‖f x‖ := by
    simpa only [G, norm_norm] using integral_norm_translate f (z * t)
  have hG : Integrable G ((volume : Measure ℝ).prod ν) := by
    refine (integrable_prod_iff' hGmeas).2 ⟨Eventually.of_forall (fun t => ?_), ?_⟩
    · exact (integrable_translate hfi (z * t)).norm
    · have : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
      simpa only [hnorm] using (integrable_const (μ := ν) (∫ x, ‖f x‖))
  refine ⟨hG.integral_prod_left, ?_⟩
  change (∫ x, ∫ t, G (x, t) ∂ν) = _
  rw [integral_integral_swap hG]
  have hshift (t : ℝ) : (∫ x, G (x, t)) = ∫ x, ‖f x‖ := integral_norm_translate f (z * t)
  simp [hshift, ν, Measure.real, Real.volume_Ioc]

private theorem taylorRemainder_norm_le {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (x z : ℝ) :
    ‖f (x + z) - f x - z • deriv f x‖ ≤ z ^ 2 * derivativeAverage (deriv (deriv f)) z x := by
  have hf' : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hf'' : Continuous (deriv (deriv f)) := (show ContDiff ℝ 0 (deriv (deriv f)) from hf'.deriv').continuous
  let A : ℝ → ℂ := fun t => (1 - t) • deriv (deriv f) (x + z * t)
  let D : ℝ → ℝ := fun t => ‖deriv (deriv f) (x + z * t)‖
  have hA : Continuous A := (continuous_const.sub continuous_id).smul (hf''.comp (by fun_prop))
  have hD : Continuous D := (hf''.comp (by fun_prop)).norm
  have hnorm : ‖∫ t in (0 : ℝ)..1, A t‖ ≤ ∫ t in (0 : ℝ)..1, D t := by
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    apply intervalIntegral.integral_mono_on zero_le_one (hA.norm.intervalIntegrable 0 1)
      (hD.intervalIntegrable 0 1)
    intro t ht
    have hweight : ‖1 - t‖ ≤ (1 : ℝ) := by rw [Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]; linarith [ht.1]
    simp only [A, D, norm_smul]
    exact (mul_le_mul_of_nonneg_right hweight (norm_nonneg _)).trans_eq (one_mul _)
  rw [taylorRemainder hf x z, norm_smul, Real.norm_of_nonneg (sq_nonneg z)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg z)
  simpa only [D, derivativeAverage, intervalIntegral.integral_of_le zero_le_one] using hnorm

private theorem symmetricIncrement_integrable {f : ℝ → ℂ} (hfi : Integrable f) (z : ℝ) :
    Integrable (fun x => symmetricIncrement f z x) := by
  have hm : Integrable (fun x => f (x - z)) := by
    simpa only [sub_eq_add_neg] using integrable_translate hfi (-z)
  unfold symmetricIncrement
  exact (((integrable_translate hfi z).add hm).sub (hfi.const_mul 2)).div_const 2

private theorem symmetricIncrement_integral_norm_le_second {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hfi : Integrable f) (hf₂i : Integrable (deriv (deriv f))) (z : ℝ) :
    (∫ x, ‖symmetricIncrement f z x‖) ≤ z ^ 2 * ∫ x, ‖deriv (deriv f) x‖ := by
  let A := derivativeAverage (deriv (deriv f))
  have hf' : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hf'' : Continuous (deriv (deriv f)) := (show ContDiff ℝ 0 (deriv (deriv f)) from hf'.deriv').continuous
  obtain ⟨hplusInt, hplusEq⟩ := derivativeAverage_integrable hf'' hf₂i z
  obtain ⟨hminusInt, hminusEq⟩ := derivativeAverage_integrable hf'' hf₂i (-z)
  have hpoint (x : ℝ) : ‖symmetricIncrement f z x‖ ≤ z ^ 2 / 2 * (A z x + A (-z) x) := by
    have heq : symmetricIncrement f z x =
        ((f (x + z) - f x - z • deriv f x) + (f (x + -z) - f x - (-z) • deriv f x)) / 2 := by
      simp only [symmetricIncrement, sub_eq_add_neg, Complex.real_smul, Complex.ofReal_neg]
      ring
    rw [heq, norm_div, Complex.norm_two]
    calc
      _ ≤ (‖f (x + z) - f x - z • deriv f x‖ + ‖f (x + -z) - f x - (-z) • deriv f x‖) / 2 :=
        div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
      _ ≤ (z ^ 2 * A z x + (-z) ^ 2 * A (-z) x) / 2 :=
        div_le_div_of_nonneg_right
          (add_le_add (taylorRemainder_norm_le hf x z) (taylorRemainder_norm_le hf x (-z))) (by norm_num)
      _ = _ := by ring
  calc
    (∫ x, ‖symmetricIncrement f z x‖) ≤ ∫ x, (z ^ 2 / 2) * (A z x + A (-z) x) :=
      integral_mono (symmetricIncrement_integrable hfi z).norm ((hplusInt.add hminusInt).const_mul _) hpoint
    _ = _ := by
      rw [integral_const_mul, integral_add hplusInt hminusInt, hplusEq, hminusEq]
      ring

private theorem symmetricIncrement_integral_norm_le_base {f : ℝ → ℂ} (hfi : Integrable f) (z : ℝ) :
    (∫ x, ‖symmetricIncrement f z x‖) ≤ 2 * ∫ x, ‖f x‖ := by
  have hip := (integrable_translate hfi z).norm
  have him := (integrable_translate hfi (-z)).norm
  have hib := hfi.norm.const_mul 2
  have hpoint (x : ℝ) : ‖symmetricIncrement f z x‖ ≤
      (‖f (x + z)‖ + ‖f (x + -z)‖ + 2 * ‖f x‖) / 2 := by
    simp only [symmetricIncrement, norm_div, Complex.norm_two, sub_eq_add_neg x z]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (norm_sub_le _ _).trans (by
      rw [norm_mul, Complex.norm_two]
      exact add_le_add (norm_add_le _ _) le_rfl)
  calc
    (∫ x, ‖symmetricIncrement f z x‖) ≤ ∫ x, (‖f (x + z)‖ + ‖f (x + -z)‖ + 2 * ‖f x‖) / 2 :=
      integral_mono (symmetricIncrement_integrable hfi z).norm (((hip.add him).add hib).div_const _) hpoint
    _ = _ := by
      have hpm : Integrable (fun x => ‖f (x + z)‖ + ‖f (x + -z)‖) := hip.add him
      rw [integral_div, integral_add hpm hib, integral_add hip him, integral_const_mul,
        integral_norm_translate f z, integral_norm_translate f (-z)]
      ring

/-- The kernel estimate is uniform in the tension ratio and in every bounded
range of radii. The small-displacement estimate uses the second derivative
and the large-displacement estimate uses the original test. -/
theorem frozenConvolution_L1_bound {R : ℝ} (_hR : 0 ≤ R) :
    ∃ M ≥ 0, ∀ θ ∈ Icc (0 : ℝ) (3 / 2), ∀ r : ℝ, |r| ≤ R → ∀ f : ℝ → ℂ,
      ContDiff ℝ 2 f → Integrable f → Integrable (deriv (deriv f)) →
      Integrable (frozenConvolution θ r f) ∧
      (∫ x, ‖frozenConvolution θ r f x‖) ≤ M * ((∫ x, ‖f x‖) + ∫ x, ‖deriv (deriv f) x‖) := by
  obtain ⟨d, hd, C, hC, hK⟩ := angularKernel_decay
  let B : ℝ → ℝ := fun w => (C * (R ^ 2 + 2)) * Real.exp (-d * |w|)
  have hBi : Integrable B := by
    convert integrable_symmetricKernelEnvelope (C * (R ^ 2 + 2) / 2) d 0 hd using 1
    ext w
    simp only [B, pow_zero]
    ring
  have hB (w : ℝ) : 0 ≤ B w := by unfold B; positivity
  refine ⟨∫ w, B w, integral_nonneg hB, fun θ hθ r hr f hf hfi hf₂i => ?_⟩
  let N₀ : ℝ := ∫ x, ‖f x‖
  let N₂ : ℝ := ∫ x, ‖deriv (deriv f) x‖
  have hN₀ : 0 ≤ N₀ := integral_nonneg fun _ => norm_nonneg _
  have hN₂ : 0 ≤ N₂ := integral_nonneg fun _ => norm_nonneg _
  let G : ℝ × ℝ → ℂ := fun p => (angularKernel θ p.1 : ℂ) * symmetricIncrement f (r * p.1) p.2
  have hGmeas : AEStronglyMeasurable G ((volume : Measure ℝ).prod volume) := by
    have hinc : Continuous (fun p : ℝ × ℝ => symmetricIncrement f (r * p.1) p.2) := by
      have hfc := hf.continuous
      unfold symmetricIncrement
      fun_prop
    exact (Complex.continuous_ofReal.measurable.comp
      ((measurable_angularKernel θ).comp measurable_fst)).aestronglyMeasurable.mul hinc.aestronglyMeasurable
  have hsquare : r ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs r]
    exact pow_le_pow_left₀ (abs_nonneg _) hr 2
  have hQ (w : ℝ) : (∫ x, ‖G (w, x)‖) ≤ B w * (N₀ + N₂) := by
    simp only [G, norm_mul, Complex.norm_real, Real.norm_eq_abs, integral_const_mul]
    by_cases hw : w = 0
    · subst w
      simp only [mul_zero, symmetricIncrement, add_zero, sub_zero, ← two_mul, sub_self, zero_div,
        norm_zero, integral_zero, mul_zero]
      exact mul_nonneg (hB 0) (add_nonneg hN₀ hN₂)
    have hE : 0 ≤ Real.exp (-d * |w|) := Real.exp_nonneg _
    have hkn := hK θ hθ w hw
    rcases le_total |w| 1 with _hnear | hfar
    · calc
        _ ≤ (C * Real.exp (-d * |w|) / |w| ^ 2) * ((r * w) ^ 2 * N₂) :=
          mul_le_mul hkn (symmetricIncrement_integral_norm_le_second hf hfi hf₂i (r * w))
            (integral_nonneg fun _ => norm_nonneg _) (by positivity)
        _ = C * Real.exp (-d * |w|) * (r ^ 2 * N₂) := by
          rw [sq_abs]
          field_simp [hw]
        _ ≤ B w * (N₀ + N₂) := by
          unfold B
          have hRN : r ^ 2 * N₂ ≤ (R ^ 2 + 2) * (N₀ + N₂) := by
            apply mul_le_mul (hsquare.trans (le_add_of_nonneg_right (by norm_num)))
              (le_add_of_nonneg_left hN₀) hN₂
            positivity
          exact (mul_le_mul_of_nonneg_left hRN (mul_nonneg hC hE)).trans_eq (by ring)
    · have hden : (1 : ℝ) ≤ |w| ^ 2 := one_le_pow₀ hfar
      have hkfar : |angularKernel θ w| ≤ C * Real.exp (-d * |w|) :=
        hkn.trans (div_le_self (mul_nonneg hC hE) hden)
      calc
        _ ≤ (C * Real.exp (-d * |w|)) * (2 * N₀) :=
          mul_le_mul hkfar (symmetricIncrement_integral_norm_le_base hfi (r * w))
            (integral_nonneg fun _ => norm_nonneg _) (mul_nonneg hC hE)
        _ ≤ B w * (N₀ + N₂) := by
          unfold B
          have hRN : 2 * N₀ ≤ (R ^ 2 + 2) * (N₀ + N₂) := by
            apply mul_le_mul (by linarith [sq_nonneg R]) (le_add_of_nonneg_right hN₂) hN₀
            positivity
          exact (mul_le_mul_of_nonneg_left hRN (mul_nonneg hC hE)).trans_eq (by ring)
  have hG : Integrable G ((volume : Measure ℝ).prod volume) := by
    refine (integrable_prod_iff hGmeas).2 ⟨Eventually.of_forall (fun w => ?_), ?_⟩
    · exact (symmetricIncrement_integrable hfi (r * w)).const_mul (angularKernel θ w : ℂ)
    · exact (hBi.mul_const (N₀ + N₂)).mono' hGmeas.norm.integral_prod_right'
        (Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]; exact hQ w)
  have hconv : Integrable (frozenConvolution θ r f) := hG.integral_prod_right
  refine ⟨hconv, ?_⟩
  calc
    (∫ x, ‖frozenConvolution θ r f x‖) ≤ ∫ x, ∫ w, ‖G (w, x)‖ :=
      integral_mono hconv.norm hG.norm.integral_prod_right (fun _ => norm_integral_le_integral_norm _)
    _ = ∫ w, ∫ x, ‖G (w, x)‖ := (integral_integral_swap hG.norm).symm
    _ ≤ ∫ w, B w * (N₀ + N₂) :=
      integral_mono hG.norm.integral_prod_left (hBi.mul_const (N₀ + N₂)) hQ
    _ = _ := integral_mul_const _ _

/-- Schwartz convergence gives convergence of every fixed derivative in
the integral norm. -/
theorem tendsto_integral_norm_iteratedDeriv_sub {f : 𝓢(ℝ, ℂ)} {u : ℕ → 𝓢(ℝ, ℂ)}
    (hu : Tendsto u atTop (𝓝 f)) (k : ℕ) :
    Tendsto (fun n => ∫ x, ‖iteratedDeriv k (⇑(u n - f)) x‖) atTop (𝓝 0) := by
  let μ : Measure ℝ := volume
  let A : ℝ := 2 ^ μ.integrablePower * (∫ x : ℝ, (1 + ‖x‖) ^ (-(μ.integrablePower : ℝ)) ∂μ)
  have hdiff : Tendsto (fun n => u n - f) atTop (𝓝 0) := by simpa using hu.sub_const f
  have hsemi (j : ℕ) :
      Tendsto (fun n => SchwartzMap.seminorm ℝ j k (u n - f)) atTop (𝓝 0) := by
    have hc := (schwartz_withSeminorms ℝ ℝ ℂ).continuous_seminorm (j, k)
    have hcomp : Tendsto (fun n => SchwartzMap.seminorm ℝ j k (u n - f)) atTop
        (𝓝 (SchwartzMap.seminorm ℝ j k 0)) := (hc.tendsto (0 : 𝓢(ℝ, ℂ))).comp hdiff
    simpa only [map_zero] using hcomp
  apply squeeze_zero (g := fun n => A * (SchwartzMap.seminorm ℝ 0 k (u n - f) +
    SchwartzMap.seminorm ℝ μ.integrablePower k (u n - f)))
    (fun _ => integral_nonneg fun _ => norm_nonneg _)
  · intro n
    simpa only [μ, A, pow_zero, one_mul, zero_add, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      using SchwartzMap.integral_pow_mul_iteratedFDeriv_le ℝ μ (u n - f) 0 k
  · simpa only [add_zero, mul_zero] using
      (tendsto_const_nhds (x := A)).mul ((hsemi 0).add (hsemi μ.integrablePower))

/-- Compactly supported Schwartz tests approximate a Schwartz test and
all of its fixed derivatives in the integral norm. Appendix D supplies
the density by dilation of a smooth spatial cutoff. -/
theorem exists_compactSupport_schwartz_approximation (f : 𝓢(ℝ, ℂ)) :
    ∃ u : ℕ → 𝓢(ℝ, ℂ), (∀ n, HasCompactSupport (u n : ℝ → ℂ)) ∧
      Tendsto u atTop (𝓝 f) ∧
      ∀ k : ℕ, Tendsto (fun n => ∫ x, ‖iteratedDeriv k (⇑(u n - f)) x‖) atTop (𝓝 0) := by
  have hdense := DropFormation.Manuscript.AppD.Lemma01FrequencyTestInjective.dense_compactSupport_schwartz
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hdense f)
  exact ⟨u, hu, hlim, fun k => tendsto_integral_norm_iteratedDeriv_sub hlim k⟩

theorem integrable_deriv_deriv_schwartz (f : 𝓢(ℝ, ℂ)) :
    Integrable (deriv (deriv (f : ℝ → ℂ))) := by
  let d := SchwartzMap.derivCLM ℝ ℂ
  have hEq (g : 𝓢(ℝ, ℂ)) : (d g : ℝ → ℂ) = deriv (g : ℝ → ℂ) := by
    funext x
    rfl
  rw [← hEq f, ← hEq (d f)]
  exact (d (d f)).integrable

private theorem frozenIntegrand_integrable_schwartz {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (3 / 2))
    (r x : ℝ) (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun w => (angularKernel θ w : ℂ) * symmetricIncrement f (r * w) x) := by
  let ψ : 𝓢(ℝ, ℂ) := 𝓕⁻ f
  have hψ : 𝓕 (ψ : ℝ → ℂ) = (f : ℝ → ℂ) := by
    rw [← SchwartzMap.fourier_coe]
    simp [ψ]
  simpa only [hψ] using (frozenConvolution_fourierTest hθ r x ψ).1

theorem frozenConvolution_sub_schwartz {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (3 / 2))
    (r x : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    frozenConvolution θ r (⇑(f - g)) x = frozenConvolution θ r f x - frozenConvolution θ r g x := by
  unfold frozenConvolution
  rw [← integral_sub (frozenIntegrand_integrable_schwartz hθ r x f)
    (frozenIntegrand_integrable_schwartz hθ r x g)]
  apply integral_congr_ae
  filter_upwards with w
  change (angularKernel θ w : ℂ) * symmetricIncrement (fun y => f y - g y) (r * w) x = _
  unfold symmetricIncrement
  ring

/-- The spatial convolution is affine in the tension ratio. Integrability
of the symmetric integrands at zero and one suffices. -/
theorem frozenConvolution_affine (θ r x : ℝ) (f : ℝ → ℂ)
    (h₀ : Integrable (fun w => (angularKernel 0 w : ℂ) * symmetricIncrement f (r * w) x))
    (h₁ : Integrable (fun w => (angularKernel 1 w : ℂ) * symmetricIncrement f (r * w) x)) :
    frozenConvolution θ r f x = frozenConvolution 0 r f x +
      (θ : ℂ) * (frozenConvolution 1 r f x - frozenConvolution 0 r f x) := by
  let K : ℝ → ℝ → ℂ := fun q w => (angularKernel q w : ℂ) * symmetricIncrement f (r * w) x
  have hpoint (w : ℝ) : K θ w = K 0 w + (θ : ℂ) * (K 1 w - K 0 w) := by
    dsimp only [K]
    rw [angularKernel_affine θ w]
    push_cast
    ring
  change (∫ w, K θ w) = (∫ w, K 0 w) + (θ : ℂ) * ((∫ w, K 1 w) - ∫ w, K 0 w)
  have h₀' : Integrable (K 0) := h₀
  have h₁' : Integrable (K 1) := h₁
  have h10 : Integrable (fun w => K 1 w - K 0 w) := h₁'.sub h₀'
  have hθ10 : Integrable (fun w => (θ : ℂ) * (K 1 w - K 0 w)) := h10.const_mul (θ : ℂ)
  rw [integral_congr_ae (Eventually.of_forall hpoint), integral_add h₀' hθ10,
    integral_const_mul, integral_sub h₁' h₀']

/-- The frozen convolution of Schwartz approximations converges in the
integral norm. -/
theorem tendsto_frozenConvolution_L1_sub_schwartz {θ r : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (3 / 2))
    {f : 𝓢(ℝ, ℂ)} {u : ℕ → 𝓢(ℝ, ℂ)} (hu : Tendsto u atTop (𝓝 f)) :
    Tendsto (fun n => ∫ x, ‖frozenConvolution θ r (u n) x - frozenConvolution θ r f x‖)
      atTop (𝓝 0) := by
  obtain ⟨M, _hM, hEst⟩ := frozenConvolution_L1_bound (abs_nonneg r)
  have h₂ (v : ℝ → ℂ) : iteratedDeriv 2 v = deriv (deriv v) := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hL₀ : Tendsto (fun n => ∫ x, ‖(u n - f) x‖) atTop (𝓝 0) := by
    simpa only [iteratedDeriv_zero] using tendsto_integral_norm_iteratedDeriv_sub hu 0
  have hL₂ : Tendsto (fun n => ∫ x, ‖deriv (deriv (⇑(u n - f))) x‖) atTop (𝓝 0) := by
    simpa only [h₂] using tendsto_integral_norm_iteratedDeriv_sub hu 2
  apply squeeze_zero (g := fun n => M * ((∫ x, ‖(u n - f) x‖) +
    ∫ x, ‖deriv (deriv (⇑(u n - f))) x‖)) (fun _ => integral_nonneg fun _ => norm_nonneg _)
  · intro n
    have hlin (x : ℝ) := frozenConvolution_sub_schwartz hθ r x (u n) f
    simp_rw [← hlin]
    exact (hEst θ hθ r le_rfl _ ((u n - f).smooth 2) (u n - f).integrable
      (integrable_deriv_deriv_schwartz (u n - f))).2
  · simpa only [add_zero, mul_zero] using (tendsto_const_nhds (x := M)).mul (hL₀.add hL₂)

end

end DropFormation.Manuscript.AppE.Lemma01PairKernelTestCutoff
