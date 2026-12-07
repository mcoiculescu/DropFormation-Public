import DropFormation.Manuscript.AppC.Lemma04KernelRealization
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# Classical derivatives of the cylinder kernel off the origin

One extra frequency derivative makes the Fourier integral differentiable in
space. The first moment follows from the next weighted symbol estimate by
Leibniz's rule, and the two terms involving the previous kernel cancel.

For the manuscript's angular-frequency convention, multiply Mathlib's kernel
by `(2π)⁻¹` and evaluate it at `z/(2π)`.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma04OffZeroKernel

open Complex Set MeasureTheory Filter
open scoped ContDiff FourierTransform Topology

noncomputable section

private theorem hasDerivAt_ofRealCast (x : ℝ) :
    HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
  have h : HasDerivAt (fun z : ℂ => z) 1 (x : ℂ) := hasDerivAt_id _
  simpa [Function.comp_def] using
    (h.complexToReal_fderiv.comp x Complex.ofRealCLM.hasFDerivAt).hasDerivAt

private theorem iteratedDeriv_frequency_mul {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (n : ℕ) (x : ℝ) :
    iteratedDeriv (n + 1) (fun y : ℝ => (y : ℂ) * g y) x =
      (x : ℂ) * iteratedDeriv (n + 1) g x + (n + 1 : ℂ) * iteratedDeriv n g x := by
  have hdiff (k : ℕ) := hg.differentiable_iteratedDeriv k
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
  induction n generalizing x with
  | zero =>
      simp only [iteratedDeriv_one, iteratedDeriv_zero, Nat.cast_zero, zero_add, one_mul]
      change deriv ((fun y : ℝ => (y : ℂ)) * g) x = _
      have hgd : DifferentiableAt ℝ g x := by
        simpa only [iteratedDeriv_zero] using hdiff 0 x
      simpa only [one_mul, add_comm] using
        ((hasDerivAt_ofRealCast x).mul hgd.hasDerivAt).deriv
  | succ n ih =>
      rw [iteratedDeriv_succ]
      have hf : iteratedDeriv (n + 1) (fun y : ℝ => (y : ℂ) * g y) =
          fun y : ℝ => (y : ℂ) * iteratedDeriv (n + 1) g y +
            (n + 1 : ℂ) * iteratedDeriv n g y := funext ih
      rw [hf]
      have h := (((hasDerivAt_ofRealCast x).mul (hdiff (n + 1) x).hasDerivAt).add
        ((hdiff n x).hasDerivAt.const_mul (n + 1 : ℂ))).deriv
      simp only [one_mul, ← iteratedDeriv_succ] at h
      change deriv (((fun y : ℝ => (y : ℂ)) * iteratedDeriv (n + 1) g) +
        (fun y : ℝ => (n + 1 : ℂ) * iteratedDeriv n g y)) x = _
      rw [h, Nat.cast_succ]
      ring

private theorem integrable_of_frequency_mul {g : ℝ → ℂ} (hg : Continuous g)
    (hmul : Integrable (fun x : ℝ => (x : ℂ) * g x)) : Integrable g := by
  let s : Set ℝ := Icc (-1) 1
  have hloc : Integrable (s.indicator g) :=
    (integrable_indicator_iff measurableSet_Icc).mpr hg.continuousOn.integrableOn_Icc
  refine (hloc.norm.add hmul.norm).mono' hg.aestronglyMeasurable ?_
  filter_upwards with x
  change ‖g x‖ ≤ ‖s.indicator g x‖ + ‖(x : ℂ) * g x‖
  by_cases hx : x ∈ s
  · simp only [indicator_of_mem hx]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · have hx' : 1 ≤ |x| := le_of_lt (not_le.mp (fun h => hx (abs_le.mp h)))
    simp only [indicator_of_notMem hx, norm_zero, zero_add, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact le_mul_of_one_le_left (norm_nonneg _) hx'

private theorem inverse_deriv {f : ℝ → ℂ}
    (hf : Integrable f) (hd : Differentiable ℝ f) (hf' : Integrable (deriv f)) (x : ℝ) :
    𝓕⁻ (deriv f) x = inverseWeight x * 𝓕⁻ f x := by
  simp only [Real.fourierInv_eq_fourier_neg, Real.fourier_deriv hf hd hf', smul_eq_mul,
    inverseWeight, Complex.ofReal_neg]
  ring

private theorem inverse_const_mul (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ (fun y : ℝ => c * f y) x = c * 𝓕⁻ f x := by
  simp only [Real.fourierInv_eq', smul_eq_mul, ← integral_const_mul]
  congr 1
  funext y
  ring

private theorem hasDerivAt_inverse {f : ℝ → ℂ}
    (hf : Integrable f) (hm : Integrable (fun x : ℝ => (x : ℂ) * f x)) (x : ℝ) :
    HasDerivAt (𝓕⁻ f) ((2 * (Real.pi : ℂ) * Complex.I) *
      𝓕⁻ (fun y : ℝ => (y : ℂ) * f y) x) x := by
  have hm' : Integrable (fun y : ℝ => y • f y) := by
    simpa only [Complex.real_smul] using hm
  have h := (Real.hasDerivAt_fourier hf hm' (-x)).scomp x (hasDerivAt_neg x)
  have hfreq :
      (fun y : ℝ => -((2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)) • f y)) =
      (fun y : ℝ => -(2 * (Real.pi : ℂ) * Complex.I) * ((y : ℂ) * f y)) := by
    funext y
    simp only [smul_eq_mul]
    ring
  simp only [Function.comp_def, neg_smul, one_smul, ← Real.fourierInv_eq_fourier_neg, neg_mul] at h
  rw [hfreq, inverse_const_mul, neg_mul, neg_neg] at h
  exact h

private theorem hasDerivAt_inverseWeight (x : ℝ) :
    HasDerivAt inverseWeight (-(2 * (Real.pi : ℂ) * Complex.I)) x := by
  change HasDerivAt (fun y : ℝ => -(2 * (Real.pi : ℂ) * Complex.I) * (y : ℂ))
    (-(2 * (Real.pi : ℂ) * Complex.I)) x
  simpa only [mul_one] using
    ((hasDerivAt_ofRealCast x).const_mul (-(2 * (Real.pi : ℂ) * Complex.I)))

theorem hasDerivAt_cylinderOffZero {R e K : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (j : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (cylinderOffZero R e j)
      ((2 * (Real.pi : ℂ) * Complex.I) * cylinderOffZero R e (j + 1) x) x := by
  let n := j + 2
  let F := iteratedDeriv n (cylinderWeighted R e j)
  let G := deriv F
  let H := iteratedDeriv (n + 1) (cylinderWeighted R e (j + 1))
  have hSmooth := (cylinderWeighted_temperate hK hR he j).1
  have hF : Integrable F := integrable_iteratedDeriv_cylinderWeighted hK hR he j
  have hH : Integrable H := integrable_iteratedDeriv_cylinderWeighted hK hR he (j + 1)
  have hFd : Differentiable ℝ F := hSmooth.differentiable_iteratedDeriv n
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
  have hGc : Continuous G := by
    rw [show G = iteratedDeriv (n + 1) (cylinderWeighted R e j) from iteratedDeriv_succ.symm]
    exact hSmooth.continuous_iteratedDeriv (n + 1) (by simp)
  have hfreq : (fun y : ℝ => (y : ℂ) * G y) = H - (n + 1 : ℂ) • F := by
    have hW : cylinderWeighted R e (j + 1) = fun y : ℝ => (y : ℂ) * cylinderWeighted R e j y := by
      funext y
      simp only [cylinderWeighted, pow_succ]
      ring
    funext y
    simp only [H, hW, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [iteratedDeriv_frequency_mul hSmooth, add_sub_cancel_right, iteratedDeriv_succ]
  have hmoment : Integrable (fun y : ℝ => (y : ℂ) * G y) := by
    rw [hfreq]
    exact hH.sub (hF.smul _)
  have hG : Integrable G := integrable_of_frequency_mul hGc hmoment
  have hFourier (y : ℝ) : 𝓕⁻ G y = inverseWeight y * 𝓕⁻ F y := inverse_deriv hF hFd hG y
  have hDer := (hasDerivAt_inverse hG hmoment x).div
    ((hasDerivAt_inverseWeight x).pow (n + 1)) (pow_ne_zero _ (inverseWeight_ne_zero hx))
  have hEq : (fun y : ℝ => 𝓕⁻ G y / inverseWeight y ^ (n + 1)) =ᶠ[nhds x]
      cylinderOffZero R e j := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∈ ({0} : Set ℝ)ᶜ from hx)] with y hy
    have hy' := inverseWeight_ne_zero (show y ≠ 0 from hy)
    change 𝓕⁻ G y / inverseWeight y ^ (n + 1) = 𝓕⁻ F y / inverseWeight y ^ n
    rw [hFourier, pow_succ]
    field_simp [hy']
  have hFourierMoment :
      𝓕⁻ (fun y : ℝ => (y : ℂ) * G y) x = 𝓕⁻ H x - (n + 1 : ℂ) * 𝓕⁻ F x := by
    rw [hfreq]
    simp only [Real.fourierInv_eq, Pi.sub_apply, Pi.smul_apply, smul_sub]
    rw [integral_sub]
    · simp_rw [← smul_eq_mul (n + 1 : ℂ), smul_comm _ (n + 1 : ℂ), integral_smul]
    · simpa only [inner_neg_right, neg_neg] using
        (Real.fourierIntegral_convergent_iff (-x)).mpr hH
    · simpa only [inner_neg_right, neg_neg, Pi.smul_apply] using
        (Real.fourierIntegral_convergent_iff (-x)).mpr (hF.smul (n + 1 : ℂ))
  apply (hDer.congr_of_eventuallyEq hEq.symm).congr_deriv
  change _ = (2 * (Real.pi : ℂ) * Complex.I) * (𝓕⁻ H x / inverseWeight x ^ (n + 1))
  simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_succ]
  rw [hFourierMoment, hFourier]
  field_simp [pow_succ, inverseWeight_ne_zero hx]
  ring

/-- The off-zero formula for the classical spatial derivative of order j. -/
def classicalCylinderKernelDeriv (R e : ℝ) (j : ℕ) (x : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I) ^ j * cylinderOffZero R e j x

theorem iteratedDeriv_cylinderOffZero {R e K : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (j : ℕ) {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv j (cylinderOffZero R e 0) x = classicalCylinderKernelDeriv R e j x := by
  induction j generalizing x with
  | zero => simp [classicalCylinderKernelDeriv]
  | succ j ih =>
      rw [iteratedDeriv_succ]
      have hder := (hasDerivAt_cylinderOffZero hK hR he j hx).const_mul
        ((2 * (Real.pi : ℂ) * Complex.I) ^ j)
      have heq : iteratedDeriv j (cylinderOffZero R e 0) =ᶠ[nhds x]
          classicalCylinderKernelDeriv R e j := by
        filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∈ ({0} : Set ℝ)ᶜ from hx)]
          with y hy
        exact ih hy
      rw [(hder.congr_of_eventuallyEq heq).deriv]
      simp only [classicalCylinderKernelDeriv, pow_succ, mul_assoc]

/-- The actual off-zero kernel of the fixed-force cylinder symbol has the
classical derivative estimates in the first sentence of Lemma C.4. -/
theorem iteratedDeriv_cylinderOffZero_decay {K : ℝ} (hK : 0 ≤ K) :
    ∃ d > 0, ∀ j : ℕ, ∃ C : ℝ,
      ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K → ∀ x : ℝ, x ≠ 0 →
        ‖iteratedDeriv j (cylinderOffZero R e 0) x‖ ≤
          C * Real.exp (-d * |x|) / |x| ^ (j + 2) := by
  obtain ⟨d, hd, h⟩ := cylinderOffZero_decay hK
  refine ⟨d, hd, fun j => ?_⟩
  obtain ⟨C, hC⟩ := h j
  let b : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  refine ⟨‖b ^ j‖ * C, fun R hR e he x hx => ?_⟩
  rw [iteratedDeriv_cylinderOffZero hK hR he j hx, classicalCylinderKernelDeriv, norm_mul]
  exact (mul_le_mul_of_nonneg_left (hC R hR e he x hx) (norm_nonneg (b ^ j))).trans_eq (by ring)

end

end DropFormation.Manuscript.AppC.Lemma04OffZeroKernel
