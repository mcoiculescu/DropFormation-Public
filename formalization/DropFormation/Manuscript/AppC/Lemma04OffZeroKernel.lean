import DropFormation.Manuscript.AppC.Lemma04ContourShift
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Off-zero kernels in Lemma C.4

Differentiating a polynomially growing symbol turns distributional inverse
Fourier transformation into multiplication by the spatial Fourier weight.
The pairing with an integrable differentiated symbol is the ordinary Fourier
integral. A separate theorem below applies the cylinder contour estimate to
the resulting off-zero kernel formula.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma04OffZeroKernel

open Filter MeasureTheory LineDeriv
open scoped BigOperators ContDiff FourierTransform RealInnerProductSpace SchwartzMap Topology

noncomputable section

/-- The spatial factor corresponding to frequency differentiation. -/
def inverseWeight (x : ℝ) : ℂ :=
  -(2 * (Real.pi : ℂ) * Complex.I) * (x : ℂ)

private theorem inverseWeight_temperate : inverseWeight.HasTemperateGrowth := by
  unfold inverseWeight
  fun_prop

/-- The distribution associated with a smooth polynomially bounded symbol. -/
def regularDistribution (g : ℝ → ℂ) (hg : g.HasTemperateGrowth) : 𝓢'(ℝ, ℂ) :=
  Function.HasTemperateGrowth.toTemperedDistribution volume hg

@[simp]
theorem regularDistribution_apply (g : ℝ → ℂ) (hg : g.HasTemperateGrowth)
    (φ : 𝓢(ℝ, ℂ)) : regularDistribution g hg φ = ∫ x : ℝ, φ x * g x := rfl

private theorem deriv_temperate {g : ℝ → ℂ} (hg : g.HasTemperateGrowth) :
    (deriv g).HasTemperateGrowth := by
  refine ⟨ContDiff.deriv' (n := ∞) (by simpa using hg.1), fun n => ?_⟩
  obtain ⟨k, C, h⟩ := hg.2 (n + 1)
  exact ⟨k, C, fun x => by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ'] using h x⟩

theorem iteratedDeriv_temperate {g : ℝ → ℂ} (hg : g.HasTemperateGrowth) (n : ℕ) :
    (iteratedDeriv n g).HasTemperateGrowth := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hg
  | succ n ih => rw [iteratedDeriv_succ]; exact deriv_temperate ih

private theorem integrable_temperate_mul_schwartz {g : ℝ → ℂ} (hg : g.HasTemperateGrowth)
    (φ : 𝓢(ℝ, ℂ)) : Integrable (fun x => g x * φ x) := by
  have heq : (⇑(SchwartzMap.smulLeftCLM ℂ g φ) : ℝ → ℂ) = fun x => g x * φ x := by
    funext x
    rw [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]
  rw [← heq]
  exact (SchwartzMap.smulLeftCLM ℂ g φ).integrable

/-- Real differentiation of a smooth temperate function agrees with the
one-dimensional distributional derivative. -/
theorem lineDeriv_regularDistribution_eq {g : ℝ → ℂ} (hg : g.HasTemperateGrowth) :
    ∂_{(1 : ℝ)} (regularDistribution g hg) =
      regularDistribution (deriv g) (deriv_temperate hg) := by
  ext1 φ
  have hD (x : ℝ) : (∂_{(1 : ℝ)} φ) x = deriv φ x := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => (hg.1.differentiable (by simp) x).hasDerivAt)
    (fun x _ => φ.hasDerivAt x)
    (by change Integrable (fun x => g x * deriv φ x)
        simpa only [SchwartzMap.derivCLM_apply] using
          integrable_temperate_mul_schwartz hg (SchwartzMap.derivCLM ℂ ℂ φ))
    (integrable_temperate_mul_schwartz (deriv_temperate hg) φ)
    (integrable_temperate_mul_schwartz hg φ)
  have hparts' := congrArg Neg.neg hparts
  rw [neg_neg] at hparts'
  rw [TemperedDistribution.lineDerivOp_apply_apply]
  simp only [regularDistribution_apply, neg_apply, hD, neg_mul, integral_neg]
  simpa only [mul_comm] using hparts'

/-- In the inverse Fourier transform, one frequency derivative corresponds
to multiplication by the function inverseWeight. -/
theorem fourierInv_lineDeriv_eq_inverseWeight (U : 𝓢'(ℝ, ℂ)) :
    𝓕⁻ (∂_{(1 : ℝ)} U) = TemperedDistribution.smulLeftCLM ℂ inverseWeight (𝓕⁻ U) := by
  rw [TemperedDistribution.fourierInv_lineDerivOp_eq]
  have hre : (fun x : ℝ => (↑(inner ℝ x (1 : ℝ)) : ℂ)) = fun x : ℝ => (x : ℂ) := by
    funext x
    simp
  rw [hre]
  have hco : (fun x : ℝ => (x : ℂ)).HasTemperateGrowth := by fun_prop
  have hw : inverseWeight = -(2 * (Real.pi : ℂ) * Complex.I) • (fun x : ℝ => (x : ℂ)) :=
    rfl
  rw [hw, TemperedDistribution.smulLeftCLM_smul hco]
  rfl

/-- Iterated differentiation of the symbol gives the spatial power used to
identify the kernel away from the origin. -/
theorem fourierInv_regularDistribution_iteratedDeriv {g : ℝ → ℂ}
    (hg : g.HasTemperateGrowth) (n : ℕ) :
    𝓕⁻ (regularDistribution (iteratedDeriv n g) (iteratedDeriv_temperate hg n)) =
      TemperedDistribution.smulLeftCLM ℂ (inverseWeight ^ n) (𝓕⁻ (regularDistribution g hg)) := by
  induction n with
  | zero =>
      simp only [iteratedDeriv_zero, pow_zero]
      simp only [Pi.one_def, TemperedDistribution.smulLeftCLM_const, one_smul]
  | succ n ih =>
      simp only [iteratedDeriv_succ]
      rw [← lineDeriv_regularDistribution_eq (iteratedDeriv_temperate hg n),
        fourierInv_lineDeriv_eq_inverseWeight, ih,
        TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
          (inverseWeight_temperate.pow n) inverseWeight_temperate, pow_succ]

set_option maxHeartbeats 500000 in
/-- Fubini for the bilinear pairing of two integrable inverse Fourier transforms. -/
theorem integral_fourierInv_mul_swap {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x : ℝ, 𝓕⁻ f x * g x) = ∫ x : ℝ, f x * 𝓕⁻ g x := by
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := -(innerSL ℝ)
  let L : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := -(innerₗ ℝ)
  have hB : Continuous (fun p : ℝ × ℝ => B p.1 p.2) := B.continuous₂
  have hL : Continuous (fun p : ℝ × ℝ => L p.1 p.2) := hB
  have hflip : L.flip = L := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change -(inner ℝ y x) = -(inner ℝ x y)
    rw [real_inner_comm]
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := L) Real.continuous_fourierChar hL hf hg
  rw [hflip] at h
  exact h

/-- The weighted inverse distribution is represented by the ordinary inverse
Fourier transform of the integrable differentiated symbol. -/
theorem weighted_inverseDistribution_apply {g : ℝ → ℂ}
    (hg : g.HasTemperateGrowth) (n : ℕ) (hGn : Integrable (iteratedDeriv n g))
    (φ : 𝓢(ℝ, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ (inverseWeight ^ n)
        (𝓕⁻ (regularDistribution g hg)) φ =
      ∫ x : ℝ, 𝓕⁻ (iteratedDeriv n g) x * φ x := by
  rw [← fourierInv_regularDistribution_iteratedDeriv hg n, TemperedDistribution.fourierInv_apply]
  rw [regularDistribution_apply, integral_fourierInv_mul_swap hGn φ.integrable]
  apply integral_congr_ae
  filter_upwards with x
  rw [SchwartzMap.fourierInv_coe, mul_comm]


theorem inverseWeight_ne_zero {x : ℝ} (hx : x ≠ 0) : inverseWeight x ≠ 0 := by
  unfold inverseWeight
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero))
    (Complex.ofReal_ne_zero.mpr hx)

/-- On compactly supported smooth tests away from zero, division by the
spatial Fourier weight identifies the inverse distribution with its
ordinary Fourier kernel. -/
theorem inverseDistribution_apply_off_zero {g : ℝ → ℂ}
    (hg : g.HasTemperateGrowth) (n : ℕ) (hGn : Integrable (iteratedDeriv n g))
    (φ : 𝓢(ℝ, ℂ)) (hcompact : HasCompactSupport (φ : ℝ → ℂ))
    (haway : 0 ∉ tsupport (φ : ℝ → ℂ)) :
    (𝓕⁻ (regularDistribution g hg)) φ =
      ∫ x : ℝ, (𝓕⁻ (iteratedDeriv n g) x / inverseWeight x ^ n) * φ x := by
  let f : ℝ → ℂ := fun x => φ x / inverseWeight x ^ n
  have hsupp : Function.support f ⊆ Function.support (φ : ℝ → ℂ) := by
    intro x hx hφ
    exact hx (by simp [f, hφ])
  have hcf : HasCompactSupport f := by
    exact hcompact.of_isClosed_subset isClosed_closure (closure_mono hsupp)
  have hZero (x : ℝ) (hx : x ∉ tsupport (φ : ℝ → ℂ)) : φ x = 0 := by
    by_contra! h
    exact hx (subset_closure h)
  have hdf : ContDiff ℝ ∞ f := by
    refine contDiff_iff_contDiffAt.2 (fun x => ?_)
    by_cases hx : x = 0
    · subst x
      have hnhds : (tsupport (φ : ℝ → ℂ))ᶜ ∈ 𝓝 (0 : ℝ) :=
        isClosed_closure.isOpen_compl.mem_nhds haway
      have hEv : ∀ᶠ y in 𝓝 (0 : ℝ), y ∈ (tsupport (φ : ℝ → ℂ))ᶜ := hnhds
      have heq : f =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℂ)) :=
        hEv.mono fun y hy => by simp [f, hZero y hy]
      exact contDiffAt_const.congr_of_eventuallyEq heq
    · have hφ : ContDiffAt ℝ ∞ (φ : ℝ → ℂ) x := φ.smooth'.contDiffAt
      have hw : ContDiffAt ℝ ∞ (fun y => inverseWeight y ^ n) x :=
        inverseWeight_temperate.1.contDiffAt.pow n
      change ContDiffAt ℝ ∞ (fun y => φ y / inverseWeight y ^ n) x
      simp only [div_eq_mul_inv]
      exact hφ.mul (hw.fun_inv (pow_ne_zero _ (inverseWeight_ne_zero hx)))
  let ψ := hcf.toSchwartzMap hdf
  have hφ : SchwartzMap.smulLeftCLM ℂ (inverseWeight ^ n) ψ = φ := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply (inverseWeight_temperate.pow n)]
    change inverseWeight x ^ n * (φ x / inverseWeight x ^ n) = φ x
    by_cases hx : x = 0
    · subst x
      rw [hZero 0 haway, zero_div, mul_zero]
    · rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ (inverseWeight_ne_zero hx))]
  nth_rw 1 [← hφ]
  rw [← TemperedDistribution.smulLeftCLM_apply_apply,
    weighted_inverseDistribution_apply hg n hGn]
  apply integral_congr_ae
  filter_upwards with x
  change 𝓕⁻ (iteratedDeriv n g) x * (φ x / inverseWeight x ^ n) =
    (𝓕⁻ (iteratedDeriv n g) x / inverseWeight x ^ n) * φ x
  rw [div_eq_mul_inv, div_eq_mul_inv]
  ring

end

end DropFormation.Manuscript.AppC.Lemma04OffZeroKernel
