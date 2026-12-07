import DropFormation.Manuscript.AppC.Lemma04RealMultiplier
import DropFormation.Manuscript.AppC.Lemma04SeparatedCommutator

/-! Lemma C.4, the physical fixed-force cylinder multiplier on the line. -/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma04

open MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap
open Lemma04AngularKernelBounds Lemma04AngularOffOrigin Lemma04CommutatorExtension
open Lemma04DyadicMultiplier Lemma04HolderInput Lemma04OffZeroKernel
open Lemma04RealMultiplier Lemma04SeparatedConvolution

noncomputable section

/-- The classical off-origin kernel represents the physical angular distribution. -/
def KernelRepresentation (K : ℝ) (hK : 0 ≤ K) : Prop :=
  ∀ (R : ℝ) (hR : R ∈ Icc (1 / 2 : ℝ) 2) (e : ℝ) (he : |e| ≤ K) (φ : 𝓢(ℝ, ℂ)),
    HasCompactSupport (φ : ℝ → ℂ) → 0 ∉ tsupport (φ : ℝ → ℂ) →
    (𝓕⁻ (regularDistribution (cylinderAngularSymbol R e)
      (cylinderAngularSymbol_temperate hK hR he))) φ =
      ∫ x : ℝ, cylinderAngularOffZero R e x * φ x

/-- All classical derivatives of the kernel obey the same exponential rate. -/
def KernelDecay (K c : ℝ) : Prop :=
  ∀ j : ℕ, ∃ C > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
    ∀ x : ℝ, x ≠ 0 →
      HasDerivAt (iteratedDeriv j (cylinderAngularOffZero R e))
        (iteratedDeriv (j + 1) (cylinderAngularOffZero R e) x) x ∧
      ‖iteratedDeriv j (cylinderAngularOffZero R e) x‖ ≤
        C * Real.exp (-c * |x|) / |x| ^ (j + 2)

/-- The actual multiplier maps real bounded `C^{1+α}` into bounded `C^α`. -/
def OrderOneHolder (K α : ℝ) : Prop :=
  ∃ C > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
    ∀ {H : ℝ} {f : ℝ → ℝ}, 0 ≤ H → ∀ hf : ContDiff ℝ 1 f,
      ∀ hbound : ∀ x, |f x| ≤ H,
      (∀ x y : ℝ, |deriv f x - deriv f y| ≤ H * |x - y| ^ α) →
      ∃ v : ℝ → ℝ, ∃ hv : Continuous v, ∃ hvBound : ∀ x, |v x| ≤ C * H,
        Lp.toTemperedDistribution (realProfileLInf hv hvBound) =
          lineMultiplier (cylinderAngularSymbol R e)
            (Lp.toTemperedDistribution (realProfileLInf hf.continuous hbound)) ∧
        ∀ x y : ℝ, |v x - v y| ≤ C * H * |x - y| ^ α

/-- The order-zero Hölder estimate for the physical cutoff commutator. -/
def CutoffCommutatorHolder (K α : ℝ) : Prop :=
  ∃ C > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
    ∀ (χ : 𝓢(ℝ, ℝ)) {J H : ℝ} {f : ℝ → ℝ}, 0 ≤ J → 0 ≤ H → ∀ hf : Continuous f,
      ∀ hbound : ∀ x, |f x| ≤ H,
      (∀ x y : ℝ, |f x - f y| ≤ H * |x - y| ^ α) →
      (∀ x, |deriv χ x| ≤ J) → (∀ x, |deriv (deriv χ) x| ≤ J) →
      (∀ x, |deriv (deriv (deriv χ)) x| ≤ J) →
      ∃ v : ℝ → ℂ, Continuous v ∧ (∀ x, ‖v x‖ ≤ C * J * H) ∧
        (∀ x y : ℝ, ‖v x - v y‖ ≤ C * J * H * |x - y| ^ α) ∧
        ∀ φ : 𝓢(ℝ, ℂ),
          cylinderAngularCommutator R e χ
              (Lp.toTemperedDistribution (realProfileLInf hf hbound)) φ =
            ∫ x : ℝ, φ x * v x

/-- The fixed-force cylinder kernel and both Hölder commutator estimates.
The exponential rate is common to every derivative order and support-gap bound. -/
theorem result {K : ℝ} (hK : 0 ≤ K) :
    ∃ c > 0, KernelRepresentation K hK ∧ KernelDecay K c ∧
      ∀ α : ℝ, 0 < α → α < 1 → OrderOneHolder K α ∧ CutoffCommutatorHolder K α ∧
        ∃ C > 0, SeparatedCommutatorBounds K α c C := by
  obtain ⟨cK, hcK, hDK⟩ := iteratedDeriv_cylinderAngularOffZero_decay hK
  obtain ⟨cS, hcS, C, hC, hS⟩ := cylinderAngularCommutator_separated_uniform hK
  let c := min cK cS
  have hleK : c ≤ cK := min_le_left _ _
  have hleS : c ≤ cS := min_le_right _ _
  refine ⟨c, lt_min hcK hcS, ?_, ?_, ?_⟩
  · intro R hR e he φ hcompact haway
    exact cylinderAngularOffZero_representation_compact hK hR he φ hcompact haway
  · intro j
    obtain ⟨Cj, hCj, hj⟩ := hDK j
    refine ⟨Cj, hCj, ?_⟩
    intro R hR e he x hx
    refine ⟨hasDerivAt_iteratedDeriv_cylinderAngularOffZero hK hR he j hx,
      (hj R hR e he x hx).trans ?_⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hleK) (abs_nonneg x))) hCj.le)
      (pow_nonneg (abs_nonneg x) _)
  · intro α hα hα₁
    refine ⟨cylinderAngular_orderOne_real_holder hK hα hα₁,
      cylinderAngularCommutator_holder hK hα hα₁, C, hC, ?_⟩
    intro R hR e he d J B hd hJ hB χ f hf hbound hχ hχ' hgap
    obtain ⟨hv, hsup, hInc, hPair⟩ :=
      hS α hα hα₁ R hR e he hd hJ hB χ hf hbound hχ hχ' hgap
    have hExp : Real.exp (-cS * d) ≤ Real.exp (-c * d) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hleS) hd.le)
    have hM : C * J * (1 + d⁻¹ ^ 2) * Real.exp (-cS * d) * B ≤
        C * J * (1 + d⁻¹ ^ 2) * Real.exp (-c * d) * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (by positivity)) hB
    exact ⟨hv, fun x => (hsup x).trans hM,
      fun x y => (hInc x y).trans (mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg (abs_nonneg _) _)),
      hPair⟩

end

end DropFormation.Manuscript.AppC.Lemma04
