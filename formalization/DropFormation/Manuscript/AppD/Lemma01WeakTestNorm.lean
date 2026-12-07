import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# A compact-frequency testing bound for Lemma D.1

Two frequency derivatives bound the Fourier transform of a compactly supported
test in `L¹`. This gives the bounded-solution pairing with compact-frequency
tests the continuity needed for the backward equation.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal FourierTransform

namespace DropFormation.Manuscript.AppD.Lemma01WeakTestNorm

noncomputable section

private theorem norm_fourier_le_integral_norm (f : ℝ → ℂ) (x : ℝ) :
    ‖𝓕 f x‖ ≤ ∫ y : ℝ, ‖f y‖ := by
  rw [Real.fourier_real_eq]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Circle.norm_smul, le_refl]

/-- The normalization of the second frequency derivative in Mathlib's Fourier convention. -/
def fourierTestDerivativeConstant : ℝ := ((2 * Real.pi) ^ 2)⁻¹

/-- The integrable spatial weight resulting from two integrations by parts. -/
def fourierTestWeightMass : ℝ := ∫ x : ℝ, (1 + x ^ 2)⁻¹

theorem fourierTestDerivativeConstant_nonneg : 0 ≤ fourierTestDerivativeConstant := by
  unfold fourierTestDerivativeConstant
  positivity

theorem fourierTestWeightMass_nonneg : 0 ≤ fourierTestWeightMass := by
  unfold fourierTestWeightMass
  exact integral_nonneg (fun _ => by positivity)

theorem fourier_second_derivative_at {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hf : Integrable φ) (hf₁ : Integrable (deriv φ)) (hf₂ : Integrable (deriv (deriv φ)))
    (x : ℝ) :
    𝓕 (deriv (deriv φ)) x = (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) ^ 2 • 𝓕 φ x := by
  rw [congr_fun (Real.fourier_deriv hf₁ hφ.differentiable_deriv_two hf₂) x]
  erw [congr_fun (Real.fourier_deriv hf (hφ.differentiable (by norm_num)) hf₁) x]
  rw [smul_smul, pow_two]

theorem fourier_compact_test_L1 {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ 2 φ) (hcompact : HasCompactSupport φ) :
    Integrable (𝓕 φ) ∧
      (∫ x : ℝ, ‖𝓕 φ x‖) ≤ fourierTestWeightMass *
        ((∫ x : ℝ, ‖φ x‖) +
          fourierTestDerivativeConstant * ∫ x : ℝ, ‖deriv (deriv φ) x‖) := by
  have hφ₁ : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  have hφ₂ : ContDiff ℝ 0 (deriv (deriv φ)) := hφ₁.deriv'
  have hf : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hcompact
  have hf₁ : Integrable (deriv φ) := hφ₁.continuous.integrable_of_hasCompactSupport hcompact.deriv
  have hf₂ : Integrable (deriv (deriv φ)) :=
    hφ₂.continuous.integrable_of_hasCompactSupport hcompact.deriv.deriv
  let A : ℝ := ∫ x : ℝ, ‖φ x‖
  let B : ℝ := ∫ x : ℝ, ‖deriv (deriv φ) x‖
  let D := A + fourierTestDerivativeConstant * B
  have hc : 0 < (2 * Real.pi) ^ 2 := by positivity
  have hpoint (x : ℝ) : ‖𝓕 φ x‖ ≤ D * (1 + x ^ 2)⁻¹ := by
    have hnorm : (2 * Real.pi) ^ 2 * (x ^ 2 * ‖𝓕 φ x‖) =
        ‖𝓕 (deriv (deriv φ)) x‖ := by
      rw [fourier_second_derivative_at hφ hf hf₁ hf₂ x]
      have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num)]
      simp only [norm_smul, norm_pow, norm_mul, Complex.norm_I, Complex.norm_real, htwo,
        Real.norm_of_nonneg Real.pi_pos.le, mul_one, Real.norm_eq_abs]
      rw [← sq_abs x]
      ring
    have hquad : x ^ 2 * ‖𝓕 φ x‖ ≤ fourierTestDerivativeConstant * B := by
      apply (le_inv_mul_iff₀ hc).2
      rw [hnorm]
      exact norm_fourier_le_integral_norm (deriv (deriv φ)) x
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + x ^ 2)]
    calc
      ‖𝓕 φ x‖ * (1 + x ^ 2) = ‖𝓕 φ x‖ + x ^ 2 * ‖𝓕 φ x‖ := by ring
      _ ≤ D := add_le_add (norm_fourier_le_integral_norm φ x) hquad
  have hcont : Continuous (𝓕 φ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  have hdom : Integrable (fun x : ℝ => D * (1 + x ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul D
  have hFT := hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall hpoint)
  refine ⟨hFT, (integral_mono hFT.norm hdom hpoint).trans_eq ?_⟩
  rw [integral_const_mul, mul_comm D]
  rfl

private theorem integral_norm_le_measure_mul {f : ℝ → ℂ} {K : Set ℝ} {M : ℝ}
    (hf : Integrable f) (hK : IsCompact K) (hs : Function.support f ⊆ K)
    (hM : ∀ x ∈ K, ‖f x‖ ≤ M) :
    (∫ x : ℝ, ‖f x‖) ≤ volume.real K * M := by
  have heq : K.indicator (fun x : ℝ => ‖f x‖) = fun x : ℝ => ‖f x‖ := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, Function.notMem_support.mp (fun h => hx (hs h))]
  rw [← heq, integral_indicator hK.measurableSet]
  have hc : Integrable (fun _ : ℝ => M) (volume.restrict K) :=
    integrableOn_const hK.measure_lt_top.ne
  refine (integral_mono_ae hf.norm.integrableOn hc ?_).trans_eq ?_
  · exact (ae_restrict_mem hK.measurableSet).mono fun x hx => hM x hx
  · rw [setIntegral_const, smul_eq_mul]

/-- Boundedness with respect to the zeroth and second uniform seminorms on a fixed compact set. -/
theorem fourier_compact_test_L1_le {φ : ℝ → ℂ} {K : Set ℝ} {M₀ M₂ : ℝ}
    (hφ : ContDiff ℝ 2 φ) (hK : IsCompact K) (hs : tsupport φ ⊆ K)
    (h₀ : ∀ x ∈ K, ‖φ x‖ ≤ M₀)
    (h₂ : ∀ x ∈ K, ‖deriv (deriv φ) x‖ ≤ M₂) :
    Integrable (𝓕 φ) ∧
      (∫ x : ℝ, ‖𝓕 φ x‖) ≤ fourierTestWeightMass *
        (volume.real K * M₀ + fourierTestDerivativeConstant * (volume.real K * M₂)) := by
  have hc : HasCompactSupport φ := hK.of_isClosed_subset isClosed_closure hs
  obtain ⟨hi, hb⟩ := fourier_compact_test_L1 hφ hc
  have hφ₂ : ContDiff ℝ 0 (deriv (deriv φ)) := (show ContDiff ℝ 1 (deriv φ) from hφ.deriv').deriv'
  have hφ₂s : Function.support (deriv (deriv φ)) ⊆ K :=
    support_deriv_subset.trans (tsupport_deriv_subset.trans hs)
  refine ⟨hi, hb.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) fourierTestWeightMass_nonneg)⟩
  · exact integral_norm_le_measure_mul
      (hφ.continuous.integrable_of_hasCompactSupport hc) hK ((subset_tsupport φ).trans hs) h₀
  · exact mul_le_mul_of_nonneg_left
      (integral_norm_le_measure_mul (hφ₂.continuous.integrable_of_hasCompactSupport hc.deriv.deriv)
        hK hφ₂s h₂) fourierTestDerivativeConstant_nonneg

theorem bounded_fourier_compact_test_pairing {f φ : ℝ → ℂ} {K : Set ℝ} {M M₀ M₂ : ℝ}
    (hf : AEStronglyMeasurable f volume) (hM : ∀ᵐ x : ℝ, ‖f x‖ ≤ M)
    (hφ : ContDiff ℝ 2 φ) (hK : IsCompact K) (hs : tsupport φ ⊆ K)
    (h₀ : ∀ x ∈ K, ‖φ x‖ ≤ M₀)
    (h₂ : ∀ x ∈ K, ‖deriv (deriv φ) x‖ ≤ M₂) :
    Integrable (fun x : ℝ => f x * 𝓕 φ x) ∧
      ‖∫ x : ℝ, f x * 𝓕 φ x‖ ≤ M * (fourierTestWeightMass *
        (volume.real K * M₀ + fourierTestDerivativeConstant * (volume.real K * M₂))) := by
  obtain ⟨hFT, hbound⟩ := fourier_compact_test_L1_le hφ hK hs h₀ h₂
  have hdom : Integrable (fun x : ℝ => M * ‖𝓕 φ x‖) := hFT.norm.const_mul M
  have hpoint : ∀ᵐ x : ℝ, ‖f x * 𝓕 φ x‖ ≤ M * ‖𝓕 φ x‖ := by
    filter_upwards [hM] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hi := hdom.mono' (hf.mul hFT.aestronglyMeasurable) hpoint
  have hM₀ : 0 ≤ M := by
    obtain ⟨x, hx⟩ := hM.exists
    exact (norm_nonneg (f x)).trans hx
  refine ⟨hi, (norm_integral_le_integral_norm _).trans ?_⟩
  refine (integral_mono_ae hi.norm hdom hpoint).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hbound hM₀

end

end DropFormation.Manuscript.AppD.Lemma01WeakTestNorm
