import DropFormation.Manuscript.AppD.Lemma01FourierL2
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic

/-!
# Weighted Cauchy–Schwarz for the inverse Fourier kernel in Lemma D.1

The manuscript's weight is `1 + x^2`. Mathlib uses the Fourier convention
with `2π` in the exponent, so the derivative part of the estimate has
the corresponding normalization factor.
-/

namespace DropFormation.Manuscript.AppD.Lemma01FourierKernel

open MeasureTheory
open scoped ENNReal FourierTransform
open Lemma01FourierL2 (integral_fourierInv_eLpNorm_two)

section Plancherel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem memLp_fourierInv_two {f : V → ℂ} (hf : Integrable f volume)
    (hf2 : MemLp f 2 volume) :
    MemLp (𝓕⁻ f) 2 (volume : Measure V) := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  have hinv : (𝓕⁻ f) = (fun x => 𝓕 f (-x)) :=
    funext (Real.fourierInv_eq_fourier_neg f)
  refine ⟨?_, ?_⟩
  · rw [hinv]
    exact (hcont.comp continuous_neg).aestronglyMeasurable
  · rw [integral_fourierInv_eLpNorm_two hf hf2]
    exact hf2.eLpNorm_lt_top

noncomputable def inverseDerivativeFactor : ℂ := (-(2 * Real.pi * Complex.I))⁻¹

theorem inverseFourier_mul_eq_deriv {m : ℝ → ℂ} (hm : Integrable m volume)
    (hmd : Differentiable ℝ m) (hd : Integrable (deriv m) volume) :
    (fun x : ℝ ↦ x • 𝓕⁻ m x) = inverseDerivativeFactor • 𝓕⁻ (deriv m) := by
  funext x
  change x • 𝓕⁻ m x = inverseDerivativeFactor • 𝓕⁻ (deriv m) x
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
    Real.fourier_deriv hm hmd hd]
  simp only [inverseDerivativeFactor, smul_eq_mul, Complex.real_smul, Complex.ofReal_neg]
  have hπ : (↑Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp

theorem memLp_mul_inverseFourier_two {m : ℝ → ℂ} (hm : Integrable m volume)
    (hmd : Differentiable ℝ m) (hd : Integrable (deriv m) volume)
    (hd2 : MemLp (deriv m) 2 volume) :
    MemLp (fun x : ℝ ↦ x • 𝓕⁻ m x) 2 volume := by
  rw [inverseFourier_mul_eq_deriv hm hmd hd]
  exact (memLp_fourierInv_two hd hd2).const_smul inverseDerivativeFactor

theorem eLpNorm_mul_inverseFourier_two {m : ℝ → ℂ} (hm : Integrable m volume)
    (hmd : Differentiable ℝ m) (hd : Integrable (deriv m) volume)
    (hd2 : MemLp (deriv m) 2 volume) :
    eLpNorm (fun x : ℝ ↦ x • 𝓕⁻ m x) 2 volume =
      ‖inverseDerivativeFactor‖ₑ * eLpNorm (deriv m) 2 volume := by
  rw [inverseFourier_mul_eq_deriv hm hmd hd, eLpNorm_const_smul,
    integral_fourierInv_eLpNorm_two hd hd2]

end Plancherel

/-- The square root of the weight in the manuscript's Cauchy–Schwarz estimate. -/
noncomputable def weight : ℝ → ℝ := fun x => Real.sqrt (1 + x ^ 2)

theorem weight_inv_memLp : MemLp (fun x : ℝ => (weight x)⁻¹) 2 volume := by
  refine (memLp_two_iff_integrable_sq (by unfold weight; fun_prop)).2 ?_
  have hh : Integrable (fun x : ℝ => ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(2 : ℝ) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (μ := volume) (by simp)
  have hpow : (-(2 : ℝ) / 2) = -1 := by norm_num
  rw [hpow] at hh
  convert hh using 1
  ext x
  rw [Real.rpow_neg_one, Real.norm_eq_abs, sq_abs]
  rw [weight, inv_pow, Real.sq_sqrt (by positivity)]

/-- Cauchy–Schwarz with weight `1 + x^2`. -/
theorem weighted_L1 {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    (hxg : MemLp (fun x : ℝ ↦ x • g x) 2 volume) :
    Integrable g volume ∧
      eLpNorm g 1 volume ≤ eLpNorm (fun x => (weight x)⁻¹) 2 volume *
        (eLpNorm g 2 volume + eLpNorm (fun x : ℝ ↦ x • g x) 2 volume) := by
  let h : ℝ → ℂ := fun x => weight x • g x
  let w : ℝ → ℝ := fun x => (weight x)⁻¹
  let b : ℝ → ℝ := fun x => ‖g x‖ + ‖x • g x‖
  have hw : MemLp w 2 volume := weight_inv_memLp
  have hb : MemLp b 2 volume := hg.norm.add hxg.norm
  have hpos (x : ℝ) : 0 < weight x := by unfold weight; positivity
  have hle (x : ℝ) : weight x ≤ 1 + |x| := by
    apply (sq_le_sq₀ (hpos x).le (by positivity)).mp
    rw [weight, Real.sq_sqrt (by positivity)]
    nlinarith [sq_abs x, abs_nonneg x]
  have hpoint (x : ℝ) : ‖h x‖ ≤ b x := by
    dsimp only [h, b]
    rw [norm_smul, Real.norm_of_nonneg (hpos x).le, norm_smul, Real.norm_eq_abs x]
    calc
      weight x * ‖g x‖ ≤ (1 + |x|) * ‖g x‖ :=
        mul_le_mul_of_nonneg_right (hle x) (norm_nonneg _)
      _ = ‖g x‖ + |x| * ‖g x‖ := by ring
  have hmeas : AEStronglyMeasurable h volume :=
    (show Continuous weight by unfold weight; fun_prop).aestronglyMeasurable.smul
      hg.aestronglyMeasurable
  have hh : MemLp h 2 volume := by
    refine ⟨hmeas, (eLpNorm_mono_real hpoint).trans_lt hb.eLpNorm_lt_top⟩
  have heq : w • h = g := by
    funext x
    change (weight x)⁻¹ • (weight x • g x) = g x
    rw [smul_smul, inv_mul_cancel₀ (hpos x).ne', one_smul]
  have hprod : MemLp (w • h) 1 volume := hh.smul hw
  constructor
  · exact memLp_one_iff_integrable.mp (heq ▸ hprod)
  calc
    eLpNorm g 1 volume = eLpNorm (w • h) 1 volume := by rw [heq]
    _ ≤ eLpNorm w 2 volume * eLpNorm h 2 volume :=
      eLpNorm_smul_le_mul_eLpNorm hh.aestronglyMeasurable hw.aestronglyMeasurable
    _ ≤ eLpNorm w 2 volume * eLpNorm b 2 volume :=
      by gcongr; exact eLpNorm_mono_real hpoint
    _ ≤ _ := by
      gcongr
      change eLpNorm ((fun x => ‖g x‖) + fun x : ℝ => ‖x • g x‖) 2 volume ≤ _
      have hh' := eLpNorm_add_le (p := 2) hg.norm.aestronglyMeasurable
        hxg.norm.aestronglyMeasurable (by norm_num)
      simpa only [Pi.add_apply, eLpNorm_norm] using hh'

/-- Plancherel and weighted Cauchy–Schwarz bound the inverse Fourier kernel in `L¹`. -/
theorem inverseFourier_kernel_L1 {m : ℝ → ℂ} (hm : Integrable m volume)
    (hm2 : MemLp m 2 volume) (hmd : Differentiable ℝ m)
    (hd : Integrable (deriv m) volume) (hd2 : MemLp (deriv m) 2 volume) :
    Integrable (𝓕⁻ m) volume ∧
      eLpNorm (𝓕⁻ m) 1 volume ≤ eLpNorm (fun x => (weight x)⁻¹) 2 volume *
        (eLpNorm m 2 volume + ‖inverseDerivativeFactor‖ₑ * eLpNorm (deriv m) 2 volume) := by
  have h := weighted_L1 (memLp_fourierInv_two hm hm2)
    (memLp_mul_inverseFourier_two hm hmd hd hd2)
  rw [integral_fourierInv_eLpNorm_two hm hm2, eLpNorm_mul_inverseFourier_two hm hmd hd hd2] at h
  exact h

end DropFormation.Manuscript.AppD.Lemma01FourierKernel
