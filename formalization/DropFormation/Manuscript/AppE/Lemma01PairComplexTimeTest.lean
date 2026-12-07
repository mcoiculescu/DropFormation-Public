import DropFormation.Manuscript.AppE.Lemma01PairWeakCoefficients
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Complex time tests with real weak coefficients

The reaction and tension ratio are real. Their weak scalar limits also
act on the complex time tests obtained from spatial Fourier pairings.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairComplexTimeTest

open Filter MeasureTheory
open scoped Topology
open Lemma01PairWeakCoefficients

private theorem tendsto_integralNorm_projection {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : ℕ → X → ℂ} {G : X → ℂ} (L : ℂ →L[ℝ] ℝ)
    (hg : ∀ᶠ n in atTop, Integrable (g n) μ) (hG : Integrable G μ)
    (hLimit : Tendsto (fun n => ∫ x, ‖g n x - G x‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖L (g n x) - L (G x)‖ ∂μ) atTop (𝓝 0) := by
  have hScale : Tendsto (fun n => ‖L‖ * ∫ x, ‖g n x - G x‖ ∂μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using hLimit.const_mul ‖L‖
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_ hScale
  filter_upwards [hg] with n hgn
  rw [← integral_const_mul]
  refine integral_mono_ae ((L.integrable_comp hgn).sub (L.integrable_comp hG)).norm
    ((hgn.sub hG).norm.const_mul ‖L‖) (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← L.map_sub]
  exact L.le_opNorm _

/-- Testing the real reaction or tension against the real and imaginary
parts of the spatial pairing gives the complex weak–strong limit. -/
theorem tendsto_integral_smul_of_projectedWeak_strong {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {a : ℕ → X → ℝ} {A : X → ℝ} {g : ℕ → X → ℂ} {G : X → ℂ} {C : ℝ}
    (ha : ∀ n, AEStronglyMeasurable (a n) μ) (haBound : ∀ n, ∀ᵐ x ∂μ, ‖a n x‖ ≤ C)
    (hg : ∀ᶠ n in atTop, Integrable (g n) μ) (hG : Integrable G μ)
    (hAG : Integrable (fun x => A x • G x) μ)
    (hWeak : ∀ L : ℂ →L[ℝ] ℝ, Tendsto (fun n => ∫ x, a n x * L (G x) ∂μ)
      atTop (𝓝 (∫ x, A x * L (G x) ∂μ)))
    (hStrong : Tendsto (fun n => ∫ x, ‖g n x - G x‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, a n x • g n x ∂μ) atTop (𝓝 (∫ x, A x • G x ∂μ)) := by
  have hAGn : ∀ᶠ n in atTop, Integrable (fun x => a n x • g n x) μ := hg.mono fun n hgn =>
    (hgn.norm.const_mul C).mono' ((ha n).smul hgn.aestronglyMeasurable) <|
      (haBound n).mono fun x hx => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hProjection (L : ℂ →L[ℝ] ℝ) :
      Tendsto (fun n => L (∫ x, a n x • g n x ∂μ)) atTop (𝓝 (L (∫ x, A x • G x ∂μ))) := by
    have hL : ∀ᶠ n in atTop, L (∫ x, a n x • g n x ∂μ) = ∫ x, a n x * L (g n x) ∂μ := by
      filter_upwards [hAGn] with n hI
      rw [← L.integral_comp_comm hI]
      simp only [L.map_smul, smul_eq_mul]
    have hL' : L (∫ x, A x • G x ∂μ) = ∫ x, A x * L (G x) ∂μ := by
      rw [← L.integral_comp_comm hAG]
      simp only [L.map_smul, smul_eq_mul]
    have h := tendsto_integral_mul_of_weakStar_strong ha haBound
      (hg.mono fun _ hI => L.integrable_comp hI) (L.integrable_comp hG) (hWeak L)
      (tendsto_integralNorm_projection L hg hG hStrong)
    simpa only [hL'] using h.congr' (hL.mono fun _ hEq => hEq.symm)
  have hRe := Complex.continuous_ofReal.continuousAt.tendsto.comp (hProjection Complex.reCLM)
  have hIm := Complex.continuous_ofReal.continuousAt.tendsto.comp (hProjection Complex.imCLM)
  simpa only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.re_add_im] using
    hRe.add (hIm.mul_const Complex.I)

end DropFormation.Manuscript.AppE.Lemma01PairComplexTimeTest
