import DropFormation.Manuscript.AppE.Lemma01PairWeakCoefficients
import DropFormation.Manuscript.AppE.Lemma01PairComplexTimeTest
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Compact spacetime tests for the rescaled pair equation

Uniform spatial convergence gives strong convergence of its time tests.
The reaction and the affine part of the cylindrical kernel can then be
integrated against their weakly converging scalar coefficients.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairSpacetimeLimit

open Filter MeasureTheory Set
open scoped Topology
open Lemma01PairWeakCoefficients Lemma01PairComplexTimeTest

noncomputable section

/-- Pairing the local uniform limit with a compact spatial test gives
strong integral convergence after multiplication by the time test. -/
theorem tendsto_integralNorm_spatialPairing {𝕜 : Type*} [RCLike 𝕜] {μ : Measure ℝ} {I K : Set ℝ}
    {F : ℕ → ℝ → ℝ → 𝕜} {f : ℝ → ℝ → 𝕜} {ψ : ℝ → ℝ} {g : ℝ → 𝕜}
    (hg : Integrable g) (hgZero : ∀ x ∉ K, g x = 0) (hψ : Integrable ψ μ)
    (hψZero : ∀ᵐ t ∂μ, t ∉ I → ψ t = 0)
    (hFn : ∀ n t, t ∈ I → Integrable (fun x => g x * F n t x))
    (hf : ∀ t ∈ I, Integrable (fun x => g x * f t x))
    (hConv : TendstoUniformlyOn (fun n (p : ℝ × ℝ) => F n p.1 p.2)
      (fun p => f p.1 p.2) atTop (I ×ˢ K)) :
    Tendsto (fun n => ∫ t, ‖ψ t • (∫ x, g x * F n t x) - ψ t • (∫ x, g x * f t x)‖ ∂μ)
      atTop (𝓝 0) := by
  let G : ℝ := ∫ x, ‖g x‖
  let P : ℝ := ∫ t, ‖ψ t‖ ∂μ
  have hG : 0 ≤ G := integral_nonneg fun _ => norm_nonneg _
  have hP : 0 ≤ P := integral_nonneg fun _ => norm_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (G * P + 1)
  have hScale : 0 < G * P + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hScale
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hConv) δ hδ] with n hn
  have hSpatial (t : ℝ) (ht : t ∈ I) :
      ‖(∫ x, g x * F n t x) - ∫ x, g x * f t x‖ ≤ δ * G := by
    rw [← integral_sub (hFn n t ht) (hf t ht)]
    change ‖∫ x, g x * F n t x - g x * f t x‖ ≤ δ * ∫ x, ‖g x‖
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
      ((hFn n t ht).sub (hf t ht)).norm (hg.norm.const_mul δ) ?_)
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K
    · dsimp only
      rw [← mul_sub, norm_mul, mul_comm δ]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [← dist_eq_norm, dist_comm]
      exact (hn (t, x) ⟨ht, hx⟩).le
    · simp only [hgZero x hx, zero_mul, sub_self, norm_zero, mul_zero, le_rfl]
  have hFinal : δ * G * P < ε := by
    calc
      δ * G * P = δ * (G * P) := by ring
      _ < δ * (G * P + 1) := mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) hδ
      _ = ε := div_mul_cancel₀ ε hScale.ne'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (hψ.norm.const_mul (δ * G)) ?_).trans_lt ?_
  · filter_upwards [hψZero] with t hψt
    by_cases ht : t ∈ I
    · rw [← smul_sub, norm_smul, mul_comm (δ * G)]
      exact mul_le_mul_of_nonneg_left (hSpatial t ht) (norm_nonneg _)
    · simp only [hψt ht, zero_smul, sub_self, norm_zero, mul_zero, le_rfl]
  · rw [integral_const_mul]
    exact hFinal

private theorem tendsto_integral_of_integralNorm_sub {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} {g : ℕ → X → E} {G : X → E}
    (hg : ∀ n, Integrable (g n) μ) (hG : Integrable G μ)
    (hNorm : Tendsto (fun n => ∫ x, ‖g n x - G x‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, G x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hNorm) ε hε] with n hn
  rw [dist_eq_norm, ← integral_sub (hg n) hG]
  have hSmall : (∫ x, ‖g n x - G x‖ ∂μ) < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x => norm_nonneg (g n x - G x))] at hn
    exact hn
  exact (norm_integral_le_integral_norm _).trans_lt hSmall

/-- The compact pair test identity survives the two weak coefficient
limits. The two kernel tests are the basis terms at tension zero and the
difference between the tension-one and tension-zero terms. -/
theorem pairTest_identity_of_limits {μ : Measure ℝ}
    {c θ vTime vReaction basisZero basisDifference error : ℕ → ℝ → ℝ}
    {C Θ VTime VReaction BZero BDifference : ℝ → ℝ} {A : ℝ}
    (hc : ∀ n, AEStronglyMeasurable (c n) μ) (hθ : ∀ n, AEStronglyMeasurable (θ n) μ)
    (hcB : ∀ n, ∀ᵐ t ∂μ, ‖c n t‖ ≤ A) (hθB : ∀ n, ∀ᵐ t ∂μ, ‖θ n t‖ ≤ A)
    (hTime : ∀ n, Integrable (vTime n) μ) (hVTime : Integrable VTime μ)
    (hReaction : ∀ n, Integrable (vReaction n) μ) (hVReaction : Integrable VReaction μ)
    (hZero : ∀ n, Integrable (basisZero n) μ) (hBZero : Integrable BZero μ)
    (hDifference : ∀ n, Integrable (basisDifference n) μ) (hBDifference : Integrable BDifference μ)
    (hTimeLimit : Tendsto (fun n => ∫ t, ‖vTime n t - VTime t‖ ∂μ) atTop (𝓝 0))
    (hReactionLimit : Tendsto (fun n => ∫ t, ‖vReaction n t - VReaction t‖ ∂μ) atTop (𝓝 0))
    (hZeroLimit : Tendsto (fun n => ∫ t, ‖basisZero n t - BZero t‖ ∂μ) atTop (𝓝 0))
    (hDiffLimit : Tendsto (fun n => ∫ t, ‖basisDifference n t - BDifference t‖ ∂μ) atTop (𝓝 0))
    (hcWeak : Tendsto (fun n => ∫ t, c n t * VReaction t ∂μ) atTop (𝓝 (∫ t, C t * VReaction t ∂μ)))
    (hθWeak : Tendsto (fun n => ∫ t, θ n t * BDifference t ∂μ) atTop (𝓝 (∫ t, Θ t * BDifference t ∂μ)))
    (hError : Tendsto (fun n => ∫ t, error n t ∂μ) atTop (𝓝 0))
    (hTest : ∀ᶠ n in atTop, (∫ t, vTime n t ∂μ) =
      -((∫ t, c n t * vReaction n t ∂μ) + (∫ t, basisZero n t ∂μ) +
        (∫ t, θ n t * basisDifference n t ∂μ) + ∫ t, error n t ∂μ)) :
    (∫ t, VTime t ∂μ) = -((∫ t, C t * VReaction t ∂μ) + (∫ t, BZero t ∂μ) +
      ∫ t, Θ t * BDifference t ∂μ) := by
  have hRe := tendsto_integral_mul_of_weakStar_strong hc hcB
    (Eventually.of_forall hReaction) hVReaction hcWeak hReactionLimit
  have hDi := tendsto_integral_mul_of_weakStar_strong hθ hθB
    (Eventually.of_forall hDifference) hBDifference hθWeak hDiffLimit
  have hZ := tendsto_integral_of_integralNorm_sub hZero hBZero hZeroLimit
  have hT := tendsto_integral_of_integralNorm_sub hTime hVTime hTimeLimit
  have hRhs := (((hRe.add hZ).add hDi).add hError).neg
  simpa only [add_zero] using tendsto_nhds_unique hT (hRhs.congr' (hTest.mono fun _ h => h.symm))

/-- The compact spatial identity passes to complex tests with real weak
time coefficients. This is the identity used before removing the compact
spatial support from the tests. -/
theorem complexPairTest_identity_of_limits {μ : Measure ℝ}
    {c θ : ℕ → ℝ → ℝ} {C Θ : ℝ → ℝ} {A : ℝ}
    {vTime vReaction basisZero basisDifference error : ℕ → ℝ → ℂ}
    {VTime VReaction BZero BDifference : ℝ → ℂ}
    (hc : ∀ n, AEStronglyMeasurable (c n) μ) (hθ : ∀ n, AEStronglyMeasurable (θ n) μ)
    (hcB : ∀ n, ∀ᵐ t ∂μ, ‖c n t‖ ≤ A) (hθB : ∀ n, ∀ᵐ t ∂μ, ‖θ n t‖ ≤ A)
    (hTime : ∀ n, Integrable (vTime n) μ) (hVTime : Integrable VTime μ)
    (hReaction : ∀ n, Integrable (vReaction n) μ) (hVReaction : Integrable VReaction μ)
    (hZero : ∀ n, Integrable (basisZero n) μ) (hBZero : Integrable BZero μ)
    (hDiff : ∀ n, Integrable (basisDifference n) μ) (hBDiff : Integrable BDifference μ)
    (hcV : Integrable (fun t => C t • VReaction t) μ)
    (hθD : Integrable (fun t => Θ t • BDifference t) μ)
    (hTimeLimit : Tendsto (fun n => ∫ t, ‖vTime n t - VTime t‖ ∂μ) atTop (𝓝 0))
    (hReactionLimit : Tendsto (fun n => ∫ t, ‖vReaction n t - VReaction t‖ ∂μ) atTop (𝓝 0))
    (hZeroLimit : Tendsto (fun n => ∫ t, ‖basisZero n t - BZero t‖ ∂μ) atTop (𝓝 0))
    (hDiffLimit : Tendsto (fun n => ∫ t, ‖basisDifference n t - BDifference t‖ ∂μ) atTop (𝓝 0))
    (hcWeak : ∀ L : ℂ →L[ℝ] ℝ, Tendsto (fun n => ∫ t, c n t * L (VReaction t) ∂μ)
      atTop (𝓝 (∫ t, C t * L (VReaction t) ∂μ)))
    (hθWeak : ∀ L : ℂ →L[ℝ] ℝ, Tendsto (fun n => ∫ t, θ n t * L (BDifference t) ∂μ)
      atTop (𝓝 (∫ t, Θ t * L (BDifference t) ∂μ)))
    (hError : Tendsto (fun n => ∫ t, error n t ∂μ) atTop (𝓝 0))
    (hTest : ∀ᶠ n in atTop, (∫ t, vTime n t ∂μ) =
      -((∫ t, c n t • vReaction n t ∂μ) + (∫ t, basisZero n t ∂μ) +
        (∫ t, θ n t • basisDifference n t ∂μ) + ∫ t, error n t ∂μ)) :
    (∫ t, VTime t ∂μ) = -((∫ t, C t • VReaction t ∂μ) + (∫ t, BZero t ∂μ) +
      ∫ t, Θ t • BDifference t ∂μ) := by
  have hRe := tendsto_integral_smul_of_projectedWeak_strong
    hc hcB (Eventually.of_forall hReaction) hVReaction hcV hcWeak hReactionLimit
  have hDi := tendsto_integral_smul_of_projectedWeak_strong
    hθ hθB (Eventually.of_forall hDiff) hBDiff hθD hθWeak hDiffLimit
  have hZ := tendsto_integral_of_integralNorm_sub hZero hBZero hZeroLimit
  have hT := tendsto_integral_of_integralNorm_sub hTime hVTime hTimeLimit
  have hRhs := (((hRe.add hZ).add hDi).add hError).neg
  simpa only [add_zero] using tendsto_nhds_unique hT (hRhs.congr' (hTest.mono fun _ h => h.symm))

end

end DropFormation.Manuscript.AppE.Lemma01PairSpacetimeLimit
