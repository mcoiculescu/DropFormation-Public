import DropFormation.Manuscript.AppD.Lemma01Convolution
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Tactic

/-!
# Compact-frequency tests in Lemma D.1

Dilated smooth cutoffs converge to the identity on the Schwartz space.
Consequently Fourier transforms of smooth compactly supported tests
determine an essentially bounded function.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppD.Lemma01FrequencyTestInjective

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap Topology
open Lemma01Convolution (LInf)

noncomputable section

private def radius (N : ℕ) : ℝ := (N : ℝ) + 1

private theorem radius_pos (N : ℕ) : 0 < radius N := by
  unfold radius
  positivity

private def cutoff (N : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨radius N, 2 * radius N, radius_pos N, by linarith [radius_pos N]⟩

private def baseBump : ContDiffBump (0 : ℝ) := cutoff 0

private def baseSchwartz : 𝓢(ℝ, ℝ) :=
  baseBump.hasCompactSupport.toSchwartzMap baseBump.contDiff

private theorem cutoff_eq_dilate (N : ℕ) (x : ℝ) :
    cutoff N x = baseBump ((radius N)⁻¹ * x) := by
  have hr : (cutoff N).rOut / (cutoff N).rIn = baseBump.rOut / baseBump.rIn := by
    change 2 * radius N / radius N = (2 * radius 0) / radius 0
    rw [mul_div_cancel_right₀ _ (radius_pos N).ne',
      mul_div_cancel_right₀ _ (radius_pos 0).ne']
  rw [(cutoff N).apply, baseBump.apply, hr]
  simp [baseBump, cutoff, radius, smul_eq_mul]

private def bumpDerivBound (n : ℕ) : ℝ :=
  SchwartzMap.seminorm ℝ 0 n baseSchwartz + 1

private theorem norm_iteratedDeriv_baseBump_sub_one_le (n : ℕ) (x : ℝ) :
    ‖iteratedDeriv n (fun y : ℝ => baseBump y - 1) x‖ ≤ bumpDerivBound n := by
  have hbound :
      ‖iteratedDeriv n (baseBump : ℝ → ℝ) x‖ ≤ SchwartzMap.seminorm ℝ 0 n baseSchwartz := by
    change ‖iteratedDeriv n (⇑baseSchwartz) x‖ ≤ SchwartzMap.seminorm ℝ 0 n baseSchwartz
    simpa only [pow_zero, one_mul] using SchwartzMap.le_seminorm' ℝ 0 n baseSchwartz x
  unfold bumpDerivBound
  cases n with
  | zero =>
      simp only [iteratedDeriv_zero] at hbound ⊢
      exact (norm_sub_le (baseBump x) 1).trans (by rw [norm_one]; exact add_le_add hbound le_rfl)
  | succ n =>
      rw [iteratedDeriv_fun_sub baseBump.contDiffAt contDiffAt_const, iteratedDeriv_const]
      simpa only [Nat.succ_ne_zero, ite_false, sub_zero] using
        hbound.trans (le_add_of_nonneg_right zero_le_one)

private theorem norm_iteratedFDeriv_cutoff_sub_one_le (N n : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ n (fun y : ℝ => cutoff N y - 1) x‖ ≤ bumpDerivBound n := by
  have hrewrite : (fun y : ℝ => cutoff N y - 1) =
      fun y : ℝ => (fun z : ℝ => baseBump z - 1) ((radius N)⁻¹ * y) := by
    funext y
    rw [cutoff_eq_dilate]
  have hbase : ContDiff ℝ n (fun y : ℝ => baseBump y - 1) :=
    baseBump.contDiff.sub contDiff_const
  have hscaleNonneg : 0 ≤ (radius N)⁻¹ := inv_nonneg.mpr (radius_pos N).le
  have hscale : ‖(radius N)⁻¹ ^ n‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (pow_nonneg hscaleNonneg _)]
    exact pow_le_one₀ hscaleNonneg (inv_le_one_of_one_le₀
      (by unfold radius; exact le_add_of_nonneg_left (Nat.cast_nonneg N)))
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hrewrite,
    iteratedDeriv_comp_const_smul hbase, norm_smul]
  exact (mul_le_mul_of_nonneg_right hscale (norm_nonneg _)).trans
    (by simpa only [one_mul] using norm_iteratedDeriv_baseBump_sub_one_le n ((radius N)⁻¹ * x))

private theorem cutoff_mul_hasCompactSupport (φ : 𝓢(ℝ, ℂ)) (N : ℕ) :
    HasCompactSupport (fun x : ℝ => cutoff N x • φ x) :=
  (cutoff N).hasCompactSupport.smul_right (f' := (φ : ℝ → ℂ))

private def approximation (φ : 𝓢(ℝ, ℂ)) (N : ℕ) : 𝓢(ℝ, ℂ) :=
  (cutoff_mul_hasCompactSupport φ N).toSchwartzMap ((cutoff N).contDiff.smul (φ.smooth ⊤))

private theorem approximation_compactSupport (φ : 𝓢(ℝ, ℂ)) (N : ℕ) :
    HasCompactSupport (approximation φ N) :=
  cutoff_mul_hasCompactSupport φ N

private theorem approximation_converges (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (approximation φ) atTop (𝓝 φ) := by
  rw [(schwartz_withSeminorms ℝ ℝ ℂ).tendsto_nhds_atTop]
  rintro ⟨k, n⟩ ε hε
  let A : ℝ := ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * bumpDerivBound i * SchwartzMap.seminorm ℝ (k + 1) (n - i) φ
  have hA : 0 ≤ A := by
    unfold A
    exact Finset.sum_nonneg fun i _ => by unfold bumpDerivBound; positivity
  have hb (N : ℕ) : SchwartzMap.seminorm ℝ k n (approximation φ N - φ) ≤ A / radius N := by
    refine SchwartzMap.seminorm_le_bound ℝ k n _ (div_nonneg hA (radius_pos N).le) (fun x => ?_)
    by_cases hin : ‖x‖ < radius N
    · have hx : x ∈ Metric.ball (0 : ℝ) ((cutoff N).rIn) := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hin
      have hzero : (⇑(approximation φ N - φ)) =ᶠ[𝓝 x] (0 : ℝ → ℂ) := by
        filter_upwards [(cutoff N).eventuallyEq_one_of_mem_ball hx] with y hy
        change cutoff N y = 1 at hy
        change cutoff N y • φ y - φ y = 0
        rw [hy, one_smul, sub_self]
      have hderiv := (hzero.iteratedFDeriv ℝ n).eq_of_nhds
      rw [hderiv, iteratedFDeriv_zero, Pi.zero_apply, norm_zero, mul_zero]
      exact div_nonneg hA (radius_pos N).le
    · have houter : radius N ≤ ‖x‖ := le_of_not_gt hin
      have heq : ⇑(approximation φ N - φ) = fun y : ℝ => (cutoff N y - 1) • φ y := by
        funext y
        change cutoff N y • φ y - φ y = (cutoff N y - 1) • φ y
        rw [sub_smul, one_smul]
      have hcut : ContDiff ℝ ∞ (fun y : ℝ => cutoff N y - 1) :=
        (cutoff N).contDiff.sub contDiff_const
      have hn : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by simp
      have hweighted :
          ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ n (approximation φ N - φ) x‖ ≤ A := by
        rw [heq]
        calc
          _ ≤ ‖x‖ ^ (k + 1) * ∑ i ∈ Finset.range (n + 1),
              (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y : ℝ => cutoff N y - 1) x‖ *
                ‖iteratedFDeriv ℝ (n - i) φ x‖ :=
            mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le hcut (φ.smooth ⊤) x hn)
              (pow_nonneg (norm_nonneg _) _)
          _ ≤ A := by
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro i _
            calc
              _ = ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y : ℝ => cutoff N y - 1) x‖) *
                    (‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) φ x‖) := by ring
              _ ≤ _ := mul_le_mul
                (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_cutoff_sub_one_le N i x) (by positivity))
                (SchwartzMap.le_seminorm ℝ (k + 1) (n - i) φ x) (by positivity)
                (by unfold bumpDerivBound; positivity)
      apply (le_div_iff₀ (radius_pos N)).2
      calc
        _ ≤ (‖x‖ ^ k * ‖iteratedFDeriv ℝ n (approximation φ N - φ) x‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_left houter (by positivity)
        _ = ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ n (approximation φ N - φ) x‖ := by
          rw [pow_succ]
          ring
        _ ≤ A := hweighted
  have hlim : Tendsto (fun N : ℕ => A / radius N) atTop (𝓝 0) := by
    simpa only [Function.comp_def, radius, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat A).comp (tendsto_add_atTop_nat 1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds hε))
  refine ⟨N, fun M hNM => ?_⟩
  change SchwartzMap.seminorm ℝ k n (approximation φ M - φ) < ε
  exact (hb M).trans_lt (hN M hNM)

theorem dense_compactSupport_schwartz :
    Dense {φ : 𝓢(ℝ, ℂ) | HasCompactSupport φ} := by
  intro φ
  exact mem_closure_of_tendsto (approximation_converges φ)
    (Eventually.of_forall (approximation_compactSupport φ))

/-- Equality on compact-frequency Schwartz tests determines an (L^infty) function. -/
theorem eq_of_compact_frequency_tests {f g : LInf}
    (h : ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ →
      (∫ x : ℝ, f x * (𝓕 (φ : ℝ → ℂ)) x) = ∫ x : ℝ, g x * (𝓕 (φ : ℝ → ℂ)) x) :
    f = g := by
  let U : 𝓢'(ℝ, ℂ) := 𝓕 (Lp.toTemperedDistribution f)
  let V : 𝓢'(ℝ, ℂ) := 𝓕 (Lp.toTemperedDistribution g)
  have htests (φ : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport φ) : U φ = V φ := by
    dsimp only [U, V]
    rw [TemperedDistribution.fourier_apply, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    simpa only [SchwartzMap.fourier_coe, smul_eq_mul, mul_comm] using h φ hc
  have hUV : U = V := by
    ext φ
    have hU : Tendsto (fun N => U (approximation φ N)) atTop (𝓝 (U φ)) :=
      U.continuous.continuousAt.tendsto.comp (approximation_converges φ)
    have hV : Tendsto (fun N => V (approximation φ N)) atTop (𝓝 (V φ)) :=
      V.continuous.continuousAt.tendsto.comp (approximation_converges φ)
    exact tendsto_nhds_unique hU
      (hV.congr fun N => (htests _ (approximation_compactSupport φ N)).symm)
  have hf : Lp.toTemperedDistribution f = Lp.toTemperedDistribution g := by
    simpa only [U, V, FourierTransform.fourierInv_fourier_eq] using
      congrArg (fun T : 𝓢'(ℝ, ℂ) => 𝓕⁻ T) hUV
  exact LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
    (μ := (volume : Measure ℝ)) (p := ∞)) hf

end

end DropFormation.Manuscript.AppD.Lemma01FrequencyTestInjective
