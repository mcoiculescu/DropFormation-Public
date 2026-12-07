import DropFormation.Manuscript.AppC.Lemma04DyadicMultiplier
import DropFormation.Manuscript.AppD.Lemma01FrequencyTestInjective
import DropFormation.Manuscript.S07.Lemma03PeriodicReconstruction
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Reconstruction of a tempered distribution from bounded line blocks

The line cutoff partition telescopes on each compact frequency test.
A uniform summable bound on the blocks gives a bounded continuous
representative of the reconstructed distribution.
-/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform SchwartzMap Topology

namespace DropFormation.Manuscript.AppC.Lemma04LineReconstruction

open Lemma04DyadicMultiplier
open DropFormation.Manuscript.AppD.Lemma01Convolution
open DropFormation.Manuscript.AppD.Lemma01FrequencyTestInjective
open DropFormation.Manuscript.S07.Lemma03DyadicCutoff
open DropFormation.Manuscript.S07.Lemma03PeriodicReconstruction

noncomputable section

/-- The low and high cutoffs on the line in the common dyadic indexing. -/
def lineDyadicCutoff : ℕ → 𝓢(ℝ, ℂ)
  | 0 => lineLowCutoff
  | j + 1 => lineHighCutoff ((2 : ℝ) ^ j) (by positivity)

theorem lineDyadicCutoff_apply (n : ℕ) (ξ : ℝ) :
    lineDyadicCutoff n ξ = (block n ξ : ℂ) := by
  cases n with
  | zero =>
      change (low (ξ / 1) : ℂ) = (block 0 ξ : ℂ)
      simp only [div_one, block]
  | succ j =>
      change (high (ξ / (2 : ℝ) ^ j) : ℂ) = (block (j + 1) ξ : ℂ)
      rw [block_succ_eq_high]

private theorem fourier_apply_of_representative
    (φ : 𝓢(ℝ, ℂ)) {g : LInf} {v : ℝ → ℂ}
    (hRep : (g : ℝ → ℂ) =ᵐ[volume] v) :
    (𝓕 (Lp.toTemperedDistribution g)) φ = ∫ x : ℝ, (𝓕 φ) x * v x := by
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [hRep] with x hx
  rw [smul_eq_mul, hx]

private theorem fourier_block_apply (U : 𝓢'(ℝ, ℂ)) (n : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    (𝓕 (lineMultiplier (lineDyadicCutoff n) U)) φ =
      (𝓕 U) (SchwartzMap.smulLeftCLM ℂ (lineDyadicCutoff n : ℝ → ℂ) φ) := by
  rw [lineMultiplier, FourierTransform.fourier_fourierInv_eq,
    TemperedDistribution.smulLeftCLM_apply_apply]

private theorem schwartz_block_sum {φ : 𝓢(ℝ, ℂ)} {J : ℕ}
    (h : ∀ ξ : ℝ, (∑ n ∈ Finset.range (J + 1), (block n ξ : ℂ) * φ ξ) = φ ξ) :
    (∑ n ∈ Finset.range (J + 1),
      SchwartzMap.smulLeftCLM ℂ (lineDyadicCutoff n : ℝ → ℂ) φ) = φ := by
  ext ξ
  have hv (s : Finset ℕ) :
      (∑ n ∈ s, SchwartzMap.smulLeftCLM ℂ (lineDyadicCutoff n : ℝ → ℂ) φ) ξ =
        ∑ n ∈ s, (block n ξ : ℂ) * φ ξ := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert n s hn ih =>
        rw [Finset.sum_insert hn, Finset.sum_insert hn]
        change SchwartzMap.smulLeftCLM ℂ (lineDyadicCutoff n : ℝ → ℂ) φ ξ +
          (∑ j ∈ s, SchwartzMap.smulLeftCLM ℂ (lineDyadicCutoff j : ℝ → ℂ) φ) ξ = _
        rw [SchwartzMap.smulLeftCLM_apply_apply (lineDyadicCutoff n).hasTemperateGrowth,
          smul_eq_mul, lineDyadicCutoff_apply, ih]
  exact (hv _).trans (h ξ)

private theorem schwartz_block_eq_zero {φ : 𝓢(ℝ, ℂ)} {n : ℕ}
    (h : ∀ ξ : ℝ, (block n ξ : ℂ) * φ ξ = 0) :
    SchwartzMap.smulLeftCLM ℂ (lineDyadicCutoff n : ℝ → ℂ) φ = 0 := by
  ext ξ
  rw [SchwartzMap.smulLeftCLM_apply_apply (lineDyadicCutoff n).hasTemperateGrowth,
    smul_eq_mul, lineDyadicCutoff_apply]
  exact h ξ

/-- The uniformly summable blocks of a tempered distribution reconstruct
a bounded continuous function representing the distribution. -/
theorem exists_memLp_tsum_eq_lineDyadic_reconstruction (U : 𝓢'(ℝ, ℂ))
    (g : ℕ → LInf) (u : ℕ → ℝ → ℂ) {W : ℕ → ℝ}
    (hu : ∀ n, Continuous (u n)) (hW : Summable W)
    (hsup : ∀ n x, ‖u n x‖ ≤ W n)
    (hRep : ∀ n, (g n : ℝ → ℂ) =ᵐ[volume] u n)
    (hBlock : ∀ n, lineMultiplier (lineDyadicCutoff n) U =
      Lp.toTemperedDistribution (g n)) :
    ∃ hmem : MemLp (fun x => ∑' n, u n x) ∞ volume,
      Lp.toTemperedDistribution (hmem.toLp (fun x => ∑' n, u n x)) = U := by
  let v : ℝ → ℂ := fun x => ∑' n, u n x
  have hv : Continuous v := continuous_tsum hu hW hsup
  have hWN (n : ℕ) : 0 ≤ W n := (norm_nonneg _).trans (hsup n 0)
  have hvbound (x : ℝ) : ‖v x‖ ≤ ∑' n, W n := by
    have hnorm : Summable (fun n => ‖u n x‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hsup n x) hW
    exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum (fun n => hsup n x) hW)
  have hvMem : MemLp v ∞ volume := by
    refine ⟨hv.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_exponent_top]
    exact (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hvbound)).trans_lt
      ENNReal.ofReal_lt_top
  refine ⟨hvMem, (FourierTransform.fourierEquiv ℂ (𝓢'(ℝ, ℂ))).injective ?_⟩
  let V := 𝓕 (Lp.toTemperedDistribution (hvMem.toLp v))
  let T := 𝓕 U
  change V = T
  have hPair (φ : 𝓢(ℝ, ℂ)) :
      V φ = ∑' n, (𝓕 (Lp.toTemperedDistribution (g n))) φ := by
    let p : 𝓢(ℝ, ℂ) := 𝓕 φ
    let F (n : ℕ) (x : ℝ) : ℂ := p x * u n x
    have hR (n : ℕ) :
        (𝓕 (Lp.toTemperedDistribution (g n))) φ = ∫ x : ℝ, F n x :=
      fourier_apply_of_representative φ (hRep n)
    have henv (n : ℕ) (x : ℝ) : ‖F n x‖ ≤ ‖p x‖ * W n := by
      dsimp only [F]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hsup n x) (norm_nonneg _)
    have hint (n : ℕ) : Integrable (F n) :=
      (p.integrable.norm.mul_const (W n)).mono'
        (p.continuous.mul (hu n)).aestronglyMeasurable (Eventually.of_forall (henv n))
    have hnorm (n : ℕ) : (∫ x : ℝ, ‖F n x‖) ≤ (∫ x : ℝ, ‖p x‖) * W n := by
      rw [← integral_mul_const]
      exact integral_mono (hint n).norm (p.integrable.norm.mul_const _) (henv n)
    have hfin : Summable (fun n => ∫ x : ℝ, ‖F n x‖) :=
      Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hnorm
        (hW.mul_left (∫ x : ℝ, ‖p x‖))
    rw [show V φ = ∫ x : ℝ, p x * v x from
      fourier_apply_of_representative φ hvMem.coeFn_toLp]
    simp_rw [hR]
    rw [integral_tsum_of_summable_integral_norm hint hfin]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [F, v, tsum_mul_left]
  have hTests (φ : 𝓢(ℝ, ℂ)) (hφ : HasCompactSupport φ) : V φ = T φ := by
    obtain ⟨J, hsum, hzero⟩ := exists_sum_block_mul_eq_of_hasCompactSupport hφ
    have hpiece (n : ℕ) : (𝓕 (Lp.toTemperedDistribution (g n))) φ =
        T (SchwartzMap.smulLeftCLM ℂ (lineDyadicCutoff n : ℝ → ℂ) φ) := by
      rw [← hBlock n, fourier_block_apply]
    have hz (n : ℕ) (hn : n ∉ Finset.range (J + 1)) :
        (𝓕 (Lp.toTemperedDistribution (g n))) φ = 0 := by
      have hj : J < n := by
        have := not_lt.mp (show ¬ n < J + 1 from fun h => hn (Finset.mem_range.mpr h))
        omega
      rw [hpiece, schwartz_block_eq_zero (hzero n hj), map_zero]
    rw [hPair, tsum_eq_sum (s := Finset.range (J + 1)) hz]
    simp_rw [hpiece]
    rw [← map_sum, schwartz_block_sum hsum]
  have hclosed : IsClosed {φ : 𝓢(ℝ, ℂ) | V φ = T φ} :=
    isClosed_eq V.continuous T.continuous
  have hsubset : {φ : 𝓢(ℝ, ℂ) | HasCompactSupport φ} ⊆ {φ | V φ = T φ} :=
    fun φ hφ => hTests φ hφ
  have hclosure := closure_minimal hsubset hclosed
  rw [dense_compactSupport_schwartz.closure_eq] at hclosure
  ext φ
  exact hclosure (Set.mem_univ φ)

end

end DropFormation.Manuscript.AppC.Lemma04LineReconstruction
