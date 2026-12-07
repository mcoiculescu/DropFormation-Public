import DropFormation.Manuscript.S07.Lemma03DyadicBlocks
import DropFormation.Manuscript.S07.Lemma03Convolution
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Complex.BigOperators
import Mathlib.Topology.Order.Compact

/-!
# Dyadic reconstruction in Lemma 7.3

The dyadic projections sum to the original continuous periodic profile when
their uniform bounds are summable. Each block is a trigonometric polynomial.
-/

open MeasureTheory
open scoped BigOperators

namespace DropFormation.Manuscript.S07.Lemma03PeriodicReconstruction

open Lemma03Convolution Lemma03DyadicBlocks Lemma03DyadicCutoff

/-- Blocks strictly above a dyadic scale vanish at every frequency within that scale. -/
theorem block_eq_zero_of_lt_index {J n : ℕ} {ξ : ℝ}
    (hξ : |ξ| ≤ (2 : ℝ) ^ J) (hn : J < n) : block n ξ = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  have hJj : J ≤ j := Nat.lt_succ_iff.mp hn
  have hpos : 0 < (2 : ℝ) ^ j := by positivity
  have hbound := hξ.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hJj)
  rw [block_succ_eq_high]
  apply high_eq_zero_of_le
  rwa [abs_div, abs_of_pos hpos, div_le_one hpos]

/-- The support of each block is in the same scale range, including at index zero. -/
theorem block_eq_zero_of_le_abs {n : ℕ} {ξ : ℝ}
    (hξ : 2 * (2 : ℝ) ^ n ≤ |ξ|) : block n ξ = 0 := by
  cases n with
  | zero =>
    exact low_eq_zero (by simpa only [pow_zero, mul_one] using hξ)
  | succ j =>
    have hpos : 0 < (2 : ℝ) ^ j := by positivity
    rw [block_succ_eq_high]
    apply high_eq_zero_of_ge
    rw [abs_div, abs_of_pos hpos, le_div_iff₀ hpos]
    rw [pow_succ] at hξ
    linarith only [hξ]

/-- The block partition telescopes at every frequency, with a finite sum there. -/
theorem tsum_block_mul (ξ : ℝ) (c : ℂ) :
    (∑' n : ℕ, (block n ξ : ℂ) * c) = c := by
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt |ξ| (by norm_num : (1 : ℝ) < 2)
  have hzero (n : ℕ) (hn : n ∉ Finset.range (J + 1)) : (block n ξ : ℂ) * c = 0 := by
    have hJn : J < n :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self J) (not_lt.mp (fun h => hn (Finset.mem_range.mpr h)))
    rw [block_eq_zero_of_lt_index hJ.le hJn, Complex.ofReal_zero, zero_mul]
  rw [tsum_eq_sum (s := Finset.range (J + 1)) hzero, ← Finset.sum_mul,
    ← Complex.ofReal_sum, sum_block_eq_one hJ.le, Complex.ofReal_one, one_mul]

/-- A common frequency cutoff works on the entire compact support of a test. -/
theorem exists_sum_block_mul_eq_of_hasCompactSupport {g : ℝ → ℂ}
    (hg : HasCompactSupport g) :
    ∃ J : ℕ,
      (∀ ξ : ℝ, (∑ n ∈ Finset.range (J + 1), (block n ξ : ℂ) * g ξ) = g ξ) ∧
      ∀ n > J, ∀ ξ : ℝ, (block n ξ : ℂ) * g ξ = 0 := by
  have hK : IsCompact (tsupport g) := hg
  obtain ⟨R, hR⟩ := hK.bddAbove_image continuous_abs.continuousOn
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt R (by norm_num : (1 : ℝ) < 2)
  have hfreq (ξ : ℝ) (hξ : g ξ ≠ 0) : |ξ| ≤ (2 : ℝ) ^ J :=
    (hR (Set.mem_image_of_mem _ (subset_tsupport g hξ))).trans hJ.le
  refine ⟨J, ?_, ?_⟩
  · intro ξ
    by_cases hξ : g ξ = 0
    · simp [hξ]
    · rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_block_eq_one (hfreq ξ hξ),
        Complex.ofReal_one, one_mul]
  · intro n hn ξ
    by_cases hξ : g ξ = 0
    · rw [hξ, mul_zero]
    · rw [block_eq_zero_of_lt_index (hfreq ξ hξ) hn, Complex.ofReal_zero, zero_mul]

/-- A normalized Haar Fourier coefficient is bounded by the uniform norm. -/
theorem bounded_fourierCoeff {L : ℝ} [Fact (0 < L)]
    (f : C(AddCircle L, ℂ)) (m : ℤ) : ‖fourierCoeff f m‖ ≤ ‖f‖ := by
  change ‖∫ x : AddCircle L, fourier (-m) x * f x ∂AddCircle.haarAddCircle‖ ≤ ‖f‖
  have hi : Integrable (fun _ : AddCircle L => ‖f‖) AddCircle.haarAddCircle :=
    integrable_const _
  calc
    _ ≤ ∫ _ : AddCircle L, ‖f‖ ∂AddCircle.haarAddCircle := by
      refine norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]
      exact f.norm_coe_le_norm x
    _ = _ := by simp

/-- Evaluation of one normalized Haar Fourier coefficient as a continuous linear map. -/
noncomputable def fourierCoeffCLM (L : ℝ) [Fact (0 < L)] (m : ℤ) :
    C(AddCircle L, ℂ) →L[ℂ] ℂ :=
  (show C(AddCircle L, ℂ) →ₗ[ℂ] ℂ from
    { toFun := fun f => fourierCoeff f m
      map_add' := fun f g => by
        have hf : Integrable f AddCircle.haarAddCircle :=
          f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hg : Integrable g AddCircle.haarAddCircle :=
          g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        exact congrFun (fourierCoeff.add hf hg) m
      map_smul' := fun c f => fourierCoeff.const_smul f c m }).mkContinuous 1
        (fun f => by
          change ‖fourierCoeff f m‖ ≤ 1 * ‖f‖
          rw [one_mul]
          exact bounded_fourierCoeff f m)

/-- The periodic dyadic projection as a continuous map. -/
noncomputable def periodicDyadicBlockContinuous {L : ℝ} [Fact (0 < L)]
    (n : ℕ) (f : C(AddCircle L, ℂ)) : C(AddCircle L, ℂ) :=
  ⟨periodicDyadicBlock n f, continuous_haarConvolution
      ((periodicBlockKernel L n).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) f.continuous⟩

@[simp] theorem periodicDyadicBlockContinuous_apply {L : ℝ} [Fact (0 < L)]
    (n : ℕ) (f : C(AddCircle L, ℂ)) (x : AddCircle L) :
    periodicDyadicBlockContinuous n f x = periodicDyadicBlock n f x := rfl


/-- Uniformly summable periodic blocks reconstruct the original function. -/
theorem eq_tsum_periodicDyadicBlock {L : ℝ} [Fact (0 < L)] (f : C(AddCircle L, ℂ))
    {W : ℕ → ℝ} (hW : Summable W) (hbound : ∀ n x, ‖periodicDyadicBlock n f x‖ ≤ W n) :
    ⇑f = fun x => ∑' n, periodicDyadicBlock n f x := by
  let u (n : ℕ) : C(AddCircle L, ℂ) := periodicDyadicBlockContinuous n f
  have hsum : Summable u := Summable.of_norm_bounded hW
    (fun n => (ContinuousMap.norm_le_of_nonempty (u n)).mpr (hbound n))
  let g : C(AddCircle L, ℂ) := ∑' n, u n
  have hfg : ⇑f = ⇑g := by
    apply eq_of_fourierCoeff_eq f.continuous g.continuous
    intro m
    symm
    change fourierCoeffCLM L m (∑' n, u n) = fourierCoeff f m
    rw [(fourierCoeffCLM L m).map_tsum hsum]
    change (∑' n, fourierCoeff (periodicDyadicBlock n f) m) = fourierCoeff f m
    simp_rw [fourierCoeff_periodicDyadicBlock _ f.continuous]
    exact tsum_block_mul _ _
  calc
    ⇑f = ⇑g := hfg
    _ = _ := by
      funext x
      change ContinuousMap.evalCLM ℂ x (∑' n, u n) = _
      exact (ContinuousMap.evalCLM ℂ x).map_tsum hsum

/-- Each periodic block is a trigonometric polynomial supported at the frequencies
where its block symbol is nonzero. -/
theorem exists_periodicDyadicBlock_eq_trig_sum {L : ℝ} [Fact (0 < L)]
    (g : C(AddCircle L, ℂ)) (n : ℕ) :
    ∃ S : Finset ℤ, (∀ m ∈ S, block n ((m : ℝ) / L) ≠ 0) ∧
      ∀ x : AddCircle L, periodicDyadicBlock n g x =
        ∑ m ∈ S, ((block n ((m : ℝ) / L) : ℂ) * fourierCoeff g m) • fourier m x := by
  classical
  have hL : 0 < L := Fact.out
  obtain ⟨R, hR⟩ := exists_nat_ge ((2 * (2 : ℝ) ^ n) * L)
  let T := Finset.Icc (-(R : ℤ)) (R : ℤ)
  let S : Finset ℤ := T.filter fun m : ℤ => block n ((m : ℝ) / L) ≠ 0
  let v : C(AddCircle L, ℂ) := periodicDyadicBlockContinuous n g
  have hlarge (m : ℤ) (hm : m ∉ T) : (R : ℝ) ≤ |(m : ℝ)| := by
    have hm' : ¬ (-(R : ℤ) ≤ m ∧ m ≤ (R : ℤ)) := by
      simpa only [T, Finset.mem_Icc] using hm
    have h : m < -(R : ℤ) ∨ (R : ℤ) < m := by omega
    rcases h with h | h
    · have h' : (m : ℝ) < -(R : ℝ) := by exact_mod_cast h
      have hR' : (R : ℝ) ≤ -(m : ℝ) := by linarith only [h']
      exact hR'.trans (neg_le_abs _)
    · have h' : (R : ℝ) < (m : ℝ) := by exact_mod_cast h
      exact h'.le.trans (le_abs_self _)
  have hzero (m : ℤ) (hm : m ∉ S) : block n ((m : ℝ) / L) = 0 := by
    by_cases hmT : m ∈ T
    · by_contra hne
      exact hm (Finset.mem_filter.mpr ⟨hmT, hne⟩)
    · apply block_eq_zero_of_le_abs
      rw [abs_div, abs_of_pos hL, le_div_iff₀ hL]
      exact hR.trans (hlarge m hmT)
  have hcoeff (m : ℤ) : fourierCoeff v m =
      (block n ((m : ℝ) / L) : ℂ) * fourierCoeff g m :=
    fourierCoeff_periodicDyadicBlock n g.continuous m
  have hcoefzero (m : ℤ) (hm : m ∉ S) : fourierCoeff v m = 0 := by
    rw [hcoeff, hzero m hm, Complex.ofReal_zero, zero_mul]
  have hsum : Summable (fourierCoeff v) := summable_of_ne_finset_zero (s := S) hcoefzero
  refine ⟨S, fun m hm => (Finset.mem_filter.mp hm).2, fun x => ?_⟩
  have h := (has_pointwise_sum_fourier_series_of_summable hsum x).tsum_eq
  rw [tsum_eq_sum (s := S) (fun m hm => by rw [hcoefzero m hm, zero_smul])] at h
  exact h.symm.trans (Finset.sum_congr rfl (fun m _ => by rw [hcoeff]))

end DropFormation.Manuscript.S07.Lemma03PeriodicReconstruction
