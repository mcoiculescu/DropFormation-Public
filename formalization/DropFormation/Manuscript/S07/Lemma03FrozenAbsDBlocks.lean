import DropFormation.Manuscript.S07.Lemma03FrozenAbsD
import DropFormation.Manuscript.S07.Lemma03FrozenBlocks

/-!
# The order-one bound on the periodic dyadic blocks

The Fourier coefficients identify the dyadic projection of the finite
frequency modulus with the modulus multiplier applied to the projected data.
The high bound comes from the annular kernel. For a fixed period, the
zeroth block has finitely many modes and each has angular frequency at most
`4 * π`.
-/

open scoped BigOperators

namespace DropFormation.Manuscript.S07.Lemma03FrozenAbsDBlocks

open Lemma03Bernstein Lemma03DyadicCutoff Lemma03FrozenAbsD Lemma03FrozenBlocks
open Lemma03FrozenFourier Lemma03FrozenMode Lemma03PeriodicReconstruction

variable {L : ℝ} [Fact (0 < L)]

/-- The finite frequency modulus commutes with projection to the exact block modes. -/
theorem periodicDyadicBlockContinuous_finiteAbsD (n : ℕ) (S : Finset ℤ) (c : ℤ → ℂ) :
    periodicDyadicBlockContinuous n (finiteAbsD (L := L) S c) =
      finiteAbsD (L := L) (periodicBlockModes L n)
        (fun k => (block n ((k : ℝ) / L) : ℂ) * fourierCoeff (trigPolynomial L S c) k) := by
  rw [periodicDyadicBlockContinuous_eq_trigPolynomial n (finiteAbsD (L := L) S c)]
  unfold finiteAbsD
  congr 1
  funext k
  simp only [fourierCoeff_trigPolynomial]
  by_cases hk : k ∈ S
  · simp only [ite_eq_left hk]
    ring
  · simp [hk]

private theorem abs_waveNumber_le_of_mem_lowModes {k : ℤ}
    (hk : k ∈ periodicBlockModes L 0) : |waveNumber L k| ≤ 4 * Real.pi := by
  have hk' := mem_periodicBlockModes.mp hk
  change low ((k : ℝ) / L) ≠ 0 at hk'
  have hFreq : |(k : ℝ) / L| ≤ 2 := le_of_not_gt fun h => hk' (low_eq_zero h.le)
  rw [waveNumber, mul_div_assoc, abs_mul, abs_of_pos (show 0 < 2 * Real.pi by positivity)]
  exact (mul_le_mul_of_nonneg_left hFreq (by positivity : 0 ≤ 2 * Real.pi)).trans_eq (by ring)

private theorem norm_finiteAbsD_lowModes_le (c : ℤ → ℂ) :
    ‖finiteAbsD (L := L) (periodicBlockModes L 0) c‖ ≤
      ((periodicBlockModes L 0).card : ℝ) * (4 * Real.pi) *
        ‖trigPolynomial L (periodicBlockModes L 0) c‖ := by
  let S := periodicBlockModes L 0
  let P := trigPolynomial L S c
  have hCoeff (k : ℤ) (hk : k ∈ S) : ‖c k‖ ≤ ‖P‖ := by
    simpa only [P, fourierCoeff_trigPolynomial, ite_eq_left hk] using bounded_fourierCoeff P k
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro z
  change ‖finiteAbsD (L := L) S c z‖ ≤ (S.card : ℝ) * (4 * Real.pi) * ‖P‖
  rw [finiteAbsD, trigPolynomial_apply]
  calc
    _ ≤ ∑ k ∈ S, ‖((|waveNumber L k| : ℝ) : ℂ) * c k * fourier k z‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _k ∈ S, (4 * Real.pi) * ‖P‖ := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [norm_mul, norm_mul, fourier_apply, Circle.norm_coe, mul_one,
        Complex.norm_of_nonneg (abs_nonneg (waveNumber L k))]
      exact mul_le_mul (abs_waveNumber_le_of_mem_lowModes hk) (hCoeff k hk) (norm_nonneg _)
        (by positivity)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- At fixed period, the finite modulus multiplier loses one dyadic order
with a constant independent of the polynomial and of the block index. -/
theorem norm_periodicDyadicBlockContinuous_finiteAbsD_le (L : ℝ) [Fact (0 < L)] :
    ∃ C > 0, ∀ (n : ℕ) (S : Finset ℤ) (c : ℤ → ℂ),
      ‖periodicDyadicBlockContinuous n (finiteAbsD (L := L) S c)‖ ≤
        C * (2 : ℝ) ^ n * ‖periodicDyadicBlockContinuous n (trigPolynomial L S c)‖ := by
  obtain ⟨C, hC, hHigh⟩ := norm_finiteAbsD_highAnnulus_le
  let B : ℝ := ((periodicBlockModes L 0).card : ℝ) * (4 * Real.pi)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨C + B, add_pos_of_pos_of_nonneg hC hB, ?_⟩
  intro n S c
  rw [periodicDyadicBlockContinuous_finiteAbsD, periodicDyadicBlockContinuous_eq_trigPolynomial]
  cases n with
  | zero =>
    rw [pow_zero, mul_one]
    exact (norm_finiteAbsD_lowModes_le _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (norm_nonneg _))
  | succ j =>
    have hj : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) := by
      rw [pow_succ]
      have hPow : (0 : ℝ) ≤ 2 ^ j := by positivity
      linarith
    refine (hHigh L j (periodicBlockModes L (j + 1)) _
      (fun _ hk _ => periodicBlockModes_succ_annulus hk)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_right hB) hj (by positivity) (add_nonneg hC.le hB))
      (norm_nonneg _)

end DropFormation.Manuscript.S07.Lemma03FrozenAbsDBlocks
