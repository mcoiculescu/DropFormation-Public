import DropFormation.Manuscript.S07.Lemma03FrozenBlocks

/-!
# The low-frequency estimate for Lemma 7.3

The low block uses only finitely many modes for each fixed period.
Its estimate needs only the contraction of the individual multipliers.
-/

open MeasureTheory Set
open scoped BigOperators

namespace DropFormation.Manuscript.S07.Lemma03FrozenLowBlock

open Lemma03Bernstein Lemma03DyadicCutoff Lemma03FrozenBlocks Lemma03FrozenFourier
open Lemma03FrozenMode Lemma03PeriodicReconstruction

variable {L : ℝ} [Fact (0 < L)]

omit [Fact (0 < L)] in
theorem norm_frozen_multiplier_le_one (a b : ℝ) (k : ℤ) {t : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) : ‖multiplier (frozenSymbol L a b k) t‖ ≤ 1 := by
  rw [norm_frozen_multiplier, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (abs_nonneg _)) ht)

/-- A finite set of modes has a uniform low-block solution estimate. -/
theorem norm_finiteSolution_le (a b : ℝ) (S : Finset ℤ) (x : ℤ → ℂ)
    (f : ℤ → ℝ → ℂ) {T t F : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc 0 T)
    (hF : ∀ r ∈ Icc 0 T, ‖trigPolynomial L S (fun k => f k r)‖ ≤ F) :
    ‖finiteSolution (L := L) a b S x f t‖ ≤
      (S.card : ℝ) * (‖trigPolynomial L S x‖ + t * F) := by
  have hX (k : ℤ) (hk : k ∈ S) : ‖x k‖ ≤ ‖trigPolynomial L S x‖ := by
    simpa only [fourierCoeff_trigPolynomial, ite_eq_left hk] using
      bounded_fourierCoeff (trigPolynomial L S x) k
  have hforce (k : ℤ) (hk : k ∈ S) (r : ℝ) (hr : r ∈ Icc 0 T) : ‖f k r‖ ≤ F := by
    have hb := bounded_fourierCoeff (trigPolynomial L S (fun m => f m r)) k
    rw [fourierCoeff_trigPolynomial, ite_eq_left hk] at hb
    exact hb.trans (hF r hr)
  have hmode (k : ℤ) (hk : k ∈ S) :
      ‖modeSolution (frozenSymbol L a b k) (x k) (f k) t‖ ≤ ‖trigPolynomial L S x‖ + t * F := by
    let ζ := frozenSymbol L a b k
    have hi : ‖multiplier ζ t * x k‖ ≤ ‖trigPolynomial L S x‖ := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_frozen_multiplier_le_one a b k ha ht.1)).trans
        (hX k hk)
    have hf : ‖∫ r in (0 : ℝ)..t, multiplier ζ (t - r) * f k r‖ ≤ t * F := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := F)
        (f := fun r => multiplier ζ (t - r) * f k r) (by
          intro r hr
          rw [uIoc_of_le ht.1] at hr
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _)
            (norm_frozen_multiplier_le_one a b k ha (sub_nonneg.mpr hr.2))).trans
              (hforce k hk r ⟨hr.1.le, hr.2.trans ht.2⟩))
      simpa only [sub_zero, abs_of_nonneg ht.1, mul_comm F t] using hb
    rw [modeSolution_duhamel]
    exact (norm_add_le _ _).trans (add_le_add hi hf)
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro y
  rw [finiteSolution, trigPolynomial_apply]
  calc
    _ ≤ ∑ k ∈ S, ‖modeSolution (frozenSymbol L a b k) (x k) (f k) t * fourier k y‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _k ∈ S, (‖trigPolynomial L S x‖ + t * F) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
      exact hmode k hk
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

/-- The zeroth dyadic block of the finite frozen solution is bounded by its own data. -/
theorem norm_lowBlock_finiteSolution_le (a b : ℝ) (S : Finset ℤ) (x : ℤ → ℂ)
    (f : ℤ → ℝ → ℂ) {T t F : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc 0 T)
    (hF : ∀ r ∈ Icc 0 T,
      ‖periodicDyadicBlockContinuous 0 (trigPolynomial L S (fun k => f k r))‖ ≤ F) :
    ‖periodicDyadicBlockContinuous 0 (finiteSolution (L := L) a b S x f t)‖ ≤
      ((periodicBlockModes L 0).card : ℝ) *
        (‖periodicDyadicBlockContinuous 0 (trigPolynomial L S x)‖ + t * F) := by
  rw [periodicDyadicBlockContinuous_finiteSolution, periodicDyadicBlockContinuous_eq_trigPolynomial]
  apply norm_finiteSolution_le a b _ _ _ ha ht
  intro r hr
  rw [← periodicDyadicBlockContinuous_eq_trigPolynomial]
  exact hF r hr

end DropFormation.Manuscript.S07.Lemma03FrozenLowBlock
