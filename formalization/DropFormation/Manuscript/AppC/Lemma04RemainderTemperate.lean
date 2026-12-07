import DropFormation.Manuscript.AppC.Lemma04TaylorRemainder
import DropFormation.Manuscript.S06.Prop01DividedDifference
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Taylor division on Schwartz cutoffs

The quadratic remainder is smooth in the translation parameter. Each
translation derivative is a weighted unit-interval average of one
derivative of the cutoff. The resulting uniform bounds give temperate
growth.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma04TaylorRemainder

open Set
open scoped ContDiff SchwartzMap
open DropFormation.Manuscript.S06.Prop01DividedDifference

noncomputable section

/-- For a Schwartz cutoff, the Taylor factor at each spatial point can
multiply a Schwartz test in the translation variable. -/
theorem cutoffTaylorRemainder_temperate (χ : 𝓢(ℝ, ℝ)) (x : ℝ) :
    (cutoffTaylorRemainder χ x).HasTemperateGrowth := by
  let w (n : ℕ) (t : ℝ) := t ^ n * (1 - t)
  let F (n : ℕ) (s : ℝ) := (-1 : ℝ) ^ n * iteratedDeriv (n + 2) χ (x - s)
  let A (n : ℕ) : ℝ → ℝ := average (w n) (F n)
  let B (n : ℕ) := SchwartzMap.seminorm ℝ 0 (n + 2) χ
  have hχ := χ.smooth ⊤
  have hwc (n : ℕ) : Continuous (w n) := by
    change Continuous (fun t : ℝ => t ^ n * (1 - t))
    fun_prop
  have hw (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |w n t| ≤ 1 := by
    change |t ^ n * (1 - t)| ≤ 1
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht.1 _), abs_of_nonneg (sub_nonneg.mpr ht.2)]
    have hp : t ^ n ≤ 1 := pow_le_one₀ ht.1 ht.2
    exact (mul_le_mul hp (by linarith [ht.1] : 1 - t ≤ 1)
      (sub_nonneg.mpr ht.2) zero_le_one).trans_eq (one_mul _)
  have hFc (n : ℕ) : Continuous (F n) := by
    have hcont := hχ.continuous_iteratedDeriv (n + 2) (by simp)
    exact continuous_const.mul (hcont.comp (continuous_const.sub continuous_id))
  have hF (n : ℕ) (s : ℝ) : |F n s| ≤ B n := by
    simpa only [F, B, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, pow_zero,
      Real.norm_eq_abs] using SchwartzMap.le_seminorm' ℝ 0 (n + 2) χ (x - s)
  have hFd (n : ℕ) (s : ℝ) : HasDerivAt (F n) (F (n + 1) s) s := by
    have hder : HasDerivAt (iteratedDeriv (n + 2) χ)
        (iteratedDeriv (n + 3) χ (x - s)) (x - s) := by
      rw [show iteratedDeriv (n + 3) (χ : ℝ → ℝ) = deriv (iteratedDeriv (n + 2) χ) from
        iteratedDeriv_succ]
      exact (hχ.differentiable_iteratedDeriv (n + 2)
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top (n + 2))) (x - s)).hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ => x - t) (-1) s := (hasDerivAt_id s).const_sub x
    apply ((hder.comp s hlin).const_mul ((-1 : ℝ) ^ n)).congr_deriv
    dsimp only [F]
    rw [pow_succ]
    ring
  have hA (n : ℕ) (s : ℝ) : HasDerivAt (A n) (A (n + 1) s) s := by
    have hh := hasDerivAt_average convex_univ isOpen_univ (Set.mem_univ (0 : ℝ))
      (Set.mem_univ s) zero_le_one (hwc n).continuousOn (hFc (n + 1)).continuousOn
      (hw n) (fun t _ => hF (n + 1) t) (fun t _ => hFd n t)
    have hweight : (fun t : ℝ => t * w n t) = w (n + 1) := by
      funext t
      simp only [w, pow_succ]
      ring
    rw [hweight] at hh
    exact hh
  have hiter (n : ℕ) : iteratedDeriv n (A 0) = A n := by
    induction n with
    | zero => exact iteratedDeriv_zero
    | succ n ih =>
        rw [iteratedDeriv_succ, ih]
        exact funext fun t => (hA n t).deriv
  have hAtemp : (A 0).HasTemperateGrowth := by
    refine ⟨contDiff_of_differentiable_iteratedDeriv (fun n _ => ?_), fun n => ⟨0, B n, ?_⟩⟩
    · rw [hiter]
      exact fun t => (hA n t).differentiableAt
    · intro s
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hiter, pow_zero, mul_one, Real.norm_eq_abs]
      have h := average_abs_le convex_univ (Set.mem_univ (0 : ℝ)) zero_le_one (hw n)
        (fun t _ => hF n t) (Set.mem_univ s)
      simpa only [A, one_mul] using h
  have hr : cutoffTaylorRemainder χ x = -(A 0) := by
    funext s
    simp only [cutoffTaylorRemainder, A, Pi.neg_apply, average, w, F,
      pow_zero, one_mul, show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ,
      iteratedDeriv_zero, mul_comm]
  rw [hr]
  exact hAtemp.neg

end

end DropFormation.Manuscript.AppC.Lemma04TaylorRemainder
