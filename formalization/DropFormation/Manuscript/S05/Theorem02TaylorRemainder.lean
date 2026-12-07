import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Taylor subtraction on a moving-window subinterval

On the interval of radius two, the fourth derivative of the Taylor remainder
is the fourth derivative of the profile minus its value at the centre.
All lower derivatives of the remainder also vanish at the centre. The
short-increment bound and integration control the remainder through order four.
-/

open Set
open scoped BigOperators ContDiff

namespace DropFormation.Manuscript.S05.Theorem02TaylorRemainder

/-- The degree-four Taylor polynomial at the origin of the translated profile. -/
noncomputable def taylorPolynomial (b : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 5, (iteratedDeriv i b 0 / (i.factorial : ℝ)) * x ^ i

/-- The profile after subtracting its degree-four Taylor polynomial. -/
noncomputable def taylorRemainder (b : ℝ → ℝ) : ℝ → ℝ := b - taylorPolynomial b

private theorem contDiff_taylorPolynomial (b : ℝ → ℝ) (n : ℕ∞ω) :
    ContDiff ℝ n (taylorPolynomial b) := by
  unfold taylorPolynomial
  exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_id.pow i)

private theorem iteratedDeriv_taylorPolynomial (b : ℝ → ℝ) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (taylorPolynomial b) x =
      ∑ i ∈ Finset.range 5, (iteratedDeriv i b 0 / (i.factorial : ℝ)) *
        iteratedDeriv j ((· ^ i) : ℝ → ℝ) x := by
  unfold taylorPolynomial
  rw [iteratedDeriv_fun_sum]
  · simp only [iteratedDeriv_const_mul_field]
  · intro i _
    exact (contDiff_const.mul (contDiff_id.pow i)).contDiffAt

private theorem iteratedDeriv_taylorPolynomial_zero (b : ℝ → ℝ) {j : ℕ} (hj : j ≤ 4) :
    iteratedDeriv j (taylorPolynomial b) 0 = iteratedDeriv j b 0 := by
  rw [iteratedDeriv_taylorPolynomial]
  have hjMem : j ∈ Finset.range 5 := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single j]
  · have hjFact : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    rw [iteratedDeriv_fun_pow_zero, ite_eq_left rfl, div_mul_cancel₀ _ hjFact]
  · intro i _ hi
    rw [iteratedDeriv_fun_pow_zero, ite_eq_right (Ne.symm hi), Nat.cast_zero, mul_zero]
  · exact fun h => (h hjMem).elim

private theorem iteratedDeriv_taylorPolynomial_four (b : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 4 (taylorPolynomial b) x = iteratedDeriv 4 b 0 := by
  rw [iteratedDeriv_taylorPolynomial, Finset.sum_eq_single 4]
  · have hFact : (((4 : ℕ).factorial : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero 4
    rw [iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one,
      div_mul_cancel₀ _ hFact]
  · intro i hi hne
    have hi' : i < 4 := by have := Finset.mem_range.mp hi; omega
    rw [iteratedDeriv_pow, Nat.descFactorial_of_lt hi', Nat.cast_zero, zero_mul, mul_zero]
  · simp

private theorem iteratedDeriv_taylorPolynomial_of_four_lt (b : ℝ → ℝ) {j : ℕ}
    (hj : 4 < j) (x : ℝ) : iteratedDeriv j (taylorPolynomial b) x = 0 := by
  rw [iteratedDeriv_taylorPolynomial]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' : i < j := by have := Finset.mem_range.mp hi; omega
  rw [iteratedDeriv_pow, Nat.descFactorial_of_lt hi', Nat.cast_zero, zero_mul, mul_zero]

theorem contDiff_taylorRemainder {b : ℝ → ℝ} (hb : ContDiff ℝ 10 b) :
    ContDiff ℝ 10 (taylorRemainder b) :=
  hb.sub (contDiff_taylorPolynomial b 10)

private theorem iteratedDeriv_taylorRemainder {b : ℝ → ℝ} (hb : ContDiff ℝ 10 b) {j : ℕ}
    (hj : j ≤ 10) (x : ℝ) : iteratedDeriv j (taylorRemainder b) x =
      iteratedDeriv j b x - iteratedDeriv j (taylorPolynomial b) x := by
  have hbj : ContDiff ℝ j b := hb.of_le (by exact_mod_cast hj)
  exact iteratedDeriv_sub hbj.contDiffAt (contDiff_taylorPolynomial b j).contDiffAt

/-- Taylor subtraction leaves every derivative above order four unchanged. -/
theorem iteratedDeriv_taylorRemainder_of_four_lt {b : ℝ → ℝ} (hb : ContDiff ℝ 10 b)
    {j : ℕ} (hj₄ : 4 < j) (hj₁₀ : j ≤ 10) (x : ℝ) :
    iteratedDeriv j (taylorRemainder b) x = iteratedDeriv j b x := by
  rw [iteratedDeriv_taylorRemainder hb hj₁₀, iteratedDeriv_taylorPolynomial_of_four_lt b hj₄,
    sub_zero]

private theorem abs_sub_le_of_next_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 10 f)
    {j : ℕ} (hj : j < 10) {K x y : ℝ} (hx : x ∈ Icc (-2 : ℝ) 2)
    (hy : y ∈ Icc (-2 : ℝ) 2) (hK : ∀ z ∈ Icc (-2 : ℝ) 2,
      |iteratedDeriv (j + 1) f z| ≤ K) :
    |iteratedDeriv j f x - iteratedDeriv j f y| ≤ K * |x - y| := by
  have hd := hf.differentiable_iteratedDeriv j (by exact_mod_cast hj)
  have hMean := (convex_Icc (-2 : ℝ) 2).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hd z) (fun z hz => by
      rw [← iteratedDeriv_succ, Real.norm_eq_abs]
      exact hK z hz) hy hx
  simpa only [Real.norm_eq_abs] using hMean

/-- The short fourth-order increments bound the Taylor remainder and its
Hölder increments through order four, with the exponent used in the induction. -/
theorem bounds_taylorRemainder {b : ℝ → ℝ} {α D : ℝ} (hb : ContDiff ℝ 10 b)
    (hα : 0 < α) (hα₁ : α < 1) (hD : 0 ≤ D)
    (hFour : ∀ x ∈ Icc (-2 : ℝ) 2, ∀ y ∈ Icc (-2 : ℝ) 2, |x - y| ≤ 1 →
      |iteratedDeriv 4 b x - iteratedDeriv 4 b y| ≤ D * |x - y| ^ α) :
    ∀ j ≤ 4,
      (∀ x ∈ Icc (-2 : ℝ) 2, |iteratedDeriv j (taylorRemainder b) x| ≤ 128 * D) ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, ∀ y ∈ Icc (-2 : ℝ) 2,
        |iteratedDeriv j (taylorRemainder b) x - iteratedDeriv j (taylorRemainder b) y| ≤
          (128 * D) * |x - y| ^ (α / 2)) := by
  let f := taylorRemainder b
  have hf : ContDiff ℝ 10 f := contDiff_taylorRemainder hb
  have h0 : (0 : ℝ) ∈ Icc (-2) 2 := ⟨by norm_num, by norm_num⟩
  have hVanishing (j : ℕ) (hj : j ≤ 4) : iteratedDeriv j f 0 = 0 := by
    change iteratedDeriv j (taylorRemainder b) 0 = 0
    rw [iteratedDeriv_taylorRemainder hb (by omega : j ≤ 10),
      iteratedDeriv_taylorPolynomial_zero b hj, sub_self]
  have hFourth (x : ℝ) : iteratedDeriv 4 f x = iteratedDeriv 4 b x - iteratedDeriv 4 b 0 := by
    change iteratedDeriv 4 (taylorRemainder b) x = _
    rw [iteratedDeriv_taylorRemainder hb (by decide : (4 : ℕ) ≤ 10),
      iteratedDeriv_taylorPolynomial_four]
  have hShort (x : ℝ) (hx : x ∈ Icc (-2 : ℝ) 2) (y : ℝ) (hy : y ∈ Icc (-2 : ℝ) 2)
      (hxy : |x - y| ≤ 1) :
      |iteratedDeriv 4 f x - iteratedDeriv 4 f y| ≤ D * |x - y| ^ α := by
    rw [hFourth, hFourth, sub_sub_sub_cancel_right]
    exact hFour x hx y hy hxy
  have hShortBound (x : ℝ) (hx : x ∈ Icc (-2 : ℝ) 2) (y : ℝ) (hy : y ∈ Icc (-2 : ℝ) 2)
      (hxy : |x - y| ≤ 1) : |iteratedDeriv 4 f x - iteratedDeriv 4 f y| ≤ D := by
    have hp : |x - y| ^ α ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (abs_nonneg (x - y)) hxy hα.le
    have hmul : D * |x - y| ^ α ≤ D * 1 := mul_le_mul_of_nonneg_left hp hD
    rw [mul_one] at hmul
    exact (hShort x hx y hy hxy).trans hmul
  have hFourthBound (x : ℝ) (hx : x ∈ Icc (-2 : ℝ) 2) : |iteratedDeriv 4 f x| ≤ 2 * D := by
    have hx₁ : |x / 2| ≤ 1 := abs_le.2 ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
    have hx₂ : x / 2 ∈ Icc (-2 : ℝ) 2 :=
      ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
    have hL := hShortBound x hx (x / 2) hx₂ (by rw [show x - x / 2 = x / 2 by ring]; exact hx₁)
    have hR := hShortBound (x / 2) hx₂ 0 h0 (by simpa only [sub_zero] using hx₁)
    calc
      _ = |iteratedDeriv 4 f x - iteratedDeriv 4 f 0| := by rw [hVanishing 4 le_rfl, sub_zero]
      _ ≤ |iteratedDeriv 4 f x - iteratedDeriv 4 f (x / 2)| +
          |iteratedDeriv 4 f (x / 2) - iteratedDeriv 4 f 0| := abs_sub_le _ _ _
      _ ≤ D + D := add_le_add hL hR
      _ = _ := by ring
  have hBound : ∀ n ≤ 4, ∀ x ∈ Icc (-2 : ℝ) 2,
      |iteratedDeriv (4 - n) f x| ≤ (2 : ℝ) ^ n * (2 * D) := by
    intro n
    induction n with
    | zero =>
      intro _ x hx
      simpa only [Nat.sub_zero, pow_zero, one_mul] using hFourthBound x hx
    | succ n ih =>
      intro hn x hx
      let j := 4 - (n + 1)
      have hj : j ≤ 4 := Nat.sub_le _ _
      have hs : j + 1 = 4 - n := by dsimp only [j]; omega
      have hNext : ∀ z ∈ Icc (-2 : ℝ) 2,
          |iteratedDeriv (j + 1) f z| ≤ (2 : ℝ) ^ n * (2 * D) := by
        rw [hs]
        exact ih (by omega)
      have hLip := abs_sub_le_of_next_deriv hf (by omega : j < 10) hx h0 hNext
      rw [hVanishing j hj, sub_zero, sub_zero] at hLip
      calc
        |iteratedDeriv j f x| ≤ ((2 : ℝ) ^ n * (2 * D)) * |x| := hLip
        _ ≤ ((2 : ℝ) ^ n * (2 * D)) * 2 :=
          mul_le_mul_of_nonneg_left (abs_le.2 hx) (by positivity)
        _ = _ := by rw [pow_succ]; ring
  have hSup (j : ℕ) (hj : j ≤ 4) (x : ℝ) (hx : x ∈ Icc (-2 : ℝ) 2) :
      |iteratedDeriv j f x| ≤ 32 * D := by
    have h := hBound (4 - j) (Nat.sub_le _ _) x hx
    rw [show 4 - (4 - j) = j by omega] at h
    refine h.trans ?_
    calc
      _ ≤ (2 : ℝ) ^ (4 : ℕ) * (2 * D) := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le 4 j)) (by positivity)
      _ = _ := by ring
  have hσ : 0 ≤ α / 2 := by linarith only [hα]
  have hPow (x y : ℝ) (hxy : 1 ≤ |x - y|) : 1 ≤ |x - y| ^ (α / 2) :=
    Real.one_le_rpow hxy hσ
  intro j hj
  constructor
  · intro x hx
    exact (hSup j hj x hx).trans (by linarith only [hD])
  intro x hx y hy
  change |iteratedDeriv j f x - iteratedDeriv j f y| ≤ (128 * D) * |x - y| ^ (α / 2)
  rcases lt_or_eq_of_le hj with hj' | rfl
  · have hLip := abs_sub_le_of_next_deriv hf (by omega : j < 10) hx hy
      (hSup (j + 1) (by omega))
    have hDist : |x - y| ≤ 4 := abs_le.2
      ⟨by linarith only [hx.1, hy.2], by linarith only [hx.2, hy.1]⟩
    have hDistPow : |x - y| ≤ 4 * |x - y| ^ (α / 2) := by
      by_cases hxy : |x - y| ≤ 1
      · have h : |x - y| ≤ |x - y| ^ (α / 2) := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
            (abs_nonneg (x - y)) hxy hσ (show α / 2 ≤ 1 by linarith only [hα₁])
        exact h.trans (le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) _) (by norm_num))
      · have hmul : (4 : ℝ) * 1 ≤ 4 * |x - y| ^ (α / 2) :=
          mul_le_mul_of_nonneg_left (hPow x y (le_of_not_ge hxy)) (by norm_num)
        rw [mul_one] at hmul
        exact hDist.trans hmul
    calc
      _ ≤ (32 * D) * |x - y| := hLip
      _ ≤ (32 * D) * (4 * |x - y| ^ (α / 2)) :=
        mul_le_mul_of_nonneg_left hDistPow (by positivity)
      _ = _ := by ring
  · by_cases hxy : |x - y| ≤ 1
    · have hp : |x - y| ^ α ≤ |x - y| ^ (α / 2) :=
        Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hxy hσ (by linarith only [hα])
      exact (hShort x hx y hy hxy).trans ((mul_le_mul_of_nonneg_left hp hD).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hD]) (Real.rpow_nonneg (abs_nonneg _) _)))
    · calc
        _ ≤ |iteratedDeriv 4 f x| + |iteratedDeriv 4 f y| := by
          simpa only [Real.norm_eq_abs] using norm_sub_le (iteratedDeriv 4 f x) (iteratedDeriv 4 f y)
        _ ≤ 2 * D + 2 * D := add_le_add (hFourthBound x hx) (hFourthBound y hy)
        _ ≤ 128 * D := by linarith only [hD]
        _ = (128 * D) * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hPow x y (le_of_not_ge hxy)) (by positivity)

end DropFormation.Manuscript.S05.Theorem02TaylorRemainder
