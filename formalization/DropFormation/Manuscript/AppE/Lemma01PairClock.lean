import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The radius on the first-label clock

The logarithmic derivative of `(H/H*)³` is `3G₁` after reparametrization.
This gives a positive bounded radius over the fixed history interval.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairClock

open Set

theorem radius_bounds_in_firstLabelClock {H G : ℝ → ℝ} {Hstar T A : ℝ}
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hH : ∀ u ∈ Icc (-T) 0, 0 < H u) (hEnd : H 0 = Hstar)
    (hDeriv : ∀ u ∈ Icc (-T) 0, HasDerivWithinAt H (H u * G u) (Icc (-T) 0) u)
    (hRate : ∀ u ∈ Icc (-T) 0, |G u| ≤ A) (u : ℝ) (hu : u ∈ Icc (-T) 0) :
    (H u / Hstar) ^ (3 : ℕ) ∈ Icc (Real.exp (-(3 * A * T))) (Real.exp (3 * A * T)) := by
  let L (v : ℝ) := 3 * (Real.log (H v) - Real.log Hstar)
  have h0 : (0 : ℝ) ∈ Icc (-T) 0 := right_mem_Icc.mpr (neg_nonpos.mpr hT)
  have hstar : 0 < Hstar := hEnd ▸ hH 0 h0
  have hLzero : L 0 = 0 := by simp [L, hEnd]
  have hL (v : ℝ) (hv : v ∈ Icc (-T) 0) : HasDerivWithinAt L (3 * G v) (Icc (-T) 0) v := by
    have hvH := hH v hv
    refine ((((hDeriv v hv).log hvH.ne').sub_const (Real.log Hstar)).const_mul 3).congr_deriv ?_
    rw [mul_comm (H v) (G v), mul_div_cancel_right₀ _ hvH.ne']
  have hEstimate := (convex_Icc (-T) 0).norm_image_sub_le_of_norm_hasDerivWithin_le
    hL (fun v hv => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      exact mul_le_mul_of_nonneg_left (hRate v hv) (by norm_num)) h0 hu
  have hAbs : |L u| ≤ 3 * A * T := by
    simp only [Real.norm_eq_abs, hLzero, sub_zero] at hEstimate
    exact hEstimate.trans (mul_le_mul_of_nonneg_left (by rw [abs_of_nonpos hu.2]; linarith only [hu.1])
      (mul_nonneg (by norm_num) hA))
  have hEq : Real.exp (L u) = (H u / Hstar) ^ (3 : ℕ) := by
    dsimp only [L]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_sub,
      Real.exp_log (hH u hu), Real.exp_log hstar]
  rw [← hEq]
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp hAbs).1, Real.exp_le_exp.mpr (abs_le.mp hAbs).2⟩

/-- The rescaled cube radius is Lipschitz on the closed history interval. -/
theorem radius_increment_le_in_firstLabelClock {H G : ℝ → ℝ} {Hstar T A : ℝ}
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hH : ∀ u ∈ Icc (-T) 0, 0 < H u) (hEnd : H 0 = Hstar)
    (hDeriv : ∀ u ∈ Icc (-T) 0, HasDerivWithinAt H (H u * G u) (Icc (-T) 0) u)
    (hRate : ∀ u ∈ Icc (-T) 0, |G u| ≤ A) {u v : ℝ}
    (hu : u ∈ Icc (-T) 0) (hv : v ∈ Icc (-T) 0) :
    |(H u / Hstar) ^ (3 : ℕ) - (H v / Hstar) ^ (3 : ℕ)| ≤
      (3 * A * Real.exp (3 * A * T)) * |u - v| := by
  let r (x : ℝ) := (H x / Hstar) ^ (3 : ℕ)
  have hstar : 0 < Hstar := hEnd ▸ hH 0 (right_mem_Icc.mpr (neg_nonpos.mpr hT))
  have hr (x : ℝ) (hx : x ∈ Icc (-T) 0) :
      HasDerivWithinAt r (3 * G x * r x) (Icc (-T) 0) x := by
    refine (((hDeriv x hx).div_const Hstar).fun_pow 3).congr_deriv ?_
    dsimp only [r]
    norm_num [div_pow]
    field_simp [hstar.ne']
  have hNorm (x : ℝ) (hx : x ∈ Icc (-T) 0) :
      ‖3 * G x * r x‖ ≤ 3 * A * Real.exp (3 * A * T) := by
    have hPos : 0 ≤ r x := pow_nonneg (div_nonneg (hH x hx).le hstar.le) 3
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num),
      abs_of_nonneg hPos]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hRate x hx) (by norm_num))
      (radius_bounds_in_firstLabelClock hT hA hH hEnd hDeriv hRate x hx).2 hPos (by positivity)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (-T) 0).norm_image_sub_le_of_norm_hasDerivWithin_le hr hNorm hv hu

/-- The minimum-to-first-height ratio has the uniform modulus required for
the closed histories. The minimum law is rescaled by the first height. -/
theorem minimumRatio_increment_le_in_firstLabelClock {H G m χp : ℝ → ℝ} {T A B : ℝ}
    (hG : ∀ u ∈ Icc (-T) 0, |G u| ≤ A) (hχp : ∀ u ∈ Icc (-T) 0, |χp u| ≤ B)
    (hPos : ∀ u ∈ Icc (-T) 0, 0 < H u)
    (hMin : ∀ u ∈ Icc (-T) 0, 0 ≤ m u ∧ m u ≤ H u)
    (hH : ∀ u ∈ Icc (-T) 0, HasDerivWithinAt H (H u * G u) (Icc (-T) 0) u)
    (hm : ∀ u ∈ Icc (-T) 0, HasDerivWithinAt m (-(H u * χp u)) (Icc (-T) 0) u)
    {u v : ℝ} (hu : u ∈ Icc (-T) 0) (hv : v ∈ Icc (-T) 0) :
    |m u / H u - m v / H v| ≤ (B + A) * |u - v| := by
  have hr (x : ℝ) (hx : x ∈ Icc (-T) 0) : HasDerivWithinAt (fun t => m t / H t)
      (-(χp x) - (m x / H x) * G x) (Icc (-T) 0) x := by
    refine ((hm x hx).fun_div (hH x hx) (hPos x hx).ne').congr_deriv ?_
    field_simp [(hPos x hx).ne']
  have hNorm (x : ℝ) (hx : x ∈ Icc (-T) 0) :
      ‖-(χp x) - (m x / H x) * G x‖ ≤ B + A := by
    have hRatio : |m x / H x| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (hMin x hx).1 (hPos x hx).le)]
      exact (div_le_one (hPos x hx)).mpr (hMin x hx).2
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |-(χp x)| + |m x / H x * G x| := abs_sub _ _
      _ ≤ B + A := by
        rw [abs_neg, abs_mul]
        exact add_le_add (hχp x hx) (by
          simpa only [one_mul] using mul_le_mul hRatio (hG x hx) (abs_nonneg _) zero_le_one)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (-T) 0).norm_image_sub_le_of_norm_hasDerivWithin_le hr hNorm hv hu

end DropFormation.Manuscript.AppE.Lemma01PairClock
