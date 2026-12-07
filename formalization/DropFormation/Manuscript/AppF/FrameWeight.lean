import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DropFormation.Manuscript.AppF.FrameWeight

open MeasureTheory

private theorem log_difference_le_ordered {b : ℝ → ℝ} {A : ℝ}
    (hb : ContDiff ℝ 1 b) (hbpos : ∀ x, 0 < b x)
    (hderiv : ∀ x, |deriv b x| ≤ A) {x y : ℝ} (hxy : x ≤ y) :
    |Real.log (b y) - Real.log (b x)| ≤ A * |∫ t in x..y, (b t)⁻¹| := by
  have hD : Continuous (fun t ↦ deriv b t / b t) :=
    hb.continuous_deriv_one.div hb.continuous (fun t ↦ (hbpos t).ne')
  have hInv : Continuous (fun t ↦ (b t)⁻¹) :=
    hb.continuous.inv₀ (fun t ↦ (hbpos t).ne')
  have hFTC : (∫ t in x..y, deriv b t / b t) =
      Real.log (b y) - Real.log (b x) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ ((hb.differentiable one_ne_zero t).hasDerivAt).log (hbpos t).ne')
      (hD.intervalIntegrable x y)
  have hI : 0 ≤ ∫ t in x..y, (b t)⁻¹ :=
    intervalIntegral.integral_nonneg_of_forall hxy (fun t ↦ inv_nonneg.mpr (hbpos t).le)
  rw [← hFTC, abs_of_nonneg hI, ← intervalIntegral.integral_const_mul]
  apply (intervalIntegral.abs_integral_le_integral_abs hxy).trans
  refine intervalIntegral.integral_mono_on hxy (hD.abs.intervalIntegrable x y)
    ((continuous_const.mul hInv).intervalIntegrable x y) ?_
  intro t _
  rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (inv_nonneg.mpr (hbpos t).le)]
  exact mul_le_mul_of_nonneg_right (hderiv t) (inv_nonneg.mpr (hbpos t).le)

/-- A uniform bound for `|b'|` controls the logarithmic radius difference in natural
    arc length. The integral is along the lift, in either orientation. -/
theorem log_difference_le {b : ℝ → ℝ} {A : ℝ}
    (hb : ContDiff ℝ 1 b) (hbpos : ∀ x, 0 < b x)
    (hderiv : ∀ x, |deriv b x| ≤ A) (x y : ℝ) :
    |Real.log (b x) - Real.log (b y)| ≤ A * |∫ t in x..y, (b t)⁻¹| := by
  rcases le_total x y with h | h
  · rw [abs_sub_comm]
    exact log_difference_le_ordered hb hbpos hderiv h
  · have H := log_difference_le_ordered hb hbpos hderiv h
    simpa only [intervalIntegral.integral_symm x y, abs_neg] using H

/-- The squared envelope in the logarithmic window satisfies the screened
    bound of Appendix F when its global slope is sufficiently small. -/
theorem screened_envelope {b : ℝ → ℝ} {A ρ ω μ : ℝ}
    (hb : ContDiff ℝ 1 b) (hbpos : ∀ x, 0 < b x)
    (hderiv : ∀ x, |deriv b x| ≤ A) (hρ : 0 < ρ) (hω : 0 ≤ ω)
    (hA : 0 ≤ A) (hμ : 8 * ω * A ≤ μ) (x y : ℝ) :
    let d := |∫ t in x..y, (b t)⁻¹|
    let w := fun t ↦ A * (min 1 (ρ * b t)) ^ ω
    Real.exp (-μ * d / 4) * w x ^ 2 ≤ w y ^ 2 := by
  dsimp only
  let d := |∫ t in x..y, (b t)⁻¹|
  let m := fun t ↦ min 1 (ρ * b t)
  change Real.exp (-μ * d / 4) * (A * m x ^ ω) ^ 2 ≤ (A * m y ^ ω) ^ 2
  have hd : 0 ≤ d := abs_nonneg _
  have hAd : 0 ≤ A * d := mul_nonneg hA hd
  have hu : ∀ t, 0 < ρ * b t := fun t ↦ mul_pos hρ (hbpos t)
  have hm : ∀ t, 0 < m t := fun t ↦ lt_min zero_lt_one (hu t)
  have hlog : Real.log (b x) - Real.log (b y) ≤ A * d :=
    (le_abs_self _).trans (log_difference_le hb hbpos hderiv x y)
  have hB : b x ≤ Real.exp (A * d) * b y := by
    calc
      b x = Real.exp (Real.log (b x)) := (Real.exp_log (hbpos x)).symm
      _ ≤ Real.exp (A * d + Real.log (b y)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (A * d) * b y := by rw [Real.exp_add, Real.exp_log (hbpos y)]
  have hmn : m x ≤ Real.exp (A * d) * m y := by
    by_cases h : ρ * b y ≤ 1
    · rw [show m y = ρ * b y from min_eq_right h]
      exact (min_le_right _ _).trans (by
        simpa only [mul_left_comm ρ] using mul_le_mul_of_nonneg_left hB hρ.le)
    · rw [show m y = 1 from min_eq_left (le_of_not_ge h), mul_one]
      exact (min_le_left _ _).trans (Real.one_le_exp hAd)
  have hw : A * m x ^ ω ≤ Real.exp (A * d * ω) * (A * m y ^ ω) := by
    have H := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hm x).le hmn hω) hA
    rw [Real.mul_rpow (Real.exp_pos _).le (hm y).le, ← Real.exp_mul] at H
    simpa only [mul_left_comm A] using H
  have hsq : (A * m x ^ ω) ^ 2 ≤ (Real.exp (A * d * ω) * (A * m y ^ ω)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hA (Real.rpow_nonneg (hm x).le _)) hw 2
  calc
    Real.exp (-μ * d / 4) * (A * m x ^ ω) ^ 2
      ≤ Real.exp (-μ * d / 4) * (Real.exp (A * d * ω) * (A * m y ^ ω)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
    _ = Real.exp (-μ * d / 4 + 2 * (A * d * ω)) * (A * m y ^ ω) ^ 2 := by
      rw [Real.exp_add, show 2 * (A * d * ω) = A * d * ω + A * d * ω by ring,
        Real.exp_add]
      ring
    _ ≤ (A * m y ^ ω) ^ 2 := by
      have hExp : Real.exp (-μ * d / 4 + 2 * (A * d * ω)) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr hμ) hd]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hExp (sq_nonneg (A * m y ^ ω))

end DropFormation.Manuscript.AppF.FrameWeight
