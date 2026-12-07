import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Time integration on a dyadic annulus

This file supplies the time integration step in (evo:annular) of the
reference manuscript. A pointwise bound on an already localized forcing
gives a factor of `2⁻ʲ` after integrating up to the final time.
-/

open MeasureTheory Set

namespace DropFormation.Manuscript.S07.Lemma03AnnularTime

/-- The exact integral of exponential decay on a finite backward interval. -/
theorem integral_backward_decay {rate t : ℝ} (hRate : rate ≠ 0) :
    (∫ r in (0 : ℝ)..t, Real.exp (-(rate * (t - r)))) =
      (1 - Real.exp (-(rate * t))) / rate := by
  have h : (fun r => Real.exp (-(rate * (t - r)))) = (fun r => Real.exp (rate * r - rate * t)) := by
    funext r
    congr 1
    ring
  rw [h, intervalIntegral.integral_comp_mul_sub (f := Real.exp) hRate]
  simp [integral_exp, div_eq_inv_mul]

/-- The time integral gains the reciprocal of the decay rate. -/
theorem integral_backward_decay_le {rate t : ℝ} (hRate : 0 < rate) :
    (∫ r in (0 : ℝ)..t, Real.exp (-(rate * (t - r)))) ≤ rate⁻¹ := by
  rw [integral_backward_decay hRate.ne', ← one_div]
  apply div_le_div_of_nonneg_right _ hRate.le
  exact sub_le_self _ (Real.exp_nonneg _)

/-- The forcing estimate obtained by integrating a pointwise annular bound. -/
theorem norm_integral_le_of_backward_decay {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E} {A rate t : ℝ} (hA : 0 ≤ A) (hRate : 0 < rate) (ht : 0 ≤ t)
    (hF : ∀ r ∈ Ioc 0 t, ‖F r‖ ≤ A * Real.exp (-(rate * (t - r)))) :
    ‖∫ r in (0 : ℝ)..t, F r‖ ≤ A / rate := by
  have hG : Continuous (fun r : ℝ => A * Real.exp (-(rate * (t - r)))) := by fun_prop
  calc
    _ ≤ ∫ r in (0 : ℝ)..t, A * Real.exp (-(rate * (t - r))) :=
      intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ hF)
        (hG.intervalIntegrable _ _)
    _ = A * ∫ r in (0 : ℝ)..t, Real.exp (-(rate * (t - r))) :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ A * rate⁻¹ := mul_le_mul_of_nonneg_left (integral_backward_decay_le hRate) hA
    _ = A / rate := (div_eq_mul_inv _ _).symm

/-- The annular Duhamel bound in scaled block norms, with a one-derivative gain. -/
theorem weighted_annular_duhamel_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (j : ℕ) (s : ℝ) {c C X Y t : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hY : 0 ≤ Y) (ht : 0 ≤ t)
    (initial : E) (forcing : ℝ → E)
    (hInitial : (2 : ℝ) ^ ((j : ℝ) * (s + 1)) * ‖initial‖ ≤ C * X)
    (hForcing : ∀ r ∈ Ioc 0 t,
      (2 : ℝ) ^ ((j : ℝ) * s) * ‖forcing r‖ ≤
        (C * Y) * Real.exp (-((c * 2 ^ j) * (t - r)))) :
    (2 : ℝ) ^ ((j : ℝ) * (s + 1)) * ‖initial + ∫ r in (0 : ℝ)..t, forcing r‖ ≤
      C * X + C * Y / c := by
  have hpow : (0 : ℝ) < 2 ^ ((j : ℝ) * s) := Real.rpow_pos_of_pos (by norm_num) _
  have hj : (0 : ℝ) < 2 ^ j := by positivity
  have hWeight : (2 : ℝ) ^ ((j : ℝ) * (s + 1)) = (2 : ℝ) ^ ((j : ℝ) * s) * 2 ^ j := by
    rw [mul_add, mul_one, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
  have hG : ∀ r ∈ Ioc 0 t, ‖forcing r‖ ≤
      (C * Y / (2 : ℝ) ^ ((j : ℝ) * s)) * Real.exp (-((c * 2 ^ j) * (t - r))) := by
    intro r hr
    rw [div_mul_eq_mul_div, le_div_iff₀ hpow, mul_comm]
    exact hForcing r hr
  have hI := norm_integral_le_of_backward_decay
    (div_nonneg (mul_nonneg hC hY) hpow.le) (mul_pos hc hj) ht hG
  calc
    _ ≤ (2 : ℝ) ^ ((j : ℝ) * (s + 1)) * (‖initial‖ + ‖∫ r in (0 : ℝ)..t, forcing r‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ ((j : ℝ) * (s + 1)) * ‖initial‖ +
        ((2 : ℝ) ^ ((j : ℝ) * s) * 2 ^ j) * ‖∫ r in (0 : ℝ)..t, forcing r‖ := by
      rw [mul_add, ← hWeight]
    _ ≤ C * X + ((2 : ℝ) ^ ((j : ℝ) * s) * 2 ^ j) *
        (C * Y / (2 : ℝ) ^ ((j : ℝ) * s) / (c * 2 ^ j)) :=
      add_le_add hInitial (mul_le_mul_of_nonneg_left hI (mul_nonneg hpow.le hj.le))
    _ = C * X + C * Y / c := by
      field_simp [hc.ne', hpow.ne', hj.ne']

end DropFormation.Manuscript.S07.Lemma03AnnularTime
