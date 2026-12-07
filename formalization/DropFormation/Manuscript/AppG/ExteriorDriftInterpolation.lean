import DropFormation.Manuscript.S07.Prop01AxialDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exterior third-jet interpolation estimate

The finite difference of the second jet is its interval average derivative.
The third-jet Hölder seminorm controls the difference from the derivative at
the base point. The resulting bound controls each jet through order three.
-/

namespace DropFormation.Manuscript.AppG.ExteriorDriftInterpolation

open Set
open scoped ContDiff ENNReal
open DropFormation.Manuscript.S07.Prop01AxialDerivative

theorem abs_circleJet_le_littleHolder_norm {L α : ℝ} {k j : ℕ}
    (Y : LittleHolder L k α) (hj : j ≤ k) (z : ℝ) :
    |circleJet L j Y.val.val z| ≤ ‖Y‖ := by
  have h := dist_circleJet_le_dist_holderProfile hj Y.val (0 : HolderProfile L k α) z
  change dist (circleJet L j Y.val.val z) (circleJet L j 0 z) ≤ dist Y.val 0 at h
  rw [circleJet_zero, Real.dist_eq, sub_zero, dist_zero_right] at h
  exact h

/-- The top jet increment is controlled in the quotient circle distance. -/
theorem abs_top_circleJet_sub_le {L α : ℝ} {k : ℕ}
    (Y : LittleHolder L k α) (x y : ℝ) :
    |circleJet L k Y.val.val x - circleJet L k Y.val.val y| ≤
      ‖Y‖ * dist (x : AddCircle L) (y : AddCircle L) ^ α := by
  classical
  by_cases hxy : (x : AddCircle L) = (y : AddCircle L)
  · have hEq : circleJet L k Y.val.val x = circleJet L k Y.val.val y :=
      congrArg (profileOfPeriodic (circleJet L k Y.val.val) (circleJet_periodic L k Y.val.val)) hxy
    rw [hEq, sub_self, abs_zero]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _)
  · let d := dist (x : AddCircle L) (y : AddCircle L)
    have hd : 0 < d := dist_pos.mpr hxy
    have hpow : 0 < d ^ α := Real.rpow_pos_of_pos hd _
    have hRatio : edist (circleJet L k Y.val.val x - circleJet L k Y.val.val y) 0 /
        ENNReal.ofReal (d ^ α) ≤ holderEDist L k α Y.val.val 0 := by
      refine le_trans ?_ (le_add_self : holderIncrementEDist L k α Y.val.val 0 ≤ _)
      unfold holderIncrementEDist
      refine le_iSup₂_of_le x y ?_
      rw [ite_eq_right hxy]
      change _ ≤ edist (circleJet L k Y.val.val x - circleJet L k Y.val.val y)
        (circleJet L k 0 x - circleJet L k 0 y) / ENNReal.ofReal (d ^ α)
      simp only [circleJet_zero, sub_self, le_refl]
    rw [edist_dist, dist_zero_right, Real.norm_eq_abs, ← ENNReal.ofReal_div_of_pos hpow] at hRatio
    have hnorm : holderEDist L k α Y.val.val 0 = ENNReal.ofReal ‖Y‖ := by
      rw [littleHolder_norm, ENNReal.ofReal_toReal Y.val.property.2]
    rw [hnorm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at hRatio
    exact (div_le_iff₀ hpow).mp hRatio

private theorem top_jet_increment_le {L α : ℝ} {k : ℕ}
    (Y : LittleHolder L k α) (hα : 0 < α) (x y : ℝ) :
    |circleJet L k Y.val.val x - circleJet L k Y.val.val y| ≤ ‖Y‖ * |x - y| ^ α := by
  have hCircle : dist (x : AddCircle L) (y : AddCircle L) ≤ |x - y| := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, ← Real.norm_eq_abs]
    exact QuotientAddGroup.norm_mk_le_norm
  exact (abs_top_circleJet_sub_le Y x y).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hCircle hα.le) (norm_nonneg _))

/-- Interpolate the third spatial jet using any positive finite-difference
step. The larger space supplies the Hölder control of the remainder. -/
theorem abs_third_jet_le_of_step {L α : ℝ} (hL : 0 < L) (hα : 0 < α) (hα₁ : α ≤ 1)
    (Y : LittleHolder L 3 α) (z : ℝ) {h : ℝ} (hh : 0 < h) :
    |circleJet L 3 Y.val.val z| ≤ h ^ α * ‖Y‖ +
      (2 / h) * ‖(lowerAxialOrder hL hα.le hα₁ Y : LittleHolder L 2 α)‖ := by
  let w : LittleHolder L 2 α := lowerAxialOrder hL hα.le hα₁ Y
  let f := circleJet L 2 Y.val.val
  let g := circleJet L 3 Y.val.val
  have hw : w.val.val = Y.val.val := by
    funext x
    exact lowerAxialOrder_apply hL hα.le hα₁ Y x
  have hf : Differentiable ℝ f := Y.val.property.1.differentiable_iteratedDeriv' 2
  have hg : Continuous g := Y.val.property.1.continuous_iteratedDeriv' 3
  have hDer (x : ℝ) : HasDerivAt f (g x) x := by
    change HasDerivAt (iteratedDeriv 2 (liftCircle L Y.val.val))
      (iteratedDeriv (2 + 1) (liftCircle L Y.val.val) x) x
    rw [iteratedDeriv_succ (n := 2)]
    exact (hf x).hasDerivAt
  have hFTC : (∫ u in z..(z + h), g u) = f (z + h) - f z :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hDer u)
      (hg.intervalIntegrable z (z + h))
  have hSpan : z + h - z = h := by ring
  have hErrEq : (∫ u in z..(z + h), g z - g u) = h * g z - (f (z + h) - f z) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hg.intervalIntegrable z (z + h)),
      intervalIntegral.integral_const, hFTC, smul_eq_mul, hSpan]
  have hErr : |h * g z - (f (z + h) - f z)| ≤ ‖Y‖ * h ^ α * h := by
    rw [← hErrEq, ← Real.norm_eq_abs]
    have hBound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := z) (b := z + h) (C := ‖Y‖ * h ^ α) (f := fun u => g z - g u) (by
        intro u hu
        rw [uIoc_of_le (le_add_of_nonneg_right hh.le)] at hu
        rw [Real.norm_eq_abs]
        have hDist : |z - u| ≤ h := by
          rw [abs_of_nonpos (sub_nonpos.mpr hu.1.le)]
          linarith only [hu.2]
        exact (top_jet_increment_le Y hα z u).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hDist hα.le) (norm_nonneg _)))
    rwa [hSpan, abs_of_pos hh] at hBound
  have hLow (x : ℝ) : |f x| ≤ ‖w‖ := by
    change |circleJet L 2 Y.val.val x| ≤ ‖w‖
    rw [← hw]
    exact abs_circleJet_le_littleHolder_norm w le_rfl x
  have hDiff : |f (z + h) - f z| ≤ 2 * ‖w‖ := by
    calc
      _ ≤ |f (z + h)| + |f z| := abs_sub _ _
      _ ≤ ‖w‖ + ‖w‖ := add_le_add (hLow _) (hLow _)
      _ = _ := (two_mul _).symm
  have hTop : h * |g z| ≤ 2 * ‖w‖ + ‖Y‖ * h ^ α * h := by
    calc
      _ = |(f (z + h) - f z) + (h * g z - (f (z + h) - f z))| := by
        rw [show (f (z + h) - f z) + (h * g z - (f (z + h) - f z)) = h * g z by ring,
          abs_mul, abs_of_pos hh]
      _ ≤ |f (z + h) - f z| + |h * g z - (f (z + h) - f z)| := abs_add_le _ _
      _ ≤ _ := add_le_add hDiff hErr
  change |g z| ≤ h ^ α * ‖Y‖ + (2 / h) * ‖w‖
  calc
    |g z| ≤ (2 * ‖w‖ + ‖Y‖ * h ^ α * h) / h :=
      (le_div_iff₀ hh).2 (by simpa only [mul_comm |g z| h] using hTop)
    _ = _ := by rw [add_div, mul_div_cancel_right₀ _ hh.ne']; ring

/-- The interpolation bound in the exterior drift argument, expressed as a
uniform estimate for the four jets defining the `C^3` sup norm. -/
theorem exists_exterior_C3_interpolation_constant {L α : ℝ} (hL : 0 < L)
    (hα : 0 < α) (hα₁ : α ≤ 1) {ν : ℝ} (hν : 0 < ν) :
    ∃ Cν > 0, ∀ (Y : LittleHolder L 3 α) (j : ℕ), j ≤ 3 → ∀ z : ℝ,
      |circleJet L j Y.val.val z| ≤ ν * ‖Y‖ +
        Cν * ‖(lowerAxialOrder hL hα.le hα₁ Y : LittleHolder L 2 α)‖ := by
  let h := ν ^ α⁻¹
  have hh : 0 < h := Real.rpow_pos_of_pos hν _
  have hν' : h ^ α = ν := Real.rpow_inv_rpow hν.le hα.ne'
  refine ⟨1 + 2 / h, by positivity, ?_⟩
  intro Y j hj z
  let w : LittleHolder L 2 α := lowerAxialOrder hL hα.le hα₁ Y
  have hCoeff : 0 ≤ 2 / h := by positivity
  by_cases hj₂ : j ≤ 2
  · have hlower : |circleJet L j Y.val.val z| ≤ ‖w‖ := by
      have hw : w.val.val = Y.val.val := by
        funext x
        exact lowerAxialOrder_apply hL hα.le hα₁ Y x
      rw [← hw]
      exact abs_circleJet_le_littleHolder_norm w hj₂ z
    have hBound : ‖w‖ ≤ (1 + 2 / h) * ‖w‖ :=
      by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1 + 2 / h from le_add_of_nonneg_right hCoeff)
          (norm_nonneg w)
    exact (hlower.trans hBound).trans (le_add_of_nonneg_left (mul_nonneg hν.le (norm_nonneg Y)))
  · have hThree : j = 3 := by omega
    subst j
    have hI : |circleJet L 3 Y.val.val z| ≤ ν * ‖Y‖ + (2 / h) * ‖w‖ := by
      have hStep := abs_third_jet_le_of_step hL hα hα₁ Y z hh
      rwa [hν'] at hStep
    have hWeight : (2 / h) * ‖w‖ ≤ (1 + 2 / h) * ‖w‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg w)
    exact hI.trans (add_le_add le_rfl hWeight)

end DropFormation.Manuscript.AppG.ExteriorDriftInterpolation
