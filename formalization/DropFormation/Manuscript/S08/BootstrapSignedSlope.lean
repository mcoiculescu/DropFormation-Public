import DropFormation.Manuscript.S03.Prop01
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
The signed-branch slope estimate of the derivative hierarchy. The signed
drift derivative lies between one and the selected exponent. The resulting
logarithmic budget keeps the slope strictly between one half and two.
-/

namespace DropFormation.Manuscript.S08.BootstrapSignedSlope

open MeasureTheory Set
open S03.Prop01

/-- The rate of the logarithmic first derivative on a signed characteristic. -/
noncomputable def slopeRate (p M₁ g₁ w₁ : ℝ) : ℝ :=
  p * (1 - g₁) + M₁ - w₁

theorem abs_slopeRate_le {δ p M₁ g₁ w₁ D : ℝ} (hg : g₁ ∈ Icc (1 : ℝ) δ)
    (hw : |w₁| ≤ D) :
    |slopeRate p M₁ g₁ w₁| ≤ (δ - 1) * |p| + (|M₁| + D) := by
  have hG : |1 - g₁| ≤ δ - 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hg.1)]
    linarith only [hg.2]
  have hP : |p * (1 - g₁)| ≤ (δ - 1) * |p| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hG (abs_nonneg _)
  unfold slopeRate
  calc
    _ ≤ |p * (1 - g₁) + M₁| + |w₁| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (p * (1 - g₁) + M₁) (-w₁)
    _ ≤ |p * (1 - g₁)| + |M₁| + |w₁| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by linarith only [hP, hw]

/-- The logarithmic margin at the selected exponent follows from the
elementary lower bound for log(4/3). -/
theorem log_budget_lt_log_two :
    Real.log (3 / 2) + 3 * (deltaZero - 1) / 20 + 1 / 20 < Real.log 2 := by
  have hHigh : deltaZero < 9 / 4 := by linarith only [deltaZero_bounds.2]
  have hLower := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
  have hLog : Real.log (4 / 3) = Real.log 2 - Real.log (3 / 2) := by
    rw [show (4 / 3 : ℝ) = 2 / (3 / 2) by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
  norm_num at hLower
  linarith only [hHigh, hLower, hLog]

/-- Integrating the first-jet equation from an initial or core-entry time
gives the improved slope and the logarithmic bound. -/
theorem signed_slope_improvement {a b : ℝ} {v p M₁ g₁ w₁ D : ℝ → ℝ}
    (hab : a ≤ b) (hv : ContinuousOn v (Icc a b))
    (hv₀ : ∀ t ∈ Icc a b, 0 < v t) (hpC : ContinuousOn p (Icc a b))
    (hMC : ContinuousOn M₁ (Icc a b)) (hgC : ContinuousOn g₁ (Icc a b))
    (hwC : ContinuousOn w₁ (Icc a b)) (hDI : IntervalIntegrable D volume a b)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt v (slopeRate (p t) (M₁ t) (g₁ t) (w₁ t) * v t) t)
    (hg : ∀ t ∈ Icc a b, g₁ t ∈ Icc (1 : ℝ) deltaZero)
    (hw : ∀ t ∈ Icc a b, |w₁ t| ≤ D t)
    (hP : (∫ t in a..b, |p t|) ≤ 3 / 20)
    (hR : (∫ t in a..b, |M₁ t| + D t) ≤ 1 / 20)
    (hEntry : v a ∈ Icc (2 / 3 : ℝ) (3 / 2)) :
    |Real.log (v b)| ≤ Real.log (3 / 2) + 3 * (deltaZero - 1) / 20 + 1 / 20 ∧
      v b ∈ Ioo (1 / 2 : ℝ) 2 := by
  let c (t : ℝ) := slopeRate (p t) (M₁ t) (g₁ t) (w₁ t)
  have hc : ContinuousOn c (Icc a b) :=
    ((hpC.mul (continuousOn_const.sub hgC)).add hMC).sub hwC
  have hLogC : ContinuousOn (fun t => Real.log (v t)) (Icc a b) :=
    hv.log (fun t ht => (hv₀ t ht).ne')
  have hLogD (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (fun r => Real.log (v r)) (c t) t :=
    ((hd t ht).log (hv₀ t (Ioo_subset_Icc_self ht)).ne').congr_deriv
      (mul_div_cancel_right₀ _ (hv₀ t (Ioo_subset_Icc_self ht)).ne')
  have hIntegral := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hab hLogC hLogD (hc.intervalIntegrable_of_Icc hab)
  have hpI : IntervalIntegrable (fun t => |p t|) volume a b :=
    hpC.abs.intervalIntegrable_of_Icc hab
  have hRI : IntervalIntegrable (fun t => |M₁ t| + D t) volume a b :=
    (hMC.abs.intervalIntegrable_of_Icc hab).add hDI
  have hδ : 0 ≤ deltaZero - 1 := by linarith only [two_lt_deltaZero]
  have hInt : |∫ t in a..b, c t| ≤ 3 * (deltaZero - 1) / 20 + 1 / 20 := by
    calc
      _ ≤ ∫ t in a..b, |c t| := intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ t in a..b, (deltaZero - 1) * |p t| + (|M₁ t| + D t) :=
        intervalIntegral.integral_mono_on hab (hc.abs.intervalIntegrable_of_Icc hab)
          ((hpI.const_mul (deltaZero - 1)).add hRI)
          (fun t ht => abs_slopeRate_le (hg t ht) (hw t ht))
      _ = (deltaZero - 1) * (∫ t in a..b, |p t|) + ∫ t in a..b, |M₁ t| + D t := by
        rw [intervalIntegral.integral_add (hpI.const_mul (deltaZero - 1)) hRI,
          intervalIntegral.integral_const_mul]
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hP hδ, hR]
  have hEntryLog : |Real.log (v a)| ≤ Real.log (3 / 2) := by
    have hInv : Real.log (2 / 3) = -Real.log (3 / 2) := by
      rw [show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, Real.log_inv]
    refine abs_le.mpr ⟨?_, Real.log_le_log (hv₀ a ⟨le_rfl, hab⟩) hEntry.2⟩
    rw [← hInv]
    exact Real.log_le_log (by norm_num) hEntry.1
  have hBound : |Real.log (v b)| ≤ Real.log (3 / 2) + 3 * (deltaZero - 1) / 20 + 1 / 20 := by
    have hEq : Real.log (v b) = Real.log (v a) + ∫ t in a..b, c t := by
      linarith only [hIntegral]
    rw [hEq]
    exact (abs_add_le _ _).trans (by linarith only [hEntryLog, hInt])
  have hLogBounds := abs_lt.mp (hBound.trans_lt log_budget_lt_log_two)
  have hHalfLog : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hValue := hv₀ b ⟨hab, le_rfl⟩
  refine ⟨hBound, ⟨?_, (Real.log_lt_log_iff hValue zero_lt_two).mp hLogBounds.2⟩⟩
  apply (Real.log_lt_log_iff (by norm_num) hValue).mp
  rw [hHalfLog]
  exact hLogBounds.1

end DropFormation.Manuscript.S08.BootstrapSignedSlope
