import DropFormation.Manuscript.S04.Prop02Selected
import DropFormation.Manuscript.S08.BootstrapNeckDecay

/-!
# The scalar stability parameters used in the bootstrap
-/

namespace DropFormation.Manuscript.S08.BootstrapScalarParameters

open Similarity
open S03.Prop01 (deltaZero two_lt_deltaZero deltaZero_bounds)
open S04
open BootstrapNeckDecay (gammaC one_hundredth_lt_gammaC)

/-- The growth exponent in the signed velocity estimate. -/
noncomputable def thetaW : ℝ := (5 - 2 * deltaZero) / deltaZero

private theorem chi_gt_quarter : (1 : ℝ) / 4 < qOfDelta deltaZero - 1 := by
  apply (lt_sub_iff_add_lt).2
  unfold qOfDelta
  apply (lt_div_iff₀ (show 0 < 2 * (deltaZero - 1) by linarith only [two_lt_deltaZero])).2
  linarith only [deltaZero_bounds.2]

private theorem gammaZero_gt_half : (1 : ℝ) / 2 < responseRate deltaZero := by
  calc
    _ = 2 * (1 / 4 : ℝ) := by norm_num
    _ < deltaZero * (1 / 4 : ℝ) := mul_lt_mul_of_pos_right two_lt_deltaZero (by norm_num)
    _ < responseRate deltaZero := mul_lt_mul_of_pos_left chi_gt_quarter
      (zero_lt_two.trans two_lt_deltaZero)

private theorem thetaW_rate : thetaW * responseRate deltaZero =
    (5 - 2 * deltaZero) * (qOfDelta deltaZero - 1) := by
  unfold thetaW responseRate
  rw [← mul_assoc, div_mul_cancel₀ _ (zero_lt_two.trans two_lt_deltaZero).ne']

private theorem thetaW_rate_gt_eighth : (1 : ℝ) / 8 < thetaW * responseRate deltaZero := by
  rw [thetaW_rate]
  have hδ : (1 : ℝ) / 2 < 5 - 2 * deltaZero := by linarith only [deltaZero_bounds.2]
  calc
    _ = (1 / 2 : ℝ) * (1 / 4 : ℝ) := by norm_num
    _ < (5 - 2 * deltaZero) * (1 / 4 : ℝ) := mul_lt_mul_of_pos_right hδ (by norm_num)
    _ < _ := mul_lt_mul_of_pos_left chi_gt_quarter (by linarith only [hδ])

theorem weight_lt_gammaC : Prop02Selected.weight < gammaC :=
  Prop02Selected.weight_spec.2.1.trans_lt one_hundredth_lt_gammaC

/-- The relaxed chart slopes, local exponent, and the two exact forcing
rates used in §8. -/
noncomputable def parameters : Prop02.Parameters Prop02Selected.weight where
  a₁ := 1 / 4
  A₁ := 4
  α := 1 / 2
  θ := thetaW
  κ := 2 * gammaC
  κI := gammaC
  a₁_pos := by norm_num
  slopes_order := by norm_num
  alpha_low := by
    apply (div_lt_iff₀ (responseRate_pos two_lt_deltaZero)).2
    linarith only [Prop02Selected.weight_spec.2.1, gammaZero_gt_half]
  alpha_high := by norm_num
  theta_low := by
    apply (div_lt_iff₀ (responseRate_pos two_lt_deltaZero)).2
    exact Prop02Selected.weight_spec.2.1.trans_lt
      ((by norm_num : (1 : ℝ) / 100 < 1 / 8).trans thetaW_rate_gt_eighth)
  theta_high := by
    have hδ : 0 < deltaZero := zero_lt_two.trans two_lt_deltaZero
    change thetaW < 3 / deltaZero - 1
    rw [show 3 / deltaZero - 1 = (3 - deltaZero) / deltaZero by rw [sub_div, div_self hδ.ne']]
    exact div_lt_div_of_pos_right (by linarith only [two_lt_deltaZero]) hδ
  forcing_decay := by
    change thetaW * responseRate deltaZero < 2 * gammaC
    rw [thetaW_rate, gammaC, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith)
      (lt_trans (by norm_num : (0 : ℝ) < 1 / 4) chi_gt_quarter)
  integral_decay := weight_lt_gammaC.le

end DropFormation.Manuscript.S08.BootstrapScalarParameters
