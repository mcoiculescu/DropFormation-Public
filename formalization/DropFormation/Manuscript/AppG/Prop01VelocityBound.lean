import DropFormation.Manuscript.AppG.Prop01LabelLift
import DropFormation.Manuscript.AppG.Prop01Velocity

/-!
# The cancelled exterior velocity kernel near the pinch label

The signed distance cancels one of the three inverse height powers in
the pointwise singularity estimate, giving the exponent `1 - 3/p`.
-/

namespace DropFormation.Manuscript.AppG.Prop01VelocityBound

open MeasureTheory Set
open Prop01Velocity

noncomputable section

private theorem inverseCube_eq_rpow {h : ℝ} (hh : 0 ≤ h) : (h ^ 3)⁻¹ = h ^ (-3 : ℝ) := by
  rw [Real.rpow_neg hh]
  norm_cast

theorem cancelledVelocityIntegrand_le {S s₀ sStar x H Ht C c p : ℝ}
    (hS : 0 < S) (hc : 0 < c) (hx : x ≠ 0)
    (hLower : c * |x| ^ (1 / p : ℝ) ≤ H) (hRate : |Ht| ≤ C) :
    |(velocityKernel S s₀ (sStar + x) - velocityKernel S s₀ sStar) * ((H ^ 3)⁻¹ * Ht)| ≤
      (2 / S * C * (c ^ 3)⁻¹) * |x| ^ (1 - 3 / p : ℝ) := by
  have hAbs : 0 < |x| := abs_pos.mpr hx
  have hPow : 0 < |x| ^ (1 / p : ℝ) := Real.rpow_pos_of_pos hAbs _
  have hH : 0 < H := (mul_pos hc hPow).trans_le hLower
  have hC : 0 ≤ C := (abs_nonneg Ht).trans hRate
  have hInv : (H ^ 3)⁻¹ ≤ (c ^ 3)⁻¹ * |x| ^ (-3 / p : ℝ) := by
    rw [inverseCube_eq_rpow hH.le, inverseCube_eq_rpow hc.le]
    calc
      _ ≤ (c * |x| ^ (1 / p : ℝ)) ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hc hPow) hLower (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow hc.le hPow.le, ← Real.rpow_mul hAbs.le]
        congr 2
        ring
  have hCross : |x| * |x| ^ (-3 / p : ℝ) = |x| ^ (1 - 3 / p : ℝ) := by
    calc
      _ = |x| ^ (1 : ℝ) * |x| ^ (-3 / p : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hAbs, neg_div, ← sub_eq_add_neg]
  have hFactor : 0 ≤ 2 / S * |x| := mul_nonneg (by positivity) hAbs.le
  rw [velocityKernel_sub_velocityKernel, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / S), abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hH.le 3))]
  calc
    _ ≤ (2 / S * |x|) * ((H ^ 3)⁻¹ * C) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hRate (inv_nonneg.mpr (pow_nonneg hH.le 3))) hFactor
    _ ≤ (2 / S * |x|) * (((c ^ 3)⁻¹ * |x| ^ (-3 / p : ℝ)) * C) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hInv hC) hFactor
    _ = _ := by rw [← hCross]; ring

theorem integrableOn_cancelledVelocityMajorant {B S C c p : ℝ} (hB : 0 ≤ B) (hp : 2 < p) :
    IntegrableOn (fun x : ℝ => (2 / S * C * (c ^ 3)⁻¹) * |x| ^ (1 - 3 / p : ℝ))
      (Icc (-B) B) := by
  have hExponent : -1 < 1 - 3 / p := by
    have hquot : 3 / p < 2 := (div_lt_iff₀ (zero_lt_two.trans hp)).mpr (by linarith)
    linarith
  exact (Prop01LabelLift.integrableOn_abs_rpow hB hExponent).const_mul _

end

end DropFormation.Manuscript.AppG.Prop01VelocityBound
