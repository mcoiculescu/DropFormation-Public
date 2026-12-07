import DropFormation.Manuscript.AppF.Lemma06ChartLimit
import DropFormation.Manuscript.AppF.Lemma06Taylor
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Differentiability through the limiting minimum in Lemma F.6

The signed square root equals the displacement times the square root of
the continuous Taylor factor. This removes the apparent singularity at
the critical label.
-/

namespace DropFormation.Manuscript.AppF.Lemma06ChartLimit

open Filter Set Similarity
open scoped Topology
open DropFormation.Manuscript.AppF.Lemma06Taylor

theorem signedChart_eq_displacement_mul_sqrt {δ center : ℝ} {X : ℝ → ℝ}
    (hX : ContDiff ℝ 2 X) (hMin : X center = 1) (hCritical : deriv X center = 0) (x : ℝ) :
    signedChart δ center (X x) x = (x - center) * (Real.sqrt
        (weightedQuadraticFactor (deriv (deriv X)) center x) *
      (X x + (2 * δ - 1)) ^ ((2 * δ - 1) / 2)) := by
  have heq : X x - 1 = (x - center) ^ 2 * weightedQuadraticFactor (deriv (deriv X)) center x := by
    simpa only [hMin] using sub_eq_sq_mul_weightedQuadraticFactor hX hCritical x
  simp only [signedChart, heightCoordinate, heq, Real.sqrt_mul (sq_nonneg (x - center)),
    Real.sqrt_sq_eq_abs]
  by_cases hx : x < center
  · rw [ite_eq_left hx, abs_of_neg (sub_neg.mpr hx)]
    ring
  · rw [ite_eq_right hx, abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hx))]
    ring

theorem hasDerivAt_signedChart_at_minimum {δ center : ℝ} {X : ℝ → ℝ} (hδ : 2 < δ)
    (hX : ContDiff ℝ 2 X) (hMin : X center = 1) (hCritical : deriv X center = 0) :
    HasDerivAt (fun x => signedChart δ center (X x) x)
      (Real.sqrt (deriv (deriv X) center / 2) *
        (1 + (2 * δ - 1)) ^ ((2 * δ - 1) / 2)) center := by
  let R := weightedQuadraticFactor (deriv (deriv X)) center
  let B (x : ℝ) := Real.sqrt (R x) * (X x + (2 * δ - 1)) ^ ((2 * δ - 1) / 2)
  have hR : Continuous R := continuous_weightedQuadraticFactor hX.deriv'.continuous_deriv_one center
  have hB : Continuous B := by
    unfold B
    exact hR.sqrt.mul ((Real.continuous_rpow_const (by linarith : 0 ≤ (2 * δ - 1) / 2)).comp
      (hX.continuous.add continuous_const))
  have hFactor (x : ℝ) : signedChart δ center (X x) x = (x - center) * B x :=
    signedChart_eq_displacement_mul_sqrt hX hMin hCritical x
  have hB₀ : B center = Real.sqrt (deriv (deriv X) center / 2) *
      (1 + (2 * δ - 1)) ^ ((2 * δ - 1) / 2) := by
    simp only [B, R, weightedQuadraticFactor_same, hMin]
  rw [← hB₀]
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine ((hB.tendsto center).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := ({center} : Set ℝ)ᶜ) (a := center)] with x hx
  have hne : x - center ≠ 0 := sub_ne_zero.mpr (show x ≠ center from hx)
  rw [slope_def_field, hFactor x, hFactor center, sub_self, zero_mul, sub_zero]
  field_simp [hne]

/-- The curvature normalization makes the unnormalized chart derivative
the reciprocal of the limiting length. -/
theorem hasDerivAt_signedChart_normalized_at_minimum {δ center scale : ℝ} {X : ℝ → ℝ}
    (hδ : 2 < δ) (hX : ContDiff ℝ 2 X) (hMin : X center = 1) (hCritical : deriv X center = 0)
    (hScale : 0 < scale)
    (hCurv : deriv (deriv X) center = deriv (deriv (profile δ hδ)) 0 / scale ^ 2) :
    HasDerivAt (fun x => signedChart δ center (X x) x) scale⁻¹ center := by
  let c := 2 * δ - 1
  let b := 1 + c
  have hb : 0 < b := by dsimp [b, c]; linarith
  have hr : 0 < b ^ (-c) := Real.rpow_pos_of_pos hb _
  have hp : 0 < b ^ (c / 2) := Real.rpow_pos_of_pos hb _
  have hPow : (b ^ (c / 2)) ^ 2 = b ^ c := by
    rw [pow_two, ← Real.rpow_add hb]
    congr 1
    ring
  have hMetric : b ^ (-c) * (b ^ (c / 2)) ^ 2 = 1 := by
    rw [hPow, ← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero]
  have hCancel : Real.sqrt (b ^ (-c)) * b ^ (c / 2) = 1 := by
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hp.le) zero_le_one).mp
    rw [mul_pow, Real.sq_sqrt hr.le, hMetric, one_pow]
  have hQuotient : (deriv (deriv X) center) / 2 = b ^ (-c) / scale ^ 2 := by
    rw [hCurv, profile_curvature]
    change (2 * b ^ (-c) / scale ^ 2) / 2 = b ^ (-c) / scale ^ 2
    ring
  have hCoefficient : Real.sqrt (deriv (deriv X) center / 2) * b ^ (c / 2) = scale⁻¹ := by
    rw [hQuotient, Real.sqrt_div hr.le, Real.sqrt_sq hScale.le, div_mul_eq_mul_div, hCancel, one_div]
  have h := hasDerivAt_signedChart_at_minimum hδ hX hMin hCritical
  exact h.congr_deriv hCoefficient

/-- Positive height gap gives ordinary differentiability at other labels. -/
theorem differentiableAt_signedChart_of_one_lt {δ center y : ℝ} {X : ℝ → ℝ} (hδ : 2 < δ)
    (hX : DifferentiableAt ℝ X y) (hne : y ≠ center) (hAbove : 1 < X y) :
    DifferentiableAt ℝ (fun x => signedChart δ center (X x) x) y := by
  have hBase : 0 < X y + (2 * δ - 1) := by linarith
  have hBranch : DifferentiableAt ℝ (fun x => heightCoordinate δ (X x)) y :=
    ((hX.sub_const 1).sqrt (sub_pos.mpr hAbove).ne').mul
      ((hX.add_const (2 * δ - 1)).rpow_const (Or.inl hBase.ne'))
  rcases lt_or_gt_of_ne hne with h | h
  · refine hBranch.neg.hasDerivAt.congr_of_eventuallyEq ?_ |>.differentiableAt
    filter_upwards [Iio_mem_nhds h] with x hx
    exact ite_eq_left (show x < center from hx)
  · refine hBranch.hasDerivAt.congr_of_eventuallyEq ?_ |>.differentiableAt
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact ite_eq_right (show ¬ x < center from (show center < x from hx).not_gt)

end DropFormation.Manuscript.AppF.Lemma06ChartLimit
