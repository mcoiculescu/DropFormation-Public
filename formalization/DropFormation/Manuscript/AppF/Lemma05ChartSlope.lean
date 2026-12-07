import DropFormation.Manuscript.AppF.Lemma06Stationary
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Positive slope of the signed chart in Lemma F.5

The height derivative has a fixed sign on each side of the unique minimum.
The height coordinate has positive derivative above the minimum, and the
Taylor factor gives the positive derivative at the minimum itself.
-/

namespace DropFormation.Manuscript.AppF.Lemma05ChartSlope

open Set Similarity
open scoped Topology
open DropFormation.Manuscript.AppF.Lemma06ChartLimit

/-- The signed chart has positive derivative at every label of the closed neck. -/
theorem deriv_signedChart_pos_on {δ left right center : ℝ} {X : ℝ → ℝ}
    (hδ : 2 < δ) (hX : ContDiff ℝ 2 X) (hCenter : center ∈ Icc left right)
    (hMin : X center = 1) (hCritical : deriv X center = 0)
    (hCurvature : 0 < deriv (deriv X) center)
    (hAbove : ∀ s ∈ Icc left right, s ≠ center → 1 < X s)
    (hSlope : ∀ s ∈ Icc left right, s ≠ center → deriv X s ≠ 0) :
    ∀ s ∈ Icc left right, 0 < deriv (fun x => signedChart δ center (X x) x) s := by
  intro s hs
  by_cases hEq : s = center
  · subst s
    rw [(hasDerivAt_signedChart_at_minimum hδ hX hMin hCritical).deriv]
    exact mul_pos (Real.sqrt_pos.2 (half_pos hCurvature))
      (Real.rpow_pos_of_pos (by linarith) _)
  have hDX : Differentiable ℝ X := hX.differentiable (by norm_num)
  have hSmoothDerivative : ContDiff ℝ 1 (deriv X) := hX.deriv'
  have hCDX : Continuous (deriv X) := hSmoothDerivative.continuous
  have hXAbove := hAbove s hs hEq
  have hHigher : X center < X s := by simpa only [hMin] using hXAbove
  have hBase : 0 < X s + (2 * δ - 1) := by linarith
  have hHeightDeriv := hasDerivAt_heightCoordinate (one_lt_two.trans hδ) hXAbove
  have hHeightPos : 0 < deriv (heightCoordinate δ) (X s) := by
    rw [hHeightDeriv.deriv]
    have hFactor : 0 < heightCoordinate δ (X s) :=
      mul_pos (Real.sqrt_pos.2 (sub_pos.mpr hXAbove)) (Real.rpow_pos_of_pos hBase _)
    have hTwo : (0 : ℝ) < 2 := by norm_num
    exact mul_pos hFactor (add_pos
      (div_pos zero_lt_one (mul_pos hTwo (sub_pos.mpr hXAbove)))
      (div_pos (by linarith) (mul_pos hTwo hBase)))
  have hChart := hHeightDeriv.differentiableAt.hasDerivAt.comp s (hDX s).hasDerivAt
  rcases lt_or_gt_of_ne hEq with hLeft | hRight
  · have hNeg : deriv X s < 0 := by
      obtain ⟨r, hr, hMean⟩ := exists_deriv_eq_slope X hLeft
        hX.continuous.continuousOn hDX.differentiableOn
      have hrNeg : deriv X r < 0 := by
        rw [hMean]
        exact div_neg_of_neg_of_pos (sub_neg.mpr hHigher) (sub_pos.mpr hLeft)
      apply lt_of_not_ge
      intro hsNonneg
      obtain ⟨z, hz, hzZero⟩ := intermediate_value_Icc' (a := s) (b := r) hr.1.le hCDX.continuousOn
        (show (0 : ℝ) ∈ Icc (deriv X r) (deriv X s) from ⟨hrNeg.le, hsNonneg⟩)
      have hzLeft : z < center := hz.2.trans_lt hr.2
      exact hSlope z ⟨hs.1.trans hz.1, hzLeft.le.trans hCenter.2⟩ hzLeft.ne hzZero
    have hSigned : HasDerivAt (fun x => signedChart δ center (X x) x)
        (-(deriv (heightCoordinate δ) (X s) * deriv X s)) s := by
      refine hChart.neg.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hLeft] with x hx
      exact ite_eq_left (show x < center from hx)
    rw [hSigned.deriv]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hHeightPos hNeg)
  · have hPos : 0 < deriv X s := by
      obtain ⟨r, hr, hMean⟩ := exists_deriv_eq_slope X hRight
        hX.continuous.continuousOn hDX.differentiableOn
      have hrPos : 0 < deriv X r := by
        rw [hMean]
        exact div_pos (sub_pos.mpr hHigher) (sub_pos.mpr hRight)
      apply lt_of_not_ge
      intro hsNonpos
      obtain ⟨z, hz, hzZero⟩ := intermediate_value_Icc' (a := r) (b := s) hr.2.le hCDX.continuousOn
        (show (0 : ℝ) ∈ Icc (deriv X s) (deriv X r) from ⟨hsNonpos, hrPos.le⟩)
      have hzRight : center < z := hr.1.trans_le hz.1
      exact hSlope z ⟨hCenter.1.trans hzRight.le, hz.2.trans hs.2⟩ hzRight.ne' hzZero
    have hSigned : HasDerivAt (fun x => signedChart δ center (X x) x)
        (deriv (heightCoordinate δ) (X s) * deriv X s) s := by
      refine hChart.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hRight] with x hx
      exact ite_eq_right (show ¬ x < center from (show center < x from hx).not_gt)
    rw [hSigned.deriv]
    exact mul_pos hHeightPos hPos

end DropFormation.Manuscript.AppF.Lemma05ChartSlope
