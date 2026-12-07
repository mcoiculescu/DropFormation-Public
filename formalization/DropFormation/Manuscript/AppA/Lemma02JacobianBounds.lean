import DropFormation.Manuscript.AppA.Lemma01Piola
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform Jacobian bounds for the Korn charts

The determinant and its derivative are bounded on a fixed finite-dimensional
matrix ball. The chain rule transfers these bounds to the absolute Jacobian
of a `C²` chart with bounded first and second derivatives. The image-volume
estimate is the change of variables for the constant function one.
-/

open ContinuousLinearMap MeasureTheory Metric Set

namespace DropFormation.Manuscript.AppA.Lemma02JacobianBounds

open Lemma01Piola

/-- On a family of `C²` charts with common derivative bounds, both the absolute
Jacobian and its first derivative have uniform bounds. -/
theorem exists_uniform_jacobian_bounds (R : ℝ) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (F : Cartesian ≃ₜ Cartesian), ContDiff ℝ 2 F → ContDiff ℝ 1 F.symm →
      ∀ x : Cartesian, ‖fderiv ℝ F x‖ ≤ R → ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ R →
        ‖jacobian F x‖ ≤ C ∧ ‖fderiv ℝ (jacobian F) x‖ ≤ C * R := by
  have : FiniteDimensional ℝ (Cartesian →L[ℝ] Cartesian) :=
    FiniteDimensional.of_injective (ContinuousLinearMap.coeLM ℝ) ContinuousLinearMap.coe_injective
  let d := fun A : Cartesian →L[ℝ] Cartesian => A.det
  have hd : ContDiff ℝ 1 d := contDiff_det_cartesian
  let g := fun A : Cartesian →L[ℝ] Cartesian => ‖d A‖ + ‖fderiv ℝ d A‖
  have hg : Continuous g := hd.continuous.norm.add (hd.continuous_fderiv one_ne_zero).norm
  let S := closedBall (0 : Cartesian →L[ℝ] Cartesian) R
  obtain ⟨a, _, ha⟩ := (isCompact_closedBall (0 : Cartesian →L[ℝ] Cartesian) R).exists_isMaxOn
    (show S.Nonempty from ⟨0, mem_closedBall_self hR⟩) hg.continuousOn
  let C := 1 + g a
  have hC : 0 < C := by
    dsimp only [C, g]
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (add_nonneg (norm_nonneg (d a)) (norm_nonneg (fderiv ℝ d a)))
  refine ⟨C, hC, ?_⟩
  intro F hF hI x hDF hDDF
  let A := fderiv ℝ F x
  have hA : A ∈ S := by
    change dist A 0 ≤ R
    simpa only [dist_zero_right] using hDF
  have hMax : ‖d A‖ + ‖fderiv ℝ d A‖ ≤ g a := ha hA
  have hDet : ‖d A‖ ≤ C := by
    dsimp only [C]
    linarith only [hMax, norm_nonneg (fderiv ℝ d A)]
  have hDetDeriv : ‖fderiv ℝ d A‖ ≤ C := by
    dsimp only [C]
    linarith only [hMax, norm_nonneg (d A)]
  have hF₁ : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hA' : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hD : HasFDerivAt (fun y => d (fderiv ℝ F y))
      ((fderiv ℝ d A).comp (fderiv ℝ (fderiv ℝ F) x)) x :=
    ((hd.differentiable one_ne_zero A).hasFDerivAt).comp x
      ((hA'.differentiable one_ne_zero x).hasFDerivAt)
  have hNZ : d A ≠ 0 := abs_pos.mp (jacobian_pos F hF₁ hI x)
  constructor
  · change ‖|d A|‖ ≤ C
    simpa only [Real.norm_eq_abs, abs_abs] using hDet
  · have h := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ d A)
      (fderiv ℝ (fderiv ℝ F) x)).trans
      (mul_le_mul hDetDeriv hDDF (norm_nonneg _) hC.le)
    change ‖fderiv ℝ (fun y => |d (fderiv ℝ F y)|) x‖ ≤ C * R
    rcases lt_or_gt_of_ne hNZ with hNeg | hPos
    · rw [(hD.abs_of_neg hNeg).fderiv, norm_neg]
      exact h
    · rw [(hD.abs_of_pos hPos).fderiv]
      exact h

/-- An upper Jacobian bound controls the volume of the image of the cut domain. -/
theorem image_volume_le_of_jacobian_bound (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F)
    {U : Set Cartesian} (hU : MeasurableSet U) [IsFiniteMeasure (volume.restrict U)]
    {C : ℝ} (hC : ∀ x ∈ U, ‖jacobian F x‖ ≤ C) :
    (volume : Measure Cartesian).real (F '' U) ≤ C * (volume : Measure Cartesian).real U := by
  have hContinuous : Continuous (jacobian F) :=
    (ContinuousLinearMap.continuous_det.comp (hF.continuous_fderiv one_ne_zero)).abs
  have hInt : IntegrableOn (jacobian F) U := by
    refine (integrable_const (μ := volume.restrict U) C).mono' hContinuous.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hU] with x hx
    exact hC x hx
  calc
    _ = ∫ y in F '' U, (1 : ℝ) := by rw [setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ x in U, jacobian F x := by
      simpa only [pullDensity, mul_one] using (integral_pullDensity F hF hU (fun _ => (1 : ℝ))).symm
    _ ≤ ∫ x in U, C :=
      setIntegral_mono_on hInt (integrable_const C) hU
        (fun x hx => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC x hx))
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]

end DropFormation.Manuscript.AppA.Lemma02JacobianBounds
