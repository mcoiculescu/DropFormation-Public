import DropFormation.Manuscript.AppA.Lemma02JacobianBounds
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Uniform squared Sobolev bounds for Piola transport on slab charts

Common derivative bounds for the chart and inverse give a positive lower
Jacobian bound and control the Piola coefficient and its derivative. The
explicit volume and gradient estimates of A.1 then have a common constant.
-/

namespace DropFormation.Manuscript.AppB.Lemma01UniformPiola

open ContinuousLinearMap MeasureTheory Set
open AppA.Lemma01Piola AppA.Lemma02JacobianBounds

private theorem jacobian_mul_jacobian_symm (F : Cartesian ≃ₜ Cartesian)
    (hF : ContDiff ℝ 1 F) (hI : ContDiff ℝ 1 F.symm) (x : Cartesian) :
    jacobian F x * jacobian F.symm (F x) = 1 := by
  have hDerivative := ((hI.differentiable one_ne_zero (F x)).hasFDerivAt).comp x
    ((hF.differentiable one_ne_zero x).hasFDerivAt)
  have hIdent : (F.symm : Cartesian → Cartesian) ∘ F = id := funext F.symm_apply_apply
  rw [hIdent] at hDerivative
  have hDet := congrArg (fun D : Cartesian →L[ℝ] Cartesian => D.det)
    (hDerivative.unique (hasFDerivAt_id x))
  change (LinearMap.comp _ _).det = LinearMap.id.det at hDet
  rw [LinearMap.det_comp, LinearMap.det_id] at hDet
  unfold jacobian
  rw [mul_comm, ← abs_mul, hDet, abs_one]

set_option maxHeartbeats 1200000 in
theorem exists_uniform_piola_coefficients (R : ℝ) (hR : 0 ≤ R) :
    ∃ j > 0, ∃ M ≥ 0,
      ∀ (F : Cartesian ≃ₜ Cartesian) (U : Set Cartesian), ContDiff ℝ 2 F → ContDiff ℝ 2 F.symm →
      (∀ x ∈ U, ‖fderiv ℝ F x‖ ≤ R ∧ ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ R) →
      (∀ y ∈ F '' U, ‖fderiv ℝ F.symm y‖ ≤ R ∧ ‖fderiv ℝ (fderiv ℝ F.symm) y‖ ≤ R) →
      ∀ x ∈ U, j ≤ jacobian F x ∧ jacobian F x ≤ M ∧ ‖fderiv ℝ F x‖ ≤ M ∧
        ‖coefficient F x‖ ≤ M ∧ ‖fderiv ℝ (coefficient F) x‖ ≤ M ∧ ‖fderiv ℝ F.symm (F x)‖ ≤ M := by
  obtain ⟨J, hJ, hJBounds⟩ := exists_uniform_jacobian_bounds R hR
  let D := J * R + J ^ 2 * (J * R) * R
  let M := J + R + J * R + D
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hJR : 0 ≤ J * R := mul_nonneg hJ.le hR
  refine ⟨J⁻¹, inv_pos.mpr hJ, M, ?_, ?_⟩
  · dsimp only [M]
    linarith only [hJ.le, hR, hJR, hD]
  intro F U hF hI hForward hInverse x hx
  have hF₁ : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hI₁ : ContDiff ℝ 1 F.symm := hI.of_le (by norm_num)
  have hPos := jacobian_pos F hF₁ hI₁ x
  have hIAt := hInverse (F x) (mem_image_of_mem F hx)
  have hForwardJ := hJBounds F hF hI₁ x (hForward x hx).1 (hForward x hx).2
  have hInverseJ := (hJBounds F.symm hI (show ContDiff ℝ 1 F.symm.symm from hF₁)
    (F x) hIAt.1 hIAt.2).1
  have hInvEq : (jacobian F x)⁻¹ = jacobian F.symm (F x) := by
    apply mul_left_cancel₀ hPos.ne'
    rw [mul_inv_cancel₀ hPos.ne', jacobian_mul_jacobian_symm F hF₁ hI₁]
  have hInvBound : (jacobian F x)⁻¹ ≤ J := by
    rw [hInvEq]
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hInverseJ)
  have hL : J⁻¹ ≤ jacobian F x := (inv_le_comm₀ hPos hJ).mp hInvBound
  have hUpper : jacobian F x ≤ J :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hForwardJ.1)
  have hCoeff : ‖coefficient F x‖ ≤ J * R := by
    rw [coefficient, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hPos.le)]
    exact mul_le_mul hInvBound (hForward x hx).1 (norm_nonneg _) hJ.le
  let JInv := fun y => (jacobian F y)⁻¹
  have hDerivJ := ((contDiff_jacobian F hF hI₁).differentiable one_ne_zero x).hasFDerivAt
  have hJacInv : HasFDerivAt JInv (-((jacobian F x) ^ 2)⁻¹ • fderiv ℝ (jacobian F) x) x :=
    (hasDerivAt_inv hPos.ne').comp_hasFDerivAt x hDerivJ
  have hDInv : ‖fderiv ℝ JInv x‖ ≤ J ^ 2 * (J * R) := by
    rw [hJacInv.fderiv, norm_smul, Real.norm_eq_abs, abs_neg, ← inv_pow, abs_pow,
      abs_of_pos (inv_pos.mpr hPos)]
    exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hPos.le) hInvBound 2) hForwardJ.2
      (norm_nonneg _) (sq_nonneg J)
  have hDeriv := ((hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  have hDCoeff : ‖fderiv ℝ (coefficient F) x‖ ≤ D := by
    have hCalc := hJacInv.smul hDeriv
    rw [← hJacInv.fderiv] at hCalc
    change HasFDerivAt (coefficient F) _ x at hCalc
    rw [hCalc.fderiv]
    refine (norm_add_le (JInv x • fderiv ℝ (fderiv ℝ F) x)
      ((fderiv ℝ JInv x).smulRight (fderiv ℝ F x))).trans ?_
    have hPart₁ : ‖JInv x • fderiv ℝ (fderiv ℝ F) x‖ ≤ J * R := by
      refine (opNorm_smul_le (JInv x) (fderiv ℝ (fderiv ℝ F) x)).trans ?_
      rw [show JInv x = (jacobian F x)⁻¹ from rfl, Real.norm_of_nonneg (inv_nonneg.mpr hPos.le)]
      exact mul_le_mul hInvBound (hForward x hx).2 (norm_nonneg _) hJ.le
    rw [norm_smulRight_apply]
    exact add_le_add hPart₁
      (mul_le_mul hDInv (hForward x hx).1 (norm_nonneg _) (mul_nonneg (sq_nonneg J) hJR))
  have hJM : J ≤ M := by dsimp only [M]; linarith only [hR, hJR, hD]
  have hRM : R ≤ M := by dsimp only [M]; linarith only [hJ.le, hJR, hD]
  have hCM : J * R ≤ M := by dsimp only [M]; linarith only [hJ.le, hR, hD]
  have hDM : D ≤ M := by dsimp only [M]; linarith only [hJ.le, hR, hJR]
  exact ⟨hL, hUpper.trans hJM, (hForward x hx).1.trans hRM, hCoeff.trans hCM,
    hDCoeff.trans hDM, hIAt.1.trans hRM⟩

set_option maxHeartbeats 800000 in
/-- The A.1 velocity and gradient estimates use the same data bounds on every chart. -/
theorem exists_uniform_pushVelocity_squaredH1 (R : ℝ) (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ (F : Cartesian ≃ₜ Cartesian) {U : Set Cartesian}, MeasurableSet U →
      ContDiff ℝ 2 F → ContDiff ℝ 2 F.symm →
      (∀ x ∈ U, ‖fderiv ℝ F x‖ ≤ R ∧ ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ R) →
      (∀ y ∈ F '' U, ‖fderiv ℝ F.symm y‖ ≤ R ∧ ‖fderiv ℝ (fderiv ℝ F.symm) y‖ ≤ R) →
      ∀ w : Cartesian → Cartesian, ContDiff ℝ 1 w →
      MemLp w 2 (volume.restrict U) → MemLp (fderiv ℝ w) 2 (volume.restrict U) →
      MemLp (pushVelocity F w) 2 (volume.restrict (F '' U)) ∧
      MemLp (fderiv ℝ (pushVelocity F w)) 2 (volume.restrict (F '' U)) ∧
      ((∫ y in F '' U, ‖pushVelocity F w y‖ ^ 2) +
        (∫ y in F '' U, ‖fderiv ℝ (pushVelocity F w) y‖ ^ 2)) ≤
        C * ((∫ x in U, ‖w x‖ ^ 2) + (∫ x in U, ‖fderiv ℝ w x‖ ^ 2)) := by
  obtain ⟨j, hj, M, hM, hBounds⟩ := exists_uniform_piola_coefficients R hR
  have hC₀ : 0 ≤ M ^ 2 / j := div_nonneg (sq_nonneg _) hj.le
  have hC₁ : 0 ≤ 2 * M ^ 5 := mul_nonneg (by norm_num) (pow_nonneg hM _)
  refine ⟨M ^ 2 / j + 2 * M ^ 5, add_nonneg hC₀ hC₁, ?_⟩
  intro F U hU hF hI hForward hInverse w hw hw₂ hDw₂
  have hF₁ : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hI₁ : ContDiff ℝ 1 F.symm := hI.of_le (by norm_num)
  have hA := contDiff_coefficient F hF hI₁
  have h := hBounds F U hF hI hForward hInverse
  obtain ⟨hVel, hVelBound⟩ := pushVelocity_L2 F hF₁ hU hw.continuous.measurable hw₂ hj hM
    (fun x hx => (h x hx).1) (fun x hx => (h x hx).2.2.1)
  obtain ⟨hGrad, hGradBound⟩ := pushVelocity_gradient_L2 F hF₁ hU
    (fun x _ => hw.differentiable one_ne_zero x)
    (fun x _ => hA.differentiable one_ne_zero x) (fun x _ => hI₁.differentiable one_ne_zero (F x))
    hw₂ hDw₂ hM (fun x hx => (h x hx).2.1) (fun x hx => (h x hx).2.2.2.1)
    (fun x hx => (h x hx).2.2.2.2.1) (fun x hx => (h x hx).2.2.2.2.2)
  have hwInt := (memLp_two_iff_integrable_sq_norm hw₂.aestronglyMeasurable).mp hw₂
  have hDwInt := (memLp_two_iff_integrable_sq_norm hDw₂.aestronglyMeasurable).mp hDw₂
  rw [integral_add hDwInt hwInt, add_comm (∫ x in U, ‖fderiv ℝ w x‖ ^ 2)] at hGradBound
  refine ⟨hVel, hGrad, (add_le_add hVelBound hGradBound).trans ?_⟩
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)) hC₀) le_rfl

end DropFormation.Manuscript.AppB.Lemma01UniformPiola
