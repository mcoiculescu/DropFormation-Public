import DropFormation.Manuscript.AppA.Lemma02LocalCapTest
import DropFormation.Manuscript.AppA.Lemma02LocalPiolaTest
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
Common bounds for the local Piola coefficient and its derivative. The
coefficient calculation from Appendix B uses the reciprocal Jacobian on
the open source and target of the local chart.
-/

open ContinuousLinearMap

namespace DropFormation.Manuscript.AppA.Lemma02LocalPiolaUniform

open Lemma02LocalCapTest Lemma02LocalChartJacobian Lemma02LocalPiolaTest

set_option maxHeartbeats 1100000 in
/-- Uniform first and second derivative bounds for a local chart and its
inverse control all coefficients in the local Piola energy estimate. -/
theorem exists_uniform_localPiola_bounds (R : ℝ) (hR : 0 ≤ R) :
    ∃ M ≥ 0, ∀ (F : OpenPartialHomeomorph Cartesian Cartesian),
      ContDiffOn ℝ 2 F F.source → ContDiffOn ℝ 2 F.symm F.target →
      (∀ x ∈ F.source, ‖fderiv ℝ F x‖ ≤ R ∧ ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ R) →
      (∀ y ∈ F.target, ‖fderiv ℝ F.symm y‖ ≤ R ∧ ‖fderiv ℝ (fderiv ℝ F.symm) y‖ ≤ R) →
      ∀ x ∈ F.source, localJacobian F x ≤ M ∧ ‖localPiolaCoefficient F x‖ ≤ M ∧
        ‖fderiv ℝ (localPiolaCoefficient F) x‖ ≤ M ∧ ‖fderiv ℝ F.symm (F x)‖ ≤ M := by
  obtain ⟨J, hJ, hJBounds⟩ := exists_uniform_localJacobian_bounds R hR
  let D := J * R + J ^ 2 * (J * R) * R
  let M := J + R + J * R + D
  have hJR : 0 ≤ J * R := mul_nonneg hJ.le hR
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨M, ?_, ?_⟩
  · dsimp only [M]
    linarith only [hJ.le, hR, hJR, hD]
  intro F hF hI hForward hInverse x hx
  have hF₁ : ContDiffOn ℝ 1 F F.source := hF.of_le (by norm_num)
  have hI₁ : ContDiffOn ℝ 1 F.symm F.target := hI.of_le (by norm_num)
  have hFsymm : ContDiffOn ℝ 1 F.symm.symm F.symm.target := hF₁
  have hx' : F x ∈ F.target := F.map_source hx
  have hForwardAt := hForward x hx
  have hInverseAt := hInverse (F x) hx'
  have hPos := localJacobian_pos F hF₁ hI₁ hx
  have hForwardJ := hJBounds F hF hI₁ x hx hForwardAt.1 hForwardAt.2
  have hInverseJ := (hJBounds F.symm hI hFsymm (F x) hx' hInverseAt.1 hInverseAt.2).1
  have hInvEq : (localJacobian F x)⁻¹ = localJacobian F.symm (F x) := by
    apply mul_left_cancel₀ hPos.ne'
    rw [mul_inv_cancel₀ hPos.ne', localJacobian_mul_symm F hF₁ hI₁ hx]
  have hInvBound : (localJacobian F x)⁻¹ ≤ J := by
    rw [hInvEq]
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hInverseJ)
  have hJac : localJacobian F x ≤ J :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hForwardJ.1)
  have hCoeff : ‖localPiolaCoefficient F x‖ ≤ J * R := by
    rw [localPiolaCoefficient, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hPos.le)]
    exact mul_le_mul hInvBound hForwardAt.1 (norm_nonneg _) hJ.le
  let JInv := fun y => (localJacobian F y)⁻¹
  have hJAt : ContDiffAt ℝ 1 (localJacobian F) x :=
    ((contDiffOn_localJacobian F hF hI₁) x hx).contDiffAt (F.open_source.mem_nhds hx)
  have hJacInv : HasFDerivAt JInv
      (-((localJacobian F x) ^ 2)⁻¹ • fderiv ℝ (localJacobian F) x) x :=
    (hasDerivAt_inv hPos.ne').comp_hasFDerivAt x (hJAt.differentiableAt one_ne_zero).hasFDerivAt
  have hDInv : ‖fderiv ℝ JInv x‖ ≤ J ^ 2 * (J * R) := by
    rw [hJacInv.fderiv, norm_smul, Real.norm_eq_abs, abs_neg, ← inv_pow, abs_pow,
      abs_of_pos (inv_pos.mpr hPos)]
    exact mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hPos.le) hInvBound 2) hForwardJ.2
      (norm_nonneg _) (sq_nonneg J)
  have hFAt : ContDiffAt ℝ 2 F x := (hF x hx).contDiffAt (F.open_source.mem_nhds hx)
  have hDFAt : ContDiffAt ℝ 1 (fderiv ℝ F) x := hFAt.fderiv_right (by norm_num)
  have hDCoeff : ‖fderiv ℝ (localPiolaCoefficient F) x‖ ≤ D := by
    have hCalc := hJacInv.smul (hDFAt.differentiableAt one_ne_zero).hasFDerivAt
    rw [← hJacInv.fderiv] at hCalc
    change HasFDerivAt (localPiolaCoefficient F) _ x at hCalc
    rw [hCalc.fderiv]
    refine (norm_add_le (JInv x • fderiv ℝ (fderiv ℝ F) x)
      ((fderiv ℝ JInv x).smulRight (fderiv ℝ F x))).trans ?_
    have hFirst : ‖JInv x • fderiv ℝ (fderiv ℝ F) x‖ ≤ J * R := by
      refine (opNorm_smul_le (JInv x) (fderiv ℝ (fderiv ℝ F) x)).trans ?_
      rw [show JInv x = (localJacobian F x)⁻¹ from rfl, Real.norm_of_nonneg (inv_nonneg.mpr hPos.le)]
      exact mul_le_mul hInvBound hForwardAt.2 (norm_nonneg _) hJ.le
    rw [norm_smulRight_apply]
    exact add_le_add hFirst
      (mul_le_mul hDInv hForwardAt.1 (norm_nonneg _) (mul_nonneg (sq_nonneg J) hJR))
  have hJM : J ≤ M := by dsimp only [M]; linarith only [hR, hJR, hD]
  have hRM : R ≤ M := by dsimp only [M]; linarith only [hJ.le, hJR, hD]
  have hCM : J * R ≤ M := by dsimp only [M]; linarith only [hJ.le, hR, hD]
  have hDM : D ≤ M := by dsimp only [M]; linarith only [hJ.le, hR, hJR]
  exact ⟨hJac.trans hJM, hCoeff.trans hCM, hDCoeff.trans hDM, hInverseAt.1.trans hRM⟩

end DropFormation.Manuscript.AppA.Lemma02LocalPiolaUniform
