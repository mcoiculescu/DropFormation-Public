import DropFormation.Manuscript.AppA.Lemma05NormalShear
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Jacobian formulas for the cutoff translations in Lemma A.5

For the cutoff translation along a Cartesian axis, the Jacobian is a rank-one
update of the identity. Its inverse matrix and volume factor are given by
explicit formulas in the parameter and cutoff derivative.
-/

open scoped ContDiff

namespace DropFormation.Manuscript.AppA.Lemma05TangentJacobian

open Lemma05NormalShear

noncomputable section

/-- The derivative of the cutoff translation, with cutoff derivative `ℓ`. -/
def cutoffDifferential (i : Fin 3) (t : ℝ) (ℓ : Cartesian →L[ℝ] ℝ) :
    Cartesian →L[ℝ] Cartesian :=
  ContinuousLinearMap.id ℝ Cartesian + (t • ℓ).smulRight (axis i)

/-- The determinant of the rank-one update of the identity. -/
def cutoffDetFactor (i : Fin 3) (t : ℝ) (ℓ : Cartesian →L[ℝ] ℝ) : ℝ :=
  1 + t * ℓ (axis i)

/-- The rank-one inverse when the determinant is nonzero. -/
def cutoffInverseDifferential (i : Fin 3) (t : ℝ) (ℓ : Cartesian →L[ℝ] ℝ) :
    Cartesian →L[ℝ] Cartesian :=
  ContinuousLinearMap.id ℝ Cartesian - ((t / cutoffDetFactor i t ℓ) • ℓ).smulRight (axis i)

theorem cutoffDifferential_apply (i : Fin 3) (t : ℝ) (ℓ : Cartesian →L[ℝ] ℝ)
    (v : Cartesian) :
    cutoffDifferential i t ℓ v = v + (t * ℓ v) • axis i := by
  simp only [cutoffDifferential, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]

theorem cutoffInverseDifferential_apply (i : Fin 3) (t : ℝ) (ℓ : Cartesian →L[ℝ] ℝ)
    (v : Cartesian) :
    cutoffInverseDifferential i t ℓ v =
      v - (t / cutoffDetFactor i t ℓ * ℓ v) • axis i := by
  simp only [cutoffInverseDifferential, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]

/-- Differentiation gives the cutoff translation's actual Cartesian Jacobian. -/
theorem hasFDerivAt_cutoffDifferential (i : Fin 3) (t : ℝ) {ζ : Cartesian → ℝ} {x : Cartesian}
    (hζ : DifferentiableAt ℝ ζ x) :
    HasFDerivAt (fun y => y + (t * ζ y) • axis i) (cutoffDifferential i t (fderiv ℝ ζ x)) x := by
  exact (hasFDerivAt_id x).add ((hζ.hasFDerivAt.const_smul t).smul_const (axis i))

/-- The explicit inverse is a right inverse of the cutoff differential. -/
theorem cutoffDifferential_comp_inverse (i : Fin 3) (t : ℝ) (ℓ : Cartesian →L[ℝ] ℝ)
    (h : cutoffDetFactor i t ℓ ≠ 0) :
    (cutoffDifferential i t ℓ).comp (cutoffInverseDifferential i t ℓ) =
      ContinuousLinearMap.id ℝ Cartesian := by
  apply ContinuousLinearMap.ext
  intro v
  let c := t / cutoffDetFactor i t ℓ
  have hCoeff : t * (ℓ v - c * ℓ v * ℓ (axis i)) - c * ℓ v = 0 := by
    dsimp only [c]
    field_simp [h]
    simp [cutoffDetFactor]
  rw [ContinuousLinearMap.comp_apply, cutoffDifferential_apply i t ℓ (cutoffInverseDifferential i t ℓ v),
    cutoffInverseDifferential_apply i t ℓ v, ContinuousLinearMap.id_apply, map_sub, map_smul, smul_eq_mul]
  change (v - (c * ℓ v) • axis i) + (t * (ℓ v - c * ℓ v * ℓ (axis i))) • axis i = v
  rw [sub_add_eq_add_sub, add_sub_assoc, ← sub_smul, hCoeff, zero_smul, add_zero]

/-- The explicit inverse is a left inverse of the cutoff differential. -/
theorem cutoffInverseDifferential_comp_differential (i : Fin 3) (t : ℝ)
    (ℓ : Cartesian →L[ℝ] ℝ) (h : cutoffDetFactor i t ℓ ≠ 0) :
    (cutoffInverseDifferential i t ℓ).comp (cutoffDifferential i t ℓ) =
      ContinuousLinearMap.id ℝ Cartesian := by
  apply ContinuousLinearMap.ext
  intro v
  let c := t / cutoffDetFactor i t ℓ
  have hCoeff : t * ℓ v - c * (ℓ v + t * ℓ v * ℓ (axis i)) = 0 := by
    dsimp only [c]
    field_simp [h]
    simp [cutoffDetFactor]
  rw [ContinuousLinearMap.comp_apply, cutoffInverseDifferential_apply i t ℓ (cutoffDifferential i t ℓ v),
    cutoffDifferential_apply i t ℓ v, ContinuousLinearMap.id_apply, map_add, map_smul, smul_eq_mul]
  change (v + (t * ℓ v) • axis i) - (c * (ℓ v + t * ℓ v * ℓ (axis i))) • axis i = v
  rw [add_sub_assoc, ← sub_smul, hCoeff, zero_smul, add_zero]

/-- The determinant of the actual Cartesian continuous linear map. -/
theorem det_cutoffDifferential (i : Fin 3) (t : ℝ) (ℓ : Cartesian →L[ℝ] ℝ) :
    (cutoffDifferential i t ℓ).det = cutoffDetFactor i t ℓ := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let u : Fin 3 → ℝ := Pi.single i 1
  let v : Fin 3 → ℝ := fun j => t * ℓ (axis j)
  have hMatrix :
      LinearMap.toMatrix b b (cutoffDifferential i t ℓ).toLinearMap =
        1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v := by
    apply Matrix.ext
    intro r s
    rw [LinearMap.toMatrix_apply, ← Matrix.vecMulVec_eq Unit]
    simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe,
      Matrix.add_apply, Matrix.vecMulVec_apply]
    change (cutoffDifferential i t ℓ (axis s)) r = (1 : Matrix (Fin 3) (Fin 3) ℝ) r s + u r * v s
    have hs : axis s r = (1 : Matrix (Fin 3) (Fin 3) ℝ) r s := by
      simp [axis, Matrix.one_apply]
    have hi : axis i r = u r := rfl
    simp only [cutoffDifferential_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hs, hi, v]
    rw [mul_comm (t * ℓ (axis s))]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, hMatrix,
    Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Unit)]
  simp only [u, dotProduct_single_one, v, cutoffDetFactor]

/-- The volume factor is positive whenever the rank-one scalar perturbation is less than one. -/
theorem cutoffDetFactor_pos (i : Fin 3) (t : ℝ) (ℓ : Cartesian →L[ℝ] ℝ)
    (h : |t * ℓ (axis i)| < 1) : 0 < cutoffDetFactor i t ℓ := by
  unfold cutoffDetFactor
  linarith only [(abs_lt.mp h).1]

/-- Smoothness in the parameter and spatial point of the derivative of the cutoff. -/
private theorem contDiff_cutoffRow {ζ : Cartesian → ℝ} (hζ : ContDiff ℝ ∞ ζ) :
    ContDiff ℝ ∞ (fun q : ℝ × Cartesian => fderiv ℝ ζ q.2) :=
  (hζ.fderiv_right (by simp : ∞ + 1 ≤ ∞)).snd'

/-- The full cutoff Jacobian varies smoothly in the parameter and spatial point. -/
theorem contDiff_cutoffDifferential (i : Fin 3) {ζ : Cartesian → ℝ} (hζ : ContDiff ℝ ∞ ζ) :
    ContDiff ℝ ∞ (fun q : ℝ × Cartesian => cutoffDifferential i q.1 (fderiv ℝ ζ q.2)) :=
  contDiff_const.add ((contDiff_fst.smul (contDiff_cutoffRow hζ)).smulRight contDiff_const)

/-- The signed determinant is jointly smooth on the entire parameter space. -/
theorem contDiff_cutoffDetFactor (i : Fin 3) {ζ : Cartesian → ℝ} (hζ : ContDiff ℝ ∞ ζ) :
    ContDiff ℝ ∞ (fun q : ℝ × Cartesian => cutoffDetFactor i q.1 (fderiv ℝ ζ q.2)) :=
  contDiff_const.add (contDiff_fst.mul ((contDiff_cutoffRow hζ).clm_apply contDiff_const))

/-- The inverse Jacobian is jointly smooth where the determinant is nonzero. -/
theorem contDiffAt_cutoffInverseDifferential (i : Fin 3) {ζ : Cartesian → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) {q : ℝ × Cartesian}
    (h : cutoffDetFactor i q.1 (fderiv ℝ ζ q.2) ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : ℝ × Cartesian =>
      cutoffInverseDifferential i y.1 (fderiv ℝ ζ y.2)) q := by
  have hRatio : ContDiffAt ℝ ∞
      (fun y : ℝ × Cartesian => y.1 / cutoffDetFactor i y.1 (fderiv ℝ ζ y.2)) q :=
    contDiffAt_fst.div (contDiff_cutoffDetFactor i hζ).contDiffAt h
  exact contDiffAt_const.sub
    ((hRatio.smul (contDiff_cutoffRow hζ).contDiffAt).smulRight contDiffAt_const)

theorem contDiffOn_cutoffInverseDifferential (i : Fin 3) {ζ : Cartesian → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Cartesian =>
      cutoffInverseDifferential i q.1 (fderiv ℝ ζ q.2))
      {q : ℝ × Cartesian | cutoffDetFactor i q.1 (fderiv ℝ ζ q.2) ≠ 0} :=
  fun _ h => (contDiffAt_cutoffInverseDifferential i hζ h).contDiffWithinAt

/-- The absolute Jacobian determinant is jointly smooth where it is nonzero. -/
theorem contDiffOn_abs_det_cutoffDifferential (i : Fin 3) {ζ : Cartesian → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Cartesian =>
      |(cutoffDifferential i q.1 (fderiv ℝ ζ q.2)).det|)
      {q : ℝ × Cartesian | cutoffDetFactor i q.1 (fderiv ℝ ζ q.2) ≠ 0} := by
  simp only [det_cutoffDifferential]
  exact (contDiff_cutoffDetFactor i hζ).contDiffOn.abs (fun _ h => h)

end
end DropFormation.Manuscript.AppA.Lemma05TangentJacobian
