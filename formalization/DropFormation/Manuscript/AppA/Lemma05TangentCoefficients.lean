import DropFormation.Manuscript.AppA.Lemma05TangentJacobian
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Sup-norm smoothness of the cutoff translation coefficients

Restriction to a compact cap puts the Jacobian and inverse Jacobian in the
Banach algebra of continuous operator-valued functions. The determinant gives
the scalar volume coefficient on the same parameter neighborhood.
-/

open scoped ContDiff

namespace DropFormation.Manuscript.AppA.Lemma05TangentCoefficients

open Lemma05NormalShear Lemma05TangentJacobian

noncomputable section

variable {K : Set Cartesian}

/-- The restriction of the smooth cutoff's derivative to the cap. -/
def cutoffRowOnCap (K : Set Cartesian) {ζ : Cartesian → ℝ} (hζ : ContDiff ℝ ∞ ζ) :
    C(K, Cartesian →L[ℝ] ℝ) :=
  ⟨fun x => fderiv ℝ ζ x,
    (hζ.fderiv_right (m := ∞) (by simp)).continuous.comp continuous_subtype_val⟩

@[simp] theorem cutoffRowOnCap_apply {ζ : Cartesian → ℝ} (hζ : ContDiff ℝ ∞ ζ) (x : K) :
    cutoffRowOnCap K hζ x = fderiv ℝ ζ x := rfl

/-- The rank-one part of the cutoff translation differential as a continuous field. -/
def rankOneOnCap (i : Fin 3) (ℓ : C(K, Cartesian →L[ℝ] ℝ)) :
    C(K, Cartesian →L[ℝ] Cartesian) :=
  ⟨fun x => (ℓ x).smulRight (axis i),
    isBoundedBilinearMap_smulRight.continuous.comp₂ ℓ.continuous continuous_const⟩

/-- The Jacobian field of the cutoff translation. -/
def jacobianOnCap (i : Fin 3) (ℓ : C(K, Cartesian →L[ℝ] ℝ)) (t : ℝ) :
    C(K, Cartesian →L[ℝ] Cartesian) :=
  1 + t • rankOneOnCap i ℓ

theorem jacobianOnCap_apply (i : Fin 3) (ℓ : C(K, Cartesian →L[ℝ] ℝ)) (t : ℝ) (x : K) :
    jacobianOnCap i ℓ t x = cutoffDifferential i t (ℓ x) := by
  apply ContinuousLinearMap.ext
  intro v
  change v + t • (ℓ x v • axis i) = cutoffDifferential i t (ℓ x) v
  rw [cutoffDifferential_apply, smul_smul]

/-- The field evaluates to the derivative of the actual cutoff translation at every cap point. -/
theorem jacobianOnCap_eq_fderiv (i : Fin 3) {ζ : Cartesian → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (t : ℝ) (x : K) :
    jacobianOnCap i (cutoffRowOnCap K hζ) t x =
      fderiv ℝ (fun y => y + (t * ζ y) • axis i) x := by
  rw [jacobianOnCap_apply, cutoffRowOnCap_apply,
    (hasFDerivAt_cutoffDifferential i t (hζ.differentiable (by simp) x)).fderiv]

/-- The signed determinant regarded as a field on the cap. -/
def determinantOnCap (i : Fin 3) (ℓ : C(K, Cartesian →L[ℝ] ℝ)) (t : ℝ) : C(K, ℝ) :=
  1 + t • (⟨fun x => ℓ x (axis i), ℓ.continuous.clm_apply continuous_const⟩ : C(K, ℝ))

theorem determinantOnCap_apply (i : Fin 3) (ℓ : C(K, Cartesian →L[ℝ] ℝ)) (t : ℝ) (x : K) :
    determinantOnCap i ℓ t x = cutoffDetFactor i t (ℓ x) := rfl

/-- The determinant field evaluates to the signed determinant of the Jacobian field. -/
theorem determinantOnCap_eq_det (i : Fin 3) (ℓ : C(K, Cartesian →L[ℝ] ℝ)) (t : ℝ) (x : K) :
    determinantOnCap i ℓ t x = (jacobianOnCap i ℓ t x).det := by
  rw [jacobianOnCap_apply, det_cutoffDifferential, determinantOnCap_apply]

/-- The inverse is taken in the algebra of continuous operator fields on the cap. -/
def inverseJacobianOnCap (i : Fin 3) (ℓ : C(K, Cartesian →L[ℝ] ℝ)) (t : ℝ) :
    C(K, Cartesian →L[ℝ] Cartesian) :=
  Ring.inverse (jacobianOnCap i ℓ t)

variable [CompactSpace K]

/-- An open parameter neighborhood on which the perturbation has sup norm less than one. -/
def cutoffParameters (i : Fin 3) (ℓ : C(K, Cartesian →L[ℝ] ℝ)) : Set ℝ :=
  {t | ‖t • rankOneOnCap i ℓ‖ < 1}

theorem isOpen_cutoffParameters (i : Fin 3) (ℓ : C(K, Cartesian →L[ℝ] ℝ)) :
    IsOpen (cutoffParameters i ℓ) := by
  have hCont : Continuous fun t : ℝ => t • rankOneOnCap i ℓ :=
    (continuous_id (X := ℝ)).smul (continuous_const (y := rankOneOnCap i ℓ))
  exact isOpen_lt ((continuous_norm (E := C(K, Cartesian →L[ℝ] Cartesian))).comp hCont) continuous_const

@[simp] theorem zero_mem_cutoffParameters (i : Fin 3) (ℓ : C(K, Cartesian →L[ℝ] ℝ)) :
    0 ∈ cutoffParameters i ℓ := by
  change ‖(0 : ℝ) • rankOneOnCap i ℓ‖ < 1
  rw [ContinuousMap.norm_lt_iff ((0 : ℝ) • rankOneOnCap i ℓ) zero_lt_one]
  intro x
  change ‖(0 : ℝ) • ((rankOneOnCap i ℓ) x)‖ < 1
  rw [zero_smul ℝ ((rankOneOnCap i ℓ) x), norm_zero]
  norm_num

/-- The affine Jacobian depends smoothly on the parameter in the sup norm. -/
theorem contDiff_jacobianOnCap (i : Fin 3) (ℓ : C(K, Cartesian →L[ℝ] ℝ)) :
    ContDiff ℝ ∞ (jacobianOnCap i ℓ) :=
  (contDiff_const (c := (1 : C(K, Cartesian →L[ℝ] Cartesian)))).add
    ((contDiff_id (𝕜 := ℝ) (E := ℝ)).smul (contDiff_const (c := rankOneOnCap i ℓ)))

/-- The scalar volume coefficient depends smoothly on the parameter in the sup norm. -/
theorem contDiff_determinantOnCap (i : Fin 3) (ℓ : C(K, Cartesian →L[ℝ] ℝ)) :
    ContDiff ℝ ∞ (determinantOnCap i ℓ) :=
  (contDiff_const (c := (1 : C(K, ℝ)))).add
    ((contDiff_id (𝕜 := ℝ) (E := ℝ)).smul
      (contDiff_const (c := (⟨fun x => ℓ x (axis i), ℓ.continuous.clm_apply continuous_const⟩ : C(K, ℝ)))))

/-- The Jacobian is a unit in the algebra of continuous coefficient fields. -/
theorem isUnit_jacobianOnCap (i : Fin 3) (ℓ : C(K, Cartesian →L[ℝ] ℝ)) {t : ℝ}
    (ht : t ∈ cutoffParameters i ℓ) : IsUnit (jacobianOnCap i ℓ t) := by
  have hsmall : ‖t • rankOneOnCap i ℓ‖ < 1 := ht
  have hnorm : ‖-(t • rankOneOnCap i ℓ)‖ < 1 :=
    (norm_neg (t • rankOneOnCap i ℓ)).trans_lt hsmall
  rw [jacobianOnCap, ← sub_neg_eq_add]
  exact isUnit_one_sub_of_norm_lt_one (R := C(K, Cartesian →L[ℝ] Cartesian)) hnorm

/-- The sup-norm smallness condition ensures the signed volume factor is positive everywhere. -/
theorem determinantOnCap_pos (i : Fin 3) (ℓ : C(K, Cartesian →L[ℝ] ℝ)) {t : ℝ}
    (ht : t ∈ cutoffParameters i ℓ) (x : K) : 0 < determinantOnCap i ℓ t x := by
  have hAxis : ‖axis i‖ = 1 := by simp [axis, PiLp.norm_single]
  have hEval : ‖(t • rankOneOnCap i ℓ) x (axis i)‖ = |t * ℓ x (axis i)| := by
    change ‖t • (ℓ x (axis i) • axis i)‖ = _
    rw [smul_smul, norm_smul, hAxis, mul_one, Real.norm_eq_abs]
  rw [determinantOnCap_apply]
  apply cutoffDetFactor_pos
  calc
    |t * ℓ x (axis i)| = ‖(t • rankOneOnCap i ℓ) x (axis i)‖ := hEval.symm
    _ ≤ ‖(t • rankOneOnCap i ℓ) x‖ * ‖axis i‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖(t • rankOneOnCap i ℓ) x‖ := by rw [hAxis, mul_one]
    _ ≤ ‖t • rankOneOnCap i ℓ‖ := ContinuousMap.norm_coe_le_norm _ _
    _ < 1 := ht

/-- On the small parameter neighborhood the determinant field is the volume factor. -/
theorem determinantOnCap_eq_abs_det (i : Fin 3) (ℓ : C(K, Cartesian →L[ℝ] ℝ)) {t : ℝ}
    (ht : t ∈ cutoffParameters i ℓ) (x : K) :
    determinantOnCap i ℓ t x = |(jacobianOnCap i ℓ t x).det| := by
  rw [← determinantOnCap_eq_det, abs_of_pos (determinantOnCap_pos i ℓ ht x)]

/-- Inversion in the Banach algebra gives joint control in the spatial sup norm. -/
theorem contDiffAt_inverseJacobianOnCap (i : Fin 3) (ℓ : C(K, Cartesian →L[ℝ] ℝ)) {t : ℝ}
    (ht : t ∈ cutoffParameters i ℓ) : ContDiffAt ℝ ∞ (inverseJacobianOnCap i ℓ) t := by
  obtain ⟨e, he⟩ := isUnit_jacobianOnCap i ℓ ht
  have hInv : ContDiffAt ℝ ∞ Ring.inverse (jacobianOnCap i ℓ t) := by
    rw [← he]
    exact contDiffAt_ringInverse (𝕜 := ℝ) (R := C(K, Cartesian →L[ℝ] Cartesian)) e
  exact hInv.comp t (contDiff_jacobianOnCap i ℓ).contDiffAt

theorem contDiffOn_inverseJacobianOnCap (i : Fin 3) (ℓ : C(K, Cartesian →L[ℝ] ℝ)) :
    ContDiffOn ℝ ∞ (inverseJacobianOnCap i ℓ) (cutoffParameters i ℓ) :=
  fun _ ht => (contDiffAt_inverseJacobianOnCap i ℓ ht).contDiffWithinAt

/-- Evaluating the Banach algebra inverse gives the explicit inverse differential. -/
theorem inverseJacobianOnCap_apply (i : Fin 3) (ℓ : C(K, Cartesian →L[ℝ] ℝ)) {t : ℝ}
    (ht : t ∈ cutoffParameters i ℓ) (x : K) :
    inverseJacobianOnCap i ℓ t x = cutoffInverseDifferential i t (ℓ x) := by
  have hLeft := congrArg (fun F : C(K, Cartesian →L[ℝ] Cartesian) => F x)
    (Ring.inverse_mul_cancel (jacobianOnCap i ℓ t) (isUnit_jacobianOnCap i ℓ ht))
  change (inverseJacobianOnCap i ℓ t x).comp (jacobianOnCap i ℓ t x) =
    ContinuousLinearMap.id ℝ Cartesian at hLeft
  rw [jacobianOnCap_apply] at hLeft
  have hNonzero : cutoffDetFactor i t (ℓ x) ≠ 0 :=
    (determinantOnCap_pos i ℓ ht x).ne'
  have hRight := cutoffDifferential_comp_inverse i t (ℓ x) hNonzero
  calc
    _ = (inverseJacobianOnCap i ℓ t x).comp
        ((cutoffDifferential i t (ℓ x)).comp (cutoffInverseDifferential i t (ℓ x))) := by
      rw [hRight, ContinuousLinearMap.comp_id]
    _ = _ := by
      rw [← ContinuousLinearMap.comp_assoc, hLeft, ContinuousLinearMap.id_comp]

end
end DropFormation.Manuscript.AppA.Lemma05TangentCoefficients
