import DropFormation.Manuscript.AppB.Lemma01OrthogonalAction
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averaging the vector data and tests in Lemma B.1

The averaged field is rotation-equivariant and invariant under pullback
by reflection. Supremum and Hölder bounds are preserved by the average.
-/

namespace DropFormation.Manuscript.AppB.Lemma01VectorAverage

open MeasureTheory Set Lemma01OrthogonalAction
open ScreenedPressureSlab (unitSlab)
open scoped InnerProductSpace

noncomputable section

def vectorPull (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (f : Cartesian → Cartesian) (x : Cartesian) :
    Cartesian := A.symm (f (A x))

def rotationAverage (f : Cartesian → Cartesian) (x : Cartesian) : Cartesian :=
  ∫ θ : Real.Angle, vectorPull (rotation θ) f x ∂angleHaar

def orthogonalAverage (f : Cartesian → Cartesian) (x : Cartesian) : Cartesian :=
  (1 / 2 : ℝ) • (rotationAverage f x + reflection (rotationAverage f (reflection x)))

private theorem rotation_pull_translate (f : Cartesian → Cartesian) (θ φ : Real.Angle)
    (x : Cartesian) :
    vectorPull (rotation θ) f (rotation φ x) = rotation φ (vectorPull (rotation (θ + φ)) f x) := by
  rw [vectorPull, vectorPull, rotation_symm, rotation_symm, ← rotation_add θ φ x,
    ← rotation_add φ (-(θ + φ)) (f (rotation (θ + φ) x))]
  rw [show φ + -(θ + φ) = -θ by abel]

/-- Rotations act equivariantly on the angular average. -/
theorem rotationAverage_rotation (f : Cartesian → Cartesian) (φ : Real.Angle) (x : Cartesian) :
    rotationAverage f (rotation φ x) = rotation φ (rotationAverage f x) := by
  let g (θ : Real.Angle) := vectorPull (rotation θ) f x
  calc
    _ = ∫ θ : Real.Angle, rotation φ (g (θ + φ)) ∂angleHaar := by
      unfold rotationAverage
      exact integral_congr_ae (.of_forall fun θ => rotation_pull_translate f θ φ x)
    _ = rotation φ (∫ θ : Real.Angle, g (θ + φ) ∂angleHaar) :=
      (rotation φ).toLinearIsometry.integral_comp_comm _
    _ = _ := congrArg (rotation φ) (integral_add_right_eq_self (μ := angleHaar) g φ)

theorem orthogonalAverage_rotation (f : Cartesian → Cartesian) (φ : Real.Angle) (x : Cartesian) :
    orthogonalAverage f (rotation φ x) = rotation φ (orthogonalAverage f x) := by
  simp only [orthogonalAverage, rotationAverage_rotation, reflection_rotation,
    neg_neg, map_smul, map_add]

theorem orthogonalAverage_reflection (f : Cartesian → Cartesian) (x : Cartesian) :
    orthogonalAverage f (reflection x) = reflection (orthogonalAverage f x) := by
  simp only [orthogonalAverage, map_smul, map_add, reflection_involution, add_comm]

theorem orthogonalAverage_axisymmetric (f : Cartesian → Cartesian) (D : Set Cartesian) :
    CartesianAxisymmetricOn D (orthogonalAverage f) := by
  intro x _ θ
  simpa only [rotation_real] using orthogonalAverage_rotation f (θ : Real.Angle) x

/-- Invariance under a meridian reflection and all rotations eliminates the swirl. -/
theorem no_swirl_of_equivariant {v : Cartesian → Cartesian}
    (hRot : ∀ (θ : Real.Angle) (x : Cartesian), v (rotation θ x) = rotation θ (v x))
    (hRef : ∀ x : Cartesian, v (reflection x) = reflection (v x)) (x : Cartesian) :
    -x 1 * v x 0 + x 0 * v x 1 = 0 := by
  let r := ‖ScreenedPressureSlab.transversePart x‖
  let m := meridianPoint r (x 2)
  obtain ⟨θ, hθ⟩ := exists_rotateCartesian_meridian (ScreenedPressureSlab.transversePart x) (x 2)
  have hVec : (WithLp.toLp 2 ![ScreenedPressureSlab.transversePart x 0,
      ScreenedPressureSlab.transversePart x 1, x 2] : Cartesian) = x := by
    ext i
    fin_cases i <;> rfl
  have hxR : rotation (θ : Real.Angle) m = x := (rotation_real θ m).trans (hθ.trans hVec)
  have hmRef : reflection m = m := by simp [reflection_apply, m, meridianPoint]
  have hZero : v m 1 = 0 := by
    have h := congrArg (fun y : Cartesian => y 1) (hRef m)
    rw [hmRef] at h
    have hEq : v m 1 = -v m 1 := h
    linarith only [hEq]
  rw [← hxR, hRot, rotation_apply, rotation_apply]
  change -(Real.sin θ * m 0 + Real.cos θ * m 1) * (Real.cos θ * v m 0 - Real.sin θ * v m 1) +
    (Real.cos θ * m 0 - Real.sin θ * m 1) * (Real.sin θ * v m 0 + Real.cos θ * v m 1) = 0
  rw [show m 1 = 0 from rfl, hZero]
  ring

theorem orthogonalAverage_swirlFree (f : Cartesian → Cartesian) (x : Cartesian) :
    -x 1 * orthogonalAverage f x 0 + x 0 * orthogonalAverage f x 1 = 0 :=
  no_swirl_of_equivariant (orthogonalAverage_rotation f) (orthogonalAverage_reflection f) x

private theorem norm_rotationAverage_le {h : ℝ → ℝ} {a C : ℝ} {f : Cartesian → Cartesian}
    (hF : ∀ y ∈ unitSlab h a, ‖f y‖ ≤ C) {x : Cartesian} (hx : x ∈ unitSlab h a) :
    ‖rotationAverage f x‖ ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := angleHaar)
    (f := fun θ => vectorPull (rotation θ) f x)
    (.of_forall fun θ => by
      rw [vectorPull, (rotation θ).symm.norm_map]
      exact hF _ ((rotation_mem_unitSlab θ h a x).mpr hx))
  simpa only [rotationAverage, probReal_univ, mul_one] using h

theorem norm_orthogonalAverage_le {h : ℝ → ℝ} {a C : ℝ} {f : Cartesian → Cartesian}
    (hF : ∀ y ∈ unitSlab h a, ‖f y‖ ≤ C) {x : Cartesian} (hx : x ∈ unitSlab h a) :
    ‖orthogonalAverage f x‖ ≤ C := by
  have hxRef := (reflection_mem_unitSlab h a x).mpr hx
  have hA := norm_rotationAverage_le hF hx
  have hB := norm_rotationAverage_le hF hxRef
  have h := norm_add_le (rotationAverage f x) (reflection (rotationAverage f (reflection x)))
  rw [reflection.norm_map] at h
  rw [orthogonalAverage, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  linarith only [h, hA, hB]

private theorem norm_rotationAverage_sub_le {h : ℝ → ℝ} {a C β : ℝ} {f : Cartesian → Cartesian}
    (hI : ∀ x ∈ unitSlab h a, Integrable (fun θ => vectorPull (rotation θ) f x) angleHaar)
    (hF : ∀ x ∈ unitSlab h a, ∀ y ∈ unitSlab h a, ‖f x - f y‖ ≤ C * dist x y ^ β)
    {x y : Cartesian} (hx : x ∈ unitSlab h a) (hy : y ∈ unitSlab h a) :
    ‖rotationAverage f x - rotationAverage f y‖ ≤ C * dist x y ^ β := by
  unfold rotationAverage
  rw [← integral_sub (hI x hx) (hI y hy)]
  have h := norm_integral_le_of_norm_le_const (μ := angleHaar)
    (f := fun θ => vectorPull (rotation θ) f x - vectorPull (rotation θ) f y)
    (.of_forall fun θ => by
      rw [vectorPull, vectorPull, ← map_sub, (rotation θ).symm.norm_map]
      have hR := hF _ ((rotation_mem_unitSlab θ h a x).mpr hx)
        _ ((rotation_mem_unitSlab θ h a y).mpr hy)
      rwa [(rotation θ).isometry.dist_eq] at hR)
  simpa only [probReal_univ, mul_one] using h

theorem norm_orthogonalAverage_sub_le {h : ℝ → ℝ} {a C β : ℝ} {f : Cartesian → Cartesian}
    (hI : ∀ x ∈ unitSlab h a, Integrable (fun θ => vectorPull (rotation θ) f x) angleHaar)
    (hF : ∀ x ∈ unitSlab h a, ∀ y ∈ unitSlab h a, ‖f x - f y‖ ≤ C * dist x y ^ β)
    {x y : Cartesian} (hx : x ∈ unitSlab h a) (hy : y ∈ unitSlab h a) :
    ‖orthogonalAverage f x - orthogonalAverage f y‖ ≤ C * dist x y ^ β := by
  have hA := norm_rotationAverage_sub_le hI hF hx hy
  have hB := norm_rotationAverage_sub_le hI hF ((reflection_mem_unitSlab h a x).mpr hx)
    ((reflection_mem_unitSlab h a y).mpr hy)
  rw [reflection.isometry.dist_eq] at hB
  have h := norm_add_le (rotationAverage f x - rotationAverage f y)
    (reflection (rotationAverage f (reflection x) - rotationAverage f (reflection y)))
  rw [reflection.norm_map] at h
  simp only [orthogonalAverage, ← smul_sub, add_sub_add_comm, ← map_sub, norm_smul,
    Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  linarith only [h, hA, hB]

end

end DropFormation.Manuscript.AppB.Lemma01VectorAverage
