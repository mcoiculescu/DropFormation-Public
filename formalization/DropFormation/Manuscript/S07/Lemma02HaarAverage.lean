import DropFormation.Manuscript.AppB.Lemma01OrthogonalAction
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Orthogonal averaging for Lemma 7.2

The rotation average is the Bochner integral over normalized angular Haar
measure. The meridian reflection supplies the other component of the
orthogonal group. The average is a contractive projection onto the vectors
fixed by both actions.
-/

namespace DropFormation.Manuscript.S07.Lemma02HaarAverage

open MeasureTheory
open DropFormation.Manuscript.AppB.Lemma01OrthogonalAction (angleHaar)
open scoped InnerProductSpace

noncomputable section

/-- An isometric angular action with continuous orbits. -/
structure AngularAction (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  rotation : Real.Angle → E →ₗᵢ[ℝ] E
  rotation_zero : ∀ u, rotation 0 u = u
  rotation_add : ∀ θ φ u, rotation (θ + φ) u = rotation θ (rotation φ u)
  continuous_orbit : ∀ u, Continuous (fun θ ↦ rotation θ u)

/-- The action of rotations and one meridian reflection. -/
structure OrthogonalAction (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    extends AngularAction E where
  reflection : E →ₗᵢ[ℝ] E
  reflection_involutive : ∀ u, reflection (reflection u) = u
  reflection_rotation : ∀ θ u, reflection (rotation θ u) = rotation (-θ) (reflection u)

private theorem integral_angle_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Real.Angle → E) :
    (∫ θ, f (-θ) ∂angleHaar) = ∫ θ, f θ ∂angleHaar := by
  let n : Real.Angle →+ Real.Angle := negAddMonoidHom
  have hn : MeasurePreserving n angleHaar angleHaar :=
    AddMonoidHom.measurePreserving (f := n) continuous_neg
      (fun θ ↦ ⟨-θ, neg_neg θ⟩) rfl
  exact hn.integral_comp (MeasurableEquiv.neg Real.Angle).measurableEmbedding f

section Angular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem integrable_rotationOrbit (A : AngularAction E) (u : E) :
    Integrable (fun θ ↦ A.rotation θ u) angleHaar :=
  (A.continuous_orbit u).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem norm_integral_rotationOrbit_le (A : AngularAction E) (u : E) :
    ‖∫ θ, A.rotation θ u ∂angleHaar‖ ≤ ‖u‖ := by
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := angleHaar)
      (ae_of_all angleHaar fun θ ↦ ((A.rotation θ).norm_map u).le)

/-- Integrate the angular orbit against the normalized Haar measure. -/
def angularAverage (A : AngularAction E) : E →L[ℝ] E := by
  let P : E →ₗ[ℝ] E :=
    { toFun := fun u ↦ ∫ θ, A.rotation θ u ∂angleHaar
      map_add' := fun u v ↦ by
        calc
          _ = ∫ θ, A.rotation θ u + A.rotation θ v ∂angleHaar :=
            integral_congr_ae (ae_of_all _ fun θ ↦ map_add (A.rotation θ) u v)
          _ = _ := integral_add (integrable_rotationOrbit A u) (integrable_rotationOrbit A v)
      map_smul' := fun c u ↦ by
        calc
          _ = ∫ θ, c • A.rotation θ u ∂angleHaar :=
            integral_congr_ae (ae_of_all _ fun θ ↦ map_smul (A.rotation θ) c u)
          _ = _ := integral_smul c _ }
  exact P.mkContinuous 1 fun u ↦ by
    change ‖∫ θ, A.rotation θ u ∂angleHaar‖ ≤ 1 * ‖u‖
    rw [one_mul]
    exact norm_integral_rotationOrbit_le A u

theorem angularAverage_apply (A : AngularAction E) (u : E) :
    angularAverage A u = ∫ θ, A.rotation θ u ∂angleHaar := rfl

theorem norm_angularAverage_apply_le (A : AngularAction E) (u : E) :
    ‖angularAverage A u‖ ≤ ‖u‖ :=
  norm_integral_rotationOrbit_le A u

theorem norm_angularAverage_le (A : AngularAction E) : ‖angularAverage A‖ ≤ 1 :=
  (angularAverage A).opNorm_le_bound zero_le_one fun u ↦ by
    simpa only [one_mul] using norm_angularAverage_apply_le A u

theorem rotation_angularAverage [CompleteSpace E] (A : AngularAction E) (φ : Real.Angle) (u : E) :
    A.rotation φ (angularAverage A u) = angularAverage A u := by
  let f := fun θ ↦ A.rotation θ u
  calc
    _ = ∫ θ, A.rotation φ (f θ) ∂angleHaar :=
      ((A.rotation φ).integral_comp_comm f).symm
    _ = ∫ θ, f (θ + φ) ∂angleHaar := by
      apply integral_congr_ae
      exact ae_of_all _ fun θ ↦ by
        change A.rotation φ (A.rotation θ u) = A.rotation (θ + φ) u
        rw [← A.rotation_add, add_comm]
    _ = _ := integral_add_right_eq_self (μ := angleHaar) f φ

theorem angularAverage_rotation (A : AngularAction E) (φ : Real.Angle) (u : E) :
    angularAverage A (A.rotation φ u) = angularAverage A u := by
  calc
    _ = ∫ θ, A.rotation (θ + φ) u ∂angleHaar :=
      integral_congr_ae (ae_of_all _ fun θ ↦ (A.rotation_add θ φ u).symm)
    _ = _ := integral_add_right_eq_self (μ := angleHaar) (fun θ ↦ A.rotation θ u) φ

variable [CompleteSpace E]

theorem angularAverage_eq_self_iff (A : AngularAction E) (u : E) :
    angularAverage A u = u ↔ ∀ θ, A.rotation θ u = u := by
  constructor
  · intro hu θ
    simpa only [hu] using rotation_angularAverage A θ u
  · intro hu
    exact integral_eq_const (μ := angleHaar) (ae_of_all _ hu)

theorem angularAverage_idempotent (A : AngularAction E) (u : E) :
    angularAverage A (angularAverage A u) = angularAverage A u :=
  (angularAverage_eq_self_iff A _).2 fun θ ↦ rotation_angularAverage A θ u

end Angular

section Orthogonal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem reflection_angularAverage [CompleteSpace E] (A : OrthogonalAction E) (u : E) :
    A.reflection (angularAverage A.toAngularAction u) =
      angularAverage A.toAngularAction (A.reflection u) := by
  calc
    _ = ∫ θ, A.reflection (A.rotation θ u) ∂angleHaar :=
      (A.reflection.integral_comp_comm (fun θ ↦ A.rotation θ u)).symm
    _ = ∫ θ, A.rotation (-θ) (A.reflection u) ∂angleHaar :=
      integral_congr_ae (ae_of_all _ fun θ ↦ A.reflection_rotation θ u)
    _ = _ := integral_angle_neg (fun θ ↦ A.rotation θ (A.reflection u))

/-- Average the rotation component and its meridian-reflected component. -/
def orthogonalAverage (A : OrthogonalAction E) : E →L[ℝ] E :=
  (1 / 2 : ℝ) • ((ContinuousLinearMap.id ℝ E + A.reflection.toContinuousLinearMap).comp
    (angularAverage A.toAngularAction))

theorem orthogonalAverage_apply (A : OrthogonalAction E) (u : E) :
    orthogonalAverage A u =
      (1 / 2 : ℝ) • (angularAverage A.toAngularAction u +
        A.reflection (angularAverage A.toAngularAction u)) := rfl

theorem norm_orthogonalAverage_apply_le (A : OrthogonalAction E) (u : E) :
    ‖orthogonalAverage A u‖ ≤ ‖u‖ := by
  let a := angularAverage A.toAngularAction u
  calc
    ‖orthogonalAverage A u‖ = (1 / 2 : ℝ) * ‖a + A.reflection a‖ := by
      rw [orthogonalAverage_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    _ ≤ (1 / 2 : ℝ) * (‖a‖ + ‖A.reflection a‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = ‖a‖ := by rw [A.reflection.norm_map]; ring
    _ ≤ ‖u‖ := norm_angularAverage_apply_le A.toAngularAction u

theorem norm_orthogonalAverage_le (A : OrthogonalAction E) : ‖orthogonalAverage A‖ ≤ 1 :=
  (orthogonalAverage A).opNorm_le_bound zero_le_one fun u ↦ by
    simpa only [one_mul] using norm_orthogonalAverage_apply_le A u

theorem rotation_orthogonalAverage [CompleteSpace E] (A : OrthogonalAction E) (θ : Real.Angle) (u : E) :
    A.rotation θ (orthogonalAverage A u) = orthogonalAverage A u := by
  let a := angularAverage A.toAngularAction u
  have hPos : A.rotation θ a = a := rotation_angularAverage A.toAngularAction θ u
  have hNeg : A.rotation (-θ) a = a := rotation_angularAverage A.toAngularAction (-θ) u
  have hReflect := A.reflection_rotation (-θ) a
  rw [hNeg, neg_neg] at hReflect
  change A.rotation θ ((1 / 2 : ℝ) • (a + A.reflection a)) =
    (1 / 2 : ℝ) • (a + A.reflection a)
  rw [map_smul, map_add, hPos, ← hReflect]

theorem reflection_orthogonalAverage (A : OrthogonalAction E) (u : E) :
    A.reflection (orthogonalAverage A u) = orthogonalAverage A u := by
  simp only [orthogonalAverage_apply, map_add, map_smul, A.reflection_involutive, add_comm]

variable [CompleteSpace E]

theorem orthogonalAverage_eq_self_iff (A : OrthogonalAction E) (u : E) :
    orthogonalAverage A u = u ↔ (∀ θ, A.rotation θ u = u) ∧ A.reflection u = u := by
  constructor
  · intro hu
    exact ⟨fun θ ↦ by simpa only [hu] using rotation_orthogonalAverage A θ u,
      by simpa only [hu] using reflection_orthogonalAverage A u⟩
  · rintro ⟨hRot, hRef⟩
    rw [orthogonalAverage_apply, (angularAverage_eq_self_iff A.toAngularAction u).2 hRot,
      hRef, ← two_smul ℝ u, smul_smul]
    norm_num

theorem orthogonalAverage_idempotent (A : OrthogonalAction E) (u : E) :
    orthogonalAverage A (orthogonalAverage A u) = orthogonalAverage A u :=
  (orthogonalAverage_eq_self_iff A _).2
    ⟨fun θ ↦ rotation_orthogonalAverage A θ u, reflection_orthogonalAverage A u⟩

end Orthogonal

section LinearMaps

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem map_angularAverage (A : AngularAction E) (B : AngularAction F) (T : E →L[ℝ] F)
    (hRot : ∀ θ u, T (A.rotation θ u) = B.rotation θ (T u)) (u : E) :
    T (angularAverage A u) = angularAverage B (T u) := by
  calc
    _ = ∫ θ, T (A.rotation θ u) ∂angleHaar :=
      (T.integral_comp_comm (integrable_rotationOrbit A u)).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun θ ↦ hRot θ u)

theorem map_orthogonalAverage (A : OrthogonalAction E) (B : OrthogonalAction F) (T : E →L[ℝ] F)
    (hRot : ∀ θ u, T (A.rotation θ u) = B.rotation θ (T u))
    (hRef : ∀ u, T (A.reflection u) = B.reflection (T u)) (u : E) :
    T (orthogonalAverage A u) = orthogonalAverage B (T u) := by
  have hA := map_angularAverage A.toAngularAction B.toAngularAction T hRot u
  simp only [orthogonalAverage_apply, map_smul, map_add, hRef, hA]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- An invariant linear map has the same value on the averaged vector. -/
theorem map_orthogonalAverage_eq_of_invariant (A : OrthogonalAction E) (T : E →L[ℝ] F)
    (hRot : ∀ θ u, T (A.rotation θ u) = T u)
    (hRef : ∀ u, T (A.reflection u) = T u) (u : E) :
    T (orthogonalAverage A u) = T u := by
  have hA : T (angularAverage A.toAngularAction u) = T u :=
    (T.integral_comp_comm (integrable_rotationOrbit A.toAngularAction u)).symm.trans
      (integral_eq_const (μ := angleHaar) (ae_of_all _ fun θ ↦ hRot θ u))
  rw [orthogonalAverage_apply, map_smul, map_add, hRef, hA, ← two_smul ℝ (T u), smul_smul]
  norm_num

end LinearMaps

section Pairing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A rotation-invariant bilinear form moves the angular projection
from one argument to the other. -/
theorem angularAverage_pairing (A : AngularAction E) (B : AngularAction F)
    (b : E →L[ℝ] F →L[ℝ] ℝ)
    (hRot : ∀ θ u v, b (A.rotation θ u) (B.rotation θ v) = b u v) (u : E) (v : F) :
    b (angularAverage A u) v = b u (angularAverage B v) := by
  have hSwap (θ : Real.Angle) : b (A.rotation θ u) v = b u (B.rotation (-θ) v) := by
    have h := hRot θ u (B.rotation (-θ) v)
    rwa [← B.rotation_add, add_neg_cancel, B.rotation_zero] at h
  calc
    _ = ∫ θ, b (A.rotation θ u) v ∂angleHaar :=
      ((b.flip v).integral_comp_comm (integrable_rotationOrbit A u)).symm
    _ = ∫ θ, b u (B.rotation (-θ) v) ∂angleHaar :=
      integral_congr_ae (ae_of_all _ hSwap)
    _ = ∫ θ, b u (B.rotation θ v) ∂angleHaar :=
      integral_angle_neg (fun θ ↦ b u (B.rotation θ v))
    _ = _ := (b u).integral_comp_comm (integrable_rotationOrbit B v)

/-- Orthogonal invariance gives the same adjoint identity for the full
rotation and reflection average. -/
theorem orthogonalAverage_pairing (A : OrthogonalAction E) (B : OrthogonalAction F)
    (b : E →L[ℝ] F →L[ℝ] ℝ)
    (hRot : ∀ θ u v, b (A.rotation θ u) (B.rotation θ v) = b u v)
    (hRef : ∀ u v, b (A.reflection u) (B.reflection v) = b u v) (u : E) (v : F) :
    b (orthogonalAverage A u) v = b u (orthogonalAverage B v) := by
  let a := angularAverage A.toAngularAction u
  let c := angularAverage B.toAngularAction v
  have hRefMove (x : E) (y : F) : b (A.reflection x) y = b x (B.reflection y) := by
    simpa only [B.reflection_involutive] using hRef x (B.reflection y)
  have hPair (y : F) : b a y = b u (angularAverage B.toAngularAction y) :=
    angularAverage_pairing A.toAngularAction B.toAngularAction b hRot u y
  calc
    _ = (1 / 2 : ℝ) • (b a v + b (A.reflection a) v) := by
      simp only [orthogonalAverage_apply, a, map_smul, map_add,
        smul_apply, add_apply]
    _ = (1 / 2 : ℝ) • (b u c + b u (B.reflection c)) := by
      rw [hRefMove, hPair v, hPair (B.reflection v), ← reflection_angularAverage B v]
    _ = _ := by simp only [orthogonalAverage_apply, c, map_smul, map_add]

theorem orthogonalAverage_pairing_of_right_fixed (A : OrthogonalAction E) (B : OrthogonalAction F)
    (b : E →L[ℝ] F →L[ℝ] ℝ)
    (hRot : ∀ θ u v, b (A.rotation θ u) (B.rotation θ v) = b u v)
    (hRef : ∀ u v, b (A.reflection u) (B.reflection v) = b u v)
    (u : E) (v : F) (hFixed : (∀ θ, B.rotation θ v = v) ∧ B.reflection v = v) :
    b (orthogonalAverage A u) v = b u v := by
  rw [orthogonalAverage_pairing A B b hRot hRef,
    (orthogonalAverage_eq_self_iff B v).2 hFixed]

end Pairing

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The orthogonal average is self-adjoint for the real Hilbert pairing. -/
theorem inner_orthogonalAverage (A : OrthogonalAction E) (u v : E) :
    ⟪orthogonalAverage A u, v⟫_ℝ = ⟪u, orthogonalAverage A v⟫_ℝ :=
  orthogonalAverage_pairing A A (innerSL ℝ)
    (fun θ x y ↦ (A.rotation θ).inner_map_map x y)
    (fun x y ↦ A.reflection.inner_map_map x y) u v

end Hilbert

end

end DropFormation.Manuscript.S07.Lemma02HaarAverage
