import DropFormation.Definitions.AxisymmetricDivergence
import DropFormation.Manuscript.AppB.ScreenedPressureSlab
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The transverse orthogonal action for Lemma B.1

The angle circle parametrizes the rotation component. Reflection across the
meridian gives the other component, with both actions fixing the axial line.
-/

namespace DropFormation.Manuscript.AppB.Lemma01OrthogonalAction

open MeasureTheory Set
open ScreenedPressureSlab (transversePart unitSlab)

noncomputable section

private instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

instance angleMeasurableSpace : MeasurableSpace Real.Angle :=
  inferInstanceAs (MeasurableSpace (AddCircle (2 * Real.pi)))

instance angleBorelSpace : BorelSpace Real.Angle :=
  inferInstanceAs (BorelSpace (AddCircle (2 * Real.pi)))

instance angleCompactSpace : CompactSpace Real.Angle :=
  inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))

instance angleSecondCountable : SecondCountableTopology Real.Angle :=
  inferInstanceAs (SecondCountableTopology (AddCircle (2 * Real.pi)))

def angleHaar : Measure Real.Angle := AddCircle.haarAddCircle (T := 2 * Real.pi)

instance angleHaarProbability : IsProbabilityMeasure angleHaar :=
  inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2 * Real.pi)))

instance angleHaarInvariant : angleHaar.IsAddHaarMeasure :=
  inferInstanceAs (AddCircle.haarAddCircle (T := 2 * Real.pi)).IsAddHaarMeasure

private def rotate (θ : Real.Angle) (x : Cartesian) : Cartesian :=
  WithLp.toLp 2 ![θ.cos * x 0 - θ.sin * x 1, θ.sin * x 0 + θ.cos * x 1, x 2]

private theorem rotate_zero (x : Cartesian) : rotate 0 x = x := by
  ext i
  fin_cases i <;> simp [rotate]

private theorem rotate_add (θ φ : Real.Angle) (x : Cartesian) :
    rotate (θ + φ) x = rotate θ (rotate φ x) := by
  ext i
  fin_cases i <;> simp [rotate, Real.Angle.cos_add, Real.Angle.sin_add] <;> ring

/-- The Cartesian orthogonal rotation with the axial direction fixed. -/
def rotation (θ : Real.Angle) : Cartesian ≃ₗᵢ[ℝ] Cartesian where
  toLinearEquiv :=
    { toFun := rotate θ
      invFun := rotate (-θ)
      left_inv := fun x => by rw [← rotate_add, neg_add_cancel, rotate_zero]
      right_inv := fun x => by rw [← rotate_add, add_neg_cancel, rotate_zero]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [rotate, PiLp.add_apply] <;> ring
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp [rotate, PiLp.smul_apply, smul_eq_mul] <;> ring }
  norm_map' := fun x => by
    change ‖rotate θ x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp [rotate, Fin.sum_univ_three]
    calc
      _ = (θ.cos ^ 2 + θ.sin ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by ring
      _ = _ := by rw [Real.Angle.cos_sq_add_sin_sq, one_mul]

theorem rotation_apply (θ : Real.Angle) (x : Cartesian) : rotation θ x =
    WithLp.toLp 2 ![θ.cos * x 0 - θ.sin * x 1, θ.sin * x 0 + θ.cos * x 1, x 2] := rfl

theorem rotation_real (θ : ℝ) (x : Cartesian) : rotation (θ : Real.Angle) x = rotateCartesian θ x := rfl

theorem rotation_add (θ φ : Real.Angle) (x : Cartesian) :
    rotation (θ + φ) x = rotation θ (rotation φ x) := rotate_add θ φ x

theorem rotation_zero (x : Cartesian) : rotation 0 x = x := rotate_zero x

theorem rotation_symm (θ : Real.Angle) : (rotation θ).symm = rotation (-θ) := by
  ext x
  rfl

theorem rotation_axial (θ : Real.Angle) (x : Cartesian) : rotation θ x 2 = x 2 := rfl

theorem continuous_rotation_uncurry : Continuous (fun p : Real.Angle × Cartesian => rotation p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  have hX (i : Fin 3) : Continuous (fun p : Real.Angle × Cartesian => p.2 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_snd
  have hC : Continuous (fun p : Real.Angle × Cartesian => p.1.cos) :=
    Real.Angle.continuous_cos.comp continuous_fst
  have hS : Continuous (fun p : Real.Angle × Cartesian => p.1.sin) :=
    Real.Angle.continuous_sin.comp continuous_fst
  fin_cases i
  · exact (hC.mul (hX 0)).sub (hS.mul (hX 1))
  · exact (hS.mul (hX 0)).add (hC.mul (hX 1))
  · exact hX 2

private def reflect (x : Cartesian) : Cartesian := WithLp.toLp 2 ![x 0, -x 1, x 2]

private theorem reflect_involution (x : Cartesian) : reflect (reflect x) = x := by
  ext i
  fin_cases i <;> simp [reflect]

/-- Reflection in the meridian plane. -/
def reflection : Cartesian ≃ₗᵢ[ℝ] Cartesian where
  toLinearEquiv :=
    { toFun := reflect
      invFun := reflect
      left_inv := reflect_involution
      right_inv := reflect_involution
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [reflect, PiLp.add_apply, add_comm]
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp [reflect, PiLp.smul_apply, smul_eq_mul] }
  norm_map' := fun x => by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [reflect, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

theorem reflection_apply (x : Cartesian) : reflection x = WithLp.toLp 2 ![x 0, -x 1, x 2] := rfl

theorem reflection_axial (x : Cartesian) : reflection x 2 = x 2 := rfl

theorem reflection_symm : reflection.symm = reflection := by
  ext x
  rfl

theorem reflection_involution (x : Cartesian) : reflection (reflection x) = x :=
  reflect_involution x

theorem reflection_rotation (θ : Real.Angle) (x : Cartesian) :
    reflection (rotation θ x) = rotation (-θ) (reflection x) := by
  ext i
  fin_cases i <;> simp [reflect, rotate, reflection, rotation, Real.Angle.sin_neg, Real.Angle.cos_neg]
  ring

private theorem norm_sq_eq_transverse (x : Cartesian) :
    ‖x‖ ^ 2 = ‖transversePart x‖ ^ 2 + (x 2) ^ 2 := by
  simp [transversePart, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]

theorem mem_unitSlab_iff_of_axial_isometry (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (hAxial : ∀ x, A x 2 = x 2) (h : ℝ → ℝ) (a : ℝ) (x : Cartesian) :
    A x ∈ unitSlab h a ↔ x ∈ unitSlab h a := by
  have hSq := norm_sq_eq_transverse (A x)
  rw [A.norm_map, hAxial, norm_sq_eq_transverse x] at hSq
  have ht : ‖transversePart (A x)‖ = ‖transversePart x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [hSq])
  change |A x 2| < a ∧ ‖transversePart (A x)‖ < h (A x 2) ↔
    |x 2| < a ∧ ‖transversePart x‖ < h (x 2)
  rw [hAxial, ht]

theorem rotation_mem_unitSlab (θ : Real.Angle) (h : ℝ → ℝ) (a : ℝ) (x : Cartesian) :
    rotation θ x ∈ unitSlab h a ↔ x ∈ unitSlab h a :=
  mem_unitSlab_iff_of_axial_isometry (rotation θ) (rotation_axial θ) h a x

theorem reflection_mem_unitSlab (h : ℝ → ℝ) (a : ℝ) (x : Cartesian) :
    reflection x ∈ unitSlab h a ↔ x ∈ unitSlab h a :=
  mem_unitSlab_iff_of_axial_isometry reflection reflection_axial h a x

theorem rotation_measurePreserving (θ : Real.Angle) :
    MeasurePreserving (rotation θ) volume volume := (rotation θ).measurePreserving

theorem reflection_measurePreserving : MeasurePreserving reflection volume volume :=
  reflection.measurePreserving

/-- Axisymmetry and absence of swirl give equivariance under the second component of O(2). -/
theorem reflection_equivariant_of_axisymmetric_swirlFree {h : ℝ → ℝ} {a : ℝ}
    {u : Cartesian → Cartesian} (hRot : CartesianAxisymmetricOn (unitSlab h a) u)
    (hSwirl : ∀ x ∈ unitSlab h a, -x 1 * u x 0 + x 0 * u x 1 = 0)
    {x : Cartesian} (hx : x ∈ unitSlab h a) : u (reflection x) = reflection (u x) := by
  let r := ‖transversePart x‖
  let m := meridianPoint r (x 2)
  obtain ⟨θ, hθ⟩ := exists_rotateCartesian_meridian (transversePart x) (x 2)
  have hVec : (WithLp.toLp 2 ![transversePart x 0, transversePart x 1, x 2] : Cartesian) = x := by
    ext i
    fin_cases i <;> rfl
  have hxR : rotation (θ : Real.Angle) m = x := (rotation_real θ m).trans (hθ.trans hVec)
  have hm : m ∈ unitSlab h a := (rotation_mem_unitSlab (θ : Real.Angle) h a m).mp (hxR ▸ hx)
  have huAngular : u m 1 = 0 := by
    by_cases hr : r = 0
    · have hfix : rotateCartesian Real.pi m = m := by simp [m, hr, meridianPoint, rotateCartesian]
      have h := congrArg (fun v : Cartesian => v 1) (hRot m hm Real.pi)
      rw [hfix] at h
      simp only [rotateCartesian, Real.sin_pi, Real.cos_pi, zero_mul, neg_one_mul, zero_add] at h
      have hEq : u m 1 = -u m 1 := h
      linarith only [hEq]
    · have hmS := hSwirl m hm
      have hrU : r * u m 1 = 0 := by simpa [m, meridianPoint] using hmS
      exact (mul_eq_zero.mp hrU).resolve_left hr
  have hmRef : reflection m = m := by simp [reflection_apply, m, meridianPoint]
  have huRef : reflection (u m) = u m := by
    ext i
    fin_cases i <;> simp [reflection_apply, huAngular]
  have hPos : u (rotation (θ : Real.Angle) m) = rotation (θ : Real.Angle) (u m) :=
    hRot m hm θ
  have hNeg : u (rotation (-(θ : Real.Angle)) m) = rotation (-(θ : Real.Angle)) (u m) := by
    rw [← Real.Angle.coe_neg]
    exact hRot m hm (-θ)
  rw [← hxR, hPos, reflection_rotation, reflection_rotation, hmRef, huRef, hNeg]

end

end DropFormation.Manuscript.AppB.Lemma01OrthogonalAction
