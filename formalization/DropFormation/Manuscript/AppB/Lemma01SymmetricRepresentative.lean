import DropFormation.Manuscript.AppA.Lemma02SlabSymmetry
import DropFormation.Manuscript.AppB.Lemma01OrbitMeasure

/-!
# Symmetric representatives of the weak slab fields

Pairwise almost-everywhere rotation equivariance passes to the product
measure. The resulting angular average has pointwise rotation symmetry.
The weak no-swirl condition then gives reflection symmetry almost everywhere.
-/

namespace DropFormation.Manuscript.AppB.Lemma01SymmetricRepresentative

open Filter MeasureTheory Set
open AppA.Lemma02SlabSymmetry
open Lemma01OrthogonalAction Lemma01OrbitMeasure Lemma01VectorAverage Lemma01VectorPairing
open ScreenedPressureSlab

private theorem ae_eq_on_angle_product {μ : Measure Cartesian} [SFinite μ]
    {F : Type*} [NormedAddCommGroup F] {f g : Real.Angle × Cartesian → F}
    (hf : AEStronglyMeasurable f (angleHaar.prod μ)) (hg : AEStronglyMeasurable g (angleHaar.prod μ))
    (hSections : ∀ θ : Real.Angle, (fun x => f (θ, x)) =ᵐ[μ] fun x => g (θ, x)) :
    f =ᵐ[angleHaar.prod μ] g := by
  have hMeas := hf.stronglyMeasurable_mk.measurableSet_eq_fun hg.stronglyMeasurable_mk
  have hMk : hf.mk f =ᵐ[angleHaar.prod μ] hg.mk g := (Measure.ae_prod_iff_ae_ae hMeas).mpr (by
    filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk, Measure.ae_ae_of_ae_prod hg.ae_eq_mk]
      with θ hθf hθg
    filter_upwards [hθf, hSections θ, hθg] with x hfx hsx hgx
    exact hfx.symm.trans (hsx.trans hgx))
  exact hf.ae_eq_mk.trans (hMk.trans hg.ae_eq_mk.symm)

/-- The angular average fixes a weakly rotation-equivariant velocity almost everywhere. -/
theorem rotationAverage_ae_eq_of_slabSymmetric {h : ℝ → ℝ} {a : ℝ} {u : Cartesian → Cartesian}
    (hD : MeasurableSet (unitSlab h a)) (hu : MemLp u 2 (volume.restrict (unitSlab h a)))
    (hSym : SlabSymmetric h a u) : rotationAverage u =ᵐ[volume.restrict (unitSlab h a)] u := by
  let μ := volume.restrict (unitSlab h a)
  have hSections (θ : Real.Angle) : vectorPull (rotation θ) u =ᵐ[μ] u := by
    induction θ using Real.Angle.induction_on with
    | _ θ =>
      filter_upwards [hSym.1 θ] with x hx
      change u (rotation (θ : Real.Angle) x) = rotation (θ : Real.Angle) (u x) at hx
      rw [vectorPull, hx, LinearIsometryEquiv.symm_apply_apply]
  have hSnd : MeasurePreserving (Prod.snd : Real.Angle × Cartesian → Cartesian) (angleHaar.prod μ) μ :=
    measurePreserving_snd
  have hPair : (fun q : Real.Angle × Cartesian => vectorPull (rotation q.1) u q.2) =ᵐ[angleHaar.prod μ]
      fun q => u q.2 := ae_eq_on_angle_product (memLp_vectorPull_rotation hD hu).aestronglyMeasurable
        (hu.comp_measurePreserving hSnd).aestronglyMeasurable hSections
  have hSwap : (fun q : Cartesian × Real.Angle => vectorPull (rotation q.2) u q.1) =ᵐ[μ.prod angleHaar]
      fun q => u q.1 := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hPair
  filter_upwards [Measure.ae_ae_of_ae_prod hSwap] with x hx
  unfold rotationAverage
  rw [integral_congr_ae hx, integral_const, probReal_univ, one_smul]

set_option maxHeartbeats 700000 in
private theorem reflection_eq_of_noSwirl_at {v : Cartesian → Cartesian}
    (hRot : ∀ θ : Real.Angle, ∀ y, v (rotation θ y) = rotation θ (v y)) {x : Cartesian}
    (hNoSwirl : -x 1 * v x 0 + x 0 * v x 1 = 0) : v (reflection x) = reflection (v x) := by
  let r := ‖transversePart x‖
  let m := meridianPoint r (x 2)
  obtain ⟨θ, hθ⟩ := exists_rotateCartesian_meridian (transversePart x) (x 2)
  have hVec : (WithLp.toLp 2 ![transversePart x 0, transversePart x 1, x 2] : Cartesian) = x := by
    ext i
    fin_cases i <;> rfl
  have hxR : rotation (θ : Real.Angle) m = x := (rotation_real θ m).trans (hθ.trans hVec)
  have hmRef : reflection m = m := by simp [reflection_apply, m, meridianPoint]
  have hAngular : v m 1 = 0 := by
    by_cases hr : r = 0
    · have hFix : rotateCartesian Real.pi m = m := by simp [m, hr, meridianPoint, rotateCartesian]
      have hPi := congrArg (fun y : Cartesian => y 1) (hRot (Real.pi : Real.Angle) m)
      rw [rotation_real, hFix, rotation_real] at hPi
      simp only [rotateCartesian, Real.sin_pi, Real.cos_pi, zero_mul, neg_one_mul, zero_add] at hPi
      linarith only [show v m 1 = -v m 1 from hPi]
    · have hCross : -x 1 * v x 0 + x 0 * v x 1 = r * v m 1 := by
        rw [← hxR, hRot, rotation_apply, rotation_apply]
        change -(Real.sin θ * m 0 + Real.cos θ * m 1) * (Real.cos θ * v m 0 - Real.sin θ * v m 1) +
          (Real.cos θ * m 0 - Real.sin θ * m 1) * (Real.sin θ * v m 0 + Real.cos θ * v m 1) = r * v m 1
        rw [show m 1 = 0 from rfl, show m 0 = r from rfl]
        calc
          _ = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (r * v m 1) := by ring
          _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]
      exact (mul_eq_zero.mp (hCross.symm.trans hNoSwirl)).resolve_left hr
  have hVRef : reflection (v m) = v m := by
    ext i
    fin_cases i <;> simp [reflection_apply, hAngular]
  calc
    v (reflection x) = rotation (-(θ : Real.Angle)) (v m) := by
      rw [← hxR, reflection_rotation, hmRef, hRot]
    _ = reflection (v x) := by rw [← hxR, hRot, reflection_rotation, hVRef]

/-- The full orthogonal average gives a pointwise symmetric representative of the weak velocity. -/
theorem orthogonalAverage_ae_eq_of_slabSymmetric {h : ℝ → ℝ} {a : ℝ} {u : Cartesian → Cartesian}
    (hD : MeasurableSet (unitSlab h a)) (hu : MemLp u 2 (volume.restrict (unitSlab h a)))
    (hSym : SlabSymmetric h a u) : orthogonalAverage u =ᵐ[volume.restrict (unitSlab h a)] u := by
  have hR := rotationAverage_ae_eq_of_slabSymmetric hD hu hSym
  filter_upwards [hR, hSym.2] with x hx hxSwirl
  have hSwirl : -x 1 * rotationAverage u x 0 + x 0 * rotationAverage u x 1 = 0 := by
    rw [hx]
    exact hxSwirl
  have hRef := reflection_eq_of_noSwirl_at (rotationAverage_rotation u) hSwirl
  rw [orthogonalAverage, hRef, reflection_involution, hx, ← two_smul ℝ, smul_smul]
  norm_num

private noncomputable def scalarRotationAverage (p : Cartesian → ℝ) (x : Cartesian) : ℝ :=
  ∫ θ : Real.Angle, p (rotation θ x) ∂angleHaar

private theorem scalarRotationAverage_rotation (p : Cartesian → ℝ) (φ : Real.Angle) (x : Cartesian) :
    scalarRotationAverage p (rotation φ x) = scalarRotationAverage p x := by
  simp only [scalarRotationAverage, ← rotation_add]
  exact integral_add_right_eq_self (μ := angleHaar) (fun θ => p (rotation θ x)) φ

private theorem scalarRotationAverage_reflection (p : Cartesian → ℝ) (x : Cartesian) :
    scalarRotationAverage p (reflection x) = scalarRotationAverage p x := by
  let m := meridianPoint ‖transversePart x‖ (x 2)
  obtain ⟨θ, hθ⟩ := exists_rotateCartesian_meridian (transversePart x) (x 2)
  have hVec : (WithLp.toLp 2 ![transversePart x 0, transversePart x 1, x 2] : Cartesian) = x := by
    ext i
    fin_cases i <;> rfl
  have hxR : rotation (θ : Real.Angle) m = x := (rotation_real θ m).trans (hθ.trans hVec)
  have hmRef : reflection m = m := by simp [reflection_apply, m, meridianPoint]
  rw [← hxR, reflection_rotation, hmRef, scalarRotationAverage_rotation, scalarRotationAverage_rotation]

/-- An almost-everywhere axisymmetric scalar field is invariant under meridian reflection. -/
theorem reflection_ae_eq_of_scalar_axisymmetric {h : ℝ → ℝ} {a : ℝ} {p : Cartesian → ℝ}
    (hD : MeasurableSet (unitSlab h a)) (hp : MemLp p 2 (volume.restrict (unitSlab h a)))
    (hRot : ∀ θ : Real.Angle, (fun x => p (rotation θ x)) =ᵐ[volume.restrict (unitSlab h a)] p) :
    (fun x => p (reflection x)) =ᵐ[volume.restrict (unitSlab h a)] p := by
  let μ := volume.restrict (unitSlab h a)
  have hSnd : MeasurePreserving (Prod.snd : Real.Angle × Cartesian → Cartesian) (angleHaar.prod μ) μ :=
    measurePreserving_snd
  have hPair : (fun q : Real.Angle × Cartesian => p (rotation q.1 q.2)) =ᵐ[angleHaar.prod μ] fun q => p q.2 :=
    ae_eq_on_angle_product (hp.comp_measurePreserving (measurePreserving_rotatedPoint hD)).aestronglyMeasurable
      (hp.comp_measurePreserving hSnd).aestronglyMeasurable hRot
  have hSwap : (fun q : Cartesian × Real.Angle => p (rotation q.2 q.1)) =ᵐ[μ.prod angleHaar] fun q => p q.1 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hPair
  have hAverage : scalarRotationAverage p =ᵐ[μ] p := by
    filter_upwards [Measure.ae_ae_of_ae_prod hSwap] with x hx
    unfold scalarRotationAverage
    rw [integral_congr_ae hx, integral_const, probReal_univ, one_smul]
  have hReflection := measurePreserving_unitSlab_restrict reflection hD (reflection_mem_unitSlab h a)
  have hReflAverage := hReflection.quasiMeasurePreserving.ae_eq_comp hAverage
  filter_upwards [hAverage, hReflAverage] with x hx hxRef
  change scalarRotationAverage p (reflection x) = p (reflection x) at hxRef
  exact hxRef.symm.trans ((scalarRotationAverage_reflection p x).trans hx)

end DropFormation.Manuscript.AppB.Lemma01SymmetricRepresentative
