import DropFormation.Manuscript.AppB.Lemma01OrthogonalAction
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Orthogonal symmetry of periodic fields in Lemma 7.2

The horizontal rotations and meridian reflection act on the transverse
plane and fix the axial circle. The same Cartesian transformations act on
velocity values, while pressure and scalar data are invariant.
-/

namespace DropFormation.Manuscript.S07.Lemma02PeriodicOrthogonalFields

open MeasureTheory Set
open DropFormation.Manuscript.AppB.Lemma01OrthogonalAction
open DropFormation.Manuscript.AppB.ScreenedPressureSlab (transversePart)

noncomputable section

private def horizontal (x : Transverse) : Cartesian := WithLp.toLp 2 ![x 0, x 1, 0]

private theorem transversePart_horizontal (x : Transverse) : transversePart (horizontal x) = x := by
  ext i
  fin_cases i <;> rfl

private theorem horizontal_transversePart (x : Cartesian) (hx : x 2 = 0) :
    horizontal (transversePart x) = x := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · exact hx.symm

private theorem norm_horizontal (x : Transverse) : ‖horizontal x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [horizontal, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]

private def transverseOrthogonal (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (hA : ∀ x, A x 2 = x 2) : Transverse ≃ₗᵢ[ℝ] Transverse := by
  have hInv (x : Cartesian) : A.symm x 2 = x 2 := by
    simpa only [A.apply_symm_apply] using (hA (A.symm x)).symm
  exact
    { toLinearEquiv :=
        { toFun := fun x ↦ transversePart (A (horizontal x))
          invFun := fun x ↦ transversePart (A.symm (horizontal x))
          left_inv := fun x ↦ by
            change transversePart (A.symm (horizontal (transversePart (A (horizontal x))))) = x
            rw [horizontal_transversePart _ (hA (horizontal x)), A.symm_apply_apply,
              transversePart_horizontal]
          right_inv := fun x ↦ by
            change transversePart (A (horizontal (transversePart (A.symm (horizontal x))))) = x
            rw [horizontal_transversePart _ (hInv (horizontal x)), A.apply_symm_apply,
              transversePart_horizontal]
          map_add' := fun x y ↦ by
            have hAdd : horizontal (x + y) = horizontal x + horizontal y := by
              ext i
              fin_cases i
              · rfl
              · rfl
              · exact (add_zero (0 : ℝ)).symm
            change transversePart (A (horizontal (x + y))) =
              transversePart (A (horizontal x)) + transversePart (A (horizontal y))
            rw [hAdd, map_add]
            ext i
            fin_cases i <;> rfl
          map_smul' := fun c x ↦ by
            have hSmul : horizontal (c • x) = c • horizontal x := by
              ext i
              fin_cases i
              · rfl
              · rfl
              · exact (smul_zero c).symm
            change transversePart (A (horizontal (c • x))) = c • transversePart (A (horizontal x))
            rw [hSmul, map_smul]
            ext i
            fin_cases i <;> rfl }
      norm_map' := fun x ↦ by
        change ‖transversePart (A (horizontal x))‖ = ‖x‖
        rw [← norm_horizontal (transversePart (A (horizontal x))),
          horizontal_transversePart _ (hA (horizontal x)), A.norm_map, norm_horizontal] }

private def periodicOrthogonal (L : ℝ) (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (hA : ∀ x, A x 2 = x 2) : PeriodicSpace L → PeriodicSpace L :=
  Prod.map (transverseOrthogonal A hA) id

/-- Rotate the transverse point by the given angle, keeping the axial coordinate. -/
def periodicRotation (L : ℝ) (θ : Real.Angle) : PeriodicSpace L → PeriodicSpace L :=
  periodicOrthogonal L (rotation θ) (rotation_axial θ)

/-- Reflect the transverse point in the meridian plane. -/
def periodicReflection (L : ℝ) : PeriodicSpace L → PeriodicSpace L :=
  periodicOrthogonal L reflection reflection_axial

theorem continuous_periodicRotation_uncurry (L : ℝ) :
    Continuous (fun p : Real.Angle × PeriodicSpace L ↦ periodicRotation L p.1 p.2) := by
  have hHorizontal : Continuous horizontal := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    · exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    · exact continuous_const
  have hTransverse : Continuous transversePart := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> exact PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _
  have hPair : Continuous (fun p : Real.Angle × PeriodicSpace L ↦ (p.1, horizontal p.2.1)) :=
    continuous_fst.prodMk (hHorizontal.comp (continuous_fst.comp continuous_snd))
  exact (hTransverse.comp (continuous_rotation_uncurry.comp hPair)).prodMk
    (continuous_snd.comp continuous_snd)

theorem periodicRotation_real (L θ : ℝ) (x : PeriodicSpace L) :
    periodicRotation L (θ : Real.Angle) x = (rotateTransverse θ x.1, x.2) := by
  apply Prod.ext
  · change transversePart (rotation (θ : Real.Angle) (horizontal x.1)) = rotateTransverse θ x.1
    exact congrArg transversePart (rotation_real θ (horizontal x.1))
  · rfl

theorem periodicRotation_projection (L : ℝ) (θ : Real.Angle) (x : Cartesian) :
    periodicRotation L θ (periodicProjection L x) = periodicProjection L (rotation θ x) := by
  apply Prod.ext
  · change transversePart (rotation θ (horizontal (transversePart x))) = transversePart (rotation θ x)
    ext i
    fin_cases i <;> rfl
  · change (x 2 : AddCircle L) = ((rotation θ x 2 : ℝ) : AddCircle L)
    rw [rotation_axial]

theorem periodicReflection_projection (L : ℝ) (x : Cartesian) :
    periodicReflection L (periodicProjection L x) = periodicProjection L (reflection x) := by
  apply Prod.ext
  · change transversePart (reflection (horizontal (transversePart x))) = transversePart (reflection x)
    ext i
    fin_cases i <;> rfl
  · change (x 2 : AddCircle L) = ((reflection x 2 : ℝ) : AddCircle L)
    rw [reflection_axial]

private theorem periodicProjection_surjective (L : ℝ) : Function.Surjective (periodicProjection L) := by
  rintro ⟨x, z⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective z
  refine ⟨WithLp.toLp 2 ![x 0, x 1, s], Prod.ext ?_ rfl⟩
  ext i
  fin_cases i <;> rfl

theorem periodicRotation_zero (L : ℝ) (x : PeriodicSpace L) : periodicRotation L 0 x = x := by
  obtain ⟨y, rfl⟩ := periodicProjection_surjective L x
  rw [periodicRotation_projection, rotation_zero]

theorem periodicRotation_add (L : ℝ) (θ φ : Real.Angle) (x : PeriodicSpace L) :
    periodicRotation L (θ + φ) x = periodicRotation L θ (periodicRotation L φ x) := by
  obtain ⟨y, rfl⟩ := periodicProjection_surjective L x
  simp only [periodicRotation_projection, rotation_add]

theorem periodicReflection_involution (L : ℝ) (x : PeriodicSpace L) :
    periodicReflection L (periodicReflection L x) = x := by
  obtain ⟨y, rfl⟩ := periodicProjection_surjective L x
  simp only [periodicReflection_projection, reflection_involution]

theorem periodicReflection_rotation (L : ℝ) (θ : Real.Angle) (x : PeriodicSpace L) :
    periodicReflection L (periodicRotation L θ x) =
      periodicRotation L (-θ) (periodicReflection L x) := by
  obtain ⟨y, rfl⟩ := periodicProjection_surjective L x
  simp only [periodicRotation_projection, periodicReflection_projection, reflection_rotation]

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}

private theorem measurePreserving_periodicOrthogonal_tube (hc : Continuous h)
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hA : ∀ x, A x 2 = x 2) :
    MeasurePreserving (periodicOrthogonal L A hA) (volume.restrict (tube h))
      (volume.restrict (tube h)) := by
  let T := transverseOrthogonal A hA
  have hVol : MeasurePreserving (periodicOrthogonal L A hA) volume volume :=
    T.measurePreserving.prod (MeasurePreserving.id (volume : Measure (AddCircle L)))
  have hPre : (periodicOrthogonal L A hA) ⁻¹' tube h = tube h := by
    ext x
    change ‖T x.1‖ < h x.2 ↔ ‖x.1‖ < h x.2
    rw [T.norm_map]
  simpa only [hPre] using hVol.restrict_preimage ((isOpen_tube hc).measurableSet)

theorem measurePreserving_periodicRotation_tube (hc : Continuous h) (θ : Real.Angle) :
    MeasurePreserving (periodicRotation L θ) (volume.restrict (tube h)) (volume.restrict (tube h)) :=
  measurePreserving_periodicOrthogonal_tube hc (rotation θ) (rotation_axial θ)

theorem measurePreserving_periodicReflection_tube (hc : Continuous h) :
    MeasurePreserving (periodicReflection L) (volume.restrict (tube h)) (volume.restrict (tube h)) :=
  measurePreserving_periodicOrthogonal_tube hc reflection reflection_axial

/-- Equivariance under every horizontal rotation and the meridian reflection in the physical tube. -/
def VelocityEquivariantAE (h : AddCircle L → ℝ) (u : Velocity L) : Prop :=
  (∀ θ : Real.Angle, (fun x ↦ u (periodicRotation L θ x)) =ᵐ[volume.restrict (tube h)]
    fun x ↦ rotation θ (u x)) ∧
  (fun x ↦ u (periodicReflection L x)) =ᵐ[volume.restrict (tube h)] fun x ↦ reflection (u x)

/-- Invariance of pressure and scalar data under the same spatial transformations. -/
def ScalarInvariantAE (h : AddCircle L → ℝ) (q : Pressure L) : Prop :=
  (∀ θ : Real.Angle, (fun x ↦ q (periodicRotation L θ x)) =ᵐ[volume.restrict (tube h)] q) ∧
  (fun x ↦ q (periodicReflection L x)) =ᵐ[volume.restrict (tube h)] q

private theorem equivariance_congr {F : Type*} {u v : PeriodicSpace L → F}
    {g : PeriodicSpace L → PeriodicSpace L} {A : F → F}
    (hg : MeasurePreserving g (volume.restrict (tube h)) (volume.restrict (tube h)))
    (huv : u =ᵐ[volume.restrict (tube h)] v)
    (hu : (fun x ↦ u (g x)) =ᵐ[volume.restrict (tube h)] fun x ↦ A (u x)) :
    (fun x ↦ v (g x)) =ᵐ[volume.restrict (tube h)] fun x ↦ A (v x) :=
  ((hg.quasiMeasurePreserving.ae_eq_comp huv).symm.trans hu).trans
    (huv.mono fun _ hx ↦ congrArg A hx)

theorem VelocityEquivariantAE.congr (hc : Continuous h) {u v : Velocity L}
    (hu : VelocityEquivariantAE h u) (huv : u =ᵐ[volume.restrict (tube h)] v) :
    VelocityEquivariantAE h v :=
  ⟨fun θ ↦ equivariance_congr (A := rotation θ)
      (measurePreserving_periodicRotation_tube hc θ) huv (hu.1 θ),
    equivariance_congr (A := reflection) (measurePreserving_periodicReflection_tube hc) huv hu.2⟩

theorem ScalarInvariantAE.congr (hc : Continuous h) {q r : Pressure L}
    (hq : ScalarInvariantAE h q) (hqr : q =ᵐ[volume.restrict (tube h)] r) :
    ScalarInvariantAE h r :=
  ⟨fun θ ↦ equivariance_congr (A := id) (measurePreserving_periodicRotation_tube hc θ) hqr (hq.1 θ),
    equivariance_congr (A := id) (measurePreserving_periodicReflection_tube hc) hqr hq.2⟩

end

end DropFormation.Manuscript.S07.Lemma02PeriodicOrthogonalFields
