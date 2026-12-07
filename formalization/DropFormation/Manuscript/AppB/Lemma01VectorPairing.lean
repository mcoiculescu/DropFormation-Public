import DropFormation.Manuscript.AppB.Lemma01VectorAverage

/-!
# Changing variables in the volume pairing of Lemma B.1

Each transverse isometry preserves the slab measure. Pairing with an
equivariant test commutes with averaging the other vector field.
-/

namespace DropFormation.Manuscript.AppB.Lemma01VectorPairing

open Filter MeasureTheory Set Lemma01OrthogonalAction Lemma01VectorAverage
open ScreenedPressureSlab (unitSlab)
open scoped InnerProductSpace

theorem measurePreserving_unitSlab_restrict {h : ℝ → ℝ} {a : ℝ}
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hD : MeasurableSet (unitSlab h a))
    (hA : ∀ x, A x ∈ unitSlab h a ↔ x ∈ unitSlab h a) :
    MeasurePreserving A (volume.restrict (unitSlab h a)) (volume.restrict (unitSlab h a)) := by
  let D := unitSlab h a
  have hPre : A ⁻¹' D = D := Set.ext hA
  have hMap : Measure.map A volume = volume := A.measurePreserving.map_eq
  exact ⟨A.continuous.measurable, calc
    _ = Measure.map A (volume.restrict (A ⁻¹' D)) := by rw [hPre]
    _ = (Measure.map A volume).restrict D := (Measure.restrict_map A.continuous.measurable hD).symm
    _ = _ := by rw [hMap]⟩

theorem integral_unitSlab_precomp_eq {h : ℝ → ℝ} {a : ℝ}
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hD : MeasurableSet (unitSlab h a))
    (hA : ∀ x, A x ∈ unitSlab h a ↔ x ∈ unitSlab h a) (f : Cartesian → ℝ) :
    (∫ x in unitSlab h a, f (A x)) = ∫ x in unitSlab h a, f x :=
  (measurePreserving_unitSlab_restrict A hD hA).integral_comp A.toHomeomorph.measurableEmbedding f

theorem integrable_unitSlab_precomp {h : ℝ → ℝ} {a : ℝ}
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hD : MeasurableSet (unitSlab h a))
    (hA : ∀ x, A x ∈ unitSlab h a ↔ x ∈ unitSlab h a) {f : Cartesian → ℝ}
    (hf : IntegrableOn f (unitSlab h a)) : IntegrableOn (fun x => f (A x)) (unitSlab h a) :=
  (measurePreserving_unitSlab_restrict A hD hA).integrable_comp_of_integrable hf

private theorem inner_vectorPull_eq {A : Cartesian ≃ₗᵢ[ℝ] Cartesian} {f v : Cartesian → Cartesian}
    {x : Cartesian} (hv : v (A x) = A (v x)) :
    ⟪vectorPull A f x, v x⟫_ℝ = ⟪f (A x), v (A x)⟫_ℝ := by
  rw [vectorPull, A.symm.inner_map_eq_flip, LinearIsometryEquiv.symm_symm, hv]

private theorem integrable_inner_rotationAverage {h : ℝ → ℝ} {a : ℝ} {f v : Cartesian → Cartesian}
    (hI : ∀ᵐ x ∂volume.restrict (unitSlab h a), Integrable (fun θ => vectorPull (rotation θ) f x) angleHaar)
    (hProd : Integrable (fun p : Cartesian × Real.Angle =>
      ⟪vectorPull (rotation p.2) f p.1, v p.1⟫_ℝ) ((volume.restrict (unitSlab h a)).prod angleHaar)) :
    IntegrableOn (fun x => ⟪rotationAverage f x, v x⟫_ℝ) (unitSlab h a) := by
  refine hProd.integral_prod_left.congr ?_
  filter_upwards [hI] with x hx
  change (∫ θ : Real.Angle, ⟪vectorPull (rotation θ) f x, v x⟫_ℝ ∂angleHaar) =
    ⟪rotationAverage f x, v x⟫_ℝ
  simpa only [innerSL_apply_apply, real_inner_comm, rotationAverage] using
    (innerSL ℝ (v x)).integral_comp_comm hx

theorem integral_inner_rotationAverage_eq {h : ℝ → ℝ} {a : ℝ} {f v : Cartesian → Cartesian}
    (hD : MeasurableSet (unitSlab h a))
    (hRot : ∀ (θ : Real.Angle) (x : Cartesian), x ∈ unitSlab h a → v (rotation θ x) = rotation θ (v x))
    (hI : ∀ᵐ x ∂volume.restrict (unitSlab h a), Integrable (fun θ => vectorPull (rotation θ) f x) angleHaar)
    (hProd : Integrable (fun p : Cartesian × Real.Angle =>
      ⟪vectorPull (rotation p.2) f p.1, v p.1⟫_ℝ) ((volume.restrict (unitSlab h a)).prod angleHaar)) :
    (∫ x in unitSlab h a, ⟪rotationAverage f x, v x⟫_ℝ) = ∫ x in unitSlab h a, ⟪f x, v x⟫_ℝ := by
  calc
    _ = ∫ x in unitSlab h a, ∫ θ : Real.Angle, ⟪vectorPull (rotation θ) f x, v x⟫_ℝ ∂angleHaar := by
      apply integral_congr_ae
      filter_upwards [hI] with x hx
      simpa only [innerSL_apply_apply, real_inner_comm, rotationAverage] using
        ((innerSL ℝ (v x)).integral_comp_comm hx).symm
    _ = ∫ θ : Real.Angle, (∫ x in unitSlab h a, ⟪vectorPull (rotation θ) f x, v x⟫_ℝ) ∂angleHaar :=
      integral_integral_swap hProd
    _ = _ := by
      apply integral_eq_const
      apply Eventually.of_forall
      intro θ
      calc
        _ = ∫ x in unitSlab h a, ⟪f (rotation θ x), v (rotation θ x)⟫_ℝ := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem hD] with x hx
          exact inner_vectorPull_eq (hRot θ x hx)
        _ = _ := integral_unitSlab_precomp_eq (rotation θ) hD (rotation_mem_unitSlab θ h a)
          (fun x => ⟪f x, v x⟫_ℝ)

/-- Equivariant tests give the same paired force before and after averaging. -/
theorem integral_inner_orthogonalAverage_eq {h : ℝ → ℝ} {a : ℝ} {f v : Cartesian → Cartesian}
    (hD : MeasurableSet (unitSlab h a))
    (hRot : ∀ (θ : Real.Angle) (x : Cartesian), x ∈ unitSlab h a → v (rotation θ x) = rotation θ (v x))
    (hRef : ∀ x ∈ unitSlab h a, v (reflection x) = reflection (v x))
    (hI : ∀ᵐ x ∂volume.restrict (unitSlab h a), Integrable (fun θ => vectorPull (rotation θ) f x) angleHaar)
    (hProd : Integrable (fun p : Cartesian × Real.Angle =>
      ⟪vectorPull (rotation p.2) f p.1, v p.1⟫_ℝ) ((volume.restrict (unitSlab h a)).prod angleHaar)) :
    (∫ x in unitSlab h a, ⟪orthogonalAverage f x, v x⟫_ℝ) = ∫ x in unitSlab h a, ⟪f x, v x⟫_ℝ := by
  let R (x : Cartesian) := ⟪rotationAverage f x, v x⟫_ℝ
  let S (x : Cartesian) := ⟪reflection (rotationAverage f (reflection x)), v x⟫_ℝ
  have hRI : IntegrableOn R (unitSlab h a) := integrable_inner_rotationAverage hI hProd
  have hEq : S =ᵐ[volume.restrict (unitSlab h a)] fun x => R (reflection x) := by
    filter_upwards [ae_restrict_mem hD] with x hx
    simpa only [S, R, vectorPull, reflection_symm] using
      (inner_vectorPull_eq (f := rotationAverage f) (A := reflection) (hRef x hx))
  have hSI : IntegrableOn S (unitSlab h a) :=
    (integrable_unitSlab_precomp reflection hD (reflection_mem_unitSlab h a) hRI).congr hEq.symm
  have hS := (integral_congr_ae hEq).trans
    (integral_unitSlab_precomp_eq reflection hD (reflection_mem_unitSlab h a) R)
  have hR := integral_inner_rotationAverage_eq hD hRot hI hProd
  simp only [orthogonalAverage, real_inner_smul_left, inner_add_left]
  change (∫ x in unitSlab h a, (1 / 2 : ℝ) * (R x + S x)) = _
  rw [integral_const_mul, integral_add hRI hSI, hS]
  change (1 / 2 : ℝ) * ((∫ x in unitSlab h a, R x) + ∫ x in unitSlab h a, R x) = _
  unfold R
  rw [hR]
  ring

end DropFormation.Manuscript.AppB.Lemma01VectorPairing
