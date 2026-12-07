import DropFormation.Manuscript.AppB.Lemma01OrbitMeasure
import DropFormation.Manuscript.AppB.Lemma01TensorAverage
import DropFormation.Manuscript.AppB.Lemma01VectorAverage
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Square-integrable orthogonal averages

Normalized angular Haar measure and reflection averaging contract the velocity
and tensor norms in the square-integrable spaces on the graph slab.
-/

namespace DropFormation.Manuscript.AppB.Lemma01AverageL2

open Filter MeasureTheory Set
open Lemma01OrthogonalAction Lemma01VectorAverage Lemma01VectorPairing
open Lemma01TensorAverage Lemma01OrbitMeasure
open ScreenedPressureSlab (unitSlab)
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem norm_sq_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ (univ : Set E) (fun z : E => ‖z‖ ^ 2) :=
  (convexOn_univ_norm (E := E)).pow (fun x _ => norm_nonneg x) 2

private theorem integral_angleAverage_memLp_sq_le {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} [SFinite μ] {F : Real.Angle × X → E}
    (hF : MemLp F 2 (angleHaar.prod μ)) :
    MemLp (fun x => ∫ θ : Real.Angle, F (θ, x) ∂angleHaar) 2 μ ∧
      (∫ x, ‖∫ θ : Real.Angle, F (θ, x) ∂angleHaar‖ ^ 2 ∂μ) ≤
        ∫ q, ‖F q‖ ^ 2 ∂angleHaar.prod μ := by
  have hSq := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hPoint : ∀ᵐ x ∂μ, ‖∫ θ : Real.Angle, F (θ, x) ∂angleHaar‖ ^ 2 ≤
      ∫ θ : Real.Angle, ‖F (θ, x)‖ ^ 2 ∂angleHaar := by
    filter_upwards [hF.aestronglyMeasurable.prodMk_right, hSq.prod_left_ae] with x hM hI
    have hLp := (memLp_two_iff_integrable_sq_norm hM).mpr hI
    exact (norm_sq_convex (E := E)).map_integral_le (continuous_norm.pow 2).continuousOn
      isClosed_univ (Eventually.of_forall fun _ => mem_univ _) (hLp.integrable (by norm_num)) hI
  have hMean := hF.aestronglyMeasurable.prod_swap.integral_prod_right'
  have hMeanSq := hSq.integral_prod_right.mono_nonneg (hMean.norm.pow 2)
    (Eventually.of_forall fun _ => sq_nonneg _) hPoint
  exact ⟨(memLp_two_iff_integrable_sq_norm hMean).mpr hMeanSq,
    (integral_mono_ae hMeanSq hSq.integral_prod_right hPoint).trans_eq (integral_prod_symm _ hSq).symm⟩

theorem angular_rotation_contraction {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {h : ℝ → ℝ} {a : ℝ} (hD : MeasurableSet (unitSlab h a))
    {f : Cartesian → E} {F : Real.Angle × Cartesian → E}
    (hf : MemLp f 2 (volume.restrict (unitSlab h a)))
    (hF : MemLp F 2 (angleHaar.prod (volume.restrict (unitSlab h a))))
    (hNorm : ∀ q, ‖F q‖ = ‖f (rotation q.1 q.2)‖) :
    MemLp (fun x => ∫ θ : Real.Angle, F (θ, x) ∂angleHaar) 2 (volume.restrict (unitSlab h a)) ∧
      (∫ x in unitSlab h a, ‖∫ θ : Real.Angle, F (θ, x) ∂angleHaar‖ ^ 2) ≤
        ∫ x in unitSlab h a, ‖f x‖ ^ 2 := by
  let μ := volume.restrict (unitSlab h a)
  let g (x : Cartesian) := ‖f x‖ ^ 2
  have hg := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hMP := measurePreserving_rotatedPoint hD
  have hMap : AEStronglyMeasurable g (Measure.map (fun q : Real.Angle × Cartesian =>
      rotation q.1 q.2) (angleHaar.prod μ)) := by
    rw [hMP.map_eq]
    exact hg.aestronglyMeasurable
  have hInt : (∫ q, ‖F q‖ ^ 2 ∂angleHaar.prod μ) = ∫ x, g x ∂μ := by
    simp_rw [hNorm]
    rw [← integral_map hMP.measurable.aemeasurable hMap, hMP.map_eq]
  obtain ⟨hMean, hh⟩ := integral_angleAverage_memLp_sq_le hF
  exact ⟨hMean, hh.trans_eq hInt⟩

theorem norm_half_add_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) : ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 ≤ (1 / 2 : ℝ) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have hTriangle := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2
    (norm_add_le x y)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  nlinarith only [hTriangle, sq_nonneg (‖x‖ - ‖y‖)]

private theorem reflection_midpoint_contraction {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {h : ℝ → ℝ} {a : ℝ}
    (hD : MeasurableSet (unitSlab h a)) {g : Cartesian → E}
    (hg : MemLp g 2 (volume.restrict (unitSlab h a)))
    (R : E →L[ℝ] E) (hR : ∀ v, ‖R v‖ = ‖v‖) :
    MemLp (fun x => (1 / 2 : ℝ) • (g x + R (g (reflection x)))) 2
      (volume.restrict (unitSlab h a)) ∧
      (∫ x in unitSlab h a, ‖(1 / 2 : ℝ) • (g x + R (g (reflection x)))‖ ^ 2) ≤
        ∫ x in unitSlab h a, ‖g x‖ ^ 2 := by
  let b (x : Cartesian) := R (g (reflection x))
  have hRef := measurePreserving_unitSlab_restrict reflection hD (reflection_mem_unitSlab h a)
  have hb : MemLp b 2 (volume.restrict (unitSlab h a)) := R.comp_memLp' (hg.comp_measurePreserving hRef)
  have hAvg := (hg.add hb).const_smul (1 / 2 : ℝ)
  have hI := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hBI := (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb
  have hAI := (memLp_two_iff_integrable_sq_norm hAvg.aestronglyMeasurable).mp hAvg
  have hEq : (∫ x in unitSlab h a, ‖b x‖ ^ 2) = ∫ x in unitSlab h a, ‖g x‖ ^ 2 := by
    simp_rw [b, hR]
    exact integral_unitSlab_precomp_eq reflection hD (reflection_mem_unitSlab h a) (fun x => ‖g x‖ ^ 2)
  refine ⟨hAvg, ?_⟩
  calc
    _ ≤ ∫ x in unitSlab h a, (1 / 2 : ℝ) * (‖g x‖ ^ 2 + ‖b x‖ ^ 2) :=
      integral_mono hAI ((hI.add hBI).const_mul _) (fun x => norm_half_add_sq (g x) (b x))
    _ = _ := by rw [integral_const_mul, integral_add hI hBI, hEq]; ring

theorem rotationAverage_memLp_sq_le {h : ℝ → ℝ} {a : ℝ} (hD : MeasurableSet (unitSlab h a))
    {u : Cartesian → Cartesian} (hu : MemLp u 2 (volume.restrict (unitSlab h a))) :
    MemLp (rotationAverage u) 2 (volume.restrict (unitSlab h a)) ∧
      (∫ x in unitSlab h a, ‖rotationAverage u x‖ ^ 2) ≤ ∫ x in unitSlab h a, ‖u x‖ ^ 2 :=
  angular_rotation_contraction hD hu (memLp_vectorPull_rotation hD hu)
    (fun q => (rotation q.1).symm.norm_map (u (rotation q.1 q.2)))

/-- The manuscript's orthogonal average contracts the velocity L² norm. -/
theorem orthogonalAverage_memLp_sq_le {h : ℝ → ℝ} {a : ℝ} (hD : MeasurableSet (unitSlab h a))
    {u : Cartesian → Cartesian} (hu : MemLp u 2 (volume.restrict (unitSlab h a))) :
    MemLp (orthogonalAverage u) 2 (volume.restrict (unitSlab h a)) ∧
      (∫ x in unitSlab h a, ‖orthogonalAverage u x‖ ^ 2) ≤ ∫ x in unitSlab h a, ‖u x‖ ^ 2 := by
  obtain ⟨hRot, hRotBound⟩ := rotationAverage_memLp_sq_le hD hu
  obtain ⟨hAvg, hAvgBound⟩ := reflection_midpoint_contraction hD hRot
    reflection.toContinuousLinearEquiv.toContinuousLinearMap reflection.norm_map
  exact ⟨hAvg, hAvgBound.trans hRotBound⟩

theorem rotationalTensorAverage_memLp_sq_le {h : ℝ → ℝ} {a : ℝ}
    (hD : MeasurableSet (unitSlab h a)) {D : Cartesian → Tensor}
    (hD₂ : MemLp D 2 (volume.restrict (unitSlab h a))) :
    MemLp (rotationalTensorAverage D) 2 (volume.restrict (unitSlab h a)) ∧
      (∫ x in unitSlab h a, ‖rotationalTensorAverage D x‖ ^ 2) ≤ ∫ x in unitSlab h a, ‖D x‖ ^ 2 :=
  angular_rotation_contraction hD hD₂ (memLp_tensorPull_rotation hD hD₂)
    (fun q => norm_tensorConjugation (rotation q.1) (D (rotation q.1 q.2)))

theorem orthogonalTensorAverage_memLp_sq_le {h : ℝ → ℝ} {a : ℝ}
    (hD : MeasurableSet (unitSlab h a)) {D : Cartesian → Tensor}
    (hD₂ : MemLp D 2 (volume.restrict (unitSlab h a))) :
    MemLp (orthogonalTensorAverage D) 2 (volume.restrict (unitSlab h a)) ∧
      (∫ x in unitSlab h a, ‖orthogonalTensorAverage D x‖ ^ 2) ≤ ∫ x in unitSlab h a, ‖D x‖ ^ 2 := by
  obtain ⟨hRot, hRotBound⟩ := rotationalTensorAverage_memLp_sq_le hD hD₂
  obtain ⟨hAvg, hAvgBound⟩ := reflection_midpoint_contraction hD hRot
    (tensorConjugation reflection).toContinuousLinearMap (norm_tensorConjugation reflection)
  exact ⟨hAvg, hAvgBound.trans hRotBound⟩

def divergenceFunctional : Tensor →L[ℝ] ℝ :=
  frobeniusPairingFunctional (ContinuousLinearMap.id ℝ Cartesian)

theorem divergenceFunctional_apply (T : Tensor) : divergenceFunctional T = divergenceOf T := by
  rw [divergenceFunctional, frobeniusPairingFunctional_apply]
  change (∑ i : Fin 3, ⟪T (EuclideanSpace.single i 1),
    (ContinuousLinearMap.id ℝ Cartesian) (EuclideanSpace.single i 1)⟫_ℝ) = divergenceOf T
  simp only [ContinuousLinearMap.id_apply, EuclideanSpace.inner_single_right, RCLike.conj_to_real,
    one_mul, divergenceOf]

theorem divergenceOf_tensorConjugation (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (D : Tensor) :
    divergenceOf (tensorConjugation A D) = divergenceOf D := by
  have hId : tensorConjugation A.symm (ContinuousLinearMap.id ℝ Cartesian) =
      ContinuousLinearMap.id ℝ Cartesian := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [tensorConjugation_apply, ContinuousLinearMap.id_apply,
      LinearIsometryEquiv.symm_apply_apply]
  simp only [← divergenceFunctional_apply, divergenceFunctional, frobeniusPairingFunctional_apply,
    frobeniusPairing_tensorConjugation_left, hId]

end

end DropFormation.Manuscript.AppB.Lemma01AverageL2
