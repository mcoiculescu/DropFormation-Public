import DropFormation.Manuscript.AppB.Lemma01VectorAverage
import DropFormation.Manuscript.AppB.Lemma01TensorAverage
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiating the averaged tests in Lemma B.1

The derivative is the corresponding conjugated average of the derivatives.
Compactness of the rotation orbits supplies the local integrable majorant.
-/

namespace DropFormation.Manuscript.AppB.Lemma01AverageDerivative

open Filter MeasureTheory Set
open Lemma01OrthogonalAction Lemma01VectorAverage Lemma01TensorAverage

noncomputable section

theorem hasFDerivAt_vectorPull (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) {f : Cartesian → Cartesian}
    {D : Tensor} {x : Cartesian} (hF : HasFDerivAt f D (A x)) :
    HasFDerivAt (vectorPull A f) (tensorConjugation A D) x := by
  let L := A.toContinuousLinearEquiv.toContinuousLinearMap
  let Linv := A.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hD : Linv.comp (D.comp L) = tensorConjugation A D := by
    apply ContinuousLinearMap.ext
    intro y
    exact (tensorConjugation_apply A D y).symm
  have hComp := hF.comp x L.hasFDerivAt
  have hLift := Linv.hasFDerivAt.comp x hComp
  rw [← hD]
  exact hLift

def rotationAverageDerivative (f : Cartesian → Cartesian) (x : Cartesian) : Tensor :=
  ∫ θ : Real.Angle, tensorConjugation (rotation θ) (fderiv ℝ f (rotation θ x)) ∂angleHaar

def orthogonalAverageDerivative (f : Cartesian → Cartesian) (x : Cartesian) : Tensor :=
  (1 / 2 : ℝ) • (rotationAverageDerivative f x +
    tensorConjugation reflection (rotationAverageDerivative f (reflection x)))

private theorem continuous_uncurry_vectorPull_rotation {f : Cartesian → Cartesian}
    (hf : Continuous f) : Continuous (fun p : Cartesian × Real.Angle => vectorPull (rotation p.2) f p.1) := by
  have hOrbit : Continuous (fun p : Cartesian × Real.Angle => rotation p.2 p.1) :=
    continuous_rotation_uncurry.comp (continuous_snd.prodMk continuous_fst)
  have hNeg : Continuous (fun p : Cartesian × Real.Angle => -p.2) :=
    continuous_neg.comp continuous_snd
  unfold vectorPull
  simp only [rotation_symm]
  exact continuous_rotation_uncurry.comp (hNeg.prodMk (hf.comp hOrbit))

set_option maxHeartbeats 1200000 in
private theorem continuous_uncurry_rotationDerivativeIntegrand {f : Cartesian → Cartesian}
    (hf : ContDiff ℝ 1 f) : Continuous (fun p : Cartesian × Real.Angle =>
      tensorConjugation (rotation p.2) (fderiv ℝ f (rotation p.2 p.1))) := by
  have hOrbit : Continuous (fun p : Cartesian × Real.Angle => rotation p.2 p.1) :=
    continuous_rotation_uncurry.comp (continuous_snd.prodMk continuous_fst)
  have hDer : Continuous (fun p : Cartesian × Real.Angle => fderiv ℝ f (rotation p.2 p.1)) :=
    (contDiff_one_iff_fderiv.mp hf).2.comp hOrbit
  have hAngle : Continuous (fun p : Cartesian × Real.Angle => p.2) := continuous_snd
  let orientation (p : Cartesian × Real.Angle) := (p.2, fderiv ℝ f (rotation p.2 p.1))
  have hOrientation : Continuous orientation := hAngle.prodMk hDer
  change Continuous ((fun q : Real.Angle × Tensor => tensorConjugation (rotation q.1) q.2) ∘ orientation)
  exact continuous_rotation_tensorConjugation.comp hOrientation

set_option maxHeartbeats 1200000 in
theorem hasFDerivAt_rotationAverage {f : Cartesian → Cartesian} (hf : ContDiff ℝ 1 f)
    (x : Cartesian) : HasFDerivAt (rotationAverage f) (rotationAverageDerivative f x) x := by
  let V (y : Cartesian) (θ : Real.Angle) := vectorPull (rotation θ) f y
  let J (y : Cartesian) (θ : Real.Angle) := tensorConjugation (rotation θ) (fderiv ℝ f (rotation θ y))
  have hV : Continuous (fun p : Cartesian × Real.Angle => V p.1 p.2) :=
    continuous_uncurry_vectorPull_rotation hf.continuous
  have hJ : Continuous (fun p : Cartesian × Real.Angle => J p.1 p.2) :=
    continuous_uncurry_rotationDerivativeIntegrand hf
  have hPick (y : Cartesian) : Continuous (fun θ : Real.Angle => (y, θ)) :=
    continuous_const.prodMk continuous_id
  have hVc (y : Cartesian) : Continuous (V y) := hV.comp (hPick y)
  have hJc (y : Cartesian) : Continuous (J y) := by
    change Continuous ((fun p : Cartesian × Real.Angle => J p.1 p.2) ∘ fun θ : Real.Angle => (y, θ))
    exact hJ.comp (hPick y)
  let U := (fun p : Real.Angle × Cartesian => rotation p.1 p.2) ''
    ((univ : Set Real.Angle) ×ˢ Metric.closedBall x 1)
  have hU : IsCompact U :=
    (isCompact_univ.prod (isCompact_closedBall x 1)).image continuous_rotation_uncurry
  obtain ⟨C, hC⟩ := hU.exists_bound_of_continuousOn (contDiff_one_iff_fderiv.mp hf).2.continuousOn
  have hBound (θ : Real.Angle) (y : Cartesian) (hy : y ∈ Metric.ball x 1) : ‖J y θ‖ ≤ C := by
    change ‖tensorConjugation (rotation θ) (fderiv ℝ f (rotation θ y))‖ ≤ C
    rw [norm_tensorConjugation]
    have hPair : (θ, y) ∈ (univ : Set Real.Angle) ×ˢ Metric.closedBall x 1 :=
      ⟨mem_univ θ, Metric.ball_subset_closedBall hy⟩
    exact hC _ (show rotation θ y ∈ U from ⟨(θ, y), hPair, rfl⟩)
  have hDiff (θ : Real.Angle) (y : Cartesian) : HasFDerivAt (fun z => V z θ) (J y θ) y :=
    hasFDerivAt_vectorPull (rotation θ) ((contDiff_one_iff_fderiv.mp hf).1 _).hasFDerivAt
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := V) (F' := J)
    (Metric.ball_mem_nhds x zero_lt_one) (.of_forall fun y => (hVc y).aestronglyMeasurable)
    ((hVc x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace (V x)))
    (hJc x).aestronglyMeasurable (.of_forall hBound) (integrable_const C)
    (.of_forall fun θ y _ => hDiff θ y)

theorem continuous_rotationAverageDerivative {f : Cartesian → Cartesian} (hf : ContDiff ℝ 1 f) :
    Continuous (rotationAverageDerivative f) := by
  let J (x : Cartesian) (θ : Real.Angle) := tensorConjugation (rotation θ) (fderiv ℝ f (rotation θ x))
  have hCont : Continuous (Function.uncurry J) := continuous_uncurry_rotationDerivativeIntegrand hf
  have h := continuous_parametric_integral_of_continuous
    (μ := angleHaar) (s := (univ : Set Real.Angle))
    (f := J) hCont isCompact_univ
  rw [show rotationAverageDerivative f = (fun x => ∫ θ in (univ : Set Real.Angle), J x θ ∂angleHaar) by
    funext x
    exact (setIntegral_univ (μ := angleHaar) (f := J x)).symm]
  exact h

theorem hasFDerivAt_orthogonalAverage {f : Cartesian → Cartesian} (hf : ContDiff ℝ 1 f)
    (x : Cartesian) : HasFDerivAt (orthogonalAverage f) (orthogonalAverageDerivative f x) x := by
  have hA := hasFDerivAt_rotationAverage hf x
  have hB := hasFDerivAt_vectorPull reflection (hasFDerivAt_rotationAverage hf (reflection x))
  have hF := (hA.add hB).const_smul (1 / 2 : ℝ)
  have hEq : orthogonalAverage f = (1 / 2 : ℝ) • (rotationAverage f +
      vectorPull reflection (rotationAverage f)) := by
    funext y
    change _ = (1 / 2 : ℝ) • (rotationAverage f y + vectorPull reflection (rotationAverage f) y)
    rw [vectorPull, reflection_symm]
    rfl
  rw [hEq]
  exact hF

theorem contDiff_one_orthogonalAverage {f : Cartesian → Cartesian} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (orthogonalAverage f) := by
  have hA := continuous_rotationAverageDerivative hf
  have hB : Continuous (fun x : Cartesian =>
      tensorConjugation reflection (rotationAverageDerivative f (reflection x))) :=
    (tensorConjugation reflection).continuous.comp (hA.comp reflection.continuous)
  refine contDiff_one_iff_hasFDerivAt.mpr
    ⟨orthogonalAverageDerivative f, ?_, hasFDerivAt_orthogonalAverage hf⟩
  exact (hA.add hB).const_smul (1 / 2 : ℝ)

/-- Orthogonal averaging preserves support in any fixed set of axial coordinates. -/
theorem orthogonalAverage_zero_of_axial_set {f : Cartesian → Cartesian} {K : Set ℝ}
    (hf : ∀ x, x 2 ∉ K → f x = 0) {x : Cartesian} (hx : x 2 ∉ K) :
    orthogonalAverage f x = 0 := by
  have hZero (y : Cartesian) (hy : y 2 ∉ K) : rotationAverage f y = 0 := by
    unfold rotationAverage
    have hEq : (fun θ : Real.Angle => vectorPull (rotation θ) f y) = fun _ => 0 := by
      funext θ
      rw [vectorPull, hf]
      · exact map_zero _
      · simpa only [rotation_axial] using hy
    rw [hEq, integral_zero]
  have hxRef : reflection x 2 ∉ K := by simpa only [reflection_axial] using hx
  simp only [orthogonalAverage, hZero x hx, hZero (reflection x) hxRef, map_zero, add_zero, smul_zero]

/-- An end-zero strip remains end-zero under the orthogonal average. -/
theorem orthogonalAverage_zero_of_axial {f : Cartesian → Cartesian} {a : ℝ}
    (hf : ∀ x, a ≤ |x 2| → f x = 0) {x : Cartesian} (hx : a ≤ |x 2|) :
    orthogonalAverage f x = 0 :=
  orthogonalAverage_zero_of_axial_set (K := {z | |z| < a})
    (fun z hz => hf z (le_of_not_gt hz)) (not_lt_of_ge hx)

end

end DropFormation.Manuscript.AppB.Lemma01AverageDerivative
