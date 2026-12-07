import DropFormation.Manuscript.AppB.Lemma01OrbitMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Essential supremum of the averaged force

The endpoint in Lemma B.1 takes only an L∞ force. Preservation of its
bound is an almost-everywhere statement in the slab and angle measures.
-/

namespace DropFormation.Manuscript.AppB.Lemma01AverageEssentialSup

open Filter MeasureTheory Set Lemma01OrthogonalAction Lemma01VectorAverage
open Lemma01VectorPairing Lemma01OrbitMeasure
open ScreenedPressureSlab (unitSlab)
open scoped ENNReal

theorem rotationAverage_ae_bound {h : ℝ → ℝ} {a K : ℝ} {f : Cartesian → Cartesian}
    (hD : MeasurableSet (unitSlab h a))
    (hBound : ∀ᵐ x ∂volume.restrict (unitSlab h a), ‖f x‖ ≤ K) :
    ∀ᵐ x ∂volume.restrict (unitSlab h a), ‖rotationAverage f x‖ ≤ K := by
  let μ := volume.restrict (unitSlab h a)
  have hOrbit := (measurePreserving_rotatedPoint hD).quasiMeasurePreserving.ae hBound
  have hJoint : ∀ᵐ q : Real.Angle × Cartesian ∂angleHaar.prod μ,
      ‖vectorPull (rotation q.1) f q.2‖ ≤ K := by
    filter_upwards [hOrbit] with q hq
    simpa only [vectorPull, LinearIsometryEquiv.norm_map] using hq
  have hSwap : ∀ᵐ q : Cartesian × Real.Angle ∂μ.prod angleHaar,
      ‖vectorPull (rotation q.2) f q.1‖ ≤ K :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hJoint
  filter_upwards [Measure.ae_ae_of_ae_prod hSwap] with x hx
  simpa only [rotationAverage, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := angleHaar) hx)

/-- The essential supremum bound survives both connected components of O(2). -/
theorem orthogonalAverage_ae_bound {h : ℝ → ℝ} {a K : ℝ} {f : Cartesian → Cartesian}
    (hD : MeasurableSet (unitSlab h a))
    (hBound : ∀ᵐ x ∂volume.restrict (unitSlab h a), ‖f x‖ ≤ K) :
    ∀ᵐ x ∂volume.restrict (unitSlab h a), ‖orthogonalAverage f x‖ ≤ K := by
  have hRot := rotationAverage_ae_bound hD hBound
  have hMeasure := measurePreserving_unitSlab_restrict reflection hD (reflection_mem_unitSlab h a)
  have hRef := hMeasure.quasiMeasurePreserving.ae hRot
  filter_upwards [hRot, hRef] with x hx hxRef
  have hRef' : ‖reflection (rotationAverage f (reflection x))‖ ≤ K := by
    rw [LinearIsometryEquiv.norm_map]
    exact hxRef
  rw [orthogonalAverage, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    _ ≤ (1 / 2 : ℝ) * (‖rotationAverage f x‖ + ‖reflection (rotationAverage f (reflection x))‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ K := by linarith only [hx, hRef']

/-- The body force norm used at `s = 1` does not increase under averaging. -/
theorem orthogonalAverage_memLp_top_norm_le {h : ℝ → ℝ} {a : ℝ} {f : Cartesian → Cartesian}
    (hD : MeasurableSet (unitSlab h a)) (hf : MemLp f ∞ (volume.restrict (unitSlab h a))) :
    MemLp (orthogonalAverage f) ∞ (volume.restrict (unitSlab h a)) ∧
      lpNorm (orthogonalAverage f) ∞ (volume.restrict (unitSlab h a)) ≤
        lpNorm f ∞ (volume.restrict (unitSlab h a)) := by
  let μ := volume.restrict (unitSlab h a)
  let C := lpNorm f ∞ μ
  have hBound := orthogonalAverage_ae_bound hD (ae_le_lpNorm_exponent_top hf)
  have hAngle := (memLp_vectorPull_rotation hD hf).aestronglyMeasurable.prod_swap
  have hRot : AEStronglyMeasurable (rotationAverage f) μ := hAngle.integral_prod_right'
  have hMeasure := measurePreserving_unitSlab_restrict reflection hD (reflection_mem_unitSlab h a)
  have hReflect : AEStronglyMeasurable (fun x => reflection (rotationAverage f (reflection x))) μ := by
    have hComp := reflection.continuous.comp_aestronglyMeasurable (hRot.comp_measurePreserving hMeasure)
    exact hComp
  have hMeas : AEStronglyMeasurable (orthogonalAverage f) μ :=
    (hRot.add hReflect).const_smul (1 / 2 : ℝ)
  refine ⟨memLp_top_of_bound hMeas C hBound, ?_⟩
  rw [← toReal_eLpNorm hMeas, eLpNorm_exponent_top]
  exact ENNReal.toReal_le_of_le_ofReal lpNorm_nonneg (eLpNormEssSup_le_of_ae_bound hBound)

end DropFormation.Manuscript.AppB.Lemma01AverageEssentialSup
