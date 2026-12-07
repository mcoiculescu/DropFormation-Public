import DropFormation.Manuscript.AppB.Lemma01VectorPairing
import DropFormation.Manuscript.AppB.Lemma01TensorPairing
import DropFormation.Manuscript.AppB.Lemma01Pressure
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The slab and angle product measure

Rotation acts by a measure-preserving skew map on the product of the angle
circle and the slab. Consequently the transported weak fields have the
same integrability as their original representatives.
-/

namespace DropFormation.Manuscript.AppB.Lemma01OrbitMeasure

open Filter MeasureTheory Set Lemma01OrthogonalAction Lemma01VectorAverage
open Lemma01TensorAverage Lemma01VectorPairing
open ScreenedPressureSlab (unitSlab)
open scoped ENNReal InnerProductSpace

theorem measurePreserving_rotation_skewVolume {h : ℝ → ℝ} {a : ℝ}
    (hD : MeasurableSet (unitSlab h a)) :
    MeasurePreserving (fun p : Real.Angle × Cartesian => (p.1, rotation p.1 p.2))
      (angleHaar.prod (volume.restrict (unitSlab h a)))
      (angleHaar.prod (volume.restrict (unitSlab h a))) :=
  (MeasurePreserving.id angleHaar).skew_product continuous_rotation_uncurry.measurable
    (.of_forall fun θ => (measurePreserving_unitSlab_restrict (rotation θ) hD
      (rotation_mem_unitSlab θ h a)).map_eq)

theorem measurePreserving_rotatedPoint {h : ℝ → ℝ} {a : ℝ}
    (hD : MeasurableSet (unitSlab h a)) :
    MeasurePreserving (fun p : Real.Angle × Cartesian => rotation p.1 p.2)
      (angleHaar.prod (volume.restrict (unitSlab h a))) (volume.restrict (unitSlab h a)) :=
  measurePreserving_snd.comp (measurePreserving_rotation_skewVolume hD)

theorem memLp_vectorPull_rotation {h : ℝ → ℝ} {a : ℝ} {p : ℝ≥0∞}
    (hD : MeasurableSet (unitSlab h a)) {f : Cartesian → Cartesian}
    (hf : MemLp f p (volume.restrict (unitSlab h a))) :
    MemLp (fun q : Real.Angle × Cartesian => vectorPull (rotation q.1) f q.2) p
      (angleHaar.prod (volume.restrict (unitSlab h a))) := by
  have hF := hf.comp_measurePreserving (measurePreserving_rotatedPoint hD)
  have hm := measurable_fst.neg.aemeasurable.prodMk hF.aestronglyMeasurable.aemeasurable
  have hMeas := (continuous_rotation_uncurry.measurable.comp_aemeasurable hm).aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · change AEStronglyMeasurable (fun q : Real.Angle × Cartesian => rotation (-q.1) (f (rotation q.1 q.2)))
      (angleHaar.prod (volume.restrict (unitSlab h a))) at hMeas
    simpa only [vectorPull, rotation_symm] using hMeas
  · have hNorm (q : Real.Angle × Cartesian) : ‖vectorPull (rotation q.1) f q.2‖ = ‖f (rotation q.1 q.2)‖ :=
      (rotation q.1).symm.norm_map _
    exact (eLpNorm_congr_norm_ae (Eventually.of_forall hNorm)).trans_lt hF.eLpNorm_lt_top

theorem memLp_tensorPull_rotation {h : ℝ → ℝ} {a : ℝ} {p : ℝ≥0∞}
    (hD : MeasurableSet (unitSlab h a)) {Φ : Cartesian → Tensor}
    (hΦ : MemLp Φ p (volume.restrict (unitSlab h a))) :
    MemLp (fun q : Real.Angle × Cartesian => tensorConjugation (rotation q.1) (Φ (rotation q.1 q.2))) p
      (angleHaar.prod (volume.restrict (unitSlab h a))) := by
  have hF := hΦ.comp_measurePreserving (measurePreserving_rotatedPoint hD)
  have hm := measurable_fst.aemeasurable.prodMk hF.aestronglyMeasurable.aemeasurable
  refine ⟨(continuous_rotation_tensorConjugation.measurable.comp_aemeasurable hm).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_congr_norm_ae (.of_forall fun q : Real.Angle × Cartesian =>
    norm_tensorConjugation (rotation q.1) (Φ (rotation q.1 q.2)))]
  exact hF.eLpNorm_lt_top

theorem ae_integrable_angle_of_memLp {h : ℝ → ℝ} {a : ℝ}
    (hD : MeasurableSet (unitSlab h a)) [IsFiniteMeasure (volume.restrict (unitSlab h a))]
    {f : Cartesian → Cartesian} (hf : MemLp f 2 (volume.restrict (unitSlab h a))) :
    ∀ᵐ x ∂volume.restrict (unitSlab h a), Integrable (fun θ => vectorPull (rotation θ) f x) angleHaar :=
  (MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) (memLp_vectorPull_rotation hD hf)).prod_left_ae

theorem integrable_rotatedVectorPairing_of_memLp {h : ℝ → ℝ} {a : ℝ}
    (hD : MeasurableSet (unitSlab h a)) {f v : Cartesian → Cartesian}
    (hf : MemLp f 2 (volume.restrict (unitSlab h a))) (hv : MemLp v 2 (volume.restrict (unitSlab h a))) :
    Integrable (fun q : Cartesian × Real.Angle => ⟪vectorPull (rotation q.2) f q.1, v q.1⟫_ℝ)
      ((volume.restrict (unitSlab h a)).prod angleHaar) := by
  have hF := memLp_vectorPull_rotation hD hf
  have hV : MemLp (fun q : Real.Angle × Cartesian => v q.2) 2
      (angleHaar.prod (volume.restrict (unitSlab h a))) := hv.comp_measurePreserving measurePreserving_snd
  have hPair : Integrable (fun q : Real.Angle × Cartesian => ⟪vectorPull (rotation q.1) f q.2, v q.2⟫_ℝ)
      (angleHaar.prod (volume.restrict (unitSlab h a))) := by
    refine (L2.integrable_inner (𝕜 := ℝ) (hF.toLp _) (hV.toLp _)).congr ?_
    filter_upwards [hF.coeFn_toLp, hV.coeFn_toLp] with q hqF hqV
    rw [hqF, hqV]
  exact hPair.swap

/-- Square-integrable volume tensors give jointly integrable rotated stress pairings. -/
theorem integrable_rotatedTensorPairing_of_memLp {h : ℝ → ℝ} {a : ℝ}
    (hD : MeasurableSet (unitSlab h a)) {Φ S : Cartesian → Tensor}
    (hΦ : MemLp Φ 2 (volume.restrict (unitSlab h a)))
    (hS : MemLp S 2 (volume.restrict (unitSlab h a))) :
    Integrable (fun q : Real.Angle × Cartesian => Lemma01TensorPairing.rotatedTensorPairing Φ S q.1 q.2)
      (angleHaar.prod (volume.restrict (unitSlab h a))) := by
  have hPull := memLp_tensorPull_rotation hD hΦ
  have hBase : MemLp (fun q : Real.Angle × Cartesian => S q.2) 2
      (angleHaar.prod (volume.restrict (unitSlab h a))) := hS.comp_measurePreserving measurePreserving_snd
  exact Lemma01Pressure.integrable_frobeniusPairing hPull hBase

end DropFormation.Manuscript.AppB.Lemma01OrbitMeasure
