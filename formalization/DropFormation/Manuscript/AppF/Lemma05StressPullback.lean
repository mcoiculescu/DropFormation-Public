import DropFormation.Definitions.TubeGeometryLemmas
import DropFormation.Manuscript.AppC.Prop01GraphChange
import DropFormation.Manuscript.S02.Prop01Balance

/-!
# Closed-tube stress pullback in Lemma F.5

The graph chart maps the closed unit tube to the closed physical tube.
The within derivative obeys the chain rule on these closed sets, and
the inverse differential recovers the physical stress at the wall.
-/

namespace DropFormation.Manuscript.AppF.Lemma05StressPullback

open Set
open DropFormation.Manuscript.AppC.Prop01GraphChange
open DropFormation.Manuscript.S02.Prop01Balance (axialStressColumn sectionPoint)

theorem mapsTo_radialMap_closedTube {L : ℝ} {h : AddCircle L → ℝ}
    (hh : Continuous h) (hPos : ∀ z, 0 < h z) :
    MapsTo (radialMap (liftCircle L h)) (liftedClosedTube (fun _ : AddCircle L => 1))
      (liftedClosedTube h) := by
  intro x hx
  have hUnit : tubeDefiningFunction (fun _ : AddCircle L => 1) x ≤ 0 :=
    (mem_liftedClosedTube_iff_definingFunction_le continuous_const (fun _ => zero_lt_one)).1 hx
  have hScale : tubeDefiningFunction h (radialMap (liftCircle L h) x) =
      liftCircle L h (x 2) ^ 2 * tubeDefiningFunction (fun _ : AddCircle L => 1) x := by
    simp only [tubeDefiningFunction, radialMap_zero, radialMap_one, radialMap_two]
    rw [show liftCircle L (fun _ : AddCircle L => (1 : ℝ)) (x 2) = 1 from rfl]
    ring
  apply (mem_liftedClosedTube_iff_definingFunction_le hh hPos).2
  rw [hScale]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hUnit

theorem sectionPoint_mem_closedUnitTube {L : ℝ} {x : Transverse} (z : ℝ)
    (hx : x ∈ Metric.closedBall (0 : Transverse) 1) :
    sectionPoint x z ∈ liftedClosedTube (fun _ : AddCircle L => 1) := by
  have hNorm : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hSq := (sq_le_sq₀ (norm_nonneg x) (zero_le_one : (0 : ℝ) ≤ 1)).2 hNorm
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hSq
  apply (mem_liftedClosedTube_iff_definingFunction_le continuous_const (fun _ => zero_lt_one)).2
  change x 0 ^ 2 + x 1 ^ 2 - (1 : ℝ) ^ 2 ≤ 0
  exact sub_nonpos.mpr hSq

/-- The closed-cylinder derivative composed with the inverse chart
differential gives the physical derivative within the closed tube. -/
theorem fderivWithin_velocity_radialMap {L : ℝ} {h : AddCircle L → ℝ} {u : Velocity L}
    (hh : Continuous h) (hPos : ∀ z, 0 < h z) (hDiff : Differentiable ℝ (liftCircle L h))
    (hu : ContDiffOn ℝ 1 (liftField L u) (liftedClosedTube h)) {x : Cartesian}
    (hx : x ∈ liftedClosedTube (fun _ : AddCircle L => 1)) :
    fderivWithin ℝ (liftField L u) (liftedClosedTube h) (radialMap (liftCircle L h) x) =
      (fderivWithin ℝ (liftField L u ∘ radialMap (liftCircle L h))
        (liftedClosedTube (fun _ : AddCircle L => 1)) x).comp
        (inverseDifferential 1 (liftCircle L h) x) := by
  let H := liftCircle L h
  let K := liftedClosedTube (fun _ : AddCircle L => 1)
  have hMap : MapsTo (radialMap H) K (liftedClosedTube h) := mapsTo_radialMap_closedTube hh hPos
  have hUnique : UniqueDiffOn ℝ K :=
    uniqueDiffOn_liftedClosedTube continuous_const (fun _ => zero_lt_one)
      (show Differentiable ℝ (fun _ : ℝ => (1 : ℝ)) from differentiable_const 1)
  have hChart : HasFDerivAt (radialMap H) (differential 1 H x) x := by
    simpa only [differential, div_one] using hasFDerivAt_radialMap (x := x) (hDiff (x 2)).hasDerivAt
  have hPhys := (hu.differentiableOn_one (radialMap H x) (hMap hx)).hasFDerivWithinAt
  have hPull := (hPhys.comp x hChart.hasFDerivWithinAt hMap).fderivWithin (hUnique x hx)
  have hInv : (differential 1 H x).comp (inverseDifferential 1 H x) =
      ContinuousLinearMap.id ℝ Cartesian :=
    differential_comp_inverse one_ne_zero (x := x) (hPos (x 2 : AddCircle L)).ne'
  change _ = (fderivWithin ℝ (liftField L u ∘ radialMap H) K x).comp _
  rw [hPull, ContinuousLinearMap.comp_assoc, hInv, ContinuousLinearMap.comp_id]

/-- The actual axial stress column on a fixed chart is determined by the
fixed-cylinder pressure and velocity gradient, including on the wall. -/
theorem axialStressColumn_radialMap {L η γ : ℝ} {h : AddCircle L → ℝ}
    {u : Velocity L} {p : Pressure L} (hh : Continuous h) (hPos : ∀ z, 0 < h z)
    (hDiff : Differentiable ℝ (liftCircle L h)) (hs : ClassicalStokes η γ h u p)
    {x : Cartesian} (hx : x ∈ liftedClosedTube (fun _ : AddCircle L => 1)) :
    axialStressColumn η h u p (radialMap (liftCircle L h) x) =
      stress η ((liftField L p ∘ radialMap (liftCircle L h)) x)
        ((fderivWithin ℝ (liftField L u ∘ radialMap (liftCircle L h))
          (liftedClosedTube (fun _ : AddCircle L => 1)) x).comp
          (inverseDifferential 1 (liftCircle L h) x)) (EuclideanSpace.single 2 1) := by
  simp only [axialStressColumn, Function.comp_apply,
    fderivWithin_velocity_radialMap hh hPos hDiff hs.velocityClosure hx]

end DropFormation.Manuscript.AppF.Lemma05StressPullback
