import DropFormation.Manuscript.AppA.Lemma02NormalizedSlabJets
import DropFormation.Manuscript.AppA.Lemma02RadialChartJets
import DropFormation.Manuscript.AppA.Lemma02ReferenceKornOperators

/-!
# Reference operators for the normalized physical chart
-/

open ContinuousLinearMap Filter MeasureTheory Set

namespace DropFormation.Manuscript.AppA.Lemma02NormalizedSlabOperators

open AppC.Prop01GraphChange
open Lemma01Piola Lemma02ChartJets Lemma02ChartL2Inverse Lemma02NormalizedSlabJets
  Lemma02RadialChartJets Lemma02RadialCoefficientBounds Lemma02ReferenceKornOperators Lemma02RigidOrthogonality
  Lemma02SlabFirstKorn Lemma02WeakH1Closed Lemma02ZeroTrace

noncomputable section

variable (p : NormalizedSlabHeight)

def inverseCoefficient (x : Cartesian) : Tensor := inverseDifferential 1 p.height x

def axialWeight (x : Cartesian) : ℝ := p.height (x 2) ^ 2

theorem continuous_inverseCoefficient : Continuous (inverseCoefficient p) := by
  have hEq : inverseCoefficient p = fun x => fderiv ℝ p.chart.symm (p.chart x) := by
    funext x
    exact (fderiv_graphChart_symm_image (by norm_num : 0 < (1 : ℝ)) p.contDiff p.pos x).symm
  rw [hEq]
  exact (p.contDiff_chart_symm.continuous_fderiv one_ne_zero).comp p.chart.continuous

theorem continuous_axialWeight : Continuous (axialWeight p) :=
  (p.contDiff.continuous.comp ((EuclideanSpace.proj (2 : Fin 3)).continuous)).pow 2

theorem ae_inverseCoefficient_bound : ∀ᵐ x ∂volume.restrict referenceSlab, ‖inverseCoefficient p x‖ ≤ 2 := by
  filter_upwards [ae_restrict_mem isOpen_referenceSlab.measurableSet] with x hx
  exact (radialKornCoefficients_bound p.heightBounds p.slopeBound hx).1

theorem ae_axialWeight_bound : ∀ᵐ x ∂volume.restrict referenceSlab, ‖axialWeight p x‖ ≤ 2 := by
  filter_upwards [ae_restrict_mem isOpen_referenceSlab.measurableSet] with x hx
  exact (radialKornCoefficients_bound p.heightBounds p.slopeBound hx).2

local instance : IsFiniteMeasure (volume.restrict referenceSlab) :=
  isFiniteMeasure_restrict.mpr isBounded_referenceSlab.measure_lt_top.ne

/-- The pullback of the physical strain to the reference cylinder. -/
def referenceSlabStrain : VelocityJets referenceSlab →L[ℝ] GradientLp referenceSlab :=
  referenceStrain referenceSlab (inverseCoefficient p) (continuous_inverseCoefficient p).aestronglyMeasurable
    (by norm_num : (0 : ℝ) ≤ 2) (ae_inverseCoefficient_bound p)

/-- The axial integral of the physical velocity in reference coordinates. -/
def referenceSlabMean : VelocityJets referenceSlab →L[ℝ] ℝ :=
  referenceAxialIntegral referenceSlab (axialWeight p) (continuous_axialWeight p).aestronglyMeasurable
    (by norm_num : (0 : ℝ) ≤ 2) (ae_axialWeight_bound p)

private def pullPhysicalStrain : GradientLp p.slab →L[ℝ] GradientLp referenceSlab :=
  chartPullbackBetweenLp p.chart p.contDiff_chart_symm p.isOpen_slab.measurableSet p.chart_preimage
    (fun y hy => (p.chart_derivative_and_jacobian.2 y hy).2)

set_option maxHeartbeats 800000 in
private theorem referenceSlabStrain_eq_pullPhysical (v : VelocityJets referenceSlab) :
    referenceSlabStrain p v = pullPhysicalStrain p (strainProjection p.slab (p.pushforward v)) := by
  have h := coeFn_graphChartBetween_strain (by norm_num : 0 < (1 : ℝ)) p.contDiff p.pos
    p.isOpen_slab p.chart_preimage (fun y hy => (p.chart_derivative_and_jacobian.2 y hy).2)
    (by norm_num : (0 : ℝ) ≤ 2) (fun x hx => (p.chart_derivative_and_jacobian.1 x hx).1) (p.pushforward v)
  change pullPhysicalStrain p (strainProjection p.slab (p.pushforward v)) =ᵐ[volume.restrict referenceSlab]
    fun x => strain (((p.pullback (p.pushforward v)).val.2 x).comp (inverseCoefficient p x)) at h
  rw [p.pullback_pushforward] at h
  have hRef := coeFn_referenceStrain referenceSlab (inverseCoefficient p)
    (continuous_inverseCoefficient p).aestronglyMeasurable (by norm_num : (0 : ℝ) ≤ 2)
    (ae_inverseCoefficient_bound p) v
  exact Lp.ext (hRef.trans h.symm)

theorem referenceSlabMean_eq_physical (v : VelocityJets referenceSlab) :
    referenceSlabMean p v = ∫ x in p.slab, (p.pushforward v).val.1 x 2 := by
  have h := integral_axial_graphChartBetween (by norm_num : 0 < (1 : ℝ)) p.contDiff p.pos
    p.isOpen_slab p.chart_preimage (fun y hy => (p.chart_derivative_and_jacobian.2 y hy).2)
    (by norm_num : (0 : ℝ) ≤ 2) (fun x hx => (p.chart_derivative_and_jacobian.1 x hx).1) (p.pushforward v)
  change (∫ x in p.slab, (p.pushforward v).val.1 x 2) =
    ∫ x in referenceSlab, (p.height (x 2) / 1) ^ 2 * (p.pullback (p.pushforward v)).val.1 x 2 at h
  rw [p.pullback_pushforward] at h
  simpa only [referenceSlabMean, referenceAxialIntegral_apply, axialWeight, div_one] using h.symm

theorem referenceSlabStrain_compare_physical (v : VelocityJets referenceSlab) :
    ‖strainProjection p.slab (p.pushforward v)‖ ≤ 2 * ‖referenceSlabStrain p v‖ ∧
      ‖referenceSlabStrain p v‖ ≤ 2 * ‖strainProjection p.slab (p.pushforward v)‖ := by
  let g := strainProjection p.slab (p.pushforward v)
  let u := referenceSlabStrain p v
  have hPull : u = pullPhysicalStrain p g := referenceSlabStrain_eq_pullPhysical p v
  let P := chartPullbackBetweenLp (E := Tensor) p.chart.symm p.contDiff_chart
    isOpen_referenceSlab.measurableSet p.chart_symm_preimage (fun x hx => (p.chart_derivative_and_jacobian.1 x hx).2)
  have hPush : P u = g := by
    rw [hPull]
    exact chartPullbackBetweenLp_symm_apply p.chart p.contDiff_chart p.contDiff_chart_symm
      p.isOpen_slab.measurableSet isOpen_referenceSlab.measurableSet p.chart_preimage p.chart_symm_preimage
      (fun y hy => (p.chart_derivative_and_jacobian.2 y hy).2)
      (fun x hx => (p.chart_derivative_and_jacobian.1 x hx).2) g
  have hSqrt : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
    norm_num
  constructor
  · change ‖g‖ ≤ 2 * ‖u‖
    rw [← hPush]
    have h := norm_chartPullbackBetweenLp_le p.chart.symm p.contDiff_chart
      isOpen_referenceSlab.measurableSet p.chart_symm_preimage (by norm_num : (0 : ℝ) ≤ 2)
      (fun x hx => (p.chart_derivative_and_jacobian.1 x hx).2) u
    exact h.trans (mul_le_mul_of_nonneg_right hSqrt (norm_nonneg _))
  · change ‖u‖ ≤ 2 * ‖g‖
    rw [hPull]
    have h := norm_chartPullbackBetweenLp_le p.chart p.contDiff_chart_symm p.isOpen_slab.measurableSet
      p.chart_preimage (by norm_num : (0 : ℝ) ≤ 2) (fun y hy => (p.chart_derivative_and_jacobian.2 y hy).2) g
    exact h.trans (mul_le_mul_of_nonneg_right hSqrt (norm_nonneg _))

end

end DropFormation.Manuscript.AppA.Lemma02NormalizedSlabOperators
