import DropFormation.Manuscript.AppA.Lemma02RadialChartJets
import DropFormation.Manuscript.AppA.Lemma02ReferenceKornOperators
import DropFormation.Manuscript.AppB.Lemma01KornChartJets

/-!
# Strain and axial mean on the reference cylinder

The weak radial pullback identifies the physical strain and axial mean
with operators on the fixed cylinder. The strain uses the inverse chart
derivative, and the axial mean uses the Jacobian weight.
-/

namespace DropFormation.Manuscript.AppB.Lemma01KornChartOperators

open ContinuousLinearMap Filter MeasureTheory Set
open AppA.Lemma01Piola AppA.Lemma02ChartJets AppA.Lemma02ChartL2Inverse AppA.Lemma02RadialChartJets
open AppA.Lemma02ReferenceKornOperators AppA.Lemma02RigidOrthogonality AppA.Lemma02SlabFirstKorn
open AppA.Lemma02WeakH1Closed AppA.Lemma02ZeroTrace
open AppC.Prop01GraphChange Lemma01KornChartJets

noncomputable section

variable {K R : ℝ} (p : SlabHeight K) (b : SlabHeight.ChartBounds p R)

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

include b in
theorem ae_inverseCoefficient_bound : ∀ᵐ x ∂volume.restrict referenceSlab, ‖inverseCoefficient p x‖ ≤ R := by
  filter_upwards [ae_restrict_mem isOpen_referenceSlab.measurableSet] with x hx
  have hImage : p.chart x ∈ p.slab := by
    change x ∈ p.chart ⁻¹' p.slab
    rw [p.chart_preimage]
    exact hx
  rw [inverseCoefficient, ← fderiv_graphChart_symm_image (by norm_num : 0 < (1 : ℝ)) p.contDiff p.pos x]
  exact (b.backward _ hImage).1

theorem ae_axialWeight_bound : ∀ᵐ x ∂volume.restrict referenceSlab, ‖axialWeight p x‖ ≤ 2 := by
  filter_upwards [ae_restrict_mem isOpen_referenceSlab.measurableSet] with x hx
  have hAxial : x 2 ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self (abs_lt.mp hx.1)
  unfold axialWeight
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (p.pos (x 2)).le (p.heightBounds (x 2) hAxial).2 2).trans (by norm_num)

local instance : IsFiniteMeasure (volume.restrict referenceSlab) :=
  isFiniteMeasure_restrict.mpr isBounded_referenceSlab.measure_lt_top.ne

/-- The pulled-back physical strain operator on the fixed cylinder. -/
def referenceSlabStrain : VelocityJets referenceSlab →L[ℝ] GradientLp referenceSlab :=
  referenceStrain referenceSlab (inverseCoefficient p) (continuous_inverseCoefficient p).aestronglyMeasurable
    (zero_le_one.trans b.one_le) (ae_inverseCoefficient_bound p b)

/-- The axial integral using the profile Jacobian on the fixed cylinder. -/
def referenceSlabMean : VelocityJets referenceSlab →L[ℝ] ℝ :=
  referenceAxialIntegral referenceSlab (axialWeight p) (continuous_axialWeight p).aestronglyMeasurable
    (by norm_num : (0 : ℝ) ≤ 2) (ae_axialWeight_bound p)

private def pullPhysicalStrain : GradientLp p.slab →L[ℝ] GradientLp referenceSlab :=
  chartPullbackBetweenLp p.chart p.contDiff_chart_symm p.isOpen_slab.measurableSet p.chart_preimage
    (fun y hy => (b.backward y hy).2)

set_option maxHeartbeats 1000000 in
private theorem referenceSlabStrain_eq_pullPhysical (v : VelocityJets referenceSlab) :
    referenceSlabStrain p b v = pullPhysicalStrain p b (strainProjection p.slab (p.pushforward b v)) := by
  have h := coeFn_graphChartBetween_strain (by norm_num : 0 < (1 : ℝ)) p.contDiff p.pos
    p.isOpen_slab p.chart_preimage (fun y hy => (b.backward y hy).2)
    (zero_le_one.trans b.one_le) (fun x hx => (b.forward x hx).1) (p.pushforward b v)
  change pullPhysicalStrain p b (strainProjection p.slab (p.pushforward b v)) =ᵐ[volume.restrict referenceSlab]
    fun x => DropFormation.strain (((p.pullback b (p.pushforward b v)).val.2 x).comp (inverseCoefficient p x)) at h
  rw [p.pullback_pushforward b] at h
  have hRef := coeFn_referenceStrain referenceSlab (inverseCoefficient p)
    (continuous_inverseCoefficient p).aestronglyMeasurable (zero_le_one.trans b.one_le)
    (ae_inverseCoefficient_bound p b) v
  exact Lp.ext (hRef.trans h.symm)

theorem referenceSlabMean_eq_physical (v : VelocityJets referenceSlab) :
    referenceSlabMean p v = ∫ x in p.slab, (p.pushforward b v).val.1 x 2 := by
  have h := integral_axial_graphChartBetween (by norm_num : 0 < (1 : ℝ)) p.contDiff p.pos
    p.isOpen_slab p.chart_preimage (fun y hy => (b.backward y hy).2)
    (zero_le_one.trans b.one_le) (fun x hx => (b.forward x hx).1) (p.pushforward b v)
  change (∫ x in p.slab, (p.pushforward b v).val.1 x 2) =
    ∫ x in referenceSlab, (p.height (x 2) / 1) ^ 2 * (p.pullback b (p.pushforward b v)).val.1 x 2 at h
  rw [p.pullback_pushforward b] at h
  simpa only [referenceSlabMean, referenceAxialIntegral_apply, axialWeight, div_one] using h.symm

theorem referenceSlabStrain_compare_physical (v : VelocityJets referenceSlab) :
    ‖strainProjection p.slab (p.pushforward b v)‖ ≤ 2 * ‖referenceSlabStrain p b v‖ ∧
      ‖referenceSlabStrain p b v‖ ≤ 2 * ‖strainProjection p.slab (p.pushforward b v)‖ := by
  let g := strainProjection p.slab (p.pushforward b v)
  let u := referenceSlabStrain p b v
  have hPull : u = pullPhysicalStrain p b g := referenceSlabStrain_eq_pullPhysical p b v
  let P := chartPullbackBetweenLp (E := Tensor) p.chart.symm p.contDiff_chart
    isOpen_referenceSlab.measurableSet p.chart_symm_preimage (fun x hx => (b.forward x hx).2)
  have hPush : P u = g := by
    rw [hPull]
    exact chartPullbackBetweenLp_symm_apply p.chart p.contDiff_chart p.contDiff_chart_symm
      p.isOpen_slab.measurableSet isOpen_referenceSlab.measurableSet p.chart_preimage p.chart_symm_preimage
      (fun y hy => (b.backward y hy).2) (fun x hx => (b.forward x hx).2) g
  have hSqrt : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
    norm_num
  constructor
  · change ‖g‖ ≤ 2 * ‖u‖
    rw [← hPush]
    have h := norm_chartPullbackBetweenLp_le p.chart.symm p.contDiff_chart
      isOpen_referenceSlab.measurableSet p.chart_symm_preimage (by norm_num : (0 : ℝ) ≤ 2)
      (fun x hx => (b.forward x hx).2) u
    exact h.trans (mul_le_mul_of_nonneg_right hSqrt (norm_nonneg _))
  · change ‖u‖ ≤ 2 * ‖g‖
    rw [hPull]
    have h := norm_chartPullbackBetweenLp_le p.chart p.contDiff_chart_symm p.isOpen_slab.measurableSet
      p.chart_preimage (by norm_num : (0 : ℝ) ≤ 2) (fun y hy => (b.backward y hy).2) g
    exact h.trans (mul_le_mul_of_nonneg_right hSqrt (norm_nonneg _))

end

end DropFormation.Manuscript.AppB.Lemma01KornChartOperators
