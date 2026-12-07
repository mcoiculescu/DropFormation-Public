import DropFormation.Manuscript.AppA.Lemma02SlabOrthogonal
import DropFormation.Manuscript.AppB.Lemma01KornChartOperators

/-!
# Uniform Korn on a compact family of unit slab charts

The compact cylinder embedding eliminates the lower-order remainder in the
first Korn inequality. The weak chart maps preserve symmetry, and the
weighted axial integral removes the remaining rigid translations.
-/

namespace DropFormation.Manuscript.AppB.Lemma01KornCompactFamily

open ContinuousLinearMap Filter MeasureTheory Set
open AppA.Lemma02ReferenceKornOperators AppA.Lemma02RigidOrthogonality AppA.Lemma02SlabFirstKorn
open AppA.Lemma02SlabOrthogonal AppA.Lemma02SlabSymmetry AppA.Lemma02WeakH1Closed
open Lemma01KornChartJets Lemma01KornChartOperators ScreenedPressureSlab
open scoped Topology

variable {P : Type*} [TopologicalSpace P] [FirstCountableTopology P]

section

noncomputable section

private def symRefV :=
  symmetricJets (fun _ => 1) 1 isOpen_referenceSlab.measurableSet

local instance : NormedAddCommGroup (VelocityJets referenceSlab) :=
  Submodule.normedAddCommGroup _

local instance : NormedAddCommGroup ↥symRefV :=
  Submodule.normedAddCommGroup symRefV

local instance : CompleteSpace ↥symRefV :=
  (isClosed_symmetricJets isOpen_referenceSlab.measurableSet).isComplete.completeSpace_coe

set_option maxHeartbeats 1400000 in
/-- A compact family of actual weak slab charts has a common mean-zero Korn constant. -/
theorem exists_uniform_chartFamily_Korn {S T : Set P} (hS : IsCompact S) (hDense : closure T = S)
    {K R : ℝ} (hR : 1 ≤ R) (p : P → SlabHeight K) (b : ∀ q, SlabHeight.ChartBounds (p q) R)
    (hInv : ∀ q ∈ S, ∀ ε > (0 : ℝ), ∀ᶠ r in 𝓝[S] q,
      ∀ᵐ x ∂volume.restrict referenceSlab, ‖inverseCoefficient (p r) x - inverseCoefficient (p q) x‖ ≤ ε)
    (hJac : ∀ q ∈ S, ∀ ε > (0 : ℝ), ∀ᶠ r in 𝓝[S] q,
      ∀ᵐ x ∂volume.restrict referenceSlab, ‖axialWeight (p r) x - axialWeight (p q) x‖ ≤ ε)
    (hCompact : IsCompactOperator (velocityProjection referenceSlab))
    {C : ℝ} (hC : 0 < C) (hFirst : ∀ q ∈ T, ∀ j : VelocityJets (p q).slab,
      ‖j.val.1‖ + ‖j.val.2‖ ≤ C * (‖strainProjection (p q).slab j‖ + ‖j.val.1‖)) :
    ∃ B > 0, ∀ q ∈ S, ∀ j : VelocityJets (p q).slab, SlabSymmetric (p q).height 1 j.val.1 →
      (∫ x in (p q).slab, j.val.1 x 2) = 0 →
      ‖j.val.1‖ + ‖j.val.2‖ ≤ B * ‖strainProjection (p q).slab j‖ := by
  let V := symRefV
  let push : ∀ q : P, V →L[ℝ] VelocityJets (unitSlab (p q).height 1) :=
    fun q => ((p q).pushforward (b q)).domRestrict V
  let D := fun q : P => (referenceSlabStrain (p q) (b q)).domRestrict V
  let mean := fun q : P => (referenceSlabMean (p q)).domRestrict V
  let _ : IsFiniteMeasure (volume.restrict referenceSlab) :=
    isFiniteMeasure_restrict.mpr isBounded_referenceSlab.measure_lt_top.ne
  have hDcont : ContinuousOn D S := by
    apply ContinuousOn.clm_comp _ continuousOn_const
    exact continuousOn_referenceStrain referenceSlab (fun q => inverseCoefficient (p q))
      (fun q => (continuous_inverseCoefficient (p q)).aestronglyMeasurable)
      (fun _ => zero_le_one.trans hR) (fun q => ae_inverseCoefficient_bound (p q) (b q)) hInv
  have hMeanCont : ContinuousOn mean S := by
    apply ContinuousOn.clm_comp _ continuousOn_const
    exact continuousOn_referenceAxialIntegral referenceSlab (fun q => axialWeight (p q))
      (fun q => (continuous_axialWeight (p q)).aestronglyMeasurable)
      (fun _ => (by norm_num : (0 : ℝ) ≤ 2)) (fun q => ae_axialWeight_bound (p q)) hJac
  have hSym (q : P) (_ : q ∈ S) (v : V) : SlabSymmetric (p q).height 1 (push q v).val.1 :=
    ((p q).symmetric_pushforward_iff (b q) v.val).mpr v.property
  have hMeanEq (q : P) (_ : q ∈ S) (v : V) :
      mean q v = ∫ x in unitSlab (p q).height 1, (push q v).val.1 x 2 :=
    referenceSlabMean_eq_physical (p q) (b q) v.val
  have hCompactV : IsCompactOperator ((velocityProjection referenceSlab).domRestrict V) :=
    hCompact.comp_clm V.subtypeL
  let M := 4 * R
  have hM : 0 < M := by dsimp only [M]; linarith only [hR]
  have hRle : 2 * R ≤ M := by dsimp only [M]; linarith only [hR]
  have hTwo : 2 ≤ M := by dsimp only [M]; linarith only [hR]
  have hFirst' : ∀ q ∈ T, ∀ w : VelocityJets (unitSlab (p q).height 1),
      ‖w.val.1‖ + ‖w.val.2‖ ≤ C * (‖strainProjection (unitSlab (p q).height 1) w‖ + ‖w.val.1‖) :=
    hFirst
  have hTransport (q : P) (_ : q ∈ S) (v : V) :
      ‖v‖ ≤ M * (‖(push q v).val.1‖ + ‖(push q v).val.2‖) ∧
      ‖(push q v).val.1‖ + ‖(push q v).val.2‖ ≤ M * ‖v‖ ∧
      ‖(push q v).val.1‖ ≤ M * ‖v.val.val.1‖ ∧
      ‖strainProjection (unitSlab (p q).height 1) (push q v)‖ ≤ M * ‖D q v‖ ∧
      ‖D q v‖ ≤ M * ‖strainProjection (unitSlab (p q).height 1) (push q v)‖ := by
    have hStrain := referenceSlabStrain_compare_physical (p q) (b q) v.val
    exact ⟨((p q).norm_le_pushforward_sum (b q) v.val).trans
      (mul_le_mul_of_nonneg_right hRle (add_nonneg (norm_nonneg _) (norm_nonneg _))),
      (p q).norm_pushforward_sum_le (b q) v.val,
      ((p q).norm_pushforward_value_le (b q) v.val).trans (mul_le_mul_of_nonneg_right hTwo (norm_nonneg _)),
      hStrain.1.trans (mul_le_mul_of_nonneg_right hTwo (norm_nonneg _)),
      hStrain.2.trans (mul_le_mul_of_nonneg_right hTwo (norm_nonneg _))⟩
  obtain ⟨B, hB, hBound⟩ := exists_uniform_symmetric_slab_korn hS hDense (fun q => (p q).height)
    (fun q _ => (p q).contDiff.continuous)
    (fun q _ z hz => ((p q).heightBounds z (Ioo_subset_Icc_self hz)).1)
    (fun q _ z hz => ((p q).heightBounds z (Ioo_subset_Icc_self hz)).2)
    push hSym D hDcont mean hMeanCont hMeanEq ((velocityProjection referenceSlab).domRestrict V)
    hCompactV hC hM hFirst' hTransport
  refine ⟨B, hB, ?_⟩
  intro q hq j hj hmean
  let j' : VelocityJets (unitSlab (p q).height 1) := j
  let v : V := ⟨(p q).pullback (b q) j', ((p q).symmetric_pullback_iff (b q) j').mpr hj⟩
  have hEq : push q v = j' := (p q).pushforward_pullback (b q) j'
  have h0 : mean q v = 0 := by
    rw [hMeanEq q hq v, hEq]
    exact hmean
  have hRes := hBound q hq v h0
  rw [hEq] at hRes
  exact hRes

end

end

end DropFormation.Manuscript.AppB.Lemma01KornCompactFamily
