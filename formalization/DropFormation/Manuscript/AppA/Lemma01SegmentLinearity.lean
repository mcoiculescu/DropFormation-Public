import DropFormation.Manuscript.AppA.Lemma01DivergenceIdentity

/-!
# Linearity of the segment pairing in the source

The time, centre and source integrals form one absolutely integrable
product integral. Its integrand is linear in the source.
-/

namespace DropFormation.Manuscript.AppA.Lemma01SegmentLinearity

open Filter MeasureTheory Set
open DropFormation.Manuscript.AppA.Lemma01DivergenceIdentity
open scoped InnerProductSpace

noncomputable section

private abbrev SegmentParameter := ℝ × (Cartesian × Cartesian)

private abbrev spatialMeasure : Measure (Cartesian × Cartesian) :=
  (volume : Measure Cartesian).prod volume

private abbrev segmentMeasure : Measure SegmentParameter :=
  (volume.restrict (Ioc (0 : ℝ) 1)).prod spatialMeasure

private def segmentIntegrand (q ω : Cartesian → ℝ) (v : Cartesian → Cartesian)
    (p : SegmentParameter) : ℝ :=
  (q p.2.2 * ω p.2.1) * ⟪p.2.1 - p.2.2, v (segmentPoint p.2.2 p.2.1 p.1)⟫_ℝ

private theorem integrable_segmentIntegrand {q ω : Cartesian → ℝ} {v : Cartesian → Cartesian}
    (hq : Continuous q) (hω : Continuous ω) (hv : Continuous v)
    (hqK : HasCompactSupport q) (hωK : HasCompactSupport ω) :
    Integrable (segmentIntegrand q ω v) segmentMeasure := by
  let S : Set SegmentParameter := Ioc (0 : ℝ) 1 ×ˢ univ
  let K : Set SegmentParameter := Icc (0 : ℝ) 1 ×ˢ (tsupport ω ×ˢ tsupport q)
  let μ : Measure SegmentParameter := (volume : Measure ℝ).prod spatialMeasure
  have hS : MeasurableSet S := measurableSet_Ioc.prod MeasurableSet.univ
  have hK : IsCompact K := isCompact_Icc.prod (hωK.prod hqK)
  have hSegment : Continuous (fun p : SegmentParameter ↦ segmentPoint p.2.2 p.2.1 p.1) := by
    unfold segmentPoint
    fun_prop
  have hCont : Continuous (segmentIntegrand q ω v) :=
    ((hq.comp continuous_snd.snd).mul (hω.comp continuous_snd.fst)).mul
      ((continuous_snd.fst.sub continuous_snd.snd).inner (hv.comp hSegment))
  have hI : Integrable (K.indicator (segmentIntegrand q ω v)) μ :=
    (integrable_indicator_iff hK.measurableSet).mpr (hCont.continuousOn.integrableOn_compact hK)
  unfold segmentMeasure
  rw [Measure.restrict_prod_eq_prod_univ]
  change Integrable (segmentIntegrand q ω v) (μ.restrict S)
  refine hI.integrableOn.congr ?_
  filter_upwards [ae_restrict_mem hS] with p hp
  by_cases hpK : p ∈ K
  · exact indicator_of_mem hpK _
  · have hPair : p.2 ∉ tsupport ω ×ˢ tsupport q :=
      fun h ↦ hpK ⟨⟨hp.1.1.le, hp.1.2⟩, h⟩
    rw [indicator_of_notMem hpK]
    by_cases hωp : p.2.1 ∈ tsupport ω
    · have hqp : p.2.2 ∉ tsupport q := fun h ↦ hPair ⟨hωp, h⟩
      simp only [segmentIntegrand, image_eq_zero_of_notMem_tsupport hqp, zero_mul]
    · simp only [segmentIntegrand, image_eq_zero_of_notMem_tsupport hωp, mul_zero, zero_mul]

private theorem segmentPairing_eq_product_integral {q ω : Cartesian → ℝ}
    {v : Cartesian → Cartesian} (hq : Continuous q) (hω : Continuous ω)
    (hv : Continuous v) (hqK : HasCompactSupport q) (hωK : HasCompactSupport ω) :
    segmentPairing q ω v = ∫ p, segmentIntegrand q ω v p ∂segmentMeasure := by
  have hI := integrable_segmentIntegrand hq hω hv hqK hωK
  unfold segmentPairing
  rw [intervalIntegral.integral_of_le zero_le_one, integral_prod _ hI]
  apply integral_congr_ae
  filter_upwards [hI.prod_right_ae] with t ht
  exact (integral_prod _ ht).symm

/-- The segment pairing is additive in compactly supported sources. -/
theorem segmentPairing_add_source {q r ω : Cartesian → ℝ} {v : Cartesian → Cartesian}
    (hq : Continuous q) (hr : Continuous r) (hω : Continuous ω) (hv : Continuous v)
    (hqK : HasCompactSupport q) (hrK : HasCompactSupport r) (hωK : HasCompactSupport ω) :
    segmentPairing (q + r) ω v = segmentPairing q ω v + segmentPairing r ω v := by
  have hAdd : segmentIntegrand (q + r) ω v =
      fun p ↦ segmentIntegrand q ω v p + segmentIntegrand r ω v p := by
    funext p
    simp only [segmentIntegrand, Pi.add_apply, add_mul]
  rw [segmentPairing_eq_product_integral (hq.add hr) hω hv (hqK.add hrK) hωK,
    segmentPairing_eq_product_integral hq hω hv hqK hωK,
    segmentPairing_eq_product_integral hr hω hv hrK hωK, hAdd]
  exact integral_add (integrable_segmentIntegrand hq hω hv hqK hωK)
    (integrable_segmentIntegrand hr hω hv hrK hωK)

/-- The segment pairing commutes with scalar multiplication of the source. -/
theorem segmentPairing_smul_source {q ω : Cartesian → ℝ} {v : Cartesian → Cartesian}
    (hq : Continuous q) (hω : Continuous ω) (hv : Continuous v)
    (hqK : HasCompactSupport q) (hωK : HasCompactSupport ω) (c : ℝ) :
    segmentPairing (c • q) ω v = c * segmentPairing q ω v := by
  have hCompact : HasCompactSupport (c • q) :=
    HasCompactSupport.smul_left (f := fun _ : Cartesian ↦ c) hqK
  have hSmul : segmentIntegrand (c • q) ω v = fun p ↦ c * segmentIntegrand q ω v p := by
    funext p
    simp only [segmentIntegrand, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [segmentPairing_eq_product_integral (hq.const_smul c) hω hv hCompact hωK,
    segmentPairing_eq_product_integral hq hω hv hqK hωK, hSmul]
  exact integral_const_mul c _

end

end DropFormation.Manuscript.AppA.Lemma01SegmentLinearity
