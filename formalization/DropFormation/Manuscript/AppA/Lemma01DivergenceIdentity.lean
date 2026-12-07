import DropFormation.Definitions.Geometry
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Star
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Ring

/-!
# The weak divergence identity in Lemma A.1

The Bogovskiĭ pairing is the segment integral labeled `an:bog-formula`. Testing
against a gradient and using the fundamental theorem of calculus along the
segment gives the normalized weak divergence identity.
-/

namespace DropFormation.Manuscript.AppA.Lemma01DivergenceIdentity

open Function MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

/-- The affine path from the source point \(y\) to the center \(z\). -/
def segmentPoint (y z : Cartesian) (t : ℝ) : Cartesian :=
  (1 - t) • y + t • z

@[simp] theorem segmentPoint_zero (y z : Cartesian) : segmentPoint y z 0 = y := by
  simp [segmentPoint]

@[simp] theorem segmentPoint_one (y z : Cartesian) : segmentPoint y z 1 = z := by
  simp [segmentPoint]

theorem hasDerivAt_segmentPoint (y z : Cartesian) (t : ℝ) :
    HasDerivAt (segmentPoint y z) (z - y) t := by
  have h₁ : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
    (hasDerivAt_id t).const_sub 1
  have h := (h₁.smul_const y).add ((hasDerivAt_id t).smul_const z)
  change HasDerivAt (segmentPoint y z) ((-1 : ℝ) • y + (1 : ℝ) • z) t at h
  rwa [neg_one_smul, one_smul, neg_add_eq_sub] at h

theorem integrated_gradient_along_segment {φ : Cartesian → ℝ}
    (hφ : ContDiff ℝ 1 φ) (y z : Cartesian) :
    (∫ t in (0 : ℝ)..1, ⟪z - y, gradient φ (segmentPoint y z t)⟫_ℝ) =
      φ z - φ y := by
  have hpoint : Continuous (segmentPoint y z) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_segmentPoint y z t).continuousAt
  have heq (t : ℝ) :
      ⟪z - y, gradient φ (segmentPoint y z t)⟫_ℝ =
        fderiv ℝ φ (segmentPoint y z t) (z - y) := by
    rw [real_inner_comm, inner_gradient_left]
  simp_rw [heq]
  have hcont : Continuous (fun t : ℝ ↦ fderiv ℝ φ (segmentPoint y z t) (z - y)) :=
    ((hφ.continuous_fderiv one_ne_zero).comp hpoint).clm_apply continuous_const
  have hd (t : ℝ) : HasDerivAt (φ ∘ segmentPoint y z)
      (fderiv ℝ φ (segmentPoint y z t) (z - y)) t :=
    (hφ.differentiable one_ne_zero (segmentPoint y z t)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_segmentPoint y z t)
  simpa only [Function.comp_apply, segmentPoint_zero, segmentPoint_one] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      (hcont.intervalIntegrable 0 1)

/-- The right side of the Bogovskiĭ pairing in Lemma A.1. -/
def segmentPairing (q ω : Cartesian → ℝ) (v : Cartesian → Cartesian) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ z : Cartesian, ∫ y : Cartesian,
    (q y * ω z) * ⟪z - y, v (segmentPoint y z t)⟫_ℝ

private abbrev SpatialPair := Cartesian × Cartesian

/-- The set swept out by the segments used in the Bogovskiĭ pairing. -/
def segmentSupport (q ω : Cartesian → ℝ) : Set Cartesian :=
  (fun p : ℝ × SpatialPair ↦ segmentPoint p.2.2 p.2.1 p.1) ''
    (Icc (0 : ℝ) 1 ×ˢ (tsupport ω ×ˢ tsupport q))

private theorem continuous_segmentPoint :
    Continuous (fun p : ℝ × SpatialPair ↦ segmentPoint p.2.2 p.2.1 p.1) :=
  ((continuous_const.sub continuous_fst).smul continuous_snd.snd).add
    (continuous_fst.smul continuous_snd.fst)

theorem isCompact_segmentSupport {q ω : Cartesian → ℝ}
    (hq : HasCompactSupport q) (hω : HasCompactSupport ω) :
    IsCompact (segmentSupport q ω) :=
  (isCompact_Icc.prod (hω.prod hq)).image continuous_segmentPoint

theorem segmentSupport_subset {q ω : Cartesian → ℝ} {U : Set Cartesian}
    (hq : tsupport q ⊆ U) (hU : ∀ z ∈ tsupport ω, StarConvex ℝ z U) :
    segmentSupport q ω ⊆ U := by
  rintro _ ⟨⟨t, z, y⟩, ⟨ht, hz, hy⟩, rfl⟩
  change (1 - t) • y + t • z ∈ U
  rw [add_comm]
  exact hU z hz (hq hy) ht.1 (sub_nonneg.mpr ht.2) (by ring)

theorem segmentPairing_eq_zero_of_eqOn {q ω : Cartesian → ℝ}
    {v : Cartesian → Cartesian} (hv : EqOn v 0 (segmentSupport q ω)) :
    segmentPairing q ω v = 0 := by
  unfold segmentPairing
  have hzero (z y : Cartesian) :
      ∀ t ∈ uIcc (0 : ℝ) 1, (q y * ω z) * ⟪z - y, v (segmentPoint y z t)⟫_ℝ = 0 := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    by_cases hz : z ∈ tsupport ω
    · by_cases hy : y ∈ tsupport q
      · rw [hv ⟨(t, z, y), ⟨ht, hz, hy⟩, rfl⟩]
        simp
      · simp [image_eq_zero_of_notMem_tsupport hy]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  calc
    _ = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      simp [hzero _ _ t ht]
    _ = 0 := intervalIntegral.integral_zero

private abbrev spatialMeasure : Measure SpatialPair := (volume : Measure Cartesian).prod volume

private def weightedPair (q ω : Cartesian → ℝ) (G : SpatialPair → ℝ)
    (p : SpatialPair) : ℝ := (q p.2 * ω p.1) * G p

private theorem zero_weightedPair_outside {q ω : Cartesian → ℝ} {G : SpatialPair → ℝ}
    {p : SpatialPair} (hp : p ∉ tsupport ω ×ˢ tsupport q) :
    weightedPair q ω G p = 0 := by
  by_cases hω : p.1 ∈ tsupport ω
  · have hq : p.2 ∉ tsupport q := fun h ↦ hp ⟨hω, h⟩
    simp only [weightedPair, image_eq_zero_of_notMem_tsupport hq, zero_mul]
  · simp only [weightedPair, image_eq_zero_of_notMem_tsupport hω, mul_zero, zero_mul]

private theorem integrable_weightedPair {q ω : Cartesian → ℝ}
    (hq : Continuous q) (hω : Continuous ω) (hqK : HasCompactSupport q)
    (hωK : HasCompactSupport ω) {G : SpatialPair → ℝ} (hG : Continuous G) :
    Integrable (weightedPair q ω G) spatialMeasure := by
  let K := tsupport ω ×ˢ tsupport q
  have hK : IsCompact K := hωK.prod hqK
  have hcont : Continuous (weightedPair q ω G) :=
    ((hq.comp continuous_snd).mul (hω.comp continuous_fst)).mul hG
  refine (integrableOn_iff_integrable_of_support_subset (s := K) ?_).mp
    (hcont.continuousOn.integrableOn_compact hK)
  intro p hp
  by_contra hn
  exact hp (zero_weightedPair_outside hn)

private theorem integrable_segment_integrand {q ω : Cartesian → ℝ}
    (hq : Continuous q) (hω : Continuous ω) (hqK : HasCompactSupport q)
    (hωK : HasCompactSupport ω) {G : ℝ → SpatialPair → ℝ}
    (hG : Continuous (uncurry G)) :
    Integrable (fun p : ℝ × SpatialPair ↦ weightedPair q ω (G p.1) p.2)
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod spatialMeasure) := by
  let S : Set (ℝ × SpatialPair) := Ioc (0 : ℝ) 1 ×ˢ univ
  let K : Set (ℝ × SpatialPair) := Icc (0 : ℝ) 1 ×ˢ (tsupport ω ×ˢ tsupport q)
  let F := fun p : ℝ × SpatialPair ↦ weightedPair q ω (G p.1) p.2
  let μ : Measure (ℝ × SpatialPair) := (volume : Measure ℝ).prod spatialMeasure
  have hK : IsCompact K := isCompact_Icc.prod (hωK.prod hqK)
  have hS : MeasurableSet S := measurableSet_Ioc.prod MeasurableSet.univ
  have hFc : Continuous F :=
    ((hq.comp continuous_snd.snd).mul (hω.comp continuous_snd.fst)).mul hG
  have hFi : Integrable (K.indicator F) μ :=
    (integrable_indicator_iff hK.measurableSet).mpr
      (hFc.continuousOn.integrableOn_compact hK)
  rw [uIoc_of_le zero_le_one, Measure.restrict_prod_eq_prod_univ]
  change Integrable F (μ.restrict S)
  apply Integrable.congr hFi.integrableOn
  filter_upwards [ae_restrict_mem hS] with p hp
  by_cases hpK : p ∈ K
  · exact indicator_of_mem hpK _
  · have hpPair : p.2 ∉ tsupport ω ×ˢ tsupport q :=
      fun h ↦ hpK ⟨⟨hp.1.1.le, hp.1.2⟩, h⟩
    rw [indicator_of_notMem hpK, show F p = 0 from zero_weightedPair_outside hpPair]

private theorem continuous_segmentGradient {φ : Cartesian → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun p : ℝ × SpatialPair ↦
      ⟪p.2.1 - p.2.2, gradient φ (segmentPoint p.2.2 p.2.1 p.1)⟫_ℝ) := by
  have heq (p : ℝ × SpatialPair) :
      ⟪p.2.1 - p.2.2, gradient φ (segmentPoint p.2.2 p.2.1 p.1)⟫_ℝ =
        fderiv ℝ φ (segmentPoint p.2.2 p.2.1 p.1) (p.2.1 - p.2.2) :=
    (real_inner_comm _ _).trans inner_gradient_left
  simp only [heq]
  exact ((hφ.continuous_fderiv one_ne_zero).comp continuous_segmentPoint).clm_apply
    (continuous_snd.fst.sub continuous_snd.snd)

set_option maxHeartbeats 800000 in
/-- The segment pairing tested against a gradient. With the weak divergence
sign convention, this is \(\operatorname{div}Bq=q\). -/
theorem segmentPairing_gradient {q ω φ : Cartesian → ℝ}
    (hq : Continuous q) (hω : Continuous ω) (hqK : HasCompactSupport q)
    (hωK : HasCompactSupport ω) (hφ : ContDiff ℝ 1 φ)
    (hmean : (∫ y : Cartesian, q y) = 0) (hnorm : (∫ z : Cartesian, ω z) = 1) :
    segmentPairing q ω (gradient φ) = -(∫ y : Cartesian, q y * φ y) := by
  let G := fun t (p : SpatialPair) ↦ ⟪p.1 - p.2, gradient φ (segmentPoint p.2 p.1 t)⟫_ℝ
  have hG : Continuous (uncurry G) := continuous_segmentGradient hφ
  have hcG (t : ℝ) : Continuous (G t) := by
    have ht : Continuous (fun p : SpatialPair ↦ (t, p)) :=
      continuous_const.prodMk continuous_id
    have hcomp : Continuous (fun p : SpatialPair ↦ (uncurry G) (t, p)) :=
      Continuous.comp' (g := uncurry G) (f := fun p : SpatialPair ↦ (t, p)) hG ht
    simpa only [Function.uncurry_apply_pair] using hcomp
  have hGi (t : ℝ) : Integrable (weightedPair q ω (G t)) spatialMeasure :=
    integrable_weightedPair hq hω hqK hωK (G := G t) (hcG t)
  have hjoint := integrable_segment_integrand hq hω hqK hωK (G := G) hG
  have htime (p : SpatialPair) :
      (∫ t in (0 : ℝ)..1, weightedPair q ω (G t) p) =
        (q p.2 * ω p.1) * (φ p.1 - φ p.2) := by
    unfold weightedPair G
    rw [intervalIntegral.integral_const_mul, integrated_gradient_along_segment hφ]
  have hqInt : Integrable q := hq.integrable_of_hasCompactSupport hqK
  have hωInt : Integrable ω := hω.integrable_of_hasCompactSupport hωK
  have hqφ : Integrable (fun y ↦ q y * φ y) :=
    (hq.mul hφ.continuous).integrable_of_hasCompactSupport hqK.mul_right
  have hωφ : Integrable (fun z ↦ ω z * φ z) :=
    (hω.mul hφ.continuous).integrable_of_hasCompactSupport hωK.mul_right
  calc
    _ = ∫ t in (0 : ℝ)..1, ∫ p, weightedPair q ω (G t) p ∂spatialMeasure := by
      unfold segmentPairing
      apply intervalIntegral.integral_congr
      intro t _
      exact (integral_prod _ (hGi t)).symm
    _ = ∫ p, (∫ t in (0 : ℝ)..1, weightedPair q ω (G t) p) ∂spatialMeasure :=
      intervalIntegral_integral_swap hjoint
    _ = ∫ p, ((ω p.1 * φ p.1) * q p.2 - ω p.1 * (q p.2 * φ p.2)) ∂spatialMeasure := by
      apply integral_congr_ae
      filter_upwards [] with p
      rw [htime]
      ring
    _ = _ := by
      have h₁ :=
        integral_prod_mul (μ := (volume : Measure Cartesian)) (ν := (volume : Measure Cartesian))
          (fun z ↦ ω z * φ z) q
      have h₂ :=
        integral_prod_mul (μ := (volume : Measure Cartesian)) (ν := (volume : Measure Cartesian))
          ω (fun y ↦ q y * φ y)
      rw [integral_sub (hωφ.mul_prod hqInt) (hωInt.mul_prod hqφ), h₁, h₂, hmean, hnorm]
      simp

end

end DropFormation.Manuscript.AppA.Lemma01DivergenceIdentity
