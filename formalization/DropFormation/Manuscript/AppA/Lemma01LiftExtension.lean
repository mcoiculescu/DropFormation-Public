import DropFormation.Manuscript.AppA.Lemma01SmoothLift
import DropFormation.Manuscript.AppA.Lemma01JetIdentity
import DropFormation.Manuscript.AppA.Lemma01SegmentLinearity
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Linear extension of the zero-trace lift

Velocity tests identify a unique Sobolev jet for each smooth mean-zero
source. The segment formula is linear in that source. Extend the
resulting bounded map to the $L^2$ closure of the smooth source space.
The separate gradient bound and the trace identity persist by continuity.
-/

namespace DropFormation.Manuscript.AppA.Lemma01LiftExtension

open Function InnerProductSpace MeasureTheory Set
open DropFormation.Manuscript.AppA.Lemma01DivergenceIdentity
open DropFormation.Manuscript.AppA.Lemma01JetIdentity
open DropFormation.Manuscript.AppA.Lemma01SegmentLinearity
open DropFormation.Manuscript.AppA.Lemma01SmoothLift
open DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph
open scoped ContDiff InnerProductSpace

noncomputable section

private abbrev SourceL2 := Lp ℝ 2 (volume : Measure Cartesian)
private abbrev GradientL2 := Lp FrobeniusGradient 2 (volume : Measure Cartesian)

/-- The compactly supported smooth mean-zero scalar data. -/
def classicalMeanZeroSource (Ω : Set Cartesian) : Submodule ℝ (Cartesian → ℝ) where
  carrier := {q | ContDiff ℝ ∞ q ∧ HasCompactSupport q ∧ tsupport q ⊆ Ω ∧ (∫ x, q x) = 0}
  zero_mem' := ⟨contDiff_zero_fun, HasCompactSupport.zero, by simp, by simp⟩
  add_mem' := by
    intro q r hq hr
    refine ⟨hq.1.add hr.1, hq.2.1.add hr.2.1,
      (tsupport_add q r).trans (union_subset hq.2.2.1 hr.2.2.1), ?_⟩
    rw [integral_add' (hq.1.continuous.integrable_of_hasCompactSupport hq.2.1)
      (hr.1.continuous.integrable_of_hasCompactSupport hr.2.1), hq.2.2.2, hr.2.2.2, add_zero]
  smul_mem' := by
    intro c q hq
    have hK : HasCompactSupport ((fun _ : Cartesian ↦ c) • q) := hq.2.1.smul_left
    refine ⟨hq.1.const_smul c, hK,
      (tsupport_smul_subset_right (fun _ : Cartesian ↦ c) q).trans hq.2.2.1, ?_⟩
    change (∫ x, c • q x) = 0
    rw [integral_smul, hq.2.2.2, smul_zero]

private theorem memLp_classicalSource {Ω : Set Cartesian} (q : classicalMeanZeroSource Ω) :
    MemLp (q : Cartesian → ℝ) 2 volume :=
  q.property.1.continuous.memLp_of_hasCompactSupport q.property.2.1

/-- Regard classical mean-zero sources as global $L^2$ classes. -/
def sourceClass (Ω : Set Cartesian) : classicalMeanZeroSource Ω →ₗ[ℝ] SourceL2 where
  toFun q := (memLp_classicalSource q).toLp q
  map_add' q r := MemLp.toLp_add (memLp_classicalSource q) (memLp_classicalSource r)
  map_smul' c q := MemLp.toLp_const_smul c (memLp_classicalSource q)

/-- The domain obtained by completing the classical mean-zero data. -/
def meanZeroSourceClosure (Ω : Set Cartesian) : Submodule ℝ SourceL2 :=
  (LinearMap.range (sourceClass Ω)).topologicalClosure

private def sourceEmbedding (Ω : Set Cartesian) :
    classicalMeanZeroSource Ω →ₗ[ℝ] meanZeroSourceClosure Ω :=
  (sourceClass Ω).codRestrict (meanZeroSourceClosure Ω) fun q ↦
    (LinearMap.range (sourceClass Ω)).le_topologicalClosure (LinearMap.mem_range_self _ q)

private theorem sourceEmbedding_dense (Ω : Set Cartesian) : DenseRange (sourceEmbedding Ω) := by
  let R := (LinearMap.range (sourceClass Ω) : Set SourceL2)
  change DenseRange (Set.inclusion (subset_closure : R ⊆ closure R) ∘
    Set.rangeFactorization (sourceClass Ω))
  exact ((denseRange_inclusion_iff subset_closure).2 subset_rfl).comp
    rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)

set_option maxHeartbeats 600000 in
private theorem norm_sourceEmbedding_sq {Ω : Set Cartesian} (q : classicalMeanZeroSource Ω) :
    ‖sourceEmbedding Ω q‖ ^ 2 = ∫ x : Cartesian, (q : Cartesian → ℝ) x ^ 2 := by
  change ‖sourceClass Ω q‖ ^ 2 = _
  have hq : ⇑(sourceClass Ω q) =ᵐ[volume] (q : Cartesian → ℝ) :=
    (memLp_classicalSource q).coeFn_toLp
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hq] with x hx
  rw [hx, Real.inner_apply, pow_two]

/-- The matrix of weak gradient entries of a zero-trace jet. -/
def gradientComponent (Ω : Set Cartesian) : zeroTraceGraph Ω →L[ℝ] GradientL2 :=
  (WithLp.sndL 2 ℝ _ _).comp (zeroTraceGraph Ω).subtypeL

/-- The divergence of a jet as a continuous map into scalar $L^2$. -/
def divergenceClass (Ω : Set Cartesian) : zeroTraceGraph Ω →L[ℝ] SourceL2 :=
  (gradientTrace.compLpL 2 volume).comp (gradientComponent Ω)

theorem coeFn_divergenceClass {Ω : Set Cartesian} (u : zeroTraceGraph Ω) :
    divergenceClass Ω u =ᵐ[volume] fun x ↦ gradientTrace ((u : SobolevJet).snd x) :=
  gradientTrace.coeFn_compLpL ((u : SobolevJet).snd)

set_option maxHeartbeats 900000 in
/-- The linear right inverse on the completed reference mean-zero data.
The separate gradient bound uses only the corresponding bound on the
dense smooth sources. -/
theorem exists_referenceDivergenceLift {bump : Cartesian → ℝ}
    (hω : ContDiff ℝ ∞ bump) (hωK : HasCompactSupport bump) (hNorm : (∫ x, bump x) = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Set Cartesian}, MeasurableSet Ω →
      (∀ z ∈ tsupport bump, StarConvex ℝ z Ω) →
      ∀ {D : ℝ}, 1 ≤ D → Ω ⊆ Metric.closedBall 0 D →
        ∃ B : meanZeroSourceClosure Ω →L[ℝ] zeroTraceGraph Ω,
          (∀ q, divergenceClass Ω (B q) = (q : SourceL2)) ∧
          ∀ q, ‖gradientComponent Ω (B q)‖ ≤ Real.sqrt (C * D ^ 5) * ‖q‖ := by
  classical
  obtain ⟨C, hC, hLift⟩ := exists_smooth_segment_lift hω hωK
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ hStar D hD hBall
  let : CompleteSpace (zeroTraceGraph Ω) := (isClosed_zeroTraceGraph Ω).completeSpace_coe
  let U := classicalMeanZeroSource Ω
  let I := sourceEmbedding Ω
  let P := gradientComponent Ω
  let R := Real.sqrt (C * D ^ 5)
  let A := Real.sqrt ((4 * D ^ 2 + 1) * (C * D ^ 5))
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hR : 0 ≤ C * D ^ 5 := mul_nonneg hC (pow_nonneg hD₀ _)
  have hA : 0 ≤ (4 * D ^ 2 + 1) * (C * D ^ 5) :=
    mul_nonneg (by positivity) hR
  let hExists (q : U) := hLift (q.property.1.of_le (by simp)) q.property.2.1
    hΩ q.property.2.2.1 hStar hD hBall
  let w : U → zeroTraceGraph Ω := fun q ↦ Classical.choose (hExists q)
  have hNorms (q : U) :
      ‖w q‖ ^ 2 ≤ (4 * D ^ 2 + 1) * (C * D ^ 5 * ∫ x : Cartesian, (q : Cartesian → ℝ) x ^ 2) ∧
      ‖P (w q)‖ ^ 2 ≤ C * D ^ 5 * ∫ x : Cartesian, (q : Cartesian → ℝ) x ^ 2 :=
    ⟨(Classical.choose_spec (hExists q)).1, (Classical.choose_spec (hExists q)).2.1⟩
  have hPair (q : U) {v : Cartesian → Cartesian} (hv : Continuous v) (hvK : HasCompactSupport v) :
      (∫ x : Cartesian, ⟪(w q : SobolevJet).fst x, v x⟫_ℝ) = segmentPairing q bump v :=
    (Classical.choose_spec (hExists q)).2.2 hv hvK
  have hPairL (q : U) {v : Cartesian → Cartesian} (hv : Continuous v) (hvK : HasCompactSupport v) :
      fieldPairing ((hv.memLp_of_hasCompactSupport hvK).toLp v) (w q : SobolevJet) =
        segmentPairing q bump v := (fieldPairing_apply _ _).trans (hPair q hv hvK)
  let B₀ : U →ₗ[ℝ] zeroTraceGraph Ω :=
    { toFun := w
      map_add' := by
        intro q r
        apply zeroTraceGraph_eq_of_field_pairings
        intro v hv hvK
        have hv₂ : MemLp v 2 (volume : Measure Cartesian) := hv.memLp_of_hasCompactSupport hvK
        let vLp := hv₂.toLp v
        rw [← fieldPairing_apply hv₂ (w (q + r) : SobolevJet),
          ← fieldPairing_apply hv₂ ((w q + w r : zeroTraceGraph Ω) : SobolevJet)]
        change fieldPairing vLp (w (q + r) : SobolevJet) =
          fieldPairing vLp ((w q : SobolevJet) + (w r : SobolevJet))
        rw [map_add, hPairL _ hv hvK, hPairL _ hv hvK, hPairL _ hv hvK]
        exact segmentPairing_add_source q.property.1.continuous r.property.1.continuous
          hω.continuous hv q.property.2.1 r.property.2.1 hωK
      map_smul' := by
        intro c q
        simp only [RingHom.id_apply]
        apply zeroTraceGraph_eq_of_field_pairings
        intro v hv hvK
        have hv₂ : MemLp v 2 (volume : Measure Cartesian) := hv.memLp_of_hasCompactSupport hvK
        let vLp := hv₂.toLp v
        rw [← fieldPairing_apply hv₂ (w (c • q) : SobolevJet),
          ← fieldPairing_apply hv₂ ((c • w q : zeroTraceGraph Ω) : SobolevJet)]
        change fieldPairing vLp (w (c • q) : SobolevJet) =
          fieldPairing vLp (c • (w q : SobolevJet))
        rw [map_smul, hPairL _ hv hvK, hPairL _ hv hvK, smul_eq_mul]
        exact segmentPairing_smul_source q.property.1.continuous hω.continuous hv q.property.2.1 hωK c }
  have hB₀ (q : U) : ‖B₀ q‖ ≤ A * ‖I q‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
    rw [mul_pow, Real.sq_sqrt hA, norm_sourceEmbedding_sq]
    exact (hNorms q).1.trans_eq (by ring)
  have hP₀ (q : U) : ‖P (B₀ q)‖ ≤ R * ‖I q‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
    rw [mul_pow, Real.sq_sqrt hR, norm_sourceEmbedding_sq]
    exact (hNorms q).2
  have hTrace₀ (q : U) : divergenceClass Ω (B₀ q) = (I q : SourceL2) := by
    apply Lp.ext
    refine (coeFn_divergenceClass (B₀ q)).trans ?_
    refine (gradientTrace_eq_ae_of_divergence_test (B₀ q) (memLp_classicalSource q) ?_).trans
      (memLp_classicalSource q).coeFn_toLp.symm
    intro ψ hψ hψK
    have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    have hGradEq : gradient ψ = (toDual ℝ Cartesian).symm ∘ fderiv ℝ ψ := rfl
    have hGrad : Continuous (gradient ψ) := by
      rw [hGradEq]
      exact (toDual ℝ Cartesian).symm.continuous.comp (hψ₁.continuous_fderiv one_ne_zero)
    have hGradK : HasCompactSupport (gradient ψ) := by
      rw [hGradEq]
      exact (hψK.fderiv ℝ).comp_left (map_zero (toDual ℝ Cartesian).symm)
    exact (hPair q hGrad hGradK).trans
      (segmentPairing_gradient q.property.1.continuous hω.continuous q.property.2.1 hωK hψ₁
        q.property.2.2.2 hNorm)
  let B := B₀.extendOfNorm I
  have hI : DenseRange I := sourceEmbedding_dense Ω
  have hEq (q : U) : B (I q) = B₀ q := LinearMap.extendOfNorm_eq hI ⟨A, hB₀⟩ q
  refine ⟨B, ?_, ?_⟩
  · exact isClosed_property hI
      (isClosed_eq ((divergenceClass Ω).continuous.comp B.continuous) continuous_subtype_val)
      (fun q ↦ by rw [hEq]; exact hTrace₀ q)
  · exact isClosed_property hI
      (isClosed_le ((P.continuous.comp B.continuous).norm) (continuous_const.mul continuous_norm))
      (fun q ↦ by rw [hEq]; exact hP₀ q)

end

end DropFormation.Manuscript.AppA.Lemma01LiftExtension
