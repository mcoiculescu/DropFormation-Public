import DropFormation.Manuscript.AppA.Lemma01H1Bound
import DropFormation.Manuscript.AppA.Lemma01Piola
import DropFormation.Manuscript.AppA.Lemma01TruncatedPairing
import DropFormation.Manuscript.AppA.Lemma01WeakLimitBounds
import DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph

/-!
# The weak Bogovskiĭ lift of smooth reference data

The truncations are compactly supported Sobolev jets with a uniform
gradient bound. Take the weak limit inside the closed zero-trace graph,
retaining the separate gradient bound. The tested segment limits identify
the velocity and give the weak divergence equation.
-/

namespace DropFormation.Manuscript.AppA.Lemma01SmoothLift

open Filter Function InnerProductSpace MeasureTheory Set
open DropFormation.Manuscript.AppA.Lemma01DivergenceIdentity
open DropFormation.Manuscript.AppA.Lemma01H1Bound
open DropFormation.Manuscript.AppA.Lemma01TruncatedPairing
open DropFormation.Manuscript.AppA.Lemma01TruncatedVector
open DropFormation.Manuscript.AppA.Lemma01WeakLimitBounds
open DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph
open scoped ContDiff InnerProductSpace Topology

noncomputable section

private def fieldProjection :
    SobolevJet →L[ℝ] Lp Cartesian 2 (volume : Measure Cartesian) :=
  WithLp.fstL 2 ℝ _ _

private def gradientProjection :
    SobolevJet →L[ℝ] Lp FrobeniusGradient 2 (volume : Measure Cartesian) :=
  WithLp.sndL 2 ℝ _ _

def fieldPairing (v : Lp Cartesian 2 (volume : Measure Cartesian)) :
    SobolevJet →L[ℝ] ℝ :=
  (innerSL ℝ v).comp fieldProjection

theorem fieldPairing_apply {v : Cartesian → Cartesian} (hv : MemLp v 2 volume)
    (w : SobolevJet) :
    fieldPairing (hv.toLp v) w = ∫ x : Cartesian, ⟪w.fst x, v x⟫_ℝ := by
  change ⟪hv.toLp v, w.fst⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv.coeFn_toLp] with x hx
  rw [hx, real_inner_comm]

set_option maxHeartbeats 600000 in
/-- A normalized smooth reference source has a jet in the completed
zero-trace graph whose tested velocity is the Bogovskiĭ pairing. The
separate squared gradient bound retains the power $D^5$. -/
theorem exists_smooth_segment_lift {bump : Cartesian → ℝ}
    (hω : ContDiff ℝ ∞ bump) (hωK : HasCompactSupport bump) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {q : Cartesian → ℝ}, ContDiff ℝ 1 q → HasCompactSupport q →
        ∀ {Ω : Set Cartesian}, MeasurableSet Ω → tsupport q ⊆ Ω →
          (∀ z ∈ tsupport bump, StarConvex ℝ z Ω) →
          ∀ {D : ℝ}, 1 ≤ D → Ω ⊆ Metric.closedBall 0 D →
            ∃ w : zeroTraceGraph Ω,
              ‖w‖ ^ 2 ≤ (4 * D ^ 2 + 1) * (C * D ^ 5 * (∫ x, q x ^ 2)) ∧
              ‖(w : SobolevJet).snd‖ ^ 2 ≤ C * D ^ 5 * (∫ x, q x ^ 2) ∧
              ∀ {v : Cartesian → Cartesian}, Continuous v → HasCompactSupport v →
                (∫ x : Cartesian, ⟪(w : SobolevJet).fst x, v x⟫_ℝ) = segmentPairing q bump v := by
  obtain ⟨C, hC, hH1⟩ := exists_truncatedBogovskii_H1_bound hω hωK
  refine ⟨C, hC, ?_⟩
  intro q hq hqK Ω hΩ hqΩ hStar D hD hBall
  let G := C * D ^ 5 * (∫ x : Cartesian, q x ^ 2)
  let R := Real.sqrt G
  let A := Real.sqrt ((4 * D ^ 2 + 1) * G)
  have hG : 0 ≤ G :=
    mul_nonneg (mul_nonneg hC (pow_nonneg (zero_le_one.trans hD) _))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hA : 0 ≤ (4 * D ^ 2 + 1) * G :=
    mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) zero_le_one) hG
  let hω₁ : ContDiff ℝ 1 bump := hω.of_le (by simp)
  let u := fun ε ↦ truncatedBogovskii (Ioc ε (1 : ℝ)) q bump
  have hFin (ε : ℝ) : volume (Ioc ε (1 : ℝ)) < ⊤ :=
    (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  have hu (ε : ℝ) (hε : 0 < ε) : ContDiff ℝ 1 (u ε) :=
    contDiff_truncatedBogovskii measurableSet_Ioc (hFin ε) hε
      (fun _ ht ↦ ht.1.le) hq hω₁ hqK hωK
  have huSeg (ε : ℝ) (hε : 0 < ε) : tsupport (u ε) ⊆ segmentSupport q bump :=
    tsupport_truncatedBogovskii_subset measurableSet_Ioc
      (fun _ ht ↦ ⟨hε.le.trans ht.1.le, ht.2⟩) (fun _ ht ↦ hε.trans ht.1) hqK hωK
  have huK (ε : ℝ) (hε : 0 < ε) : HasCompactSupport (u ε) :=
    (isCompact_segmentSupport hqK hωK).of_isClosed_subset isClosed_closure (huSeg ε hε)
  have huΩ (ε : ℝ) (hε : 0 < ε) : tsupport (u ε) ⊆ Ω :=
    (huSeg ε hε).trans (segmentSupport_subset hqΩ hStar)
  let W := fun ε : ℝ ↦
    if hε : 0 < ε then compactFieldJet (u ε) (hu ε hε) (huK ε hε) (huΩ ε hε) else
      (0 : zeroTraceGraph Ω)
  have hW (ε : ℝ) (hε : 0 < ε) :
      (W ε : SobolevJet) = testJet (u ε) (hu ε hε) (huK ε hε) := by
    simp only [W, dite_eq_left hε, compactFieldJet]
  have hPositive : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
  have hSmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 / 2 :=
    (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hNorms : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖W ε‖ ≤ A ∧ ‖gradientProjection (W ε : SobolevJet)‖ ≤ R := by
    filter_upwards [hPositive, hSmall] with ε hε hεsmall
    obtain ⟨hVel, hGrad, hGradBound, hVelBound⟩ :=
      hH1 hq hqK hΩ hqΩ hStar hD hBall hε hεsmall.le
    have hVel₂ : MemLp (u ε) 2 volume := hVel
    have hGrad₂ : MemLp (gradientEntries (u ε)) 2 volume := hGrad
    have hGradSq : (∫ x : Cartesian, ‖gradientEntries (u ε) x‖ ^ 2) ≤ G := hGradBound
    have hVelSq : (∫ x : Cartesian, ‖u ε x‖ ^ 2) ≤ (4 * D ^ 2) * G := hVelBound
    constructor
    · refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 ?_
      change ‖(W ε : SobolevJet)‖ ^ 2 ≤ A ^ 2
      rw [hW ε hε, testJet_norm_sq, show A ^ 2 = _ from Real.sq_sqrt hA]
      rw [integral_add ((memLp_two_iff_integrable_sq_norm hVel₂.aestronglyMeasurable).1 hVel₂)
        ((memLp_two_iff_integrable_sq_norm hGrad₂.aestronglyMeasurable).1 hGrad₂)]
      exact (add_le_add hVelSq hGradSq).trans_eq (by ring)
    · refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 ?_
      change ‖(W ε : SobolevJet).snd‖ ^ 2 ≤ R ^ 2
      rw [hW ε hε, testJet_snd_norm_sq, show R ^ 2 = G from Real.sq_sqrt hG]
      exact hGradBound
  obtain ⟨w, hwNorm, hwProj, hwPair⟩ :=
    exists_bounded_pairing_limit_submodule_with_projection (zeroTraceGraph Ω)
      (isClosed_zeroTraceGraph Ω) gradientProjection (hNorms.mono fun _ h ↦ h.1)
      (hNorms.mono fun _ h ↦ h.2)
  have hwSq := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hwProj
  have hwH1 := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hwNorm
  change ‖(w : SobolevJet).snd‖ ^ 2 ≤ R ^ 2 at hwSq
  change ‖w‖ ^ 2 ≤ A ^ 2 at hwH1
  rw [show R ^ 2 = G from Real.sq_sqrt hG] at hwSq
  rw [show A ^ 2 = (4 * D ^ 2 + 1) * G from Real.sq_sqrt hA] at hwH1
  refine ⟨w, hwH1, hwSq, ?_⟩
  intro v hv hvK
  have hv₂ : MemLp v 2 volume := hv.memLp_of_hasCompactSupport hvK
  let L := fieldPairing (hv₂.toLp v)
  have hEq : (fun ε ↦ L (W ε : SobolevJet)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ∫ x : Cartesian, ⟪u ε x, v x⟫_ℝ) := by
    filter_upwards [hPositive] with ε hε
    change fieldPairing (hv₂.toLp v) (W ε : SobolevJet) = _
    rw [hW ε hε, fieldPairing_apply hv₂, testJet_fst]
    apply integral_congr_ae
    filter_upwards [(memLp_testField (hu ε hε) (huK ε hε)).coeFn_toLp] with x hx
    rw [hx]
  have hT : Tendsto (fun ε ↦ L (W ε : SobolevJet)) (𝓝[>] (0 : ℝ))
      (𝓝 (segmentPairing q bump v)) :=
    (tendsto_congr' hEq).2 (tendsto_truncatedBogovskii_inner_test hq hω₁ hv hqK hωK hvK)
  have hPair := hwPair L hT
  change fieldPairing (hv₂.toLp v) (w : SobolevJet) = _ at hPair
  exact (fieldPairing_apply hv₂ _).symm.trans hPair

/-- Smooth mean-zero data have a zero-trace weak divergence lift with the
normalized $C D^5$ squared gradient bound. -/
theorem exists_smooth_zeroTrace_divergence_lift {bump : Cartesian → ℝ}
    (hω : ContDiff ℝ ∞ bump) (hωK : HasCompactSupport bump) (hNorm : (∫ x, bump x) = 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {q : Cartesian → ℝ}, ContDiff ℝ 1 q → HasCompactSupport q → (∫ x, q x) = 0 →
        ∀ {Ω : Set Cartesian}, MeasurableSet Ω → tsupport q ⊆ Ω →
          (∀ z ∈ tsupport bump, StarConvex ℝ z Ω) →
          ∀ {D : ℝ}, 1 ≤ D → Ω ⊆ Metric.closedBall 0 D →
            ∃ w : zeroTraceGraph Ω,
              ‖(w : SobolevJet).snd‖ ^ 2 ≤ C * D ^ 5 * (∫ x, q x ^ 2) ∧
              Lemma01Piola.WeakDivergence Ω (w : SobolevJet).fst q := by
  obtain ⟨C, hC, hLift⟩ := exists_smooth_segment_lift hω hωK
  refine ⟨C, hC, ?_⟩
  intro q hq hqK hMean Ω hΩ hqΩ hStar D hD hBall
  obtain ⟨w, _, hw, hPair⟩ := hLift hq hqK hΩ hqΩ hStar hD hBall
  refine ⟨w, hw, ?_⟩
  intro φ hφ hφK hφΩ
  let T := (toDual ℝ Cartesian).symm
  have hGradEq : gradient φ = T ∘ fderiv ℝ φ := rfl
  have hGrad : Continuous (gradient φ) := by
    rw [hGradEq]
    exact T.continuous.comp (hφ.continuous_fderiv one_ne_zero)
  have hGradK : HasCompactSupport (gradient φ) := by
    rw [hGradEq]
    exact (hφK.fderiv ℝ).comp_left (map_zero T)
  have hGradSupp : tsupport (gradient φ) ⊆ Ω := by
    rw [hGradEq]
    exact (tsupport_comp_subset (map_zero T) _).trans ((tsupport_fderiv_subset ℝ).trans hφΩ)
  have hInner : support (fun x : Cartesian ↦ ⟪(w : SobolevJet).fst x, gradient φ x⟫_ℝ) ⊆ Ω := by
    intro x hx
    refine hGradSupp (subset_tsupport _ ?_)
    intro hZero
    apply hx
    change ⟪(w : SobolevJet).fst x, gradient φ x⟫_ℝ = 0
    rw [hZero, inner_zero_right]
  have hProduct : support (fun x : Cartesian ↦ q x * φ x) ⊆ Ω :=
    (support_mul_subset_right q φ).trans ((subset_tsupport φ).trans hφΩ)
  rw [← integral_indicator hΩ, indicator_eq_self.2 hInner,
    ← integral_indicator hΩ, indicator_eq_self.2 hProduct]
  exact (hPair hGrad hGradK).trans
    (segmentPairing_gradient hq.continuous hω.continuous hqK hωK hφ hMean hNorm)

end

end DropFormation.Manuscript.AppA.Lemma01SmoothLift
