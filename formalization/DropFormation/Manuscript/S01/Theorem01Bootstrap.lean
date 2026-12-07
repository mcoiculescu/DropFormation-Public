import DropFormation.Manuscript.S01.Theorem01Initial
import DropFormation.Manuscript.S03.ProfileRegularity
import DropFormation.Manuscript.S08.BootstrapGlobalMinimum
import DropFormation.Manuscript.S08.BootstrapMinimumLaw

/-!
# Bootstrap closure on the entire maximal lifespan `[0, T)` for Theorem 1.1

Implements `proof-bootstrap.tex`, lines 148–160 (`\ref{boot:closure}`):
runs `AppF.Lemma05BootstrapFields.continuation_of_prefixContinuity` using
`AppF.Lemma05Statement.conclusion.persistence`,
`S08.BootstrapGlobalMinimum.global_minimum_and_tension_on_prefix`, and
`setup.hS08_step` to establish strict bootstrap bounds, `ClosureEstimates`,
`ScalarImprovement`, `ImprovedBounds`, `AntitoneOn m (lifespan T)`, and the
exterior height lower bound `c + (5 / 48) * t ≤ H t s` on `lifespan T`.
-/

noncomputable section

namespace DropFormation.Manuscript.S01.Theorem01Bootstrap

open Filter MeasureTheory Set Similarity
open scoped ContDiff Topology
open Theorem01SobolevInputs Theorem01Initial
open S02.Prop01 (VolumeLabelReduction tension)
open S03.Prop01 (deltaZero two_lt_deltaZero deltaZero_bounds)
open S06.Prop01Tension (labelBracket)
open S08.BootstrapContinuation (lifespan)
open S08.BootstrapContinuationAssembly (Bounds Parameters)
open S08.BootstrapContinuationNeck (NeckBounds)
open S08.BootstrapContinuationPair (naturalPairQuotient)
open S08.BootstrapContinuationScalar (strict_scalarBounds_of_improvement)
open S08.BootstrapGlobalMinimum (global_minimum_and_tension_on_prefix)
open S08.BootstrapJetStages (strict_period_bounds_of_improvements)
open S08.BootstrapMinimumLaw (hasDerivAt_minimum_of_label_law)
open S08.Prop01Bootstrap (ImprovedBounds ScalarImprovement alphaStar endpointBudget kappa
  targets targets_delta theta xStarTarget)
open S08.TerminalMass (tauMin)
open AppF (JointSpatialJets PositiveInitialNeckClass modelScalarParameters)
open AppF.Lemma04Statement (ClosureEstimates)
open AppF.Lemma05BootstrapFields (continuousOn_compact_supremum continuation_of_prefixContinuity
  minimumHeight physicalFields PeriodContinuity PrefixContinuity)
open AppF.Lemma05BootstrapMinimum (curvatureLength)
open AppF.Lemma05BootstrapNeck (PhysicalNeckJets normalizedNeckInverse rawNeckInverse
  signedForward signedInverseJet signedLeft signedRight)
open AppF.Lemma05BootstrapPeriod (circleField circleField_coe labelError labelHeight
  labelHeight_periodic labelJet labelRemainder volumePeriod)
open AppF.Lemma05Minimizer (labelCurvature)
open AppF.Lemma05Statement (MinimumPersistence RegularNeck Setting)
open AppF.Lemma06ChartLimit (signedChart)
open AppF.Prop01 (InitialBounds)
open S08.Prop01Statement (weight_le)

/-! ### Elementary calculus, compactness, and similarity profile helpers -/

private theorem strictMonoOn_profile_nonneg :
    StrictMonoOn (profile deltaZero two_lt_deltaZero) (Ici 0) := by
  intro x hx y hy hxy
  apply lt_of_not_ge
  intro h
  have hCoord := (strictMonoOn_heightCoordinate two_lt_deltaZero).monotoneOn
    (one_le_profile deltaZero two_lt_deltaZero y) (one_le_profile deltaZero two_lt_deltaZero x) h
  rw [heightCoordinate_profile, heightCoordinate_profile, abs_of_nonneg hy, abs_of_nonneg hx] at hCoord
  exact hxy.not_ge hCoord

private theorem profile_eq_of_signedChart {c X s : ℝ} (hX : 1 ≤ X) :
    profile deltaZero two_lt_deltaZero (signedChart deltaZero c X s) = X := by
  have hAbs : |signedChart deltaZero c X s| = heightCoordinate deltaZero X := by
    dsimp only [signedChart]
    have hNonneg := heightCoordinate_nonneg two_lt_deltaZero hX
    split_ifs <;> simp [abs_neg, abs_of_nonneg hNonneg]
  exact (eq_profile_of_heightCoordinate_eq two_lt_deltaZero hX hAbs.symm).symm

private theorem deriv_profile_pos_of_pos {y : ℝ} (hy : 0 < y) :
    0 < deriv (profile deltaZero two_lt_deltaZero) y := by
  have hP := profile_deriv_mul_label deltaZero two_lt_deltaZero y
  dsimp only at hP
  have hx : 1 < profile deltaZero two_lt_deltaZero y := by
    have h0 : profile deltaZero two_lt_deltaZero 0 = 1 := by
      have h := profile_eq_of_signedChart (c := 0) (X := 1) (s := 0) le_rfl
      simpa only [signedChart, heightCoordinate_one, lt_self_iff_false, ↓reduceIte, neg_zero] using h
    rw [← h0]
    exact strictMonoOn_profile_nonneg (mem_Ici.mpr le_rfl) hy.le hy
  have hδ : 0 < deltaZero := zero_lt_two.trans two_lt_deltaZero
  have hx₀ : 0 < profile deltaZero two_lt_deltaZero y := zero_lt_one.trans hx
  have hProd : 0 < y * deriv (profile deltaZero two_lt_deltaZero) y := by
    rw [hP]
    exact div_pos (mul_pos (sub_pos.mpr hx) (by linarith)) (mul_pos hδ hx₀)
  exact (mul_pos_iff_of_pos_left hy).mp hProd

private theorem contDiff_profile (δ : ℝ) (hδ : 2 < δ) (n : ℕ∞ω) :
    ContDiff ℝ n (profile δ hδ) := by
  rw [show profile δ hδ =
      fun y => 1 + Similarity.profileRoot δ hδ y ^ 2 from
    funext (Similarity.profile_eq_one_add_profileRoot_sq δ hδ)]
  exact contDiff_iff_contDiffAt.mpr fun y =>
    (contDiffAt_const.add ((Similarity.analyticAt_profileRoot δ hδ y).contDiffAt.pow 2)).of_le
      le_top

private theorem deriv_profile_neg_of_neg {y : ℝ} (hy : y < 0) :
    deriv (profile deltaZero two_lt_deltaZero) y < 0 := by
  have hEven : (fun z => profile deltaZero two_lt_deltaZero (-z)) =
      profile deltaZero two_lt_deltaZero := funext (profile_even deltaZero two_lt_deltaZero)
  have hDiff : DifferentiableAt ℝ (profile deltaZero two_lt_deltaZero) (-y) :=
    (contDiff_profile deltaZero two_lt_deltaZero 2).differentiable (by norm_num) (-y)
  have hComp : HasDerivAt (fun z => profile deltaZero two_lt_deltaZero (-z))
      (deriv (profile deltaZero two_lt_deltaZero) (-y) * (-1)) y := by
    simpa only [Function.comp_def] using hDiff.hasDerivAt.comp y (hasDerivAt_id y).neg
  rw [hEven] at hComp
  have hEq : deriv (profile deltaZero two_lt_deltaZero) y =
      -deriv (profile deltaZero two_lt_deltaZero) (-y) := by
    linarith only [hComp.deriv]
  rw [hEq]
  exact neg_neg_of_pos (deriv_profile_pos_of_pos (neg_pos.mpr hy))

private theorem continuousOn_compact_min_diff {D : Set ℝ} {F : ℝ → ℝ → ℝ}
    (hF : Continuous (fun q : D × ℝ => F q.1 q.2))
    {t : ℝ} (ht : t ∈ D) {K : Set ℝ} (hK : IsCompact K) {c : ℝ}
    (hc : ∀ s ∈ K, c < F t s) :
    ∀ᶠ u in 𝓝[D] t, ∀ s ∈ K, c < F u s := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact Eventually.of_forall fun _ _ hs => hs.elim
  let G : ℝ × ℝ → ℝ := fun q => c - F q.1 q.2
  have hGCont : ContinuousOn G (D ×ˢ K) := by
    refine continuousOn_const.sub ?_
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    let lift : (D ×ˢ K) → D × ℝ := fun q => (⟨q.1.1, q.2.1⟩, q.1.2)
    have hLift : Continuous lift :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
    exact hF.comp hLift
  let M (u : ℝ) := sSup (G '' ({u} ×ˢ K))
  have hM : ContinuousOn M D := continuousOn_compact_supremum hK hKne hGCont
  have hMt : M t < 0 := by
    have hMin : ContinuousOn (fun s => G (t, s)) K := by
      refine hGCont.comp (continuousOn_const.prodMk continuousOn_id) ?_
      intro s hs
      exact ⟨ht, hs⟩
    obtain ⟨s₀, hs₀, hMax⟩ := hK.exists_isMaxOn hKne hMin
    have hSup : M t = G (t, s₀) := by
      apply le_antisymm
      · dsimp only [M]
        refine csSup_le ⟨G (t, s₀), ⟨(t, s₀), ⟨rfl, hs₀⟩, rfl⟩⟩ ?_
        rintro _ ⟨⟨t', s'⟩, ⟨ht', hs'⟩, rfl⟩
        have ht_eq : t' = t := mem_singleton_iff.mp ht'
        rw [ht_eq]
        exact hMax hs'
      · exact le_csSup ((isCompact_singleton.prod hK).bddAbove_image
            (hGCont.mono fun ⟨t', s'⟩ h => ⟨(mem_singleton_iff.mp h.1).symm ▸ ht, h.2⟩))
          ⟨(t, s₀), ⟨rfl, hs₀⟩, rfl⟩
    rw [hSup]
    exact sub_neg.mpr (hc s₀ hs₀)
  have hNeg : ∀ᶠ u in 𝓝[D] t, M u < 0 := (hM t ht).eventually (Iio_mem_nhds hMt)
  filter_upwards [hNeg, self_mem_nhdsWithin] with u hu huD s hs
  have hBdd : BddAbove (G '' ({u} ×ˢ K)) :=
    (isCompact_singleton.prod hK).bddAbove_image
      (hGCont.mono fun ⟨t', s'⟩ h => ⟨(mem_singleton_iff.mp h.1).symm ▸ huD, h.2⟩)
  have hLe : G (u, s) ≤ M u := le_csSup hBdd ⟨(u, s), ⟨mem_singleton u, hs⟩, rfl⟩
  change c - F u s ≤ M u at hLe
  linarith only [hLe, hu]

private theorem hasFDerivAt_of_continuous_partials
    {F : ℝ → ℝ → ℝ} {dt dx : ℝ → ℝ → ℝ} {a b t₀ s₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b)
    (hSpace : ∀ t ∈ Ioo a b, ∀ s, HasDerivAt (F t) (dx t s) s)
    (hTime : ∀ t ∈ Ioo a b, HasDerivAt (fun τ => F τ s₀) (dt t s₀) t)
    (hdxCont : ContinuousOn (fun q : ℝ × ℝ => dx q.1 q.2) (Ioo a b ×ˢ univ)) :
    HasFDerivAt (fun q : ℝ × ℝ => F q.1 q.2)
      (dt t₀ s₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        dx t₀ s₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) (t₀, s₀) := by
  let J : (ℝ × ℝ) →L[ℝ] ℝ :=
    dt t₀ s₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      dx t₀ s₀ • ContinuousLinearMap.snd ℝ ℝ ℝ
  rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  have hqPos : 0 < ε / 4 := by linarith only [hε]
  have hdxAt : ContinuousAt (fun q : ℝ × ℝ => dx q.1 q.2) (t₀, s₀) :=
    hdxCont.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ s₀⟩)
  obtain ⟨δ₁, hδ₁, hdxBall⟩ := Metric.continuousAt_iff.mp hdxAt (ε / 4) hqPos
  have htSmall : ∀ᶠ t in 𝓝 t₀,
      ‖F t s₀ - F t₀ s₀ - (t - t₀) * dt t₀ s₀‖ ≤ (ε / 4) * ‖t - t₀‖ := by
    have hIsO := (hasDerivAt_iff_isLittleO.mp (hTime t₀ ht₀)).bound hqPos
    filter_upwards [hIsO] with t ht
    simpa only [smul_eq_mul] using ht
  obtain ⟨δ₂, hδ₂, htBall⟩ := Metric.mem_nhds_iff.mp htSmall
  obtain ⟨δ₀, hδ₀, hIooSub⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds ht₀)
  refine Metric.eventually_nhds_iff.mpr ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀ (lt_min hδ₁ hδ₂), ?_⟩
  rintro ⟨t, s⟩ hDist
  have hDist₀ : dist t t₀ < δ₀ :=
    (le_max_left (dist t t₀) (dist s s₀)).trans_lt (hDist.trans_le (min_le_left _ _))
  have hDist₁ : dist (t, s) (t₀, s₀) < δ₁ :=
    hDist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hDist₂ : dist t t₀ < δ₂ :=
    (le_max_left (dist t t₀) (dist s s₀)).trans_lt
      (hDist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have htMem : t ∈ Ioo a b := hIooSub hDist₀
  have hSpaceBound : ‖F t s - F t s₀ - (s - s₀) * dx t₀ s₀‖ ≤ (ε / 4) * ‖s - s₀‖ := by
    let φ : ℝ → ℝ := fun ξ => F t ξ - ξ * dx t₀ s₀
    have hφDiff : ∀ ξ ∈ segment ℝ s₀ s, DifferentiableAt ℝ φ ξ := fun ξ _ =>
      (hSpace t htMem ξ).differentiableAt.sub (differentiableAt_id.mul_const _)
    have hφDeriv : ∀ ξ ∈ segment ℝ s₀ s, ‖deriv φ ξ‖ ≤ ε / 4 := by
      intro ξ hξ
      have hξDistS : dist ξ s₀ ≤ dist s s₀ := by
        rw [Real.dist_eq, Real.dist_eq]
        exact norm_sub_le_of_mem_segment hξ
      have hξDist : dist (t, ξ) (t₀, s₀) < δ₁ :=
        max_lt ((le_max_left (dist t t₀) (dist s s₀)).trans_lt hDist₁)
          (hξDistS.trans_lt ((le_max_right (dist t t₀) (dist s s₀)).trans_lt hDist₁))
      have hdφ : deriv φ ξ = dx t ξ - dx t₀ s₀ := by
        have h2 : HasDerivAt (fun x : ℝ => x * dx t₀ s₀) (dx t₀ s₀) ξ :=
          (hasDerivAt_id' ξ).mul_const (dx t₀ s₀) |>.congr_deriv (one_mul _)
        exact ((hSpace t htMem ξ).sub h2).deriv
      rw [hdφ]
      exact (hdxBall hξDist).le
    have hMV := Convex.norm_image_sub_le_of_norm_deriv_le hφDiff hφDeriv (convex_segment s₀ s)
      (left_mem_segment ℝ s₀ s) (right_mem_segment ℝ s₀ s)
    rw [show F t s - F t s₀ - (s - s₀) * dx t₀ s₀ = φ s - φ s₀ by dsimp only [φ]; ring]
    exact hMV
  have hTimeBound : ‖F t s₀ - F t₀ s₀ - (t - t₀) * dt t₀ s₀‖ ≤ (ε / 4) * ‖t - t₀‖ :=
    htBall hDist₂
  have hDecomp :
      F t s - F t₀ s₀ - J ((t, s) - (t₀, s₀)) =
        (F t s - F t s₀ - (s - s₀) * dx t₀ s₀) +
        (F t s₀ - F t₀ s₀ - (t - t₀) * dt t₀ s₀) := by
    simp only [J, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  have hNormT : ‖t - t₀‖ ≤ ‖(t, s) - (t₀, s₀)‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]; exact le_max_left _ _
  have hNormS : ‖s - s₀‖ ≤ ‖(t, s) - (t₀, s₀)‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]; exact le_max_right _ _
  change dist (‖(t, s) - (t₀, s₀)‖⁻¹ * ‖F t s - F t₀ s₀ - J ((t, s) - (t₀, s₀))‖) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  by_cases hZero : ‖(t, s) - (t₀, s₀)‖ = 0
  · simp only [hZero, inv_zero, zero_mul, hε]
  · have hPos : 0 < ‖(t, s) - (t₀, s₀)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hZero)
    have hNum : ‖F t s - F t₀ s₀ - J ((t, s) - (t₀, s₀))‖ ≤ (ε / 2) * ‖(t, s) - (t₀, s₀)‖ := by
      calc
        ‖F t s - F t₀ s₀ - J ((t, s) - (t₀, s₀))‖
            ≤ ‖F t s - F t s₀ - (s - s₀) * dx t₀ s₀‖ +
              ‖F t s₀ - F t₀ s₀ - (t - t₀) * dt t₀ s₀‖ := by rw [hDecomp]; exact norm_add_le _ _
        _ ≤ (ε / 4) * ‖s - s₀‖ + (ε / 4) * ‖t - t₀‖ := add_le_add hSpaceBound hTimeBound
        _ ≤ (ε / 4) * ‖(t, s) - (t₀, s₀)‖ + (ε / 4) * ‖(t, s) - (t₀, s₀)‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hNormS hqPos.le)
              (mul_le_mul_of_nonneg_left hNormT hqPos.le)
        _ = (ε / 2) * ‖(t, s) - (t₀, s₀)‖ := by ring
    calc
      ‖(t, s) - (t₀, s₀)‖⁻¹ * ‖F t s - F t₀ s₀ - J ((t, s) - (t₀, s₀))‖
          ≤ ‖(t, s) - (t₀, s₀)‖⁻¹ * ((ε / 2) * ‖(t, s) - (t₀, s₀)‖) :=
            mul_le_mul_of_nonneg_left hNum (inv_nonneg.mpr hPos.le)
      _ = ε / 2 := by rw [mul_left_comm, inv_mul_cancel₀ hPos.ne', mul_one]
      _ < ε := half_lt_self hε

private theorem coe_not_mem_neck_image {origin S a b' r : ℝ}
    (ha : origin < a) (hb : b' < origin + S)
    (hr : r ∈ Icc origin (origin + S)) (hrOut : r ∉ Ioo a b') :
    (r : AddCircle S) ∉ (fun s : ℝ => (s : AddCircle S)) '' Ioo a b' := by
  rintro ⟨s, hs, hEq⟩
  have hDiff0 : ((r - s : ℝ) : AddCircle S) = 0 := by
    rw [AddCircle.coe_sub, ← hEq, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff S).mp hDiff0
  have hn0 : n = 0 := by
    by_contra hne
    have hSpos : 0 < S := by linarith only [ha, hb, hs.1, hs.2]
    have hAbs : S ≤ |r - s| := by
      rw [← hn, zsmul_eq_mul, abs_mul, abs_of_pos hSpos]
      have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      exact le_mul_of_one_le_left hSpos.le hn1
    have hLt : |r - s| < S := by
      rw [abs_lt]
      exact ⟨by linarith only [hr.1, hs.2, hb], by linarith only [hr.2, hs.1, ha]⟩
    exact hLt.not_ge hAbs
  rw [hn0, zero_zsmul] at hn
  have hrs : r = s := by linarith only [hn]
  exact hrOut (hrs ▸ hs)

/-! ### Openness of `Regular` within `lifespan T` -/

private theorem regularNeck_local_open {L : ℝ} [Fact (0 < L)]
    {S : Setting L} (hS_conc : AppF.Lemma05Statement.conclusion S)
    {P : Parameters} (hδ : 2 < P.δ)
    {origin a b' : ℝ} {center : ℝ → ℝ}
    (hab : a < b')
    (hNeckInLift : Icc a b' ⊆ Icc origin (origin + volumePeriod S.h 0))
    (hCenterProp : ∀ t ∈ lifespan S.T, center t ∈ Icc origin (origin + volumePeriod S.h 0) ∧
      ∀ s, labelHeight S.h S.Z t (center t) ≤ labelHeight S.h S.Z t s)
    {t : ℝ} (ht : t ∈ lifespan S.T)
    (hRegT : RegularNeck (Icc 0 t) (labelHeight S.h S.Z) center a b')
    (hExtT : ∀ u ∈ Icc 0 t, ∀ s ∈ Icc origin (origin + volumePeriod S.h 0),
      s ∉ Ioo a b' → labelHeight S.h S.Z u (center u) < labelHeight S.h S.Z u s)
    (hCutT : ∀ u ∈ Icc 0 t,
      (physicalFields S.hRed P hδ a b' center).toFields.left u < -P.cutoff ∧
        P.cutoff < (physicalFields S.hRed P hδ a b' center).toFields.right u) :
    let H := labelHeight S.h S.Z
    let C := physicalFields S.hRed P hδ a b' center
    ∀ᶠ u in 𝓝[lifespan S.T] t,
      u ∈ lifespan S.T ∧ RegularNeck (Icc 0 u) H center a b' ∧
      (∀ w ∈ Icc 0 u, ∀ s ∈ Icc origin (origin + volumePeriod S.h 0),
        s ∉ Ioo a b' → H w (center w) < H w s) ∧
      (∀ w ∈ Icc 0 u, C.toFields.left w < -P.cutoff ∧ P.cutoff < C.toFields.right w) := by
  let D := lifespan S.T
  let H := labelHeight S.h S.Z
  let m := minimumHeight S.h S.Z center
  let C := physicalFields S.hRed P hδ a b' center
  let K := Icc origin (origin + volumePeriod S.h 0)
  let Kout := K \ Ioo a b'
  have hH_jets := hS_conc.height_jets
  have hKout_compact : IsCompact Kout := isCompact_Icc.diff isOpen_Ioo
  have ha_Kout : a ∈ Kout := ⟨hNeckInLift ⟨le_rfl, hab.le⟩, fun h => h.1.ne rfl⟩
  obtain ⟨sMin, hsMin, hMinOut⟩ := hKout_compact.exists_isMinOn ⟨a, ha_Kout⟩
    ((hH_jets.slices ⟨t, ht⟩).continuous.continuousOn)
  have hGapPos : 0 < H t sMin - H t (center t) :=
    sub_pos.mpr (hExtT t ⟨ht.1, le_rfl⟩ sMin hsMin.1 hsMin.2)
  let gap := H t sMin - H t (center t)
  have hOutEv : ∀ᶠ u in 𝓝[D] t, ∀ s ∈ Kout, H t (center t) + gap / 2 < H u s := by
    refine continuousOn_compact_min_diff hH_jets.continuous ht hKout_compact (fun s hs => ?_)
    have hLe : H t sMin ≤ H t s := hMinOut hs
    linarith only [hLe, hGapPos]
  have hCtEv : ∀ᶠ u in 𝓝[D] t, H u (center t) < H t (center t) + gap / 2 := by
    have hAt : ContinuousWithinAt (fun u => H u (center t)) D t :=
      (continuousWithinAt_iff_continuousAt_domRestrict (fun u => H u (center t)) ht).mpr
        (hH_jets.continuous.comp (continuous_id.prodMk continuous_const :
          Continuous (fun u : D => (u, center t)))).continuousAt
    exact hAt.eventually (Iio_mem_nhds (by linarith only [hGapPos]))
  have hExtNear : ∀ᶠ u in 𝓝[D] t, ∀ s ∈ Kout, H u (center u) < H u s := by
    filter_upwards [hOutEv, hCtEv, self_mem_nhdsWithin] with u huOut huCt huD s hs
    exact ((hCenterProp u huD).2 (center t)).trans_lt (huCt.trans (huOut s hs))
  have hCenterInIoo : ∀ᶠ u in 𝓝[D] t, center u ∈ Ioo a b' := by
    filter_upwards [hExtNear, self_mem_nhdsWithin] with u hu huD
    by_contra hnot
    exact (hu (center u) ⟨(hCenterProp u huD).1, hnot⟩).false
  obtain ⟨sPers, hsPers0, hsPersCont, hsPersEv, _, _⟩ := hS_conc.persistence t (center t) (Icc a b')
    ht isCompact_Icc (interior_Icc (a := a) (b := b') ▸ hRegT.interior t ⟨ht.1, le_rfl⟩)
    (hRegT.uniqueMinimum t ⟨ht.1, le_rfl⟩) (hRegT.nondegenerate t ⟨ht.1, le_rfl⟩) two_lt_deltaZero
  have hCenterEq : ∀ᶠ u in 𝓝[D] t, center u = sPers u := by
    filter_upwards [hCenterInIoo, hsPersEv, self_mem_nhdsWithin] with u huIoo huPers huD
    exact huPers.2.2 (center u) (Ioo_subset_Icc_self huIoo) (fun s _ => (hCenterProp u huD).2 s)
  have hCenterCont : ContinuousWithinAt center D t :=
    hsPersCont.congr_of_eventuallyEq (by filter_upwards [hCenterEq] with u hu; exact hu) hsPers0.symm
  have hmCont : ContinuousWithinAt m D t := by
    have hSub : ContinuousAt (fun q : D × ℝ => H q.1 q.2) (⟨t, ht⟩, center t) :=
      hH_jets.continuous.continuousAt
    rw [continuousWithinAt_iff_continuousAt_domRestrict _ ht]
    exact hSub.comp_of_eq (continuousAt_id.prodMk
      ((continuousWithinAt_iff_continuousAt_domRestrict center ht).mp hCenterCont)) rfl
  have hmT_pos : 0 < m t := S.positive t ht _
  have hCtInt := hRegT.interior t ⟨ht.1, le_rfl⟩
  have hH1_cont : Continuous (fun q : D × ℝ => deriv (H q.1) q.2) := by
    simpa only [iteratedDeriv_one] using hH_jets.joint 1 (by decide)
  have hH2_cont : Continuous (fun q : D × ℝ => deriv (deriv (H q.1)) q.2) := by
    have h2 : (fun q : D × ℝ => iteratedDeriv 2 (H q.1) q.2) =
        fun q => deriv (deriv (H q.1)) q.2 :=
      funext fun q => by rw [iteratedDeriv_succ', iteratedDeriv_one]
    exact h2 ▸ hH_jets.joint 2 (by decide)
  have hCurvT_pos_at : 0 < deriv (deriv (H t)) (center t) := hRegT.nondegenerate t ⟨ht.1, le_rfl⟩
  have hCurvT_at : ContinuousAt (deriv (deriv (H t))) (center t) :=
    ((hH_jets.slices ⟨t, ht⟩).of_le (by norm_num : (2 : ℕ∞ω) ≤ 10)).continuous_iteratedDeriv 2
      le_rfl |>.congr (fun s => by rw [iteratedDeriv_succ', iteratedDeriv_one]) |>.continuousAt
  obtain ⟨r₁, hr₁, hCurvBall⟩ := Metric.mem_nhds_iff.mp
    (hCurvT_at.preimage_mem_nhds (Ioi_mem_nhds hCurvT_pos_at))
  let r₀ := min (min (center t - a) (b' - center t)) r₁ / 2
  have hr₀ : 0 < r₀ := by
    dsimp only [r₀]
    have h1 : 0 < min (center t - a) (b' - center t) := lt_min (sub_pos.mpr hCtInt.1) (sub_pos.mpr hCtInt.2)
    exact div_pos (lt_min h1 hr₁) (by norm_num)
  have hCurvBoxT : ∀ s ∈ Icc (center t - r₀) (center t + r₀), 0 < deriv (deriv (H t)) s := by
    intro s hs
    apply hCurvBall
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hle : r₀ ≤ r₁ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    exact ⟨by linarith only [hs.1, hle, hr₁], by linarith only [hs.2, hle, hr₁]⟩
  have hCurvEv : ∀ᶠ u in 𝓝[D] t, ∀ s ∈ Icc (center t - r₀) (center t + r₀),
      0 < deriv (deriv (H u)) s :=
    continuousOn_compact_min_diff hH2_cont ht isCompact_Icc hCurvBoxT
  have hDecEv : ∀ᶠ u in 𝓝[D] t, ∀ s ∈ Icc a (center t - r₀ / 2), deriv (H u) s < 0 := by
    have hNeg : ∀ᶠ u in 𝓝[D] t, ∀ s ∈ Icc a (center t - r₀ / 2), 0 < -deriv (H u) s :=
      continuousOn_compact_min_diff (continuous_neg.comp hH1_cont) ht isCompact_Icc fun s hs => by
        have hlt : s < center t := hs.2.trans_lt (by linarith only [hr₀])
        exact neg_pos.mpr (hRegT.decreasing t ⟨ht.1, le_rfl⟩ s ⟨hs.1, hlt⟩)
    exact hNeg.mono fun u hu s hs => neg_pos.mp (hu s hs)
  have hIncEv : ∀ᶠ u in 𝓝[D] t, ∀ s ∈ Icc (center t + r₀ / 2) b', 0 < deriv (H u) s :=
    continuousOn_compact_min_diff hH1_cont ht isCompact_Icc fun s hs => by
      have hgt : center t < s := lt_of_lt_of_le (by linarith only [hr₀]) hs.1
      exact hRegT.increasing t ⟨ht.1, le_rfl⟩ s ⟨hgt, hs.2⟩
  have hCenterClose : ∀ᶠ u in 𝓝[D] t, |center u - center t| < r₀ / 2 :=
    (hCenterCont.eventually (Metric.ball_mem_nhds (center t) (half_pos hr₀))).mono fun _ hu =>
      by simpa only [Real.dist_eq] using hu
  have hLeftCont : ContinuousWithinAt C.toFields.left D t := by
    have hHa : ContinuousWithinAt (fun u => H u a) D t :=
      (continuousWithinAt_iff_continuousAt_domRestrict (fun u => H u a) ht).mpr
        (hH_jets.continuous.comp (continuous_id.prodMk continuous_const :
          Continuous (fun u : D => (u, a)))).continuousAt
    have hZ : ContinuousWithinAt (fun u => -heightCoordinate P.δ (H u a / m u)) D t :=
      ((Similarity.continuous_heightCoordinate hδ).tendsto _).comp
        (hHa.div hmCont hmT_pos.ne') |>.neg
    refine hZ.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hCenterInIoo] with u hu
      change signedLeft P.δ H center m a u = _
      unfold signedLeft signedForward signedChart
      rw [ite_eq_left hu.1]
    · change signedLeft P.δ H center m a t = _
      unfold signedLeft signedForward signedChart
      rw [ite_eq_left hCtInt.1]
  have hRightCont : ContinuousWithinAt C.toFields.right D t := by
    have hHb : ContinuousWithinAt (fun u => H u b') D t :=
      (continuousWithinAt_iff_continuousAt_domRestrict (fun u => H u b') ht).mpr
        (hH_jets.continuous.comp (continuous_id.prodMk continuous_const :
          Continuous (fun u : D => (u, b')))).continuousAt
    have hZ : ContinuousWithinAt (fun u => heightCoordinate P.δ (H u b' / m u)) D t :=
      ((Similarity.continuous_heightCoordinate hδ).tendsto _).comp
        (hHb.div hmCont hmT_pos.ne')
    refine hZ.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hCenterInIoo] with u hu
      change signedRight P.δ H center m b' u = _
      unfold signedRight signedForward signedChart
      rw [ite_eq_right (not_lt.mpr hu.2.le)]
    · change signedRight P.δ H center m b' t = _
      unfold signedRight signedForward signedChart
      rw [ite_eq_right (not_lt.mpr hCtInt.2.le)]
  have hCutNear : ∀ᶠ u in 𝓝[D] t, C.toFields.left u < -P.cutoff ∧ P.cutoff < C.toFields.right u :=
    (hLeftCont.eventually (Iio_mem_nhds (hCutT t ⟨ht.1, le_rfl⟩).1)).and
      (hRightCont.eventually (Ioi_mem_nhds (hCutT t ⟨ht.1, le_rfl⟩).2))
  have hAllEv : ∀ᶠ u in 𝓝[D] t,
      center u ∈ Ioo a b' ∧
      (∀ s ∈ Kout, H u (center u) < H u s) ∧
      (∀ s ∈ Icc (center t - r₀) (center t + r₀), 0 < deriv (deriv (H u)) s) ∧
      (∀ s ∈ Icc a (center t - r₀ / 2), deriv (H u) s < 0) ∧
      (∀ s ∈ Icc (center t + r₀ / 2) b', 0 < deriv (H u) s) ∧
      |center u - center t| < r₀ / 2 ∧
      C.toFields.left u < -P.cutoff ∧ P.cutoff < C.toFields.right u ∧
      (∀ x ∈ Icc a b', IsMinOn (H u) (Icc a b') x → x = sPers u) ∧
      center u = sPers u := by
    filter_upwards [hCenterInIoo, hExtNear, hCurvEv, hDecEv, hIncEv, hCenterClose, hCutNear,
      hsPersEv, hCenterEq] with u h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2, h3, h4, h5, h6, h7.1, h7.2, h8.2.2, h9⟩
  obtain ⟨r₂, hr₂, hBall⟩ := Metric.mem_nhdsWithin_iff.mp hAllEv
  rw [eventually_nhdsWithin_iff]
  refine Metric.eventually_nhds_iff.mpr ⟨r₂, hr₂, fun u huBall huD => ?_⟩
  have hwProp : ∀ w ∈ Icc 0 u, t < w → w ∈ D ∧
      center w ∈ Ioo a b' ∧
      (∀ s ∈ Kout, H w (center w) < H w s) ∧
      (∀ s ∈ Icc (center t - r₀) (center t + r₀), 0 < deriv (deriv (H w)) s) ∧
      (∀ s ∈ Icc a (center t - r₀ / 2), deriv (H w) s < 0) ∧
      (∀ s ∈ Icc (center t + r₀ / 2) b', 0 < deriv (H w) s) ∧
      |center w - center t| < r₀ / 2 ∧
      C.toFields.left w < -P.cutoff ∧ P.cutoff < C.toFields.right w ∧
      (∀ x ∈ Icc a b', IsMinOn (H w) (Icc a b') x → x = sPers w) ∧
      center w = sPers w := by
    intro w hw htw
    have hwD : w ∈ D := ⟨hw.1, (WithTop.coe_le_coe.mpr hw.2).trans_lt huD.2⟩
    have huPos : u ∈ Metric.ball t r₂ := huBall
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at huPos
    have hwBall : w ∈ Metric.ball t r₂ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith only [htw, hr₂], by linarith only [hw.2, huPos.2]⟩
    exact ⟨hwD, hBall ⟨hwBall, hwD⟩⟩
  refine ⟨huD, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rcases le_or_gt w t with hwt | htw
      · exact hRegT.interior w ⟨hw.1, hwt⟩
      · exact (hwProp w hw htw).2.1
    · intro w hw s hs hne
      rcases le_or_gt w t with hwt | htw
      · exact hRegT.uniqueMinimum w ⟨hw.1, hwt⟩ s hs hne
      · have hw' := hwProp w hw htw
        have hMinW : IsMinOn (H w) (Icc a b') (center w) := fun x _ => (hCenterProp w hw'.1).2 x
        exact lt_of_le_of_ne (hMinW hs) fun hEq => hne (by
          have hMinS : IsMinOn (H w) (Icc a b') s := fun x _ => by
            change labelHeight S.h S.Z w s ≤ labelHeight S.h S.Z w x
            change labelHeight S.h S.Z w (center w) = labelHeight S.h S.Z w s at hEq
            rw [← hEq]
            exact (hCenterProp w hw'.1).2 x
          rw [hw'.2.2.2.2.2.2.2.2.2.2, hw'.2.2.2.2.2.2.2.2.2.1 s hs hMinS])
    · intro w hw
      rcases le_or_gt w t with hwt | htw
      · exact hRegT.nondegenerate w ⟨hw.1, hwt⟩
      · have hw' := hwProp w hw htw
        have hIn : center w ∈ Icc (center t - r₀) (center t + r₀) := by
          have := abs_lt.mp hw'.2.2.2.2.2.2.1
          exact ⟨by linarith only [this.1, hr₀], by linarith only [this.2, hr₀]⟩
        exact hw'.2.2.2.1 _ hIn
    · intro w hw s hs
      rcases le_or_gt w t with hwt | htw
      · exact hRegT.decreasing w ⟨hw.1, hwt⟩ s hs
      · have hw' := hwProp w hw htw
        by_cases hLeft : s ≤ center t - r₀ / 2
        · exact hw'.2.2.2.2.1 s ⟨hs.1, hLeft⟩
        · have hSlt : center t - r₀ / 2 < s := lt_of_not_ge hLeft
          have hCw_mem : center w ∈ Icc (center t - r₀) (center t + r₀) := by
            have := abs_lt.mp hw'.2.2.2.2.2.2.1
            exact ⟨by linarith only [this.1, hr₀], by linarith only [this.2, hr₀]⟩
          have hS_mem : s ∈ Icc (center t - r₀) (center t + r₀) :=
            ⟨by linarith only [hSlt, hr₀], hs.2.le.trans hCw_mem.2⟩
          have hContW : Continuous (deriv (H w)) := by
            have hC := ((hH_jets.slices ⟨w, hw'.1⟩).of_le
              (by norm_num : (2 : ℕ∞ω) ≤ 10)).continuous_iteratedDeriv 1 (by norm_num)
            exact hC.congr fun x => congrFun (iteratedDeriv_one (f := H w)) x
          have hH1_contW : ContinuousOn (deriv (H w)) (Icc (center t - r₀) (center t + r₀)) :=
            hContW.continuousOn
          have hMono := strictMonoOn_of_deriv_pos (convex_Icc _ _) hH1_contW
            fun x hx => hw'.2.2.2.1 x (interior_subset hx)
          have hStat : deriv (H w) (center w) = 0 :=
            (show IsLocalMin (H w) (center w) from
              Eventually.of_forall fun x => (hCenterProp w hw'.1).2 x).deriv_eq_zero
          rw [← hStat]
          exact hMono hS_mem hCw_mem hs.2
    · intro w hw s hs
      rcases le_or_gt w t with hwt | htw
      · exact hRegT.increasing w ⟨hw.1, hwt⟩ s hs
      · have hw' := hwProp w hw htw
        by_cases hRight : center t + r₀ / 2 ≤ s
        · exact hw'.2.2.2.2.2.1 s ⟨hRight, hs.2⟩
        · have hSgt : s < center t + r₀ / 2 := lt_of_not_ge hRight
          have hCw_mem : center w ∈ Icc (center t - r₀) (center t + r₀) := by
            have := abs_lt.mp hw'.2.2.2.2.2.2.1
            exact ⟨by linarith only [this.1, hr₀], by linarith only [this.2, hr₀]⟩
          have hS_mem : s ∈ Icc (center t - r₀) (center t + r₀) :=
            ⟨hCw_mem.1.trans hs.1.le, by linarith only [hSgt, hr₀]⟩
          have hContW : Continuous (deriv (H w)) := by
            have hC := ((hH_jets.slices ⟨w, hw'.1⟩).of_le
              (by norm_num : (2 : ℕ∞ω) ≤ 10)).continuous_iteratedDeriv 1 (by norm_num)
            exact hC.congr fun x => congrFun (iteratedDeriv_one (f := H w)) x
          have hH1_contW : ContinuousOn (deriv (H w)) (Icc (center t - r₀) (center t + r₀)) :=
            hContW.continuousOn
          have hMono := strictMonoOn_of_deriv_pos (convex_Icc _ _) hH1_contW
            fun x hx => hw'.2.2.2.1 x (interior_subset hx)
          have hStat : deriv (H w) (center w) = 0 :=
            (show IsLocalMin (H w) (center w) from
              Eventually.of_forall fun x => (hCenterProp w hw'.1).2 x).deriv_eq_zero
          rw [← hStat]
          exact hMono hCw_mem hS_mem hs.1
  · intro w hw s hsK hsOut
    rcases le_or_gt w t with hwt | htw
    · exact hExtT w ⟨hw.1, hwt⟩ s hsK hsOut
    · exact (hwProp w hw htw).2.2.1 s ⟨hsK, hsOut⟩
  · intro w hw
    rcases le_or_gt w t with hwt | htw
    · exact hCutT w ⟨hw.1, hwt⟩
    · exact ⟨(hwProp w hw htw).2.2.2.2.2.2.2.1, (hwProp w hw htw).2.2.2.2.2.2.2.2.1⟩

/-! ### Global minimum, monotone `m`, and exterior lower bound on a regular prefix -/

private theorem prefix_global_minimum_and_exterior {s : ℝ} (setup : BootstrapSetup s) :
    let _ : Fact (0 < 1 / setup.ε) := setup.factPeriod
    ∀ {p : PositiveInitialNeckClass (1 / setup.ε) s setup.c setup.κ
      (-((1 / setup.ε) / 2)) (-setup.b) (-setup.d) setup.d setup.b ((1 / setup.ε) / 2)}
    (_hm₀_cap : p.val.minHeight < chiMin deltaZero * setup.c / 4)
    {T : WithTop ℝ} {h : ℝ → AddCircle (1 / setup.ε) → ℝ} {u : ℝ → Velocity (1 / setup.ε)}
    {π : ℝ → Pressure (1 / setup.ε)} {A Z : ℝ → ℝ → ℝ}
    (hRed : VolumeLabelReduction (L := 1 / setup.ε) 1 1 (lifespan T) 0 h u π A Z)
    (_hS_pos : 0 < volumePeriod h 0)
    (S : Setting (1 / setup.ε)) (_hST : S.T = T) (_hSh : S.h = h) (_hSu : S.u = u)
    (_hSπ : S.π = π) (_hSZ : S.Z = Z)
    (_hS_conc : AppF.Lemma05Statement.conclusion S)
    {origin a b' : ℝ} {center : ℝ → ℝ}
    (_hOrigin_lt_a : origin < a) (_hb_lt_end : b' < origin + volumePeriod h 0)
    (_hInitNeck : S08.Prop01Bootstrap.IsInitialSublevelNeck (labelHeight h Z 0) setup.c origin
      (volumePeriod h 0) a b')
    (_hm₀_eq : labelHeight h Z 0 (center 0) = p.val.minHeight)
    (_hCenterProp : ∀ t ∈ lifespan T, center t ∈ Icc origin (origin + volumePeriod h 0) ∧
      ∀ x, labelHeight h Z t (center t) ≤ labelHeight h Z t x)
    {tb : ℝ} (_htb : tb ∈ lifespan T) (_htb_pos : 0 < tb)
    (_hReg : RegularNeck (Icc 0 tb) (labelHeight h Z) center a b')
    (_hB : ∀ t ∈ Icc 0 tb,
      let H := labelHeight h Z
      let m₀ := H 0 (center 0)
      let l₀ := curvatureLength deltaZero two_lt_deltaZero H center (minimumHeight h Z center) 0
      let P := targets setup.ηp (setup.CF * (m₀ ^ 3 / l₀) ^ 2)
        (heightCoordinate deltaZero (setup.c / m₀)) setup.ζc setup.V xStarTarget setup.ε
        setup.B setup.K
      let C := physicalFields hRed P (targets_delta _ _ _ _ _ _ _ _ _) a b' center
      Bounds (· ≤ ·) P C.toFields t),
    let H := labelHeight h Z
    let m := minimumHeight h Z center
    AntitoneOn m (Icc 0 tb) ∧
      (∀ t ∈ Icc 0 tb, ∀ r ∈ Icc origin (origin + volumePeriod h 0), r ∉ Ioo a b' →
        setup.c + (5 / 48 : ℝ) * t ≤ H t r) := by
  intro instFact p hm₀_cap T h u π A Z hRed hS_pos S hST hSh hSu hSπ hSZ hS_conc origin a b' center
    hOrigin_lt_a hb_lt_end hInitNeck hm₀_eq hCenterProp tb htb htb_pos hReg hB
  let _ : Fact (0 < 1 / setup.ε) := instFact
  let _ : Fact (0 < volumePeriod h 0) := ⟨hS_pos⟩
  let H := labelHeight h Z
  let m := minimumHeight h Z center
  let m₀ := H 0 (center 0)
  let l₀ := curvatureLength deltaZero two_lt_deltaZero H center m 0
  let Λbar := heightCoordinate deltaZero (setup.c / m₀)
  let P := targets setup.ηp (setup.CF * (m₀ ^ 3 / l₀) ^ 2) Λbar setup.ζc setup.V xStarTarget setup.ε
    setup.B setup.K
  let C := physicalFields hRed P (targets_delta _ _ _ _ _ _ _ _ _) a b' center
  have hUD : Icc 0 tb ⊆ lifespan T := fun _ ht =>
    ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt htb.2⟩
  have hH_pos_S : ∀ τ ∈ lifespan T, ∀ z, 0 < h τ z := by
    cases hST; cases hSh; exact hS_conc.fixedCylinder.positive
  have h0T : (0 : ℝ) ∈ lifespan T := ⟨le_rfl, (WithTop.coe_le_coe.mpr htb.1).trans_lt htb.2⟩
  have hm₀_lt_c : m₀ < setup.c := by
    change labelHeight h Z 0 (center 0) < setup.c
    rw [hm₀_eq]
    have hChi : chiMin deltaZero < 1 := by
      unfold chiMin
      exact (div_lt_one (by linarith only [two_lt_deltaZero])).mpr (by linarith only [two_lt_deltaZero])
    linarith only [hm₀_cap, mul_le_of_le_one_left setup.hc.le hChi.le, setup.hc]
  have hStage : tauMin deltaZero m 0 ≤ setup.c / 4 := by
    unfold tauMin
    change labelHeight h Z 0 (center 0) / chiMin deltaZero ≤ setup.c / 4
    rw [hm₀_eq]
    exact (div_le_iff₀ (S08.TerminalMass.chiMin_pos two_lt_deltaZero)).mpr (by linarith only [hm₀_cap])
  have hPref := by
    cases hST; cases hSh; cases hSZ
    exact hS_conc.prefixConclusion P (targets_delta _ _ _ _ _ _ _ _ _) a b' tb center
      htb hReg (fun t ht x => (hCenterProp t (hUD ht)).2 x)
  have hmc : ContinuousOn m (Icc 0 tb) := by
    obtain ⟨_, dm, _, _, _, _, hDeriv⟩ := hPref.1
    intro t ht
    have hD := (hDeriv t ht).2.1
    cases hSh; cases hSZ
    exact hD.continuousWithinAt
  have hH_jets : JointSpatialJets 10 (fun (t : lifespan T) => H t) := by
    have h := hS_conc.height_jets
    cases hST; cases hSh; cases hSZ
    exact h
  have hTimeDeriv : ∀ (r : ℝ), r ∈ Icc 0 tb → ∀ s : ℝ,
      HasDerivWithinAt (fun τ => H τ s)
        ((1 / 6 : ℝ) * (1 - (tension 1 1 h u π r - labelError 1 1 h u π Z r s) / H r s))
        (Icc 0 tb) r := by
    intro r hr s
    have hR := (hRed.radiusLaw s r (hUD hr)).mono hUD
    change HasDerivWithinAt (fun τ => H τ s) _ (Icc 0 tb) r
    simpa only [one_mul, mul_one, H, labelHeight, labelError] using hR
  have hMd : ∀ r ∈ Ioo 0 tb, HasDerivAt m ((1 - (qOfDelta deltaZero + C.toFields.p r)) / 6) r := by
    intro r hr
    have hrD : r ∈ lifespan T := hUD (Ioo_subset_Icc_self hr)
    obtain ⟨dc, dm, _, _, _, _, hDeriv⟩ := hPref.1
    have hCentreD : HasDerivAt center (dc r) r := by
      have hc := (hDeriv r (Ioo_subset_Icc_self hr)).1
      exact hc.hasDerivAt (Icc_mem_nhds hr.1 hr.2)
    have hTimeD : HasDerivAt (fun τ => H τ (center r))
        ((1 / 6 : ℝ) * (1 - (tension 1 1 h u π r - labelError 1 1 h u π Z r (center r)) /
          H r (center r))) r :=
      (hTimeDeriv r (Ioo_subset_Icc_self hr) (center r)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
    have hSpace : ∀ t ∈ Ioo 0 tb, ∀ s : ℝ, HasDerivAt (H t) (deriv (H t) s) s := fun t ht s =>
      ((hH_jets.slices ⟨t, hUD (Ioo_subset_Icc_self ht)⟩).of_le
        (by norm_num : (2 : ℕ∞ω) ≤ 10) |>.differentiable (by norm_num) s).hasDerivAt
    have hTimeAll : ∀ t ∈ Ioo 0 tb, HasDerivAt (fun τ => H τ (center r))
        ((1 / 6 : ℝ) * (1 - (tension 1 1 h u π t - labelError 1 1 h u π Z t (center r)) /
          H t (center r))) t := fun t ht =>
      (hTimeDeriv t (Ioo_subset_Icc_self ht) (center r)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hdxCont : ContinuousOn (fun q : ℝ × ℝ => deriv (H q.1) q.2) (Ioo 0 tb ×ˢ univ) := by
      have hSub : Ioo 0 tb ×ˢ (univ : Set ℝ) ⊆ lifespan T ×ˢ univ :=
        prod_mono (Ioo_subset_Icc_self.trans hUD) Subset.rfl
      refine (continuousOn_iff_continuous_domRestrict.mpr ?_).mono hSub
      let lift : (lifespan T ×ˢ (univ : Set ℝ)) → lifespan T × ℝ := fun q => (⟨q.1.1, q.2.1⟩, q.1.2)
      have hLift : Continuous lift :=
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val)
      have hJ := (hH_jets.joint 1 (by decide)).comp hLift
      exact hJ.congr fun q => by simp only [lift, iteratedDeriv_one]; rfl
    have hF := hasFDerivAt_of_continuous_partials
      (dt := fun t _ => (1 / 6 : ℝ) * (1 - (tension 1 1 h u π t - labelError 1 1 h u π Z t (center r)) / H t (center r)))
      hr hSpace hTimeAll hdxCont
    have hCrit : HasDerivAt (H r) 0 (center r) := by
      have hd0 : deriv (H r) (center r) = 0 :=
        IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => (hCenterProp r hrD).2 s)
      simpa only [hd0] using hSpace r hr (center r)
    exact hasDerivAt_minimum_of_label_law hF hCentreD hTimeD hCrit rfl
      (by
        change 6 * ((1 / 6 : ℝ) * (1 - (tension 1 1 h u π r -
            labelError 1 1 h u π Z r (center r)) / H r (center r))) =
          1 - (tension 1 1 h u π r - labelError 1 1 h u π Z r (center r)) / H r (center r)
        ring)
      rfl
  have hp : ∀ t ∈ Icc 0 tb, |C.toFields.p t| ≤ 3 / 200 := by
    intro t ht
    have hBt := hB t ht
    dsimp only at hBt
    have hb := hBt.1.1
    change |C.toFields.p t| ≤ P.ηp * Real.exp (-P.μ * C.toFields.σ t) at hb
    have hη_le : P.ηp ≤ 3 / 200 := by
      change setup.ηp ≤ 3 / 200
      exact setup.hηp_mem.2.trans (by linarith only [S08.Prop01Statement.weight_le])
    have hσ₀ : 0 ≤ C.toFields.σ t := by
      change 0 ≤ S08.TerminalMass.logarithmicTime m t
      unfold S08.TerminalMass.logarithmicTime
      exact intervalIntegral.integral_nonneg ht.1 fun v hv =>
        inv_nonneg.mpr (mul_nonneg (by norm_num)
          (hH_pos_S v (hUD ⟨hv.1, hv.2.trans ht.2⟩) _).le)
    have hExp : Real.exp (-P.μ * C.toFields.σ t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hμ : 0 ≤ P.μ := S04.Prop02Selected.weight_spec.1.le
      nlinarith only [hμ, hσ₀]
    exact hb.trans ((mul_le_of_le_one_right setup.hηp_mem.1.le hExp).trans hη_le)
  have he : ∀ t ∈ Icc 0 tb, ∀ x : AddCircle (volumePeriod h 0), |C.toFields.e t x| ≤ 3 / 200 :=
    fun t ht x => (hB t ht).1.2.1 x (mem_univ _)
  let neckC : Set (AddCircle (volumePeriod h 0)) :=
    (fun s : ℝ => (s : AddCircle (volumePeriod h 0))) '' Ioo a b'
  have hMinC : ∀ t ∈ Icc 0 tb,
      C.toFields.H t (center t : AddCircle (volumePeriod h 0)) = m t ∧
      ∀ x ∈ neckC, m t ≤ C.toFields.H t x := by
    intro t ht
    have htD := hUD ht
    refine ⟨?_, ?_⟩
    · change circleField H _ t (center t : AddCircle (volumePeriod h 0)) = m t
      rw [circleField_coe _ _ htD]
      rfl
    · rintro x ⟨s, _, rfl⟩
      change m t ≤ circleField H _ t (s : AddCircle (volumePeriod h 0))
      rw [circleField_coe _ _ htD]
      exact (hCenterProp t htD).2 s
  have hInitC : ∀ x ∉ neckC, setup.c ≤ C.toFields.H 0 x := by
    intro x hx
    let r := AddCircle.equivIco (volumePeriod h 0) origin x
    have hrCoe : ((r : ℝ) : AddCircle (volumePeriod h 0)) = x := AddCircle.coe_equivIco
    have hEq : C.toFields.H 0 x = H 0 (r : ℝ) := by
      rw [← hrCoe]
      change circleField H _ 0 ((r : ℝ) : AddCircle (volumePeriod h 0)) = H 0 (r : ℝ)
      rw [circleField_coe _ _ h0T]
    rw [hEq]
    have hrOut : (r : ℝ) ∉ Ioo a b' := fun hI => hx ⟨(r : ℝ), hI, hrCoe⟩
    by_cases ha_eq : (r : ℝ) = a
    · exact ha_eq ▸ hInitNeck.leftEnd.ge
    · by_cases hb_eq : (r : ℝ) = b'
      · exact hb_eq ▸ hInitNeck.rightEnd.ge
      · have hrIcc : (r : ℝ) ∈ Icc origin (origin + volumePeriod h 0) \ Icc a b' := by
          refine ⟨⟨r.property.1, r.property.2.le⟩, fun hIcc => ?_⟩
          rcases eq_or_lt_of_le hIcc.1 with h1 | h1
          · exact ha_eq h1.symm
          · rcases eq_or_lt_of_le hIcc.2 with h2 | h2
            · exact hb_eq h2
            · exact hrOut ⟨h1, h2⟩
        exact hInitNeck.outside (r : ℝ) hrIcc
  let Ht : ℝ → AddCircle (volumePeriod h 0) → ℝ := fun r x =>
    (1 / 6 : ℝ) * (1 - C.tension r / C.toFields.H r x + C.toFields.e r x)
  have hHc : ∀ x ∉ neckC, ContinuousOn (fun t => C.toFields.H t x) (Icc 0 tb) := by
    intro x _
    obtain ⟨r, rfl⟩ := Quotient.exists_rep x
    have hEq : EqOn (fun t => C.toFields.H t (r : AddCircle (volumePeriod h 0))) (fun t => H t r)
        (Icc 0 tb) := fun t ht => by
      change circleField H _ t (r : AddCircle (volumePeriod h 0)) = H t r
      exact circleField_coe _ _ (hUD ht) r
    have hContH : ContinuousOn (fun t => H t r) (Icc 0 tb) := fun τ hτ =>
      (hTimeDeriv τ hτ r).continuousWithinAt
    exact hContH.congr hEq
  have hHd : ∀ x ∉ neckC, ∀ r ∈ Icc 0 tb,
      HasDerivWithinAt (fun t => C.toFields.H t x) (Ht r x) (Icc 0 tb) r := by
    intro x _ r hr
    obtain ⟨s, rfl⟩ := Quotient.exists_rep x
    have hEq : EqOn (fun t => C.toFields.H t (s : AddCircle (volumePeriod h 0))) (fun t => H t s)
        (Icc 0 tb) := fun t ht => by
      change circleField H _ t (s : AddCircle (volumePeriod h 0)) = H t s
      exact circleField_coe _ _ (hUD ht) s
    have hDrv := (hTimeDeriv r hr s).congr_of_mem (fun τ hτ => hEq hτ) hr
    have hHpos : H r s ≠ 0 := (hH_pos_S r (hUD hr) _).ne'
    have hVal : (1 / 6 : ℝ) * (1 - (tension 1 1 h u π r - labelError 1 1 h u π Z r s) / H r s) =
        Ht r (s : AddCircle (volumePeriod h 0)) := by
      dsimp only [Ht]
      change (1 / 6 : ℝ) * (1 - (C.tension r - labelError 1 1 h u π Z r s) / H r s) =
        (1 / 6 : ℝ) * (1 - C.tension r / circleField H _ r (s : AddCircle (volumePeriod h 0)) +
          circleField (labelError 1 1 h u π Z) _ r (s : AddCircle (volumePeriod h 0)) /
            circleField H _ r (s : AddCircle (volumePeriod h 0)))
      rw [circleField_coe _ _ (hUD hr), circleField_coe _ _ (hUD hr)]
      field_simp [hHpos]
      ring
    exact hVal ▸ hDrv
  have hTension : ∀ t ∈ Icc 0 tb,
      C.tension t / m t = qOfDelta deltaZero + C.toFields.p t +
        C.toFields.e t (center t : AddCircle (volumePeriod h 0)) := by
    intro t ht
    have hm_pos : m t ≠ 0 := (hH_pos_S t (hUD ht) _).ne'
    change C.tension t / m t = qOfDelta deltaZero +
      ((C.tension t - labelError 1 1 h u π Z t (center t)) / m t - qOfDelta deltaZero) +
      circleField (labelError 1 1 h u π Z) _ t (center t : AddCircle (volumePeriod h 0)) /
        circleField H _ t (center t : AddCircle (volumePeriod h 0))
    rw [circleField_coe _ _ (hUD ht), circleField_coe _ _ (hUD ht)]
    change C.tension t / m t = qOfDelta deltaZero +
      ((C.tension t - labelError 1 1 h u π Z t (center t)) / m t - qOfDelta deltaZero) +
      labelError 1 1 h u π Z t (center t) / m t
    field_simp [hm_pos]
    ring
  have hmPos : ∀ t ∈ Icc 0 tb, 0 < m t := fun t ht =>
    hH_pos_S t (hUD ht) _
  have hGlobal := global_minimum_and_tension_on_prefix htb_pos setup.hc hStage hm₀_lt_c.le
    hmPos hmc hMinC hMd hp he hTension hInitC hHc hHd (fun _ _ _ => rfl)
  refine ⟨hGlobal.1, ?_⟩
  intro t ht r hr hrOut
  have hxOut := coe_not_mem_neck_image hOrigin_lt_a hb_lt_end hr hrOut
  have hIn := hGlobal.2.2.1 t ht _ hxOut
  simpa only [C, physicalFields, circleField_coe _ _ (hUD ht)] using hIn

/-! ### Endpoint recovery of `Regular` and strict improvement at limit times -/

private theorem hasDerivWithinAt_label_neck_comp {Hw Sfn : ℝ → ℝ}
    {c l s dH dS left right y : ℝ}
    (hVal : c + l * Sfn y = s)
    (hH : HasDerivAt Hw dH s)
    (hS : HasDerivWithinAt Sfn dS (Icc left right) y) :
    HasDerivWithinAt (fun z => Hw (c + l * Sfn z)) (dH * (l * dS)) (Icc left right) y := by
  have hComp : HasDerivWithinAt (fun z => c + l * Sfn z) (l * dS) (Icc left right) y :=
    ((hasDerivWithinAt_const y _ c).add
      ((hasDerivWithinAt_const y _ l).mul hS)).congr_deriv (by ring)
  rw [← hVal] at hH
  exact hH.comp_hasDerivWithinAt y hComp

private theorem endpoint_deriv_signs
    {L : ℝ} [Fact (0 < L)]
    {T : WithTop ℝ} {h : ℝ → AddCircle L → ℝ} {Z : ℝ → ℝ → ℝ}
    {a b' t ΛMax L_max L_min : ℝ}
    (hUD : ∀ w ∈ Icc 0 t, w ∈ lifespan T)
    (hH_jets : JointSpatialJets 10 (fun τ : lifespan T => labelHeight h Z τ))
    {center m l : ℝ → ℝ}
    (hm_eq : ∀ τ, m τ = labelHeight h Z τ (center τ))
    (hm_pos : ∀ τ ∈ lifespan T, 0 < m τ)
    (hmCont : ContinuousOn m (lifespan T))
    (hCenterProp : ∀ τ ∈ lifespan T, ∀ x : ℝ, labelHeight h Z τ (center τ) ≤ labelHeight h Z τ x)
    (hLmax_pos : 0 < L_max) (hLmin_pos : 0 < L_min)
    (hCt_in_Ioo : center t ∈ Ioo a b') (ht : t ∈ lifespan T)
    (hm_t_pos : 0 < m t)
    (hUniqueBefore : ∀ w ∈ Ico 0 t,
      ∀ s ∈ Icc a b', s ≠ center w → labelHeight h Z w (center w) < labelHeight h Z w s)
    {v : ℕ → ℝ} (hv_mem : ∀ k, v k ∈ Ioo 0 t) (hv_lim : Tendsto v atTop (𝓝 t))
    (hCen_t : Tendsto (fun k => center (v k)) atTop (𝓝 (center t)))
    (hSigned_lower : ∀ (k : ℕ) (s : ℝ), s ∈ Icc a b' →
      |s - center (v k)| / (4 * L_max) ≤
        |signedForward deltaZero (labelHeight h Z) center m (v k) s|)
    (hSigned_abs_le : ∀ w ∈ Ico 0 t, ∀ s ∈ Icc a b',
      |signedForward deltaZero (labelHeight h Z) center m w s| ≤ ΛMax)
    (hl_bounds : ∀ w ∈ Ico 0 t, L_min ≤ l w ∧ l w ≤ L_max)
    (hDerivChain : ∀ (k : ℕ) {s : ℝ}, s ∈ Icc a b' →
      let w := v k
      let y := signedForward deltaZero (labelHeight h Z) center m w s
      ∃ y' ∈ Icc (1 / 4 : ℝ) 4,
        deriv (labelHeight h Z w) s * (l w * y') =
          m w * deriv (profile deltaZero two_lt_deltaZero) y) :
    (∀ s ∈ Ico a (center t), deriv (labelHeight h Z t) s < 0) ∧
    (∀ s ∈ Ioc (center t) b', 0 < deriv (labelHeight h Z t) s) := by
  let H := labelHeight h Z
  have hH1_cont : Continuous (fun q : lifespan T × ℝ => deriv (H q.1) q.2) :=
    (hH_jets.joint 1 (by decide)).congr fun q => congrFun (iteratedDeriv_one (f := H q.1)) q.2
  have hDecT : ∀ s ∈ Ico a (center t), deriv (H t) s < 0 := by
    intro s hs
    have hs_mem : s ∈ Icc a b' := ⟨hs.1, hs.2.le.trans hCt_in_Ioo.2.le⟩
    have hGap : 0 < center t - s := sub_pos.mpr hs.2
    have hClose : ∀ᶠ k in atTop, s < center (v k) ∧ (center t - s) / 2 ≤ |s - center (v k)| := by
      filter_upwards [hCen_t.eventually (Metric.ball_mem_nhds (center t) (half_pos hGap))] with k hk
      rw [Real.dist_eq, abs_lt] at hk
      have h1 : s < center (v k) := by linarith only [hk.1, hGap]
      have h2 : (center t - s) / 2 ≤ |s - center (v k)| := by
        rw [abs_of_neg (sub_neg.mpr h1)]
        linarith only [hk.1]
      exact ⟨h1, h2⟩
    have hSign_y : ∀ k, s < center (v k) →
        signedForward deltaZero H center m (v k) s < 0 ∧
        |signedForward deltaZero H center m (v k) s| =
          -signedForward deltaZero H center m (v k) s := fun k hk => by
      have hNeg : signedForward deltaZero H center m (v k) s < 0 := by
        unfold signedForward signedChart
        rw [ite_eq_left hk]
        have hmPosK := hm_pos (v k) (hUD (v k) (Ioo_subset_Icc_self (hv_mem k)))
        have hGe1 : 1 ≤ H (v k) s / m (v k) := by
          rw [hm_eq (v k)]
          exact (one_le_div (by rw [← hm_eq (v k)]; exact hmPosK)).mpr
            (hCenterProp (v k) (hUD (v k) (Ioo_subset_Icc_self (hv_mem k))) s)
        have hStrict1 : 1 < H (v k) s / m (v k) := by
          rw [hm_eq (v k), one_lt_div (by rw [← hm_eq (v k)]; exact hmPosK)]
          exact hUniqueBefore (v k) (Ioo_subset_Ico_self (hv_mem k)) s hs_mem hk.ne
        have hPosHC : 0 < heightCoordinate deltaZero (H (v k) s / m (v k)) := by
          rw [← heightCoordinate_one deltaZero]
          exact strictMonoOn_heightCoordinate two_lt_deltaZero
            (mem_Ici.mpr le_rfl) (mem_Ici.mpr hGe1) hStrict1
        exact neg_neg_of_pos hPosHC
      exact ⟨hNeg, abs_of_neg hNeg⟩
    obtain ⟨k₀, hk₀⟩ := hClose.exists
    let yLo := -ΛMax
    let yHi := -((center t - s) / (8 * L_max))
    have hy₀_mem : signedForward deltaZero H center m (v k₀) s ∈ Icc yLo yHi := by
      have hwk₀ : v k₀ ∈ Ico 0 t := Ioo_subset_Ico_self (hv_mem k₀)
      have hΛk₀ := hSigned_abs_le (v k₀) hwk₀ s hs_mem
      have hLow : (center t - s) / (8 * L_max) ≤
          -signedForward deltaZero H center m (v k₀) s := by
        rw [← (hSign_y k₀ hk₀.1).2]
        have h1 : (center t - s) / (8 * L_max) ≤ |s - center (v k₀)| / (4 * L_max) := by
          rw [div_le_div_iff₀ (mul_pos (by norm_num) hLmax_pos) (mul_pos (by norm_num) hLmax_pos)]
          nlinarith only [hk₀.2, hLmax_pos]
        exact h1.trans (hSigned_lower k₀ s hs_mem)
      rw [abs_le] at hΛk₀
      exact ⟨hΛk₀.1, by linarith only [hLow]⟩
    have _ : yLo ≤ yHi := hy₀_mem.1.trans hy₀_mem.2
    have hProfDeriv_cont : ContinuousOn (fun y => -deriv (profile deltaZero two_lt_deltaZero) y)
        (Icc yLo yHi) :=
      ((contDiff_profile deltaZero two_lt_deltaZero 2).continuous_deriv (by norm_num)).neg.continuousOn
    obtain ⟨yMin, hyMin_mem, hyMin_le⟩ :=
      isCompact_Icc.exists_isMinOn ⟨signedForward deltaZero H center m (v k₀) s, hy₀_mem⟩ hProfDeriv_cont
    let ηMin := -deriv (profile deltaZero two_lt_deltaZero) yMin
    have hηMin_pos : 0 < ηMin := by
      have hyMin_neg : yMin < 0 := hyMin_mem.2.trans_lt
        (neg_neg_of_pos (div_pos hGap (mul_pos (by norm_num) hLmax_pos)))
      exact neg_pos.mpr (deriv_profile_neg_of_neg hyMin_neg)
    have hUpper_ev : ∀ᶠ k in atTop,
        deriv (H (v k)) s ≤ -(m (v k) * ηMin / (4 * L_max)) := by
      filter_upwards [hClose] with k hk
      have hwk : v k ∈ Ico 0 t := Ioo_subset_Ico_self (hv_mem k)
      have hwD : v k ∈ lifespan T := hUD (v k) (Ico_subset_Icc_self hwk)
      obtain ⟨y', hy', hEqChain⟩ := hDerivChain k hs_mem
      have hy_mem : signedForward deltaZero H center m (v k) s ∈ Icc yLo yHi := by
        have hΛk := hSigned_abs_le (v k) hwk s hs_mem
        have hLow : (center t - s) / (8 * L_max) ≤
            -signedForward deltaZero H center m (v k) s := by
          rw [← (hSign_y k hk.1).2]
          have h1 : (center t - s) / (8 * L_max) ≤ |s - center (v k)| / (4 * L_max) := by
            rw [div_le_div_iff₀ (mul_pos (by norm_num) hLmax_pos) (mul_pos (by norm_num) hLmax_pos)]
            nlinarith only [hk.2, hLmax_pos]
          exact h1.trans (hSigned_lower k s hs_mem)
        rw [abs_le] at hΛk
        exact ⟨hΛk.1, by linarith only [hLow]⟩
      have hNegDeriv_ge : ηMin ≤ -deriv (profile deltaZero two_lt_deltaZero)
          (signedForward deltaZero H center m (v k) s) := hyMin_le hy_mem
      have hDenom_pos : 0 < l (v k) * y' :=
        mul_pos (hLmin_pos.trans_le (hl_bounds (v k) hwk).1) (lt_of_lt_of_le (by norm_num) hy'.1)
      have hDenom_le : l (v k) * y' ≤ 4 * L_max := by
        nlinarith only [(hl_bounds (v k) hwk).2, hy'.2,
          (hLmin_pos.trans_le (hl_bounds (v k) hwk).1), hy'.1]
      have hDerivEq : -deriv (H (v k)) s =
          m (v k) * (-deriv (profile deltaZero two_lt_deltaZero)
            (signedForward deltaZero H center m (v k) s)) / (l (v k) * y') := by
        rw [eq_div_iff hDenom_pos.ne']
        linarith only [hEqChain]
      have hLowFrac : m (v k) * ηMin / (4 * L_max) ≤ -deriv (H (v k)) s := by
        rw [hDerivEq]
        calc
          m (v k) * ηMin / (4 * L_max)
              ≤ m (v k) * ηMin / (l (v k) * y') :=
                div_le_div_of_nonneg_left
                  (mul_nonneg (hm_pos (v k) hwD).le hηMin_pos.le)
                  hDenom_pos hDenom_le
          _ ≤ m (v k) * (-deriv (profile deltaZero two_lt_deltaZero)
                  (signedForward deltaZero H center m (v k) s)) / (l (v k) * y') :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hNegDeriv_ge
                    (hm_pos (v k) hwD).le) hDenom_pos.le
      linarith only [hLowFrac]
    have hLimD : Tendsto (fun k => deriv (H (v k)) s) atTop (𝓝 (deriv (H t) s)) := by
      have hPair : Tendsto (fun k => ((⟨v k, hUD (v k) (Ioo_subset_Icc_self (hv_mem k))⟩ : lifespan T), s))
          atTop (𝓝 ((⟨t, ht⟩ : lifespan T), s)) :=
        (tendsto_subtype_rng.mpr hv_lim).prodMk_nhds tendsto_const_nhds
      exact (hH1_cont.tendsto ((⟨t, ht⟩ : lifespan T), s)).comp hPair
    have hLimRhs : Tendsto (fun k => -(m (v k) * ηMin / (4 * L_max))) atTop
        (𝓝 (-(m t * ηMin / (4 * L_max)))) :=
      (((hmCont t ht).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_lim
        (Eventually.of_forall fun k =>
          hUD (v k) (Ioo_subset_Icc_self (hv_mem k))))).mul_const
        ηMin |>.div_const (4 * L_max)).neg
    have hLeLim : deriv (H t) s ≤ -(m t * ηMin / (4 * L_max)) :=
      le_of_tendsto_of_tendsto hLimD hLimRhs hUpper_ev
    exact hLeLim.trans_lt (neg_neg_of_pos (div_pos (mul_pos hm_t_pos hηMin_pos)
      (mul_pos (by norm_num) hLmax_pos)))
  have hIncT : ∀ s ∈ Ioc (center t) b', 0 < deriv (H t) s := by
    intro s hs
    have hs_mem : s ∈ Icc a b' := ⟨hCt_in_Ioo.1.le.trans hs.1.le, hs.2⟩
    have hGap : 0 < s - center t := sub_pos.mpr hs.1
    have hClose : ∀ᶠ k in atTop, center (v k) < s ∧ (s - center t) / 2 ≤ |s - center (v k)| := by
      filter_upwards [hCen_t.eventually (Metric.ball_mem_nhds (center t) (half_pos hGap))] with k hk
      rw [Real.dist_eq, abs_lt] at hk
      have h1 : center (v k) < s := by linarith only [hk.2, hGap]
      have h2 : (s - center t) / 2 ≤ |s - center (v k)| := by
        rw [abs_of_pos (sub_pos.mpr h1)]
        linarith only [hk.2]
      exact ⟨h1, h2⟩
    have hSign_y : ∀ k, center (v k) < s →
        0 < signedForward deltaZero H center m (v k) s ∧
        |signedForward deltaZero H center m (v k) s| =
          signedForward deltaZero H center m (v k) s := fun k hk => by
      have hPos : 0 < signedForward deltaZero H center m (v k) s := by
        unfold signedForward signedChart
        rw [ite_eq_right (not_lt.mpr hk.le)]
        have hmPosK := hm_pos (v k) (hUD (v k) (Ioo_subset_Icc_self (hv_mem k)))
        have hGe1 : 1 ≤ H (v k) s / m (v k) := by
          rw [hm_eq (v k)]
          exact (one_le_div (by rw [← hm_eq (v k)]; exact hmPosK)).mpr
            (hCenterProp (v k) (hUD (v k) (Ioo_subset_Icc_self (hv_mem k))) s)
        have hStrict1 : 1 < H (v k) s / m (v k) := by
          rw [hm_eq (v k), one_lt_div (by rw [← hm_eq (v k)]; exact hmPosK)]
          exact hUniqueBefore (v k) (Ioo_subset_Ico_self (hv_mem k)) s hs_mem hk.ne'
        rw [← heightCoordinate_one deltaZero]
        exact strictMonoOn_heightCoordinate two_lt_deltaZero
          (mem_Ici.mpr le_rfl) (mem_Ici.mpr hGe1) hStrict1
      exact ⟨hPos, abs_of_pos hPos⟩
    obtain ⟨k₀, hk₀⟩ := hClose.exists
    let yLo := (s - center t) / (8 * L_max)
    let yHi := ΛMax
    have hy₀_mem : signedForward deltaZero H center m (v k₀) s ∈ Icc yLo yHi := by
      have hwk₀ : v k₀ ∈ Ico 0 t := Ioo_subset_Ico_self (hv_mem k₀)
      have hΛk₀ := hSigned_abs_le (v k₀) hwk₀ s hs_mem
      have hLow : (s - center t) / (8 * L_max) ≤
          signedForward deltaZero H center m (v k₀) s := by
        rw [← (hSign_y k₀ hk₀.1).2]
        have h1 : (s - center t) / (8 * L_max) ≤ |s - center (v k₀)| / (4 * L_max) := by
          rw [div_le_div_iff₀ (mul_pos (by norm_num) hLmax_pos) (mul_pos (by norm_num) hLmax_pos)]
          nlinarith only [hk₀.2, hLmax_pos]
        exact h1.trans (hSigned_lower k₀ s hs_mem)
      rw [abs_le] at hΛk₀
      exact ⟨hLow, hΛk₀.2⟩
    have hProfDeriv_cont : ContinuousOn (deriv (profile deltaZero two_lt_deltaZero)) (Icc yLo yHi) :=
      ((contDiff_profile deltaZero two_lt_deltaZero 2).continuous_deriv (by norm_num)).continuousOn
    obtain ⟨yMin, hyMin_mem, hyMin_le⟩ :=
      isCompact_Icc.exists_isMinOn ⟨signedForward deltaZero H center m (v k₀) s, hy₀_mem⟩ hProfDeriv_cont
    let ηMin := deriv (profile deltaZero two_lt_deltaZero) yMin
    have hηMin_pos : 0 < ηMin :=
      deriv_profile_pos_of_pos ((div_pos hGap (mul_pos (by norm_num) hLmax_pos)).trans_le hyMin_mem.1)
    have hLower_ev : ∀ᶠ k in atTop,
        m (v k) * ηMin / (4 * L_max) ≤ deriv (H (v k)) s := by
      filter_upwards [hClose] with k hk
      have hwk : v k ∈ Ico 0 t := Ioo_subset_Ico_self (hv_mem k)
      have hwD : v k ∈ lifespan T := hUD (v k) (Ico_subset_Icc_self hwk)
      obtain ⟨y', hy', hEqChain⟩ := hDerivChain k hs_mem
      have hy_mem : signedForward deltaZero H center m (v k) s ∈ Icc yLo yHi := by
        have hΛk := hSigned_abs_le (v k) hwk s hs_mem
        have hLow : (s - center t) / (8 * L_max) ≤
            signedForward deltaZero H center m (v k) s := by
          rw [← (hSign_y k hk.1).2]
          have h1 : (s - center t) / (8 * L_max) ≤ |s - center (v k)| / (4 * L_max) := by
            rw [div_le_div_iff₀ (mul_pos (by norm_num) hLmax_pos) (mul_pos (by norm_num) hLmax_pos)]
            nlinarith only [hk.2, hLmax_pos]
          exact h1.trans (hSigned_lower k s hs_mem)
        rw [abs_le] at hΛk
        exact ⟨hLow, hΛk.2⟩
      have hDeriv_ge : ηMin ≤ deriv (profile deltaZero two_lt_deltaZero)
          (signedForward deltaZero H center m (v k) s) := hyMin_le hy_mem
      have hDenom_pos : 0 < l (v k) * y' :=
        mul_pos (hLmin_pos.trans_le (hl_bounds (v k) hwk).1) (lt_of_lt_of_le (by norm_num) hy'.1)
      have hDenom_le : l (v k) * y' ≤ 4 * L_max := by
        nlinarith only [(hl_bounds (v k) hwk).2, hy'.2,
          (hLmin_pos.trans_le (hl_bounds (v k) hwk).1), hy'.1]
      have hDerivEq : deriv (H (v k)) s =
          m (v k) * deriv (profile deltaZero two_lt_deltaZero)
            (signedForward deltaZero H center m (v k) s) / (l (v k) * y') := by
        rw [eq_div_iff hDenom_pos.ne']
        exact hEqChain
      rw [hDerivEq]
      calc
        m (v k) * ηMin / (4 * L_max)
            ≤ m (v k) * ηMin / (l (v k) * y') :=
              div_le_div_of_nonneg_left
                (mul_nonneg (hm_pos (v k) hwD).le hηMin_pos.le)
                hDenom_pos hDenom_le
        _ ≤ m (v k) * deriv (profile deltaZero two_lt_deltaZero)
                (signedForward deltaZero H center m (v k) s) / (l (v k) * y') :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hDeriv_ge
                  (hm_pos (v k) hwD).le) hDenom_pos.le
    have hLimD : Tendsto (fun k => deriv (H (v k)) s) atTop (𝓝 (deriv (H t) s)) := by
      have hPair : Tendsto (fun k => ((⟨v k, hUD (v k) (Ioo_subset_Icc_self (hv_mem k))⟩ : lifespan T), s))
          atTop (𝓝 ((⟨t, ht⟩ : lifespan T), s)) :=
        (tendsto_subtype_rng.mpr hv_lim).prodMk_nhds tendsto_const_nhds
      exact (hH1_cont.tendsto ((⟨t, ht⟩ : lifespan T), s)).comp hPair
    have hLimLhs : Tendsto (fun k => m (v k) * ηMin / (4 * L_max)) atTop
        (𝓝 (m t * ηMin / (4 * L_max))) :=
      ((hmCont t ht).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_lim
        (Eventually.of_forall fun k =>
          hUD (v k) (Ioo_subset_Icc_self (hv_mem k))))).mul_const
        ηMin |>.div_const (4 * L_max)
    have hGeLim : m t * ηMin / (4 * L_max) ≤ deriv (H t) s :=
      le_of_tendsto_of_tendsto hLimLhs hLimD hLower_ev
    exact lt_of_lt_of_le (div_pos (mul_pos hm_t_pos hηMin_pos) (mul_pos (by norm_num) hLmax_pos)) hGeLim
  exact ⟨hDecT, hIncT⟩

private theorem endpoint_deriv_chain
    {L : ℝ} [Fact (0 < L)]
    {T : WithTop ℝ} {h : ℝ → AddCircle L → ℝ} {Z : ℝ → ℝ → ℝ}
    {a b' S_per : ℝ}
    {center m l : ℝ → ℝ}
    (hH_pos : ∀ τ ∈ lifespan T, ∀ z : AddCircle L, 0 < h τ z)
    (hm_eq : ∀ τ, m τ = labelHeight h Z τ (center τ))
    (hH_jets : JointSpatialJets 10 (fun τ : lifespan T => labelHeight h Z τ))
    (hCenterProp : ∀ τ ∈ lifespan T, ∀ x : ℝ, labelHeight h Z τ (center τ) ≤ labelHeight h Z τ x)
    {w : ℝ} (hwD : w ∈ lifespan T) (hw_nn : 0 ≤ w)
    (hNJ : PhysicalNeckJets (Icc 0 w) deltaZero a b' (labelHeight h Z) center m l)
    {P : Parameters} {C : AppF.Lemma05BootstrapFields.PhysicalFields S_per}
    (hL_eq : C.toFields.left w = signedLeft deltaZero (labelHeight h Z) center m a w)
    (hR_eq : C.toFields.right w = signedRight deltaZero (labelHeight h Z) center m b' w)
    (hSjet_eq : ∀ y, C.toFields.Sjet 1 (w, y) =
      iteratedDerivWithin 1 (normalizedNeckInverse deltaZero (labelHeight h Z) center m l a b' w)
        (Icc (C.toFields.left w) (C.toFields.right w)) y)
    (hCutW : C.toFields.left w < -P.cutoff ∧ P.cutoff < C.toFields.right w)
    (hCutoff_pos : 0 < P.cutoff)
    (hl_pos : 0 < l w)
    (hSjet_bd : ∀ y ∈ Icc (C.toFields.left w) (C.toFields.right w),
      1 / 4 < C.toFields.Sjet 1 (w, y) ∧ C.toFields.Sjet 1 (w, y) < 4)
    {s : ℝ} (hs : s ∈ Icc a b') :
    let y := signedForward deltaZero (labelHeight h Z) center m w s
    ∃ y' ∈ Icc (1 / 4 : ℝ) 4,
      deriv (labelHeight h Z w) s * (l w * y') =
        m w * deriv (profile deltaZero two_lt_deltaZero) y := by
  let H := labelHeight h Z
  have hwIcc : w ∈ Icc 0 w := ⟨hw_nn, le_rfl⟩
  let Sfn := normalizedNeckInverse deltaZero H center m l a b' w
  let y := signedForward deltaZero H center m w s
  have hyMem : y ∈ Icc (C.toFields.left w) (C.toFields.right w) := by
    rw [hL_eq, hR_eq, ← hNJ.signedImage w hwIcc]
    exact mem_image_of_mem _ hs
  have hLR : C.toFields.left w < C.toFields.right w := by linarith only [hCutW.1, hCutW.2, hCutoff_pos]
  have hDiffOn : DifferentiableOn ℝ (rawNeckInverse deltaZero H center m a b' w)
      (Icc (C.toFields.left w) (C.toFields.right w)) := by
    rw [hL_eq, hR_eq]
    exact (hNJ.rawContDiff w hwIcc).differentiableOn (by norm_num)
  have hS_within : HasDerivWithinAt Sfn (C.toFields.Sjet 1 (w, y))
      (Icc (C.toFields.left w) (C.toFields.right w)) y := by
    have hD := (((hDiffOn y hyMem).sub_const (center w)).div_const (l w)).hasDerivWithinAt
    have hDW : derivWithin (fun x => (rawNeckInverse deltaZero H center m a b' w x - center w) / l w)
        (Icc (C.toFields.left w) (C.toFields.right w)) y = C.toFields.Sjet 1 (w, y) := by
      rw [← iteratedDerivWithin_one]
      exact (hSjet_eq y).symm
    exact hD.congr_deriv hDW
  have hl_ne : l w ≠ 0 := hl_pos.ne'
  have hVal_y : center w + l w * Sfn y = s := by
    dsimp only [Sfn, normalizedNeckInverse, y]
    rw [hNJ.rawLeftInverse w hwIcc hs]
    field_simp [hl_ne]
    ring
  have hH_at : HasDerivAt (H w) (deriv (H w) s) s :=
    ((hH_jets.slices ⟨w, hwD⟩).of_le (by norm_num : (2 : ℕ∞ω) ≤ 10)).differentiable
      (by norm_num) s |>.hasDerivAt
  have hLHS : HasDerivWithinAt (fun z => H w (center w + l w * Sfn z))
      (deriv (H w) s * (l w * C.toFields.Sjet 1 (w, y)))
      (Icc (C.toFields.left w) (C.toFields.right w)) y :=
    hasDerivWithinAt_label_neck_comp hVal_y hH_at hS_within
  have hRHS_eq : EqOn (fun z => H w (center w + l w * Sfn z))
      (fun z => m w * profile deltaZero two_lt_deltaZero z)
      (Icc (C.toFields.left w) (C.toFields.right w)) := fun z hz => by
    have hz' : z ∈ Icc (signedLeft deltaZero H center m a w) (signedRight deltaZero H center m b' w) := by
      rwa [← hL_eq, ← hR_eq]
    have hRawMem := hNJ.rawMapsTo w hwIcc hz'
    have hzVal : center w + l w * Sfn z = rawNeckInverse deltaZero H center m a b' w z := by
      dsimp only [Sfn, normalizedNeckInverse]
      field_simp [hl_ne]
      ring
    dsimp only
    rw [hzVal]
    have hFwdZ : signedForward deltaZero H center m w
        (rawNeckInverse deltaZero H center m a b' w z) = z :=
      hNJ.rawRightInverse w hwIcc hz'
    have hProf : profile deltaZero two_lt_deltaZero
        (signedForward deltaZero H center m w (rawNeckInverse deltaZero H center m a b' w z)) =
        H w (rawNeckInverse deltaZero H center m a b' w z) / m w := by
      have hmPosW : 0 < m w := by
        rw [hm_eq w]
        exact hH_pos w hwD _
      exact profile_eq_of_signedChart ((one_le_div hmPosW).mpr (by
        rw [hm_eq w]
        exact hCenterProp w hwD (rawNeckInverse deltaZero H center m a b' w z)))
    rw [hFwdZ] at hProf
    rw [hProf, hm_eq w]
    exact (mul_div_cancel₀ (H w (rawNeckInverse deltaZero H center m a b' w z))
      (hH_pos w hwD (Z (center w) w)).ne').symm
  have hRHS : HasDerivWithinAt (fun z => m w * profile deltaZero two_lt_deltaZero z)
      (m w * deriv (profile deltaZero two_lt_deltaZero) y)
      (Icc (C.toFields.left w) (C.toFields.right w)) y := by
    have hPDiff := (contDiff_profile deltaZero two_lt_deltaZero 2).differentiable (by norm_num) y
    exact (hPDiff.hasDerivAt.const_mul (m w)).hasDerivWithinAt
  have hLHS_r : HasDerivWithinAt (fun z => m w * profile deltaZero two_lt_deltaZero z)
      (deriv (H w) s * (l w * C.toFields.Sjet 1 (w, y)))
      (Icc (C.toFields.left w) (C.toFields.right w)) y :=
    hLHS.congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun _ hz => (hRHS_eq hz).symm) (hRHS_eq hyMem).symm
  have hUniqW : UniqueDiffWithinAt ℝ (Icc (C.toFields.left w) (C.toFields.right w)) y :=
    (uniqueDiffOn_Icc hLR) y hyMem
  have hBd := hSjet_bd y hyMem
  exact ⟨C.toFields.Sjet 1 (w, y), ⟨hBd.1.le, hBd.2.le⟩,
    (hLHS_r.derivWithin hUniqW).symm.trans (hRHS.derivWithin hUniqW)⟩

private theorem regular_recover_at_endpoint {s : ℝ} (setup : BootstrapSetup s) :
    let _ : Fact (0 < 1 / setup.ε) := setup.factPeriod
    ∀ {p : PositiveInitialNeckClass (1 / setup.ε) s setup.c setup.κ
      (-((1 / setup.ε) / 2)) (-setup.b) (-setup.d) setup.d setup.b ((1 / setup.ε) / 2)}
    (_hStageHeight : 8 < heightCoordinate deltaZero (setup.c / p.val.minHeight))
    (_hm₀_cap : p.val.minHeight < chiMin deltaZero * setup.c / 4)
    {T : WithTop ℝ} {h : ℝ → AddCircle (1 / setup.ε) → ℝ} {u : ℝ → Velocity (1 / setup.ε)}
    {π : ℝ → Pressure (1 / setup.ε)} {A Z : ℝ → ℝ → ℝ}
    (hRed : VolumeLabelReduction (L := 1 / setup.ε) 1 1 (lifespan T) 0 h u π A Z)
    (hS_pos : 0 < volumePeriod h 0)
    (S : Setting (1 / setup.ε)) (_hST : S.T = T) (_hSh : S.h = h) (_hSu : S.u = u)
    (_hSπ : S.π = π) (_hSZ : S.Z = Z)
    (_hS_conc : AppF.Lemma05Statement.conclusion S)
    {origin a b' : ℝ} {center : ℝ → ℝ}
    (_hOrigin_lt_a : origin < a) (_hb_lt_end : b' < origin + volumePeriod h 0)
    (_hInitNeck : S08.Prop01Bootstrap.IsInitialSublevelNeck (labelHeight h Z 0) setup.c origin
      (volumePeriod h 0) a b')
    (_hm₀_eq : labelHeight h Z 0 (center 0) = p.val.minHeight)
    (_hCenterProp : ∀ t ∈ lifespan T, center t ∈ Icc origin (origin + volumePeriod h 0) ∧
      ∀ x, labelHeight h Z t (center t) ≤ labelHeight h Z t x)
    {t : ℝ} (_ht : t ∈ lifespan T) (_ht_pos : 0 < t)
    {C : let _ : Fact (0 < volumePeriod h 0) := ⟨hS_pos⟩
      AppF.Lemma05BootstrapFields.PhysicalFields (volumePeriod h 0)}
    (_hC_eq :
      let P := targets setup.ηp
        (setup.CF * (labelHeight h Z 0 (center 0) ^ 3 /
          curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center
            (minimumHeight h Z center) 0) ^ 2)
        (heightCoordinate deltaZero (setup.c / labelHeight h Z 0 (center 0)))
        setup.ζc setup.V xStarTarget setup.ε setup.B setup.K
      C = physicalFields hRed P (targets_delta _ _ _ _ _ _ _ _ _) a b' center)
    (_hBefore : ∀ w ∈ Ico 0 t,
      let P := targets setup.ηp
        (setup.CF * (labelHeight h Z 0 (center 0) ^ 3 /
          curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center
            (minimumHeight h Z center) 0) ^ 2)
        (heightCoordinate deltaZero (setup.c / labelHeight h Z 0 (center 0)))
        setup.ζc setup.V xStarTarget setup.ε setup.B setup.K
      (w ∈ lifespan T ∧ RegularNeck (Icc 0 w) (labelHeight h Z) center a b' ∧
        (∀ r ∈ Icc 0 w, ∀ r' ∈ Icc origin (origin + volumePeriod h 0), r' ∉ Ioo a b' →
          labelHeight h Z r (center r) < labelHeight h Z r r') ∧
        (∀ r ∈ Icc 0 w, C.toFields.left r < -P.cutoff ∧ P.cutoff < C.toFields.right r)) ∧
      Bounds (· < ·) P C.toFields w),
    let P := targets setup.ηp
      (setup.CF * (labelHeight h Z 0 (center 0) ^ 3 /
        curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center
          (minimumHeight h Z center) 0) ^ 2)
      (heightCoordinate deltaZero (setup.c / labelHeight h Z 0 (center 0)))
      setup.ζc setup.V xStarTarget setup.ε setup.B setup.K
    t ∈ lifespan T ∧ RegularNeck (Icc 0 t) (labelHeight h Z) center a b' ∧
      (∀ r ∈ Icc 0 t, ∀ r' ∈ Icc origin (origin + volumePeriod h 0), r' ∉ Ioo a b' →
        labelHeight h Z r (center r) < labelHeight h Z r r') ∧
      (∀ r ∈ Icc 0 t, C.toFields.left r < -P.cutoff ∧ P.cutoff < C.toFields.right r) := by
  intro instFact p hStageHeight hm₀_cap T h u π A Z hRed hS_pos S hST hSh hSu hSπ hSZ hS_conc
    origin a b' center hOrigin_lt_a hb_lt_end hInitNeck hm₀_eq hCenterProp t ht ht_pos
    C hC_eq hBefore
  let _ : Fact (0 < 1 / setup.ε) := instFact
  let _ : Fact (0 < volumePeriod h 0) := ⟨hS_pos⟩
  let H := labelHeight h Z
  let m := minimumHeight h Z center
  let m₀ := H 0 (center 0)
  let l₀ := curvatureLength deltaZero two_lt_deltaZero H center m 0
  let Λbar := heightCoordinate deltaZero (setup.c / m₀)
  let P := targets setup.ηp (setup.CF * (m₀ ^ 3 / l₀) ^ 2) Λbar setup.ζc setup.V xStarTarget
    setup.ε setup.B setup.K
  have hUD : Icc 0 t ⊆ lifespan T := fun _ hw =>
    ⟨hw.1, (WithTop.coe_le_coe.mpr hw.2).trans_lt ht.2⟩
  have h0T : (0 : ℝ) ∈ lifespan T := hUD ⟨le_rfl, ht_pos.le⟩
  have hH_pos_S : ∀ τ ∈ lifespan T, ∀ z, 0 < h τ z := by
    have hF := hS_conc.fixedCylinder.positive
    cases hST; cases hSh
    exact hF
  have hH_jets : JointSpatialJets 10 (fun (τ : lifespan T) => H τ) := by
    have hJ := hS_conc.height_jets
    cases hST; cases hSh; cases hSZ
    exact hJ
  have hPeriod' : AppF.Lemma05BootstrapFields.PeriodContinuity P
      (physicalFields hRed P (targets_delta _ _ _ _ _ _ _ _ _) a b' center) (lifespan T) := by
    have hp := hS_conc.periodContinuity P setup.hε (targets_delta _ _ _ _ _ _ _ _ _) a b' center
    cases hST; cases hSh; cases hSu; cases hSπ; cases hSZ
    exact hp
  have hPeriod : AppF.Lemma05BootstrapFields.PeriodContinuity P C (lifespan T) := by
    rw [hC_eq]
    exact hPeriod'
  have hmCont : ContinuousOn m (lifespan T) :=
    AppF.Lemma05BootstrapFields.continuousOn_minimumHeight hRed
      (targets_delta _ _ _ _ _ _ _ _ _) a b' hPeriod'
      (fun τ hτ x => (hCenterProp τ hτ).2 x)
  have hPrefixBound : ∀ w ∈ Ico 0 t, 0 < w →
      AntitoneOn m (Icc 0 w) ∧
      ∀ r ∈ Icc 0 w, ∀ r' ∈ Icc origin (origin + volumePeriod h 0), r' ∉ Ioo a b' →
        setup.c + (5 / 48 : ℝ) * r ≤ H r r' := by
    intro w hw hwPos
    exact prefix_global_minimum_and_exterior setup hm₀_cap hRed hS_pos S hST hSh hSu hSπ hSZ hS_conc
      hOrigin_lt_a hb_lt_end hInitNeck hm₀_eq hCenterProp (hUD (Ico_subset_Icc_self hw)) hwPos
      (hBefore w hw).1.2.1 fun r hr => by
        have hrLt : r < t := hr.2.trans_lt hw.2
        have hb := (hBefore r ⟨hr.1, hrLt⟩).2
        rw [hC_eq] at hb
        refine ⟨⟨hb.1.1.le, fun x hx => (hb.1.2.1 x hx).le, hb.1.2.2.1.le, hb.1.2.2.2.le⟩,
          ⟨fun y hy => ⟨(hb.2.1.1 y hy).1.le, (hb.2.1.1 y hy).2.le⟩,
            fun j hj y hy hCut => (hb.2.1.2.1 j hj y hy hCut).le,
            fun j hj z hz => (hb.2.1.2.2 j hj z hz).le⟩,
          fun j hj s => (hb.2.2.1 j hj s).le,
          fun x y => (hb.2.2.2 x y).le⟩
  have hm₀_lt_c : m₀ < setup.c := by
    change labelHeight h Z 0 (center 0) < setup.c
    rw [hm₀_eq]
    have hChi : chiMin deltaZero < 1 := by
      unfold chiMin
      exact (div_lt_one (by linarith only [two_lt_deltaZero])).mpr (by linarith only [two_lt_deltaZero])
    linarith only [hm₀_cap, mul_le_of_le_one_left setup.hc.le hChi.le, setup.hc]
  -- Sequence `u_n ↑ t` inside `Ioo 0 t`
  let uSeq : ℕ → ℝ := fun n => t * (1 - 1 / ((n : ℝ) + 2))
  have huMem : ∀ n, uSeq n ∈ Ioo 0 t := fun n => by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
    have h1 : 0 < 1 - 1 / ((n : ℝ) + 2) := by
      rw [sub_pos, div_lt_one (by linarith)]
      linarith
    have h2 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      rw [sub_lt_self_iff]
      positivity
    exact ⟨mul_pos ht_pos h1, by simpa only [mul_one] using mul_lt_mul_of_pos_left h2 ht_pos⟩
  have huLim : Tendsto uSeq atTop (𝓝 t) := by
    have hFrac : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have hSub : Tendsto (fun n : ℕ => 1 - (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hFrac
    simpa only [sub_zero, mul_one] using tendsto_const_nhds.mul hSub
  have hm_le_m0_ico : ∀ w ∈ Ico 0 t, m w ≤ m₀ := fun w hw => by
    rcases eq_or_lt_of_le hw.1 with rfl | hwPos
    · exact le_rfl
    · exact (hPrefixBound w hw hwPos).1 ⟨le_rfl, hwPos.le⟩ ⟨hw.1, le_rfl⟩ hw.1
  have hm_t_le : m t ≤ m₀ := by
    have hLimM : Tendsto (fun n => m (uSeq n)) atTop (𝓝 (m t)) :=
      (hmCont t ht).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ huLim
        (Eventually.of_forall fun n => hUD (Ioo_subset_Icc_self (huMem n))))
    exact le_of_tendsto hLimM (Eventually.of_forall fun n =>
      hm_le_m0_ico (uSeq n) (Ioo_subset_Ico_self (huMem n)))
  have hm_t_lt_c : m t < setup.c := hm_t_le.trans_lt hm₀_lt_c
  have hExt_t : ∀ r' ∈ Icc origin (origin + volumePeriod h 0), r' ∉ Ioo a b' →
      setup.c + (5 / 48 : ℝ) * t ≤ H t r' := by
    intro r' hr' hr'Out
    have hContH : ContinuousOn (fun τ => H τ r') (Icc 0 t) := by
      refine continuousOn_iff_continuous_domRestrict.mpr ?_
      let lift : Icc 0 t → lifespan T × ℝ := fun τ => (⟨τ.1, hUD τ.2⟩, r')
      have hLift : Continuous lift :=
        ((continuous_subtype_val.subtype_mk _)).prodMk continuous_const
      exact hH_jets.continuous.comp hLift
    have hLimH : Tendsto (fun n => H (uSeq n) r') atTop (𝓝 (H t r')) :=
      (hContH t ⟨ht_pos.le, le_rfl⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ huLim
          (Eventually.of_forall fun n => Ioo_subset_Icc_self (huMem n)))
    have hLimRhs : Tendsto (fun n => setup.c + (5 / 48 : ℝ) * uSeq n) atTop
        (𝓝 (setup.c + (5 / 48 : ℝ) * t)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul huLim)
    exact le_of_tendsto_of_tendsto hLimRhs hLimH (Eventually.of_forall fun n =>
      (hPrefixBound (uSeq n) (Ioo_subset_Ico_self (huMem n)) (huMem n).1).2
        (uSeq n) ⟨(huMem n).1.le, le_rfl⟩ r' hr' hr'Out)
  have hCt_in_Ioo : center t ∈ Ioo a b' := by
    by_contra hNot
    have hLow := hExt_t (center t) (hCenterProp t ht).1 hNot
    have hPosT : 0 ≤ (5 / 48 : ℝ) * t := mul_nonneg (by norm_num) ht_pos.le
    change setup.c + (5 / 48 : ℝ) * t ≤ m t at hLow
    linarith only [hm_t_lt_c, hPosT, hLow]
  have hExt_all : ∀ r ∈ Icc 0 t, ∀ r' ∈ Icc origin (origin + volumePeriod h 0), r' ∉ Ioo a b' →
      H r (center r) < H r r' := by
    intro r hr r' hr' hr'Out
    rcases lt_or_eq_of_le hr.2 with hrt | hrEq
    · exact (hBefore r ⟨hr.1, hrt⟩).1.2.2.1 r ⟨hr.1, le_rfl⟩ r' hr' hr'Out
    · rw [hrEq]
      have hLow := hExt_t r' hr' hr'Out
      have hPosT : 0 ≤ (5 / 48 : ℝ) * t := mul_nonneg (by norm_num) ht_pos.le
      change m t < H t r'
      linarith only [hm_t_lt_c, hPosT, hLow]
  have hCut_all : ∀ r ∈ Icc 0 t, C.toFields.left r < -P.cutoff ∧ P.cutoff < C.toFields.right r := by
    intro r hr
    rcases lt_or_eq_of_le hr.2 with hrt | hrEq
    · exact (hBefore r ⟨hr.1, hrt⟩).1.2.2.2 r ⟨hr.1, le_rfl⟩
    · rw [hrEq]
      have ha_mem : a ∈ Icc origin (origin + volumePeriod h 0) := hInitNeck.inLift ⟨le_rfl, hInitNeck.order.le⟩
      have hb_mem : b' ∈ Icc origin (origin + volumePeriod h 0) := hInitNeck.inLift ⟨hInitNeck.order.le, le_rfl⟩
      have hHa_ge : setup.c ≤ H t a := by
        have h := hExt_t a ha_mem (fun ha => ha.1.ne rfl)
        linarith only [h, mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 48) ht_pos.le]
      have hHb_ge : setup.c ≤ H t b' := by
        have h := hExt_t b' hb_mem (fun hb => hb.2.ne rfl)
        linarith only [h, mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 48) ht_pos.le]
      have hm_t_pos : 0 < m t := hH_pos_S t ht _
      have hm0_pos : 0 < m₀ := hH_pos_S 0 h0T _
      have hc_div_le_a : setup.c / m₀ ≤ H t a / m t :=
        (div_le_div_iff₀ hm0_pos hm_t_pos).mpr
          (by nlinarith only [setup.hc, hHa_ge, hm_t_le, hm_t_pos, hm0_pos])
      have hc_div_le_b : setup.c / m₀ ≤ H t b' / m t :=
        (div_le_div_iff₀ hm0_pos hm_t_pos).mpr
          (by nlinarith only [setup.hc, hHb_ge, hm_t_le, hm_t_pos, hm0_pos])
      have h1_le_cm0 : 1 ≤ setup.c / m₀ := (one_le_div hm0_pos).mpr hm₀_lt_c.le
      have hΛ_le_a : Λbar ≤ heightCoordinate deltaZero (H t a / m t) :=
        (strictMonoOn_heightCoordinate two_lt_deltaZero).monotoneOn h1_le_cm0
          (h1_le_cm0.trans hc_div_le_a) hc_div_le_a
      have hΛ_le_b : Λbar ≤ heightCoordinate deltaZero (H t b' / m t) :=
        (strictMonoOn_heightCoordinate two_lt_deltaZero).monotoneOn h1_le_cm0
          (h1_le_cm0.trans hc_div_le_b) hc_div_le_b
      have hLeftEq : C.toFields.left t = -heightCoordinate deltaZero (H t a / m t) := by
        rw [hC_eq]
        change signedLeft deltaZero H center m a t = _
        unfold signedLeft signedForward signedChart
        rw [ite_eq_left hCt_in_Ioo.1]
      have hRightEq : C.toFields.right t = heightCoordinate deltaZero (H t b' / m t) := by
        rw [hC_eq]
        change signedRight deltaZero H center m b' t = _
        unfold signedRight signedForward signedChart
        rw [ite_eq_right (not_lt.mpr hCt_in_Ioo.2.le)]
      have hΛbar_gt8 : 8 < Λbar := by
        change 8 < heightCoordinate deltaZero (setup.c / labelHeight h Z 0 (center 0))
        rw [hm₀_eq]
        exact hStageHeight
      have hCutoff_le : P.cutoff ≤ 1 / 16 := by
        change setup.ζc / 16 ≤ 1 / 16
        linarith only [setup.hζc₁]
      rw [hLeftEq, hRightEq]
      exact ⟨by linarith only [hΛ_le_a, hΛbar_gt8, hCutoff_le],
        by linarith only [hΛ_le_b, hΛbar_gt8, hCutoff_le]⟩
  -- Uniform `[L_min, L_max]` bounds on `l u` across `u ∈ Ico 0 t` via `Sjet 1 ∈ (1/4, 4)`
  let l := curvatureLength deltaZero two_lt_deltaZero H center m
  have hm_cont_icc : ContinuousOn m (Icc 0 t) := hmCont.mono hUD
  have hm_min_ex : ∃ mMin > 0, ∀ w ∈ Icc 0 t, mMin ≤ m w := by
    obtain ⟨w₀, hw₀, hMinW⟩ := isCompact_Icc.exists_isMinOn ⟨0, ⟨le_rfl, ht_pos.le⟩⟩ hm_cont_icc
    exact ⟨m w₀, hH_pos_S w₀ (hUD hw₀) _, fun _ hw => hMinW hw⟩
  obtain ⟨mMin, hmMin_pos, hm_ge_mMin⟩ := hm_min_ex
  have hσ_cont : ContinuousOn C.toFields.σ (Icc 0 t) := by
    let u (v : ℝ) := min t (max 0 v)
    let f (v : ℝ) := (6 * m (u v))⁻¹
    have hU : ∀ v, u v ∈ Icc 0 t := fun v => ⟨le_min ht_pos.le (le_max_left _ _), min_le_left _ _⟩
    have hf : Continuous f :=
      (continuous_const.mul (hm_cont_icc.comp_continuous
        (continuous_const.min (continuous_const.max continuous_id)) hU)).inv₀
        fun v => (mul_pos (by norm_num) (hH_pos_S (u v) (hUD (hU v)) _)).ne'
    have hEq : EqOn C.toFields.σ (fun w => ∫ v in (0 : ℝ)..w, f v) (Icc 0 t) := fun w hw => by
      rw [hC_eq]
      change S08.TerminalMass.logarithmicTime m w = ∫ v in (0 : ℝ)..w, f v
      unfold S08.TerminalMass.logarithmicTime
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hw.1] at hv
      change (6 * m v)⁻¹ = (6 * m (u v))⁻¹
      simp only [u, max_eq_right hv.1, min_eq_right (hv.2.trans hw.2)]
    have hIntCont : Continuous (fun w => ∫ v in (0 : ℝ)..w, f v) :=
      intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) 0
    exact hIntCont.continuousOn.congr hEq
  obtain ⟨σ₀, hσ₀, hMaxσ⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, ht_pos.le⟩⟩ hσ_cont
  let σMax := C.toFields.σ σ₀
  have hΛ_bound : ∀ w ∈ Ico 0 t,
      C.toFields.Λhat w ≤ Real.exp (P.γ₀ * σMax + P.a₀ + 1) * P.Λbar := by
    intro w hw
    have hbΛ := (hBefore w hw).2.1.2.2.2
    have hγ₀ : 0 ≤ P.γ₀ := by
      change 0 ≤ Similarity.responseRate deltaZero
      exact (Similarity.responseRate_pos two_lt_deltaZero).le
    have hσ_le : C.toFields.σ w ≤ σMax := hMaxσ (Ico_subset_Icc_self hw)
    have hExp : Real.exp (P.γ₀ * C.toFields.σ w + P.a₀ + 1) ≤
        Real.exp (P.γ₀ * σMax + P.a₀ + 1) := by
      rw [Real.exp_le_exp]
      nlinarith only [hγ₀, hσ_le]
    have hΛbar_nn : 0 ≤ P.Λbar :=
      heightCoordinate_nonneg two_lt_deltaZero ((one_le_div (hH_pos_S 0 h0T _)).mpr hm₀_lt_c.le)
    calc
      C.toFields.Λhat w ≤ Real.exp (P.γ₀ * C.toFields.σ w + P.a₀ + 1) * P.Λbar := hbΛ.le
      _ ≤ Real.exp (P.γ₀ * σMax + P.a₀ + 1) * P.Λbar :=
        mul_le_mul_of_nonneg_right hExp hΛbar_nn
  let ΛMax := Real.exp (P.γ₀ * σMax + P.a₀ + 1) * P.Λbar
  have hΛMax_pos : 0 < ΛMax := by
    have hΛbar_gt8 : 8 < P.Λbar := by
      change 8 < heightCoordinate deltaZero (setup.c / labelHeight h Z 0 (center 0))
      rw [hm₀_eq]
      exact hStageHeight
    exact mul_pos (Real.exp_pos _) (lt_trans (by norm_num) hΛbar_gt8)
  have hCutoff_pos : 0 < P.cutoff := div_pos setup.hζc (by norm_num)
  let L_max : ℝ := 2 * (b' - a) / P.cutoff
  let L_min : ℝ := (b' - a) / (8 * ΛMax)
  have hb_sub_a : 0 < b' - a := sub_pos.mpr hInitNeck.order
  have hLmax_pos : 0 < L_max := div_pos (mul_pos (by norm_num) hb_sub_a) hCutoff_pos
  have hLmin_pos : 0 < L_min := div_pos hb_sub_a (mul_pos (by norm_num) hΛMax_pos)
  have hNJ_at : ∀ w ∈ Ico 0 t, PhysicalNeckJets (Icc 0 w) deltaZero a b' H center m l := by
    intro w hw
    have hwD : w ∈ lifespan T := hUD (Ico_subset_Icc_self hw)
    have hPrefW := hS_conc.prefixConclusion P (targets_delta _ _ _ _ _ _ _ _ _) a b' w center
      (by simpa only [hST] using hwD)
      (by simpa only [hSh, hSZ] using (hBefore w hw).1.2.1)
      (fun τ hτ x => by
        dsimp only [minimumHeight]
        simpa only [hSh, hSZ] using (hCenterProp τ (hUD ⟨hτ.1, (hτ.2.trans_lt hw.2).le⟩)).2 x)
    have h4 := hPrefW.2.2.2.1
    cases hSh; cases hSZ
    exact h4
  have hSigned_abs_le : ∀ w ∈ Ico 0 t, ∀ s ∈ Icc a b',
      |signedForward deltaZero H center m w s| ≤ ΛMax := fun w hw s hs => by
    have hNJ := hNJ_at w hw
    have hyIcc : signedForward deltaZero H center m w s ∈
        Icc (C.toFields.left w) (C.toFields.right w) := by
      rw [hC_eq]
      change _ ∈ Icc (signedLeft deltaZero H center m a w) (signedRight deltaZero H center m b' w)
      rw [← hNJ.signedImage w ⟨hw.1, le_rfl⟩]
      exact mem_image_of_mem _ hs
    have hΛ_bd := hΛ_bound w hw
    have hAbsL : |C.toFields.left w| ≤ ΛMax := (le_max_left _ _).trans hΛ_bd
    have hAbsR : |C.toFields.right w| ≤ ΛMax := (le_max_right _ _).trans hΛ_bd
    rw [abs_le] at hAbsL hAbsR ⊢
    exact ⟨hAbsL.1.trans hyIcc.1, hyIcc.2.trans hAbsR.2⟩
  have hl_bounds : ∀ w ∈ Ico 0 t, L_min ≤ l w ∧ l w ≤ L_max := by
    intro w hw
    have hwD : w ∈ lifespan T := hUD (Ico_subset_Icc_self hw)
    have hNJ := hNJ_at w hw
    have hwIcc : w ∈ Icc 0 w := ⟨hw.1, le_rfl⟩
    have hCutW := hCut_all w (Ico_subset_Icc_self hw)
    have hLR : C.toFields.left w < C.toFields.right w := by linarith only [hCutW.1, hCutW.2, hCutoff_pos]
    have hL_eq : C.toFields.left w = signedLeft deltaZero H center m a w := by rw [hC_eq]; rfl
    have hR_eq : C.toFields.right w = signedRight deltaZero H center m b' w := by rw [hC_eq]; rfl
    let Sfn := normalizedNeckInverse deltaZero H center m l a b' w
    have hl_pos : 0 < l w := by
      unfold l curvatureLength
      refine Real.sqrt_pos.mpr (div_pos (mul_pos (hH_pos_S w hwD _) ?_) ?_)
      · rw [Similarity.profile_curvature]
        exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith only [two_lt_deltaZero]) _)
      · exact (hBefore w hw).1.2.1.nondegenerate w hwIcc
    have hS_cont : ContinuousOn Sfn (Icc (C.toFields.left w) (C.toFields.right w)) := by
      have hRawCont : ContinuousOn (rawNeckInverse deltaZero H center m a b' w)
          (Icc (C.toFields.left w) (C.toFields.right w)) := by
        rw [hL_eq, hR_eq]
        exact (hNJ.rawContDiff w hwIcc).continuousOn
      exact (hRawCont.sub continuousOn_const).div_const _
    have hS_deriv : ∀ y ∈ Ioo (C.toFields.left w) (C.toFields.right w),
        HasDerivAt Sfn (C.toFields.Sjet 1 (w, y)) y := by
      intro y hy
      have hIcc := Ioo_subset_Icc_self hy
      have hDiffOn : DifferentiableOn ℝ (rawNeckInverse deltaZero H center m a b' w)
          (Icc (C.toFields.left w) (C.toFields.right w)) := by
        rw [hL_eq, hR_eq]
        exact (hNJ.rawContDiff w hwIcc).differentiableOn (by norm_num)
      have hS_diff : DifferentiableWithinAt ℝ Sfn (Icc (C.toFields.left w) (C.toFields.right w)) y :=
        ((hDiffOn y hIcc).sub_const _).div_const _
      have hDerivW := hS_diff.hasDerivWithinAt
      have hD_at : HasDerivAt Sfn (derivWithin Sfn (Icc (C.toFields.left w) (C.toFields.right w)) y) y :=
        hDerivW.hasDerivAt (Icc_mem_nhds hy.1 hy.2)
      rw [hC_eq]
      change HasDerivAt Sfn (iteratedDerivWithin 1 Sfn (Icc (signedLeft deltaZero H center m a w)
        (signedRight deltaZero H center m b' w)) y) y
      rw [← hL_eq, ← hR_eq]
      simpa only [← iteratedDerivWithin_one] using hD_at
    have hS_left_val : Sfn (C.toFields.left w) = (a - center w) / l w := by
      dsimp only [Sfn, normalizedNeckInverse]
      have haEq : signedForward deltaZero H center m w a = C.toFields.left w := hL_eq.symm
      rw [← haEq, hNJ.rawLeftInverse w hwIcc ⟨le_rfl, hInitNeck.order.le⟩]
    have hS_right_val : Sfn (C.toFields.right w) = (b' - center w) / l w := by
      dsimp only [Sfn, normalizedNeckInverse]
      have hbEq : signedForward deltaZero H center m w b' = C.toFields.right w := hR_eq.symm
      rw [← hbEq, hNJ.rawLeftInverse w hwIcc ⟨hInitNeck.order.le, le_rfl⟩]
    have hS_diff_val : Sfn (C.toFields.right w) - Sfn (C.toFields.left w) = (b' - a) / l w := by
      rw [hS_right_val, hS_left_val]
      ring
    obtain ⟨ξ, hξ, hMVT⟩ := exists_hasDerivAt_eq_slope Sfn _ hLR hS_cont
      (fun y hy => hS_deriv y hy)
    have hSlope_eq : Sfn (C.toFields.right w) - Sfn (C.toFields.left w) =
        C.toFields.Sjet 1 (w, ξ) * (C.toFields.right w - C.toFields.left w) := by
      have hSub : C.toFields.right w - C.toFields.left w ≠ 0 := (sub_pos.mpr hLR).ne'
      rw [eq_div_iff hSub] at hMVT
      exact hMVT.symm
    have hSjet_bd := (hBefore w hw).2.2.1.1 ξ (Ioo_subset_Icc_self hξ)
    have hWidth_ge : 2 * P.cutoff ≤ C.toFields.right w - C.toFields.left w := by
      linarith only [hCutW.1, hCutW.2]
    have hWidth_le : C.toFields.right w - C.toFields.left w ≤ 2 * ΛMax := by
      have hΛw := hΛ_bound w hw
      have hL_abs : |C.toFields.left w| ≤ ΛMax := (le_max_left _ _).trans hΛw
      have hR_abs : |C.toFields.right w| ≤ ΛMax := (le_max_right _ _).trans hΛw
      rw [abs_le] at hL_abs hR_abs
      linarith only [hL_abs.1, hR_abs.2]
    refine ⟨?_, ?_⟩
    · have hFrac_le : (b' - a) / l w ≤ 8 * ΛMax := by
        rw [← hS_diff_val, hSlope_eq]
        nlinarith only [hSjet_bd.2, hWidth_le, hLR]
      rw [div_le_iff₀ hl_pos] at hFrac_le
      rw [div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 8) hΛMax_pos)]
      linarith only [hFrac_le]
    · have hFrac_ge : P.cutoff / 2 ≤ (b' - a) / l w := by
        rw [← hS_diff_val, hSlope_eq]
        have h1 : 1 / 4 * (2 * P.cutoff) ≤ C.toFields.Sjet 1 (w, ξ) * (C.toFields.right w - C.toFields.left w) := by
          nlinarith only [hSjet_bd.1, hWidth_ge, hCutoff_pos]
        linarith only [h1]
      rw [le_div_iff₀ hl_pos] at hFrac_ge
      rw [le_div_iff₀ hCutoff_pos]
      linarith only [hFrac_ge]
  -- Extract convergent subsequence `v k = uSeq (φ k) → t` with `center (v k) → c* ∈ Icc a b'`
  have hCen_mem : ∀ n, center (uSeq n) ∈ Icc a b' := fun n =>
    Ioo_subset_Icc_self ((hBefore (uSeq n) (Ioo_subset_Ico_self (huMem n))).1.2.1.interior
      (uSeq n) ⟨(huMem n).1.le, le_rfl⟩)
  obtain ⟨cStar, hcStar_mem, φ, hφ_mono, hCen_lim⟩ := isCompact_Icc.tendsto_subseq hCen_mem
  let v : ℕ → ℝ := fun k => uSeq (φ k)
  have hv_mem : ∀ k, v k ∈ Ioo 0 t := fun k => huMem (φ k)
  have hv_lim : Tendsto v atTop (𝓝 t) := huLim.comp hφ_mono.tendsto_atTop
  -- Transfer the signed-chart comparison for `s ∈ Icc a b'`
  have hSigned_lower : ∀ (k : ℕ) (s : ℝ), s ∈ Icc a b' →
      |s - center (v k)| / (4 * L_max) ≤ |signedForward deltaZero H center m (v k) s| := by
    intro k s hs
    let w := v k
    have hw : w ∈ Ico 0 t := Ioo_subset_Ico_self (hv_mem k)
    have hwD : w ∈ lifespan T := hUD (Ico_subset_Icc_self hw)
    have hNJ := hNJ_at w hw
    have hwIcc : w ∈ Icc 0 w := ⟨hw.1, le_rfl⟩
    have hL_eq : C.toFields.left w = signedLeft deltaZero H center m a w := by rw [hC_eq]; rfl
    have hR_eq : C.toFields.right w = signedRight deltaZero H center m b' w := by rw [hC_eq]; rfl
    let Sfn := normalizedNeckInverse deltaZero H center m l a b' w
    let y := signedForward deltaZero H center m w s
    have hyMem : y ∈ Icc (C.toFields.left w) (C.toFields.right w) := by
      rw [hL_eq, hR_eq, ← hNJ.signedImage w hwIcc]
      exact mem_image_of_mem _ hs
    have h0Mem : (0 : ℝ) ∈ Icc (C.toFields.left w) (C.toFields.right w) := by
      rw [hL_eq, hR_eq]
      exact Ioo_subset_Icc_self (hNJ.zeroInterior w hwIcc)
    have hSy : Sfn y = (s - center w) / l w := by
      dsimp only [Sfn, normalizedNeckInverse, y]
      rw [hNJ.rawLeftInverse w hwIcc hs]
    have hS0 : Sfn 0 = 0 := by
      dsimp only [Sfn, normalizedNeckInverse]
      have h0Fwd : signedForward deltaZero H center m w (center w) = 0 := by
        unfold signedForward
        have hmEq : H w (center w) / m w = 1 := by
          change H w (center w) / H w (center w) = 1
          exact div_self (hH_pos_S w hwD _).ne'
        rw [hmEq]
        simp only [AppF.Lemma06ChartLimit.signedChart, lt_self_iff_false, ↓reduceIte,
          heightCoordinate_one]
      have hRaw0 : rawNeckInverse deltaZero H center m a b' w 0 = center w := by
        conv_lhs => rw [← h0Fwd]
        exact hNJ.rawLeftInverse w hwIcc (Ioo_subset_Icc_self
          ((hBefore w hw).1.2.1.interior w hwIcc))
      rw [hRaw0, sub_self, zero_div]
    have hl_pos : 0 < l w := hLmin_pos.trans_le (hl_bounds w hw).1
    have hl_le : l w ≤ L_max := (hl_bounds w hw).2
    have hS_cont : ContinuousOn Sfn (Icc (C.toFields.left w) (C.toFields.right w)) := by
      rw [hL_eq, hR_eq]
      exact ((hNJ.rawContDiff w hwIcc).continuousOn.sub continuousOn_const).div_const _
    have hS_deriv : ∀ z ∈ Ioo (C.toFields.left w) (C.toFields.right w),
        HasDerivAt Sfn (C.toFields.Sjet 1 (w, z)) z := by
      intro z hz
      have hDiffOn : DifferentiableOn ℝ (rawNeckInverse deltaZero H center m a b' w)
          (Icc (C.toFields.left w) (C.toFields.right w)) := by
        rw [hL_eq, hR_eq]
        exact (hNJ.rawContDiff w hwIcc).differentiableOn (by norm_num)
      have hDerivW := (((hDiffOn z (Ioo_subset_Icc_self hz)).sub_const (center w)).div_const (l w)).hasDerivWithinAt
      have hDerivEq : iteratedDerivWithin 1 (fun x => (rawNeckInverse deltaZero H center m a b' w x - center w) / l w)
          (Icc (C.toFields.left w) (C.toFields.right w)) z =
          C.toFields.Sjet 1 (w, z) := by
        rw [hC_eq]
        rfl
      have hDW : derivWithin (fun x => (rawNeckInverse deltaZero H center m a b' w x - center w) / l w)
          (Icc (C.toFields.left w) (C.toFields.right w)) z = C.toFields.Sjet 1 (w, z) := by
        rw [← iteratedDerivWithin_one, hDerivEq]
      exact (hDerivW.hasDerivAt (Icc_mem_nhds hz.1 hz.2)).congr_deriv hDW
    have hAbsSlope : |Sfn y - Sfn 0| ≤ 4 * |y - 0| := by
      rcases lt_trichotomy y 0 with hy0 | hy0 | hy0
      · have hIccSub : Icc y 0 ⊆ Icc (C.toFields.left w) (C.toFields.right w) :=
          Icc_subset_Icc hyMem.1 h0Mem.2
        have hIooSub : Ioo y 0 ⊆ Ioo (C.toFields.left w) (C.toFields.right w) :=
          Ioo_subset_Ioo hyMem.1 h0Mem.2
        obtain ⟨ξ, hξ, hMVT⟩ := exists_hasDerivAt_eq_slope Sfn _ hy0 (hS_cont.mono hIccSub)
          (fun z hz => hS_deriv z (hIooSub hz))
        have hBd := (hBefore w hw).2.2.1.1 ξ (Ioo_subset_Icc_self (hIooSub hξ))
        have hEq : Sfn 0 - Sfn y = C.toFields.Sjet 1 (w, ξ) * (0 - y) := by
          have hSub : (0 : ℝ) - y ≠ 0 := (sub_pos.mpr hy0).ne'
          rw [eq_div_iff hSub] at hMVT
          exact hMVT.symm
        rw [abs_sub_comm (Sfn y) (Sfn 0), hEq, abs_mul, abs_sub_comm y 0]
        exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith only [hBd.1], by linarith only [hBd.2]⟩)
          (abs_nonneg _)
      · rw [hy0]; simp
      · have hIccSub : Icc 0 y ⊆ Icc (C.toFields.left w) (C.toFields.right w) :=
          Icc_subset_Icc h0Mem.1 hyMem.2
        have hIooSub : Ioo 0 y ⊆ Ioo (C.toFields.left w) (C.toFields.right w) :=
          Ioo_subset_Ioo h0Mem.1 hyMem.2
        obtain ⟨ξ, hξ, hMVT⟩ := exists_hasDerivAt_eq_slope Sfn _ hy0 (hS_cont.mono hIccSub)
          (fun z hz => hS_deriv z (hIooSub hz))
        have hBd := (hBefore w hw).2.2.1.1 ξ (Ioo_subset_Icc_self (hIooSub hξ))
        have hEq : Sfn y - Sfn 0 = C.toFields.Sjet 1 (w, ξ) * (y - 0) := by
          have hSub : y - (0 : ℝ) ≠ 0 := (sub_pos.mpr hy0).ne'
          rw [eq_div_iff hSub] at hMVT
          exact hMVT.symm
        rw [hEq, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith only [hBd.1], by linarith only [hBd.2]⟩)
          (abs_nonneg _)
    rw [hSy, hS0, sub_zero, sub_zero, abs_div, abs_of_pos hl_pos] at hAbsSlope
    have h1 : |s - center w| ≤ 4 * l w * |y| := by
      have h := (div_le_iff₀ hl_pos).mp hAbsSlope
      linarith only [h]
    have h2 : |s - center w| ≤ 4 * L_max * |y| := h1.trans (by nlinarith only [hl_le, abs_nonneg y])
    exact (div_le_iff₀ (mul_pos (by norm_num) hLmax_pos)).mpr (by linarith only [h2])
  have hCen_v : Tendsto (fun k => center (v k)) atTop (𝓝 cStar) := hCen_lim
  -- Show `H t s / m t > 1` for `s ∈ Icc a b'`, `s ≠ cStar`, hence `center t = cStar` and `uniqueMinimum`
  have hm_t_pos : 0 < m t := hH_pos_S t ht _
  have hStrict_cStar : ∀ s ∈ Icc a b', s ≠ cStar → m t < H t s := by
    intro s hs hne
    have hδPos : 0 < |s - cStar| := abs_sub_pos.mpr hne
    have hFar : ∀ᶠ k in atTop, |s - cStar| / 2 ≤ |s - center (v k)| := by
      filter_upwards [hCen_v.eventually (Metric.ball_mem_nhds cStar (half_pos hδPos))] with k hk
      simp only [Real.dist_eq] at hk
      have hTri : |s - cStar| ≤ |s - center (v k)| + |center (v k) - cStar| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (s - center (v k)) (center (v k) - cStar)
      linarith only [hTri, hk]
    let y₀ := |s - cStar| / (8 * L_max)
    have hy₀_pos : 0 < y₀ := div_pos hδPos (mul_pos (by norm_num) hLmax_pos)
    have hProf_gt : 1 < profile deltaZero two_lt_deltaZero y₀ := by
      have h0 : profile deltaZero two_lt_deltaZero 0 = 1 := by
        have h := profile_eq_of_signedChart (c := 0) (X := 1) (s := 0) le_rfl
        simpa only [signedChart, heightCoordinate_one, lt_self_iff_false, ↓reduceIte, neg_zero] using h
      rw [← h0]
      exact strictMonoOn_profile_nonneg (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy₀_pos.le) hy₀_pos
    have hEvRatio : ∀ᶠ k in atTop,
        profile deltaZero two_lt_deltaZero y₀ ≤ H (v k) s / m (v k) := by
      filter_upwards [hFar] with k hk
      have hy_ge : y₀ ≤ |signedForward deltaZero H center m (v k) s| := by
        have h1 : y₀ ≤ |s - center (v k)| / (4 * L_max) := by
          dsimp only [y₀]
          rw [div_le_div_iff₀ (mul_pos (by norm_num) hLmax_pos) (mul_pos (by norm_num) hLmax_pos)]
          nlinarith only [hk, hLmax_pos]
        exact h1.trans (hSigned_lower k s hs)
      have hEqProf : profile deltaZero two_lt_deltaZero
          |signedForward deltaZero H center m (v k) s| = H (v k) s / m (v k) := by
        have hEven : profile deltaZero two_lt_deltaZero
            |signedForward deltaZero H center m (v k) s| =
            profile deltaZero two_lt_deltaZero (signedForward deltaZero H center m (v k) s) := by
          rcases le_total 0 (signedForward deltaZero H center m (v k) s) with h0 | h0
          · rw [abs_of_nonneg h0]
          · rw [abs_of_nonpos h0, profile_even]
        rw [hEven]
        exact profile_eq_of_signedChart ((one_le_div (hH_pos_S (v k)
          (hUD (Ioo_subset_Icc_self (hv_mem k))) _)).mpr
          ((hCenterProp (v k) (hUD (Ioo_subset_Icc_self (hv_mem k)))).2 s))
      rw [← hEqProf]
      exact strictMonoOn_profile_nonneg.monotoneOn
        (mem_Ici.mpr hy₀_pos.le) (mem_Ici.mpr (abs_nonneg _)) hy_ge
    have hH_cont : ContinuousOn (fun τ => H τ s) (Icc 0 t) := by
      refine continuousOn_iff_continuous_domRestrict.mpr ?_
      exact hH_jets.continuous.comp
        ((continuous_subtype_val.subtype_mk fun x => hUD x.2).prodMk continuous_const)
    have hLimRatio : Tendsto (fun k => H (v k) s / m (v k)) atTop (𝓝 (H t s / m t)) := by
      have h1 : Tendsto (fun k => H (v k) s) atTop (𝓝 (H t s)) :=
        (hH_cont t ⟨ht_pos.le, le_rfl⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_lim
            (Eventually.of_forall fun k => Ioo_subset_Icc_self (hv_mem k)))
      have h2 : Tendsto (fun k => m (v k)) atTop (𝓝 (m t)) :=
        (hmCont t ht).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_lim
          (Eventually.of_forall fun k => hUD (Ioo_subset_Icc_self (hv_mem k))))
      exact h1.div h2 hm_t_pos.ne'
    have hLeLim : profile deltaZero two_lt_deltaZero y₀ ≤ H t s / m t :=
      ge_of_tendsto hLimRatio hEvRatio
    exact (one_lt_div hm_t_pos).mp (hProf_gt.trans_le hLeLim)
  have hcStar_eq : cStar = center t := by
    by_contra hne
    exact (hStrict_cStar (center t) (Ioo_subset_Icc_self hCt_in_Ioo) (Ne.symm hne)).false
  have hUniqMinT : ∀ s ∈ Icc a b', s ≠ center t → H t (center t) < H t s := by
    intro s hs hne
    rw [← hcStar_eq] at hne
    exact hStrict_cStar s hs hne
  -- Nondegeneracy at `t`: `deriv (deriv (H t)) (center t) ≥ m t * f''(0) / L_max^2 > 0`
  have hNondegT : 0 < deriv (deriv (H t)) (center t) := by
    have hProf2_pos : 0 < deriv (deriv (profile deltaZero two_lt_deltaZero)) 0 := by
      rw [Similarity.profile_curvature]
      exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith only [two_lt_deltaZero]) _)
    have hLower_all : ∀ k, m (v k) * deriv (deriv (profile deltaZero two_lt_deltaZero)) 0 / L_max ^ 2 ≤
        deriv (deriv (H (v k))) (center (v k)) := fun k => by
      have hw := Ioo_subset_Ico_self (hv_mem k)
      have hwD := hUD (Ico_subset_Icc_self hw)
      have hCurv_pos := (hBefore (v k) hw).1.2.1.nondegenerate (v k) ⟨hw.1, le_rfl⟩
      have hl_le : l (v k) ≤ L_max := (hl_bounds (v k) hw).2
      have hl_pos : 0 < l (v k) := hLmin_pos.trans_le (hl_bounds (v k) hw).1
      have hl_sq : l (v k) ^ 2 = m (v k) * deriv (deriv (profile deltaZero two_lt_deltaZero)) 0 /
          deriv (deriv (H (v k))) (center (v k)) := by
        unfold l curvatureLength labelCurvature
        exact Real.sq_sqrt (div_pos (mul_pos (hH_pos_S (v k) hwD _) hProf2_pos)
          hCurv_pos).le
      have hEqCurv : deriv (deriv (H (v k))) (center (v k)) =
          m (v k) * deriv (deriv (profile deltaZero two_lt_deltaZero)) 0 / l (v k) ^ 2 := by
        rw [eq_div_iff hCurv_pos.ne'] at hl_sq
        rw [eq_div_iff (sq_pos_of_pos hl_pos).ne', mul_comm, ← hl_sq]
      rw [hEqCurv]
      have hSqLe : l (v k) ^ 2 ≤ L_max ^ 2 := sq_le_sq' (by linarith only [hl_pos, hLmax_pos]) hl_le
      exact div_le_div_of_nonneg_left
        (mul_nonneg (hH_pos_S (v k) hwD _).le hProf2_pos.le)
        (sq_pos_of_pos hl_pos) hSqLe
    have hH2_cont : Continuous (fun q : lifespan T × ℝ => deriv (deriv (H q.1)) q.2) := by
      have h2 : ∀ (q : lifespan T × ℝ), iteratedDeriv 2 (H q.1) q.2 = deriv (deriv (H q.1)) q.2 :=
        fun q => by rw [iteratedDeriv_succ', iteratedDeriv_one]
      simpa only [h2] using hH_jets.joint 2 (by decide)
    have hLimH2 : Tendsto (fun k => deriv (deriv (H (v k))) (center (v k))) atTop
        (𝓝 (deriv (deriv (H t)) (center t))) := by
      have hPair : Tendsto (fun k => ((⟨v k, hUD (Ioo_subset_Icc_self (hv_mem k))⟩ : lifespan T),
          center (v k))) atTop (𝓝 ((⟨t, ht⟩ : lifespan T), center t)) :=
        (tendsto_subtype_rng.mpr hv_lim).prodMk_nhds (hcStar_eq ▸ hCen_v)
      exact (hH2_cont.tendsto ((⟨t, ht⟩ : lifespan T), center t)).comp hPair
    have hLimLhs : Tendsto
        (fun k => m (v k) * deriv (deriv (profile deltaZero two_lt_deltaZero)) 0 / L_max ^ 2)
        atTop (𝓝 (m t * deriv (deriv (profile deltaZero two_lt_deltaZero)) 0 / L_max ^ 2)) :=
      ((hmCont t ht).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_lim
        (Eventually.of_forall fun k => hUD (Ioo_subset_Icc_self (hv_mem k))))).mul_const _ |>.div_const _
    have hGe : m t * deriv (deriv (profile deltaZero two_lt_deltaZero)) 0 / L_max ^ 2 ≤
        deriv (deriv (H t)) (center t) :=
      le_of_tendsto_of_tendsto hLimLhs hLimH2 (Eventually.of_forall hLower_all)
    exact lt_of_lt_of_le (div_pos (mul_pos hm_t_pos hProf2_pos) (sq_pos_of_pos hLmax_pos)) hGe
  -- Monotonicity of `H t` via `deriv (H (v k)) s = m (v k) * profile' (y_k(s)) / (l * S')`
  have hDerivChain : ∀ (k : ℕ) {s : ℝ}, s ∈ Icc a b' →
      let w := v k
      let y := signedForward deltaZero H center m w s
      ∃ y' ∈ Icc (1 / 4 : ℝ) 4,
        deriv (H w) s * (l w * y') = m w * deriv (profile deltaZero two_lt_deltaZero) y := fun k s hs => by
    have hw : v k ∈ Ico 0 t := Ioo_subset_Ico_self (hv_mem k)
    have hL_eq : C.toFields.left (v k) = signedLeft deltaZero H center m a (v k) := by rw [hC_eq]; rfl
    have hR_eq : C.toFields.right (v k) = signedRight deltaZero H center m b' (v k) := by rw [hC_eq]; rfl
    exact endpoint_deriv_chain hH_pos_S (fun _ => rfl) hH_jets (fun τ hτ x => (hCenterProp τ hτ).2 x)
      (hUD (Ico_subset_Icc_self hw)) hw.1 (hNJ_at (v k) hw) hL_eq hR_eq
      (fun y => by rw [hC_eq]; rfl) (hCut_all (v k) (Ico_subset_Icc_self hw)) hCutoff_pos
      (hLmin_pos.trans_le (hl_bounds (v k) hw).1) (fun y hy => (hBefore (v k) hw).2.2.1.1 y hy) hs
  have hCen_t : Tendsto (fun k => center (v k)) atTop (𝓝 (center t)) := by
    rw [← hcStar_eq]
    exact hCen_v
  obtain ⟨hDecT, hIncT⟩ := endpoint_deriv_signs
    (fun _ hw' => hUD hw') hH_jets (fun _ => rfl) (fun τ hτ => hH_pos_S τ hτ _) hmCont
    (fun τ hτ x => (hCenterProp τ hτ).2 x)
    hLmax_pos hLmin_pos hCt_in_Ioo ht hm_t_pos
    (fun w hw s hs hne => (hBefore w hw).1.2.1.uniqueMinimum w ⟨hw.1, le_rfl⟩ s hs hne)
    hv_mem hv_lim hCen_t hSigned_lower hSigned_abs_le hl_bounds hDerivChain
  refine ⟨ht, ⟨?_, ?_, ?_, ?_, ?_⟩, hExt_all, hCut_all⟩
  · intro r hr
    rcases lt_or_eq_of_le hr.2 with hrt | hrEq
    · exact (hBefore r ⟨hr.1, hrt⟩).1.2.1.interior r ⟨hr.1, le_rfl⟩
    · rw [hrEq]; exact hCt_in_Ioo
  · intro r hr s hs hne
    rcases lt_or_eq_of_le hr.2 with hrt | hrEq
    · exact (hBefore r ⟨hr.1, hrt⟩).1.2.1.uniqueMinimum r ⟨hr.1, le_rfl⟩ s hs hne
    · rw [hrEq] at hne ⊢; exact hUniqMinT s hs hne
  · intro r hr
    rcases lt_or_eq_of_le hr.2 with hrt | hrEq
    · exact (hBefore r ⟨hr.1, hrt⟩).1.2.1.nondegenerate r ⟨hr.1, le_rfl⟩
    · rw [hrEq]; exact hNondegT
  · intro r hr s hs
    rcases lt_or_eq_of_le hr.2 with hrt | hrEq
    · exact (hBefore r ⟨hr.1, hrt⟩).1.2.1.decreasing r ⟨hr.1, le_rfl⟩ s hs
    · rw [hrEq] at hs ⊢; exact hDecT s hs
  · intro r hr s hs
    rcases lt_or_eq_of_le hr.2 with hrt | hrEq
    · exact (hBefore r ⟨hr.1, hrt⟩).1.2.1.increasing r ⟨hr.1, le_rfl⟩ s hs
    · rw [hrEq] at hs ⊢; exact hIncT s hs

/-! ### Converting Proposition 8.1 improvements to strict continuation bounds -/

private theorem strict_bounds_of_improvements {s : ℝ} (setup : BootstrapSetup s)
    {L_per : ℝ} [Fact (0 < L_per)]
    {m₀ l₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_lt_c : m₀ < setup.c) (hl₀ : 0 < l₀)
    {T : WithTop ℝ} {h : ℝ → AddCircle (1 / setup.ε) → ℝ}
    {u : ℝ → Velocity (1 / setup.ε)} {π : ℝ → Pressure (1 / setup.ε)} {A Z : ℝ → ℝ → ℝ}
    {P : Parameters}
    (hP_eq : P = targets setup.ηp (setup.CF * (m₀ ^ 3 / l₀) ^ 2)
      (heightCoordinate deltaZero (setup.c / m₀)) setup.ζc setup.V xStarTarget setup.ε
      setup.B setup.K)
    (_hRed : VolumeLabelReduction (L := 1 / setup.ε) 1 1 (lifespan T) 0 h u π A Z)
    {C : AppF.Lemma05BootstrapFields.PhysicalFields L_per}
    (_hPeriodPer : L_per = volumePeriod h 0)
    (hE_eq : ∀ t ∈ lifespan T, ∀ x : AddCircle L_per, ∃ r : ℝ,
      C.toFields.e t x = labelError 1 1 h u π Z t r / labelHeight h Z t r)
    {t : ℝ} (ht : t ∈ lifespan T)
    (hClos : ClosureEstimates setup.C₅ setup.CR0 setup.ΨR setup.Cσ setup.ε
      (tension 1 1 h u π t) (labelHeight h Z t) (labelError 1 1 h u π Z t)
      (labelRemainder h u π Z t) (fun j => labelJet h Z t j))
    (hScImp : ScalarImprovement P C.toFields C.M₀ C.physicalM₁ t)
    (hImpB : ImprovedBounds P C.toFields t) :
    Bounds (· < ·) P C.toFields t := by
  subst hP_eq
  have hm₀_le_c : 1 ≤ setup.c / m₀ := (one_le_div hm₀).mpr hm₀_lt_c.le
  have hΛbar : 0 < heightCoordinate deltaZero (setup.c / m₀) := by
    rw [← heightCoordinate_one deltaZero]
    exact strictMonoOn_heightCoordinate two_lt_deltaZero (mem_Ici.mpr le_rfl) hm₀_le_c
      ((one_lt_div hm₀).mpr hm₀_lt_c)
  have hBudget : 0 < (setup.CF * (m₀ ^ 3 / l₀) ^ 2) / (2 * S08.BootstrapNeckDecay.gammaC) :=
    div_pos (mul_pos setup.hCF (pow_pos (div_pos (pow_pos hm₀ 3) hl₀) 2))
      (mul_pos (by norm_num) S08.BootstrapNeckDecay.gammaC_pos)
  have hΘ : theta < 1 := by
    unfold theta
    linarith only [S04.Prop02Selected.weight_spec.2.2.1]
  have he : ∀ x ∈ (univ : Set (AddCircle L_per)), |C.toFields.e t x| ≤ 1 / 400 := by
    intro x _
    obtain ⟨r, hr⟩ := hE_eq t ht x
    rw [hr]
    have hp := hClos.2.1 r
    exact hp.1.trans (hp.2.trans (by norm_num))
  have hSc : S08.BootstrapContinuationScalar.ScalarBounds (· < ·)
      (targets setup.ηp (setup.CF * (m₀ ^ 3 / l₀) ^ 2)
        (heightCoordinate deltaZero (setup.c / m₀)) setup.ζc setup.V xStarTarget setup.ε
        setup.B setup.K).ηp
      (targets setup.ηp (setup.CF * (m₀ ^ 3 / l₀) ^ 2)
        (heightCoordinate deltaZero (setup.c / m₀)) setup.ζc setup.V xStarTarget setup.ε
        setup.B setup.K).μ
      (targets setup.ηp (setup.CF * (m₀ ^ 3 / l₀) ^ 2)
        (heightCoordinate deltaZero (setup.c / m₀)) setup.ζc setup.V xStarTarget setup.ε
        setup.B setup.K).η₀
      (targets setup.ηp (setup.CF * (m₀ ^ 3 / l₀) ^ 2)
        (heightCoordinate deltaZero (setup.c / m₀)) setup.ζc setup.V xStarTarget setup.ε
        setup.B setup.K).εM
      (targets setup.ηp (setup.CF * (m₀ ^ 3 / l₀) ^ 2)
        (heightCoordinate deltaZero (setup.c / m₀)) setup.ζc setup.V xStarTarget setup.ε
        setup.B setup.K).κT
      (targets setup.ηp (setup.CF * (m₀ ^ 3 / l₀) ^ 2)
        (heightCoordinate deltaZero (setup.c / m₀)) setup.ζc setup.V xStarTarget setup.ε
        setup.B setup.K).γ₀
      (targets setup.ηp (setup.CF * (m₀ ^ 3 / l₀) ^ 2)
        (heightCoordinate deltaZero (setup.c / m₀)) setup.ζc setup.V xStarTarget setup.ε
        setup.B setup.K).a₀
      (targets setup.ηp (setup.CF * (m₀ ^ 3 / l₀) ^ 2)
        (heightCoordinate deltaZero (setup.c / m₀)) setup.ζc setup.V xStarTarget setup.ε
        setup.B setup.K).Λbar
      C.toFields.σ C.toFields.p C.toFields.e C.toFields.Λhat C.toFields.M₁ univ t :=
    strict_scalarBounds_of_improvement setup.hηp_mem.1 hBudget hΛbar hΘ
      hScImp.2.2.1 hScImp.1 he hScImp.2.1 hScImp.2.2.2.1
  have hV_pos : 0 < setup.V := by linarith only [setup.hV]
  have hxStar_pos : 0 < xStarTarget := by
    unfold xStarTarget S08.BootstrapCoreSources.target
    have hCurv : 0 ≤ S08.BootstrapCoreSources.selectedCurvature ^ 2 := sq_nonneg _
    have hRef : 0 ≤ S08.BootstrapCoreSources.selectedReferenceJetNorm :=
      S08.BootstrapCoreSources.selectedReferenceJetNorm_nonneg
    linarith only [hCurv, hRef]
  have hB_pos : 0 < setup.B := setup.hBd.trans_le setup.hB
  have hK_pos : 0 < setup.K := by
    have h := (AppF.Prop01Model.selectedInitialPairConstant_pos setup.hBd.le).le
    linarith only [setup.hK, h]
  refine ⟨hSc, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro y hy
    have h := hImpB.1 y hy
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  · intro j hj y hy hCut
    have h := hImpB.2.1 j hj y hy hCut
    have hOneLe : 1 ≤ labelBracket y := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg y])
    have hBr : 0 < labelBracket y ^ (1 - (j : ℝ)) :=
      Real.rpow_pos_of_pos (zero_lt_one.trans_le hOneLe) _
    have hPosTerm : 0 < setup.V * labelBracket y ^ (1 - (j : ℝ)) := mul_pos hV_pos hBr
    refine h.trans_lt ?_
    dsimp only [targets]
    linarith only [hPosTerm]
  · intro j hj z hz
    have h := hImpB.2.2.1 j hj z hz
    refine h.trans_lt ?_
    dsimp only [targets]
    linarith only [hxStar_pos]
  · intro j hj x
    have h := hImpB.2.2.2.1 j hj x
    have hPosTerm : 0 < setup.B * setup.ε ^ j := mul_pos hB_pos (pow_pos setup.hε j)
    refine h.trans_lt ?_
    dsimp only [targets]
    linarith only [hPosTerm]
  · intro x y
    have h := hImpB.2.2.2.2 x y
    have hK9 : kappa = (9 / 2 : ℝ) := by unfold kappa alphaStar; norm_num
    have hA1 : alphaStar = (1 / 2 : ℝ) := rfl
    rw [hK9, hA1] at h
    refine h.trans_lt ?_
    dsimp only [targets]
    linarith only [hK_pos]

/-! ### Complete global bootstrap closure on `[0, T)` -/

/-- Runs the global continuation on `[0, T)` from `initial_bootstrap_bounds`,
establishing strict bootstrap bounds, `ClosureEstimates`, `ScalarImprovement`,
`ImprovedBounds`, `AntitoneOn m (lifespan T)`, and the exterior height growth
`setup.c + (5 / 48) * t ≤ H t r` on the entire maximal lifespan `[0, T)`. -/
theorem bootstrap_closure_of_initial {s : ℝ} (setup : BootstrapSetup s)
    (hS07 : S07.Prop01Statement.statement) (hF5 : AppF.Lemma05Statement.statement)
    {f : @PeriodicSobolev (1 / setup.ε) s setup.factPeriod} (hf : f ∈ setup.U) :
    let _ : Fact (0 < 1 / setup.ε) := setup.factPeriod
    ∃ (p : PositiveInitialNeckClass (1 / setup.ε) s setup.c setup.κ
        (-((1 / setup.ε) / 2)) (-setup.b) (-setup.d) setup.d setup.b ((1 / setup.ε) / 2))
      (e : ℝ ≃o ℝ),
      p.val.val = f ∧
      InitialBounds (L₁ := 1) (modelScalarParameters _ weight_le) p e setup.ε setup.Bd setup.CF
        setup.cLambda setup.CLambda setup.bEnd setup.BEnd setup.ηp setup.stage setup.dStar ∧
      InitialBounds (L₁ := 1) (modelScalarParameters _ weight_le) p e setup.ε setup.Bd setup.CF
        setup.cLambda setup.CLambda setup.bEnd setup.BEnd setup.ηp
        (min setup.stage (Similarity.chiMin deltaZero * setup.c / 4))
        (min setup.dStar setup.dStarP2) ∧
      ∃ (T : WithTop ℝ) (h : ℝ → AddCircle (1 / setup.ε) → ℝ)
        (u : ℝ → Velocity (1 / setup.ε)) (π : ℝ → Pressure (1 / setup.ε))
        (A Z : ℝ → ℝ → ℝ) (hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u π A Z),
        (0 : WithTop ℝ) < T ∧
        S07.Prop01Statement.IsUniqueMaximalPositiveEvolution 1 1 S08.Prop01Bootstrap.alphaStar T
          p.val.val.continuousProfile h ∧
        ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun tz : ℝ × ℝ => liftCircle (1 / setup.ε) (h tz.1) tz.2)
          {tz : ℝ × ℝ | 0 < tz.1 ∧ (tz.1 : WithTop ℝ) < T} ∧
        S08.Prop01Statement.Evolution T p.val.val.continuousProfile h u π ∧
        ∃ (S : Setting (1 / setup.ε)),
          S.T = T ∧ S.ν = S08.Prop01Bootstrap.alphaStar ∧ S.h = h ∧ S.u = u ∧ S.π = π ∧
            S.A = A ∧ S.Z = Z ∧
          ∃ (origin a b' : ℝ) (center : ℝ → ℝ),
            origin = p.labelCentre - p.volumePeriod / 2 ∧
            a = p.labelLeft ∧ b' = p.labelRight ∧
            center 0 = p.labelCentre ∧
            labelHeight h Z 0 (center 0) = p.val.minHeight ∧
            curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center
              (minimumHeight h Z center) 0 =
              p.val.curvatureScale deltaZero two_lt_deltaZero ∧
            (∀ t ∈ lifespan T, center t ∈ Icc origin (origin + volumePeriod h 0) ∧
              ∀ x : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t x) ∧
            S08.Prop01Bootstrap.IsInitialSublevelNeck (labelHeight h Z 0) setup.c origin
              (volumePeriod h 0) a b' ∧
            let H := labelHeight h Z
            let m₀ := H 0 (center 0)
            let l₀ := curvatureLength deltaZero two_lt_deltaZero H center
              (minimumHeight h Z center) 0
            let P := targets setup.ηp (setup.CF * (m₀ ^ 3 / l₀) ^ 2)
              (heightCoordinate deltaZero (setup.c / m₀)) setup.ζc setup.V xStarTarget setup.ε
              setup.B setup.K
            let C := physicalFields hRed P (targets_delta _ _ _ _ _ _ _ _ _) a b' center
            (∀ t ∈ lifespan T,
              RegularNeck (Icc 0 t) H center a b' ∧
              (∀ r ∈ Icc 0 t, C.toFields.left r < -P.cutoff ∧ P.cutoff < C.toFields.right r) ∧
              Bounds (· < ·) P C.toFields t) ∧
            AntitoneOn (minimumHeight h Z center) (lifespan T) ∧
            (∀ t ∈ lifespan T, ∀ r ∈ Icc origin (origin + volumePeriod h 0),
              r ∉ Ioo a b' → setup.c + (5 / 48 : ℝ) * t ≤ H t r) ∧
            (∀ t ∈ lifespan T,
              ClosureEstimates setup.C₅ setup.CR0 setup.ΨR setup.Cσ setup.ε
                  (tension 1 1 h u π t) (H t) (labelError 1 1 h u π Z t)
                  (labelRemainder h u π Z t) (fun j => labelJet h Z t j) ∧
                ScalarImprovement P C.toFields C.M₀ C.physicalM₁ t ∧
                ImprovedBounds P C.toFields t) := by
  let _ : Fact (0 < 1 / setup.ε) := setup.factPeriod
  obtain ⟨p, e, hpf, hInit, hInitTight, T, h, u, π, A, Z, hRed, hT_pos, hMax, hSmooth, hEvo,
    S, hST, hSν, hSh, hSu, hSπ, hSA, hSZ, origin, a, b', center, hOr, ha, hb', hc0,
    hm₀_eq, hPer0, hl₀_eq, hCenterProp, hInitNeck, hReg0, hCutL, hCutMid, hCutR, hB0⟩ :=
    initial_bootstrap_bounds setup hS07 hF5 hf
  have hS_conc : AppF.Lemma05Statement.conclusion S := hF5 (div_pos zero_lt_one setup.hε) S
  have hS_pos : 0 < volumePeriod h 0 := hPer0 ▸ p.volumePeriod_pos
  let _ : Fact (0 < volumePeriod h 0) := ⟨hS_pos⟩
  have hm₀_cap : p.val.minHeight < chiMin deltaZero * setup.c / 4 :=
    hInitTight.stage_height.trans_le (min_le_right _ _)
  have hStageHeight : 8 < heightCoordinate deltaZero (setup.c / p.val.minHeight) :=
    (le_max_right _ _).trans_lt hInitTight.lower_endpoint
  have hOrigin_lt_a : origin < a := by
    rw [hOr, ha]
    have hGapL : p.labelCentre - p.volumePeriod / 8 < p.labelLeft := hInit.label_neck.1
    linarith only [hGapL, p.volumePeriod_pos]
  have hb_lt_end : b' < origin + volumePeriod h 0 := by
    rw [hOr, hb', hPer0]
    have hGapR : p.labelRight < p.labelCentre + p.volumePeriod / 8 := hInit.label_neck.2
    linarith only [hGapR, p.volumePeriod_pos]
  let H := labelHeight h Z
  let m := minimumHeight h Z center
  let m₀ := H 0 (center 0)
  let l₀ := curvatureLength deltaZero two_lt_deltaZero H center m 0
  let Λbar := heightCoordinate deltaZero (setup.c / m₀)
  let P := targets setup.ηp (setup.CF * (m₀ ^ 3 / l₀) ^ 2) Λbar setup.ζc setup.V xStarTarget setup.ε
    setup.B setup.K
  let C := physicalFields hRed P (targets_delta _ _ _ _ _ _ _ _ _) a b' center
  have h0T : (0 : ℝ) ∈ lifespan T := ⟨le_rfl, hT_pos⟩
  have hm₀_pos : 0 < m₀ := by
    dsimp only [m₀, H]
    rw [hm₀_eq]
    exact p.val.minHeight_pos
  have hl₀_pos : 0 < l₀ := by
    dsimp only [l₀, H, m]
    rw [hl₀_eq]
    exact p.val.curvatureScale_pos setup.hκ deltaZero two_lt_deltaZero
  have hm₀_lt_c : m₀ < setup.c := by
    change labelHeight h Z 0 (center 0) = _ at hm₀_eq
    change H 0 (center 0) < setup.c
    rw [show H 0 (center 0) = labelHeight h Z 0 (center 0) from rfl, hm₀_eq]
    have hChi : chiMin deltaZero < 1 := by
      unfold chiMin
      exact (div_lt_one (by linarith only [two_lt_deltaZero])).mpr (by linarith only [two_lt_deltaZero])
    linarith only [hm₀_cap, mul_le_of_le_one_left setup.hc.le hChi.le, setup.hc]
  let Regular (t : ℝ) : Prop :=
    t ∈ lifespan T ∧ RegularNeck (Icc 0 t) H center a b' ∧
      (∀ r ∈ Icc 0 t, ∀ r' ∈ Icc origin (origin + volumePeriod h 0), r' ∉ Ioo a b' →
        H r (center r) < H r r') ∧
      (∀ r ∈ Icc 0 t, C.toFields.left r < -P.cutoff ∧ P.cutoff < C.toFields.right r)
  have hPeriod : AppF.Lemma05BootstrapFields.PeriodContinuity P C (lifespan T) := by
    have hp := hS_conc.periodContinuity P setup.hε (targets_delta _ _ _ _ _ _ _ _ _) a b' center
    cases hST; cases hSh; cases hSu; cases hSπ; cases hSZ
    exact hp
  have hInit_ext : ∀ r' ∈ Icc origin (origin + volumePeriod h 0), r' ∉ Ioo a b' →
      setup.c ≤ H 0 r' := by
    intro r' hr' hr'Out
    by_cases haEq : r' = a
    · rw [haEq]; exact hInitNeck.leftEnd.ge
    · by_cases hbEq : r' = b'
      · rw [hbEq]; exact hInitNeck.rightEnd.ge
      · refine hInitNeck.outside r' ⟨hr', fun hIcc => ?_⟩
        rcases eq_or_lt_of_le hIcc.1 with h1 | h1
        · exact haEq h1.symm
        · rcases eq_or_lt_of_le hIcc.2 with h2 | h2
          · exact hbEq h2
          · exact hr'Out ⟨h1, h2⟩
  have hReg_init : Regular 0 := by
    refine ⟨h0T, hReg0, ?_, ?_⟩
    · intro r hr r' hr' hr'Out
      have hr0 : r = 0 := le_antisymm hr.2 hr.1
      subst hr0
      change m₀ < H 0 r'
      exact hm₀_lt_c.trans_le (hInit_ext r' hr' hr'Out)
    · intro r hr
      have hr0 : r = 0 := le_antisymm hr.2 hr.1
      subst hr0
      exact ⟨hCutL, hCutR⟩
  have hWeak_of_strict : ∀ {t : ℝ}, Bounds (· < ·) P C.toFields t →
      Bounds (· ≤ ·) P C.toFields t := fun hb =>
    ⟨⟨hb.1.1.le, fun x hx => (hb.1.2.1 x hx).le, hb.1.2.2.1.le, hb.1.2.2.2.le⟩,
      ⟨fun y hy => ⟨(hb.2.1.1 y hy).1.le, (hb.2.1.1 y hy).2.le⟩,
        fun j hj y hy hCut => (hb.2.1.2.1 j hj y hy hCut).le,
        fun j hj z hz => (hb.2.1.2.2 j hj z hz).le⟩,
      fun j hj s => (hb.2.2.1 j hj s).le,
      fun x y => (hb.2.2.2 x y).le⟩
  have hE_eq : ∀ t ∈ lifespan T, ∀ x : AddCircle (volumePeriod h 0), ∃ r : ℝ,
      C.toFields.e t x = labelError 1 1 h u π Z t r / labelHeight h Z t r := by
    intro t ht x
    obtain ⟨r, rfl⟩ := Quotient.exists_rep x
    refine ⟨r, ?_⟩
    change circleField (labelError 1 1 h u π Z) _ t (r : AddCircle (volumePeriod h 0)) /
      circleField H _ t (r : AddCircle (volumePeriod h 0)) = _
    rw [circleField_coe _ _ ht, circleField_coe _ _ ht]
  have hStep : ∀ t ∈ lifespan T, RegularNeck (Icc 0 t) H center a b' →
      (∀ u ∈ Icc 0 t, Bounds (· ≤ ·) P C.toFields u) →
      ClosureEstimates setup.C₅ setup.CR0 setup.ΨR setup.Cσ setup.ε
          (tension 1 1 h u π t) (H t) (labelError 1 1 h u π Z t)
          (labelRemainder h u π Z t) (fun j => labelJet h Z t j) ∧
        ScalarImprovement P C.toFields C.M₀ C.physicalM₁ t ∧
        ImprovedBounds P C.toFields t := fun t ht hRegT hBounds =>
    setup.hS08_step p e hInit T h u π hEvo A Z hRed origin a b' center hInitNeck t ht hRegT
      hBounds t ⟨ht.1, le_rfl⟩
  have hAll : ∀ t ∈ lifespan T, Regular t ∧ Bounds (· < ·) P C.toFields t := by
    refine continuation_of_prefixContinuity P C ⟨hReg_init, hB0⟩ ?_ ?_ ?_ setup.hζc.le ?_ ?_
    · intro t ht ht_pos hBefore
      exact regular_recover_at_endpoint setup hStageHeight hm₀_cap hRed hS_pos S hST hSh hSu hSπ
        hSZ hS_conc hOrigin_lt_a hb_lt_end hInitNeck hm₀_eq hCenterProp ht ht_pos rfl hBefore
    · intro t ht hReg
      have hCenterPropS : ∀ t ∈ lifespan S.T, center t ∈ Icc origin (origin + volumePeriod S.h 0) ∧
          ∀ s, labelHeight S.h S.Z t (center t) ≤ labelHeight S.h S.Z t s := by
        simpa only [hST, hSh, hSZ] using hCenterProp
      have hRegS : RegularNeck (Icc 0 t) (labelHeight S.h S.Z) center a b' := by
        simpa only [hSh, hSZ] using hReg.2.1
      have hExtS : ∀ u ∈ Icc 0 t, ∀ s ∈ Icc origin (origin + volumePeriod S.h 0), s ∉ Ioo a b' →
          labelHeight S.h S.Z u (center u) < labelHeight S.h S.Z u s := by
        simpa only [hSh, hSZ] using hReg.2.2.1
      have hCutS : ∀ u ∈ Icc 0 t,
          (physicalFields S.hRed P (targets_delta _ _ _ _ _ _ _ _ _) a b' center).toFields.left u <
            -P.cutoff ∧
          P.cutoff < (physicalFields S.hRed P (targets_delta _ _ _ _ _ _ _ _ _) a b' center).toFields.right u := by
        have := hReg.2.2.2
        cases hST; cases hSh; cases hSu; cases hSπ; cases hSZ
        exact this
      have hLoc := regularNeck_local_open hS_conc (targets_delta _ _ _ _ _ _ _ _ _) hInitNeck.order
        (by simpa only [hSh] using hInitNeck.inLift) hCenterPropS (by simpa only [hST] using ht)
        hRegS hExtS hCutS
      cases hST; cases hSh; cases hSu; cases hSπ; cases hSZ
      exact hLoc
    · intro t hReg
      exact ⟨(hReg.2.2.2 t ⟨hReg.1.1, le_rfl⟩).1.le, hCutMid,
        (hReg.2.2.2 t ⟨hReg.1.1, le_rfl⟩).2.le⟩
    · intro b hb hRegB
      have hFix : AppF.Lemma05BootstrapFields.FixedCylinderData (lifespan T) h u π := by
        have hF := hS_conc.fixedCylinder
        cases hST; cases hSh; cases hSu; cases hSπ
        exact hF
      refine AppF.Lemma05BootstrapFields.prefixContinuity_physicalFields hRed
        hFix (targets_delta _ _ _ _ _ _ _ _ _) hInitNeck.order hb
        hInitNeck.inLift (fun τ hτ s => (hCenterProp τ hτ).2 s) hPeriod ?_
        (fun τ hτ => ⟨(hRegB.2.2.2 τ hτ).1.le, hCutMid, (hRegB.2.2.2 τ hτ).2.le⟩) setup.hζc.le
      refine ⟨hRegB.2.1.interior, ?_, hRegB.2.1.nondegenerate, ?_⟩
      · intro τ hτ r hrK hne
        by_cases hrIoo : r ∈ Ioo a b'
        · exact hRegB.2.1.uniqueMinimum τ hτ r (Ioo_subset_Icc_self hrIoo) hne
        · exact hRegB.2.2.1 τ hτ r hrK hrIoo
      · intro τ hτ r hr hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hRegB.2.1.decreasing τ hτ r ⟨hr.1, hlt⟩).ne
        · exact (hRegB.2.1.increasing τ hτ r ⟨hgt, hr.2⟩).ne'
    · intro t ht _ hBefore
      obtain ⟨hClos, hScImp, hImpB⟩ := hStep t ht (hBefore t ⟨ht.1, le_rfl⟩).1.2.1
        (fun w hw => (hBefore w hw).2)
      exact strict_bounds_of_improvements setup hm₀_pos hm₀_lt_c hl₀_pos rfl hRed rfl hE_eq ht
        hClos hScImp hImpB
  have hExt_all : ∀ t ∈ lifespan T, ∀ r ∈ Icc origin (origin + volumePeriod h 0),
      r ∉ Ioo a b' → setup.c + (5 / 48 : ℝ) * t ≤ H t r := by
    intro t ht r hr hrOut
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa only [mul_zero, add_zero] using hInit_ext r hr hrOut
    · have hPref := prefix_global_minimum_and_exterior setup hm₀_cap hRed hS_pos S hST hSh hSu
        hSπ hSZ hS_conc hOrigin_lt_a hb_lt_end hInitNeck hm₀_eq hCenterProp ht ht_pos
        (hAll t ht).1.2.1 fun w hw => hWeak_of_strict
          (hAll w ⟨hw.1, (WithTop.coe_le_coe.mpr hw.2).trans_lt ht.2⟩).2
      exact hPref.2 t ⟨ht_pos.le, le_rfl⟩ r hr hrOut
  have hAnti : AntitoneOn m (lifespan T) := by
    intro t₁ ht₁ t₂ ht₂ h12
    rcases eq_or_lt_of_le ht₂.1 with rfl | ht₂_pos
    · have h10 : t₁ = 0 := le_antisymm h12 ht₁.1
      rw [h10]
    · have hPref := prefix_global_minimum_and_exterior setup hm₀_cap hRed hS_pos S hST hSh hSu
        hSπ hSZ hS_conc hOrigin_lt_a hb_lt_end hInitNeck hm₀_eq hCenterProp ht₂ ht₂_pos
        (hAll t₂ ht₂).1.2.1 fun w hw => hWeak_of_strict
          (hAll w ⟨hw.1, (WithTop.coe_le_coe.mpr hw.2).trans_lt ht₂.2⟩).2
      exact hPref.1 ⟨ht₁.1, h12⟩ ⟨ht₂_pos.le, le_rfl⟩ h12
  refine ⟨p, e, hpf, hInit, hInitTight, T, h, u, π, A, Z, hRed, hT_pos, hMax, hSmooth, hEvo,
    S, hST, hSν, hSh, hSu, hSπ, hSA, hSZ, origin, a, b', center, hOr, ha, hb', hc0,
    hm₀_eq, hl₀_eq, hCenterProp, hInitNeck,
    (fun t ht => ⟨(hAll t ht).1.2.1, (hAll t ht).1.2.2.2, (hAll t ht).2⟩),
    hAnti, hExt_all,
    (fun t ht => hStep t ht (hAll t ht).1.2.1 fun w hw => hWeak_of_strict
      (hAll w ⟨hw.1, (WithTop.coe_le_coe.mpr hw.2).trans_lt ht.2⟩).2)⟩

end DropFormation.Manuscript.S01.Theorem01Bootstrap