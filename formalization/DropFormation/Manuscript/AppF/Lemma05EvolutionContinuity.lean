import DropFormation.Manuscript.AppF.Lemma05BootstrapClock
import DropFormation.Manuscript.AppF.Lemma05BootstrapFields
import DropFormation.Manuscript.AppF.Lemma05BootstrapMinimum
import DropFormation.Manuscript.AppF.Lemma05BootstrapModulation
import DropFormation.Manuscript.AppF.Lemma05BootstrapNeck
import DropFormation.Manuscript.AppF.Lemma05ChartTime
import DropFormation.Manuscript.AppF.Lemma05InitialLength
import DropFormation.Manuscript.AppF.Lemma05InitialMinimum
import DropFormation.Manuscript.AppF.Lemma05LabelJets
import DropFormation.Manuscript.AppF.Lemma05LabelSpaceNorm
import DropFormation.Manuscript.AppF.Lemma05MeanVelocityJets
import DropFormation.Manuscript.AppF.Lemma05OneSided
import DropFormation.Manuscript.AppF.Lemma05Statement

/-!
# Time continuity, minimizer persistence, and prefix regularity for Lemma F.5

From `Setting L` and `FixedCylinderData`, this file establishes the remaining fields of
`AppF.Lemma05Statement.conclusion`:
1. `evolution_height_time_jets` (`C¹`-in-time spatial jet continuity of `labelHeight`);
2. `evolution_persistence` (`MinimumPersistence` at any isolated interior neck minimum);
3. `evolution_prefixConclusion` (`PrefixConclusion` on `[0, tb]`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace DropFormation.Manuscript.AppF.Lemma05EvolutionContinuity

open ContinuousLinearMap Filter Metric Set
open scoped ContDiff Topology

open DropFormation
open DropFormation.Manuscript.AppF.Lemma05BootstrapClock
open DropFormation.Manuscript.AppF.Lemma05BootstrapFields
open DropFormation.Manuscript.AppF.Lemma05BootstrapMinimum
open DropFormation.Manuscript.AppF.Lemma05BootstrapModulation
open DropFormation.Manuscript.AppF.Lemma05BootstrapNeck
open DropFormation.Manuscript.AppF.Lemma05BootstrapPeriod
open DropFormation.Manuscript.AppF.Lemma05ChartTime
open DropFormation.Manuscript.AppF.Lemma05LabelJets
open DropFormation.Manuscript.AppF.Lemma05LabelSpaceNorm
open DropFormation.Manuscript.AppF.Lemma05MeanVelocityJets
open DropFormation.Manuscript.AppF.Lemma05Minimizer
open DropFormation.Manuscript.AppF.Lemma05MixedTime
open DropFormation.Manuscript.AppF.Lemma05SpatialJets
open DropFormation.Manuscript.AppF.Lemma05Statement
open DropFormation.Manuscript.S02.Prop01 (flux meanVelocity sectionError tension)
open DropFormation.Manuscript.S08
open DropFormation.Manuscript.S08.BootstrapContinuation
open DropFormation.Manuscript.S08.BootstrapContinuationAssembly
open DropFormation.Manuscript.S08.BootstrapContinuationNeck
open DropFormation.Manuscript.S08.BootstrapContinuationPair
open DropFormation.Manuscript.S08.BootstrapContinuationPeriod
open DropFormation.Manuscript.S08.BootstrapContinuationScalar
open DropFormation.Manuscript.S08.TerminalMass (logarithmicTime)

noncomputable section

section BasicEvolution

theorem fact_volumePeriod_pos {L : ℝ} [Fact (0 < L)]
    (S : AppF.Lemma05Statement.Setting L) :
    Fact (0 < volumePeriod S.h 0) := by
  obtain ⟨valuesHi, _, _, _, _, _, hHiEq, _⟩ := S.regularity
  have h0 : (0 : ℝ) ∈ lifespan S.T := ⟨le_rfl, S.T_pos⟩
  have hCont0 : Continuous (liftCircle L (S.h 0)) := by
    have hEq : (fun z => (valuesHi 0 : AddCircle L → ℝ) z) = S.h 0 := (hHiEq 0 h0).1
    have hC : Continuous (liftCircle L (valuesHi 0 : AddCircle L → ℝ)) :=
      (valuesHi 0).val.property.1.continuous
    simpa only [liftCircle, hEq] using hC
  exact ⟨volumePeriod_pos Fact.out hCont0 (S.positive 0 h0)⟩

private theorem ordConnected_lifespan (T : WithTop ℝ) : (lifespan T).OrdConnected := by
  refine ⟨fun x hx y hy z hz => ?_⟩
  exact ⟨hx.1.trans hz.1, (WithTop.coe_le_coe.mpr hz.2).trans_lt hy.2⟩

private theorem mem_nhds_lifespan_of_pos {T : WithTop ℝ} {t : ℝ}
    (ht : t ∈ lifespan T) (htPos : 0 < t) : lifespan T ∈ 𝓝 t := by
  cases hT : T with
  | top =>
    exact Filter.mem_of_superset (Ioi_mem_nhds htPos) fun _ hu =>
      ⟨hu.le, WithTop.coe_lt_top _⟩
  | coe r =>
    have htr : t < r := WithTop.coe_lt_coe.mp (hT ▸ ht.2)
    exact Filter.mem_of_superset (Ioo_mem_nhds htPos htr) fun _ hu =>
      ⟨hu.1.le, WithTop.coe_lt_coe.mpr hu.2⟩

private theorem labelEvolution_of_fixedCylinder {L : ℝ} [Fact (0 < L)]
    (S : AppF.Lemma05Statement.Setting L)
    (hFix : FixedCylinderData (lifespan S.T) S.h S.u S.π) :
    let D := lifespan S.T
    let H := labelHeight S.h S.Z
    let Ht := fun t s => 1 / 6 * (1 - (tension 1 1 S.h S.u S.π t -
      labelError 1 1 S.h S.u S.π S.Z t s) / H t s)
    JointSpatialJets 11 (fun (t : D) s => S.Z s t.1) ∧
      JointSpatialJets 10 (fun (t : D) => H t.1) ∧
      JointSpatialJets 8 (fun (t : D) => Ht t.1) ∧
      ∀ (t : D) (s : ℝ), HasDerivWithinAt (fun τ => H τ s) (Ht t.1 s) D t.1 := by
  let D := lifespan S.T
  have hLab := physicalLabelJets S.hRed hFix
  have hMV : JointSpatialJets 9 (fun (t : D) z =>
      meanVelocity (fun x τ => liftCircle L (S.h τ) x) (flux S.h S.u) z t.1) :=
    meanVelocity_jets S.positive (fun t ht => (S.stokes t ht).axisymmetric) hFix.velocityJets
  obtain ⟨hZ, hH, _, _, hHt, hDeriv⟩ :=
    labelEvolution_jets S.hRed zero_lt_one S.positive hFix.heightJets hMV hLab.1
  let Ht := fun t s => 1 / 6 * (1 - (tension 1 1 S.h S.u S.π t -
    labelError 1 1 S.h S.u S.π S.Z t s) / labelHeight S.h S.Z t s)
  have hHtEq :
      (fun (t : D) s => 1 / (6 * 1 : ℝ) * (1 - (tension 1 1 S.h S.u S.π t.1 -
        (fun (t : D) s => sectionError 1 1 S.h S.u S.π (S.Z s t.1) t.1) t s) /
        (1 * (fun (t : D) s => liftCircle L (S.h t.1) (S.Z s t.1)) t s))) =
      fun (t : D) s => Ht t.1 s := by
    funext t s
    dsimp only [Ht, labelError, labelHeight]
    simp only [mul_one, one_mul]
  rw [hHtEq] at hHt hDeriv
  exact ⟨hZ, hH, hHt, fun t s => (hDeriv t s).2⟩

theorem evolution_height_time_jets {L : ℝ} [Fact (0 < L)]
    (S : AppF.Lemma05Statement.Setting L)
    (hFix : FixedCylinderData (lifespan S.T) S.h S.u S.π) :
    ∀ n ≤ 8, ∀ a b : ℝ, a ≤ b →
      let H := labelHeight S.h S.Z
      let Ht := fun t s => 1 / 6 * (1 - (tension 1 1 S.h S.u S.π t -
        labelError 1 1 S.h S.u S.π S.Z t s) / H t s)
      ∃ f g : ℝ → C(Icc a b, ℝ),
        ContinuousOn f (lifespan S.T) ∧
        ContinuousOn g (lifespan S.T) ∧
        (∀ t ∈ lifespan S.T, ∀ s : Icc a b,
          (f t) s = iteratedDeriv n (H t) s.1 ∧ (g t) s = iteratedDeriv n (Ht t) s.1) ∧
        ∀ t ∈ lifespan S.T, HasDerivWithinAt f (g t) (lifespan S.T) t := by
  intro n hn a b _
  obtain ⟨_, hH, hHt, hTime⟩ := labelEvolution_of_fixedCylinder S hFix
  exact exists_timeDerivative_restricted_spatialJet (K := Icc a b)
    (ordConnected_lifespan S.T) (hH.of_le (by omega)) (hHt.of_le hn)
    (fun t ht x => hTime ⟨t, ht⟩ x)

end BasicEvolution

section DifferentialHelpers

private theorem tendstoUniformlyOn_of_joint_continuous
    {times K : Set ℝ} {H : ℝ → ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ times) (hK : IsCompact K)
    (hJoint : Continuous (fun p : times × ℝ => H p.1.1 p.2)) :
    TendstoUniformlyOn H (H t₀) (𝓝[times] t₀) K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let F : ℝ → ℝ → ℝ := fun u s => |H t₀ s - H u s| - ε
  have hContF : ∀ s ∈ K, ContinuousWithinAt (fun z : ℝ × ℝ => F z.1 z.2) (times ×ˢ K) (t₀, s) := by
    intro s hs
    have hOn : ContinuousOn (fun z : ℝ × ℝ => F z.1 z.2) (times ×ˢ K) := by
      refine continuousOn_iff_continuous_domRestrict.mpr ?_
      change Continuous (fun z : (times ×ˢ K : Set (ℝ × ℝ)) => |H t₀ z.1.2 - H z.1.1 z.1.2| - ε)
      have hH0 : Continuous (fun z : (times ×ˢ K : Set (ℝ × ℝ)) => H t₀ z.1.2) :=
        hJoint.comp ((continuous_const (y := (⟨t₀, ht₀⟩ : times))).prodMk
          (continuous_snd.comp continuous_subtype_val))
      have hH1 : Continuous (fun z : (times ×ˢ K : Set (ℝ × ℝ)) => H z.1.1 z.1.2) :=
        hJoint.comp ((Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val)
          fun z => z.2.1).prodMk (continuous_snd.comp continuous_subtype_val))
      exact ((hH0.sub hH1).abs).sub continuous_const
    exact hOn (t₀, s) ⟨ht₀, hs⟩
  have hNeg : ∀ s ∈ K, F t₀ s < 0 := fun s _ => by
    dsimp [F]; rw [sub_self, abs_zero]; linarith
  have hEv := eventually_all_lt_of_compact ht₀ hK hContF hNeg
  filter_upwards [hEv] with u hu s hs
  rw [Real.dist_eq]
  linarith [hu s hs]

private theorem hasFDerivWithinAt_iteratedDeriv_of_partial
    {D : Set ℝ} (hD : D.OrdConnected)
    {H Gt : ℝ → ℝ → ℝ} {n : ℕ}
    (hH : JointSpatialJets (n + 1) (fun (t : D) => H t.1))
    (hGt : JointSpatialJets n (fun (t : D) => Gt t.1))
    (hTime : ∀ t ∈ D, ∀ x, HasDerivWithinAt (fun u => H u x) (Gt t x) D t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ D) (s₀ : ℝ) :
    let F : ℝ × ℝ → ℝ := fun p => iteratedDeriv n (H p.1) p.2
    let Dt : ℝ := iteratedDeriv n (Gt t₀) s₀
    let Ds : ℝ := iteratedDeriv (n + 1) (H t₀) s₀
    HasFDerivWithinAt F
      (Dt • ContinuousLinearMap.fst ℝ ℝ ℝ + Ds • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (D ×ˢ univ) (t₀, s₀) := by
  intro F Dt Ds
  let gt : ℝ → ℝ → ℝ := fun t s => iteratedDeriv n (Gt t) s
  have hGtCont : Continuous (fun p : D × ℝ => gt p.1.1 p.2) := hGt.joint n le_rfl
  have hDerivT : ∀ (t : D) (x : ℝ), HasDerivWithinAt (fun u => F (u, x)) (gt t.1 x) D t.1 :=
    hasDerivWithinAt_iteratedDeriv_of_timeDerivative hD (hH.of_le (Nat.le_succ n)) hGt hTime
  have hDerivS : HasDerivAt (fun x => F (t₀, x)) Ds s₀ := by
    have hCD : ContDiff ℝ (n + 1) (H t₀) := hH.slices ⟨t₀, ht₀⟩
    have hDiff : Differentiable ℝ (iteratedDeriv n (H t₀)) :=
      hCD.differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n)
    simpa only [F, Ds, iteratedDeriv_succ] using (hDiff s₀).hasDerivAt
  rw [hasFDerivWithinAt_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hε4 : 0 < ε / 4 := by linarith
  have hGtAt : ContinuousWithinAt (fun p : ℝ × ℝ => gt p.1 p.2) (D ×ˢ univ) (t₀, s₀) := by
    have hOn : ContinuousOn (fun p : ℝ × ℝ => gt p.1 p.2) (D ×ˢ univ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hGtCont.comp ((Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val)
        fun p => p.2.1).prodMk (continuous_snd.comp continuous_subtype_val))
    exact hOn (t₀, s₀) ⟨ht₀, mem_univ _⟩
  obtain ⟨U₁, hU₁, hGtSub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (hGtAt.tendsto (Metric.ball_mem_nhds Dt hε4))
  obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨δ₂, hδ₂, hDsNear⟩ := Metric.mem_nhds_iff.mp
    ((hasDerivAt_iff_tendsto.mp hDerivS) (Metric.ball_mem_nhds (0 : ℝ) hε4))
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Metric.ball (t₀, s₀) (min δ₁ δ₂), Metric.ball_mem_nhds (t₀, s₀) (lt_min hδ₁ hδ₂), ?_⟩
  rintro p ⟨hpDist, hpMem⟩
  rw [Metric.mem_ball] at hpDist
  have hGtNear : ∀ q ∈ D ×ˢ (univ : Set ℝ), dist q (t₀, s₀) < δ₁ → dist (gt q.1 q.2) Dt < ε / 4 :=
    fun q hqM hqD => hGtSub ⟨hB₁ hqD, hqM⟩
  have htMem : p.1 ∈ D := hpMem.1
  have hSeg : ∀ u ∈ uIcc t₀ p.1, u ∈ D := fun u hu => hD.uIcc_subset ht₀ htMem hu
  have hBoundSeg : ∀ u ∈ uIcc t₀ p.1, ‖gt u p.2 - Dt‖ ≤ ε / 4 := by
    intro u hu
    have hDistU : dist (u, p.2) (t₀, s₀) < δ₁ := by
      have hU : dist u t₀ ≤ dist p.1 t₀ := by
        rw [Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
        rcases le_total t₀ p.1 with htp | hpt
        · rw [uIcc_of_le htp] at hu
          rw [abs_of_nonneg (sub_nonneg.mpr htp)]
          constructor <;> linarith [hu.1, hu.2]
        · rw [uIcc_comm, uIcc_of_le hpt] at hu
          rw [abs_of_nonpos (sub_nonpos.mpr hpt)]
          constructor <;> linarith [hu.1, hu.2]
      rw [Prod.dist_eq]
      exact max_lt (hU.trans_lt ((le_max_left (dist p.1 t₀) (dist p.2 s₀)).trans_lt
          (hpDist.trans_le (min_le_left _ _))))
        ((le_max_right (dist p.1 t₀) (dist p.2 s₀)).trans_lt (hpDist.trans_le (min_le_left _ _)))
    exact (hGtNear (u, p.2) ⟨hSeg u hu, mem_univ _⟩ hDistU).le
  have hMVT := (convex_uIcc t₀ p.1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => F (u, p.2) - Dt * u) (f' := fun u => gt u p.2 - Dt)
    (fun u hu => ((hDerivT ⟨u, hSeg u hu⟩ p.2).mono (fun _ hv => hSeg _ hv)).sub
      (((hasDerivWithinAt_id u (uIcc t₀ p.1)).const_mul Dt).congr_deriv (mul_one Dt)))
    hBoundSeg left_mem_uIcc right_mem_uIcc
  have hFirst : |F (p.1, p.2) - F (t₀, p.2) - Dt * (p.1 - t₀)| ≤ ε / 4 * ‖p - (t₀, s₀)‖ := by
    have hEq1 : (F (p.1, p.2) - Dt * p.1) - (F (t₀, p.2) - Dt * t₀) =
        F (p.1, p.2) - F (t₀, p.2) - Dt * (p.1 - t₀) := by ring
    rw [Real.norm_eq_abs, hEq1] at hMVT
    have hNorm1 : ‖p.1 - t₀‖ ≤ ‖p - (t₀, s₀)‖ := norm_fst_le (p - (t₀, s₀))
    rw [Real.norm_eq_abs] at hNorm1
    exact hMVT.trans (mul_le_mul_of_nonneg_left hNorm1 hε4.le)
  have hSecond : |F (t₀, p.2) - F (t₀, s₀) - Ds * (p.2 - s₀)| ≤ ε / 4 * ‖p - (t₀, s₀)‖ := by
    by_cases hps : p.2 = s₀
    · simp [hps]; positivity
    · have hDistS : dist p.2 s₀ < δ₂ :=
        (le_max_right (dist p.1 t₀) (dist p.2 s₀)).trans_lt (hpDist.trans_le (min_le_right _ _))
      have hQ : dist (‖p.2 - s₀‖⁻¹ * ‖F (t₀, p.2) - F (t₀, s₀) - (p.2 - s₀) • Ds‖) 0 < ε / 4 :=
        hDsNear hDistS
      have hPos : 0 < ‖p.2 - s₀‖ := norm_sub_pos_iff.mpr hps
      have hS1 : |F (t₀, p.2) - F (t₀, s₀) - Ds * (p.2 - s₀)| ≤ ε / 4 * ‖p.2 - s₀‖ := by
        have hS0 : ‖p.2 - s₀‖⁻¹ * ‖F (t₀, p.2) - F (t₀, s₀) - (p.2 - s₀) • Ds‖ ≤ ε / 4 := by
          simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity :
            0 ≤ ‖p.2 - s₀‖⁻¹ * ‖F (t₀, p.2) - F (t₀, s₀) - (p.2 - s₀) • Ds‖)] using hQ.le
        rw [smul_eq_mul, mul_comm (p.2 - s₀) Ds, Real.norm_eq_abs] at hS0
        calc |F (t₀, p.2) - F (t₀, s₀) - Ds * (p.2 - s₀)|
            ≤ ‖p.2 - s₀‖ * (ε / 4) := (inv_mul_le_iff₀ hPos).mp hS0
          _ = ε / 4 * ‖p.2 - s₀‖ := mul_comm _ _
      exact hS1.trans (mul_le_mul_of_nonneg_left (norm_snd_le (p - (t₀, s₀))) hε4.le)
  have hLinEq :
      F p - F (t₀, s₀) - (Dt • ContinuousLinearMap.fst ℝ ℝ ℝ + Ds • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (p - (t₀, s₀)) =
      (F (p.1, p.2) - F (t₀, p.2) - Dt * (p.1 - t₀)) +
        (F (t₀, p.2) - F (t₀, s₀) - Ds * (p.2 - s₀)) := by
    have hApply :
        (Dt • ContinuousLinearMap.fst ℝ ℝ ℝ + Ds • ContinuousLinearMap.snd ℝ ℝ ℝ) (p - (t₀, s₀)) =
          Dt * (p.1 - t₀) + Ds * (p.2 - s₀) := by
      simp [smul_eq_mul]
    rw [hApply]
    ring
  change dist (‖p - (t₀, s₀)‖⁻¹ * ‖F p - F (t₀, s₀) -
    (Dt • ContinuousLinearMap.fst ℝ ℝ ℝ + Ds • ContinuousLinearMap.snd ℝ ℝ ℝ) (p - (t₀, s₀))‖) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  rw [Real.norm_eq_abs, hLinEq]
  have hSum : |(F (p.1, p.2) - F (t₀, p.2) - Dt * (p.1 - t₀)) +
        (F (t₀, p.2) - F (t₀, s₀) - Ds * (p.2 - s₀))| ≤ ε / 2 * ‖p - (t₀, s₀)‖ := by
    calc |(F (p.1, p.2) - F (t₀, p.2) - Dt * (p.1 - t₀)) +
            (F (t₀, p.2) - F (t₀, s₀) - Ds * (p.2 - s₀))|
        ≤ |F (p.1, p.2) - F (t₀, p.2) - Dt * (p.1 - t₀)| +
            |F (t₀, p.2) - F (t₀, s₀) - Ds * (p.2 - s₀)| := abs_add_le _ _
      _ ≤ ε / 4 * ‖p - (t₀, s₀)‖ + ε / 4 * ‖p - (t₀, s₀)‖ := add_le_add hFirst hSecond
      _ = ε / 2 * ‖p - (t₀, s₀)‖ := by ring
  by_cases hp0 : p = (t₀, s₀)
  · simp [hp0, hε]
  · have hpPos : 0 < ‖p - (t₀, s₀)‖ := norm_sub_pos_iff.mpr hp0
    calc ‖p - (t₀, s₀)‖⁻¹ *
          |(F (p.1, p.2) - F (t₀, p.2) - Dt * (p.1 - t₀)) +
            (F (t₀, p.2) - F (t₀, s₀) - Ds * (p.2 - s₀))|
        ≤ ‖p - (t₀, s₀)‖⁻¹ * (ε / 2 * ‖p - (t₀, s₀)‖) :=
          mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr hpPos.le)
      _ = ε / 2 := by rw [← mul_assoc, mul_comm (‖p - (t₀, s₀)‖⁻¹) (ε / 2), mul_assoc,
          inv_mul_cancel₀ hpPos.ne', mul_one]
      _ < ε := half_lt_self hε

private theorem contDiffAt_one_of_continuousOn_hasDerivAt {f g : ℝ → ℝ} {u : Set ℝ} {t₀ : ℝ}
    (hu : u ∈ 𝓝 t₀) (hg : ContinuousOn g u) (hf : ∀ t ∈ u, HasDerivAt f (g t) t) :
    ContDiffAt ℝ 1 f t₀ := by
  let L : ℝ → (ℝ →L[ℝ] ℝ) := fun t => g t • (1 : ℝ →L[ℝ] ℝ)
  refine contDiffAt_one_iff.mpr ⟨L, u, hu, hg.smul continuousOn_const, fun t ht => ?_⟩
  exact (hf t ht).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun x => by
    dsimp [L]; simp [smul_eq_mul, mul_comm])

private theorem continuousOn_comp_joint {D U : Set ℝ} (hSub : U ⊆ D)
    {F : ℝ → ℝ → ℝ} (hF : Continuous (fun p : D × ℝ => F p.1.1 p.2))
    {s : ℝ → ℝ} (hs : ContinuousOn s U) :
    ContinuousOn (fun t => F t (s t)) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hPair : Continuous (fun t : U => ((⟨t.1, hSub t.2⟩ : D), s t.1)) :=
    (Continuous.subtype_mk continuous_subtype_val fun t => hSub t.2).prodMk
      (continuousOn_iff_continuous_domRestrict.mp hs)
  exact hF.comp hPair

private theorem jointSpatialJets_restrict {D U : Set ℝ} (hSub : U ⊆ D) {n : ℕ}
    {F : ℝ → ℝ → ℝ} (hF : JointSpatialJets n (fun (t : D) => F t.1)) :
    JointSpatialJets n (fun (t : U) => F t.1) := by
  refine ⟨fun t => hF.slices ⟨t.1, hSub t.2⟩, fun j hj => ?_⟩
  have hMap : Continuous (fun p : U × ℝ => ((⟨p.1.1, hSub p.1.2⟩ : D), p.2)) :=
    (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst)
      fun p => hSub p.1.2).prodMk continuous_snd
  exact (hF.joint j hj).comp hMap

private theorem jointSpatialJets_div_time {T : Type*} [TopologicalSpace T] {n : ℕ}
    {F : T → ℝ → ℝ} {m : T → ℝ}
    (hF : JointSpatialJets n F) (hm : Continuous m) (hmPos : ∀ t, 0 < m t) :
    JointSpatialJets n (fun t s => F t s / m t) := by
  refine ⟨fun t => (hF.slices t).div_const (m t), fun j hj => ?_⟩
  have hEq : (fun p : T × ℝ => iteratedDeriv j (fun s => F p.1 s / m p.1) p.2) =
      fun p : T × ℝ => iteratedDeriv j (F p.1) p.2 / m p.1 := by
    funext p
    exact iteratedDeriv_div_const (F p.1) (m p.1)
  rw [hEq]
  exact (hF.joint j hj).div (hm.comp continuous_fst) fun p => (hmPos p.1).ne'

end DifferentialHelpers

section Persistence

theorem evolution_persistence {L : ℝ} [Fact (0 < L)]
    (S : AppF.Lemma05Statement.Setting L)
    (hFix : FixedCylinderData (lifespan S.T) S.h S.u S.π) :
    ∀ t₀ s₀ K, MinimumPersistence S t₀ s₀ K := by
  intro t₀ s₀ K ht₀ hK hs₀ hStrict hCurv δ hδ
  obtain ⟨_, hH, hHt, hTime⟩ := labelEvolution_of_fixedCylinder S hFix
  let D := lifespan S.T
  let H := labelHeight S.h S.Z
  let Ht := fun t s => 1 / 6 * (1 - (tension 1 1 S.h S.u S.π t -
    labelError 1 1 S.h S.u S.π S.Z t s) / H t s)
  have hOrd := ordConnected_lifespan S.T
  have hSliceCont : ∀ t ∈ D, ContinuousOn (H t) K := fun t ht =>
    (hH.slices ⟨t, ht⟩).continuous.continuousOn
  have hUnif : TendstoUniformlyOn H (H t₀) (𝓝[D] t₀) K :=
    tendstoUniformlyOn_of_joint_continuous ht₀ hK (hH.joint 0 (Nat.zero_le _))
  have hSlopeDeriv : ∀ (t : D) (x : ℝ),
      HasDerivWithinAt (fun τ => labelSlope H τ x) (deriv (Ht t.1) x) D t.1 := by
    intro t x
    simpa only [labelSlope, ← iteratedDeriv_one] using
      hasDerivWithinAt_iteratedDeriv_of_timeDerivative hOrd (n := 1) (hH.of_le (by omega))
        (hHt.of_le (by omega)) (fun u hu y => hTime ⟨u, hu⟩ y) t x
  have hSlopeDiff : ∀ t ∈ D, Differentiable ℝ (labelSlope H t) := fun t ht => by
    have hCD : ContDiff ℝ 9 (deriv (H t)) := ((hH.slices ⟨t, ht⟩).of_le (by norm_num)).deriv'
    exact hCD.differentiable (by norm_num)
  have hCurvCont : Continuous (fun p : D × ℝ => labelCurvature H p.1.1 p.2) :=
    (hH.joint 2 (by omega)).congr fun p => by
      change iteratedDeriv 2 (H p.1.1) p.2 = labelCurvature H p.1.1 p.2
      rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
  have hCurvAt : ContinuousWithinAt (fun p : ℝ × ℝ => labelCurvature H p.1 p.2) (D ×ˢ univ) (t₀, s₀) := by
    have hOn : ContinuousOn (fun p : ℝ × ℝ => labelCurvature H p.1 p.2) (D ×ˢ univ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hCurvCont.comp ((Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val)
        fun p => p.2.1).prodMk (continuous_snd.comp continuous_subtype_val))
    exact hOn (t₀, s₀) ⟨ht₀, mem_univ _⟩
  have hCurv0 : 0 < labelCurvature H t₀ s₀ := by
    change 0 < deriv (deriv (H t₀)) s₀
    exact hCurv
  obtain ⟨s, hsEq, hsCont, hsMin, _⟩ := exists_hasDerivWithinAt_minimizingLabel
    ht₀ hK hs₀ hSliceCont hStrict hUnif (hSlopeDeriv ⟨t₀, ht₀⟩ s₀)
    hSlopeDiff hCurvAt hCurv0
  let m := fun t => H t (s t)
  let l := fun t => curvatureLength δ hδ H s m t
  let c := deriv (deriv (Similarity.profile δ hδ)) 0
  have hcPos : 0 < c := by
    dsimp [c]
    rw [Similarity.profile_curvature]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  let ds : ℝ → ℝ := fun t => -(deriv (Ht t) (s t) / labelCurvature H t (s t))
  let dm : ℝ → ℝ := fun t => Ht t (s t) + labelSlope H t (s t) * ds t
  let k : ℝ → ℝ := fun t => labelCurvature H t (s t)
  let dk : ℝ → ℝ := fun t => iteratedDeriv 2 (Ht t) (s t) + iteratedDeriv 3 (H t) (s t) * ds t
  let dl : ℝ → ℝ := fun t => ((dm t * c * k t - m t * c * dk t) / k t ^ 2) / (2 * l t)
  have hNearCurv : ∀ᶠ t in 𝓝[D] t₀, 0 < labelCurvature H t (s t) := by
    have hPair : Tendsto (fun t => (t, s t)) (𝓝[D] t₀) (𝓝[D ×ˢ univ] (t₀, s₀)) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuousWithinAt_id.tendsto).prodMk_nhds
        (hsEq ▸ hsCont.tendsto),
        eventually_nhdsWithin_of_forall fun _ ht => ⟨ht, mem_univ _⟩⟩
    exact (hCurvAt.tendsto.comp hPair).eventually (Ioi_mem_nhds hCurv0)
  have hNearAll : ∀ᶠ t in 𝓝[D] t₀,
      t ∈ D ∧ (s t ∈ interior K ∧ IsMinOn (H t) K (s t) ∧
        ∀ x ∈ K, IsMinOn (H t) K x → x = s t) ∧ 0 < labelCurvature H t (s t) :=
    (show ∀ᶠ t in 𝓝[D] t₀, t ∈ D from self_mem_nhdsWithin).and (hsMin.and hNearCurv)
  obtain ⟨U₀, hU₀, hBallSet⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hNearAll
  obtain ⟨ρ, hρ, hBρ⟩ := Metric.mem_nhds_iff.mp hU₀
  let U : Set ℝ := D ∩ Metric.ball t₀ ρ
  have hU_nhds : U ∈ 𝓝[D] t₀ := inter_mem_nhdsWithin D (Metric.ball_mem_nhds t₀ hρ)
  have hU_sub : U ⊆ D := inter_subset_left
  have hU_prop : ∀ t ∈ U, (s t ∈ interior K ∧ IsMinOn (H t) K (s t) ∧
      ∀ x ∈ K, IsMinOn (H t) K x → x = s t) ∧ 0 < labelCurvature H t (s t) :=
    fun t ht => (hBallSet ⟨hBρ ht.2, ht.1⟩).2
  have hsContU : ContinuousOn s U := by
    intro t ht
    have ht_prop := hU_prop t ht
    have hStrictT : ∀ x ∈ K, x ≠ s t → H t (s t) < H t x := fun x hx hne =>
      lt_of_le_of_ne (ht_prop.1.2.1 hx) fun hEq => hne (ht_prop.1.2.2 x hx
        fun y hy => hEq ▸ ht_prop.1.2.1 hy)
    have hUnifT : TendstoUniformlyOn H (H t) (𝓝[D] t) K :=
      tendstoUniformlyOn_of_joint_continuous ht.1 hK (hH.joint 0 (Nat.zero_le _))
    have hCurvAtT : ContinuousWithinAt (fun p : ℝ × ℝ => labelCurvature H p.1 p.2)
        (D ×ˢ univ) (t, s t) := by
      have hOn : ContinuousOn (fun p : ℝ × ℝ => labelCurvature H p.1 p.2) (D ×ˢ univ) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact hCurvCont.comp ((Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val)
          fun p => p.2.1).prodMk (continuous_snd.comp continuous_subtype_val))
      exact hOn (t, s t) ⟨ht.1, mem_univ _⟩
    obtain ⟨s', _, hs'Cont, hs'Min, _⟩ := exists_hasDerivWithinAt_minimizingLabel
      ht.1 hK ht_prop.1.1 hSliceCont hStrictT hUnifT (hSlopeDeriv ⟨t, ht.1⟩ (s t))
      hSlopeDiff hCurvAtT ht_prop.2
    have hBallT : D ∩ Metric.ball t₀ ρ ∈ 𝓝[D] t :=
      inter_mem_nhdsWithin D (Metric.isOpen_ball.mem_nhds ht.2)
    have hEqS : ∀ᶠ τ in 𝓝[D] t, s τ = s' τ := by
      filter_upwards [hBallT, hs'Min] with τ hτ hMin'
      have hτU := hU_prop τ hτ
      exact hMin'.2.2 (s τ) (interior_subset hτU.1.1) fun y hy => hτU.1.2.1 hy
    have hsContD : ContinuousWithinAt s D t := hs'Cont.congr_of_eventuallyEq hEqS
      (hEqS.self_of_nhdsWithin ht.1)
    exact hsContD.mono hU_sub
  have hDerivU : ∀ t ∈ U,
      HasDerivWithinAt s (ds t) D t ∧ HasDerivWithinAt m (dm t) D t ∧ HasDerivWithinAt l (dl t) D t := by
    intro t ht
    have ht_prop := hU_prop t ht
    have hBallT : D ∩ Metric.ball t₀ ρ ∈ 𝓝[D] t :=
      inter_mem_nhdsWithin D (Metric.isOpen_ball.mem_nhds ht.2)
    have hSlopeZero : ∀ τ ∈ U, labelSlope H τ (s τ) = 0 := fun τ hτ =>
      ((hU_prop τ hτ).1.2.1.isLocalMin (Filter.mem_of_superset
        (isOpen_interior.mem_nhds (hU_prop τ hτ).1.1) interior_subset)).deriv_eq_zero
    have hsContD : ContinuousWithinAt s D t := by
      have hN : 𝓝[U] t = 𝓝[D] t := by
        dsimp only [U]; rw [inter_comm]
        exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht.2))
      change Tendsto s (𝓝[D] t) (𝓝 (s t))
      rw [← hN]
      exact hsContU t ht
    have hCurvAtT : ContinuousWithinAt (fun p : ℝ × ℝ => labelCurvature H p.1 p.2)
        (D ×ˢ univ) (t, s t) := by
      have hOn : ContinuousOn (fun p : ℝ × ℝ => labelCurvature H p.1 p.2) (D ×ˢ univ) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact hCurvCont.comp ((Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val)
          fun p => p.2.1).prodMk (continuous_snd.comp continuous_subtype_val))
      exact hOn (t, s t) ⟨ht.1, mem_univ _⟩
    have hsDeriv := hasDerivWithinAt_criticalLabel hsContD
      (Filter.eventually_of_mem hBallT hSlopeZero) (hSlopeZero t ht)
      (hSlopeDeriv ⟨t, ht.1⟩ (s t)) (eventually_nhdsWithin_of_forall hSlopeDiff) hCurvAtT ht_prop.2
    have hFH := hasFDerivWithinAt_iteratedDeriv_of_partial hOrd (Gt := Ht) (n := 0)
      (hH.of_le (by omega)) (hHt.of_le (by omega)) (fun u hu y => hTime ⟨u, hu⟩ y) ht.1 (s t)
    have hFC := hasFDerivWithinAt_iteratedDeriv_of_partial hOrd (Gt := Ht) (n := 2)
      (hH.of_le (by omega)) (hHt.of_le (by omega)) (fun u hu y => hTime ⟨u, hu⟩ y) ht.1 (s t)
    have hFHeq : HasFDerivWithinAt (fun p : ℝ × ℝ => H p.1 p.2)
        (Ht t (s t) • fst ℝ ℝ ℝ + labelSlope H t (s t) • snd ℝ ℝ ℝ) (D ×ˢ univ) (t, s t) := by
      refine (hFH.congr_of_eventuallyEq (Eventually.of_forall fun p => by
        change H p.1 p.2 = iteratedDeriv 0 (H p.1) p.2; simp [iteratedDeriv_zero])
        (by change H t (s t) = iteratedDeriv 0 (H t) (s t); simp [iteratedDeriv_zero])).congr_fderiv ?_
      change _ = Ht t (s t) • fst ℝ ℝ ℝ + deriv (H t) (s t) • snd ℝ ℝ ℝ
      rw [iteratedDeriv_zero, Nat.zero_add, iteratedDeriv_one]
    have hFCeq : HasFDerivWithinAt (fun p : ℝ × ℝ => labelCurvature H p.1 p.2)
        (iteratedDeriv 2 (Ht t) (s t) • fst ℝ ℝ ℝ + iteratedDeriv 3 (H t) (s t) • snd ℝ ℝ ℝ)
        (D ×ˢ univ) (t, s t) := by
      refine hFC.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_) ?_
      · change labelCurvature H p.1 p.2 = iteratedDeriv 2 (H p.1) p.2
        rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
      · change labelCurvature H t (s t) = iteratedDeriv 2 (H t) (s t)
        rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
    have hmPos : 0 < H t (s t) := by
      change 0 < liftCircle L (S.h t) (S.Z (s t) t)
      exact S.positive t ht.1 _
    obtain ⟨hmD, hlD⟩ := hasDerivWithinAt_minimumHeight_normalizedLength hδ hsDeriv hFHeq hFCeq hmPos ht_prop.2
    refine ⟨hsDeriv, hmD.congr_deriv ?_, hlD.congr_deriv ?_⟩
    · dsimp [dm, ds]; simp [smul_eq_mul]
    · dsimp [dl, dm, dk, k, ds, l, c, m, curvatureLength]; simp [smul_eq_mul]
  have hContHt1 : ContinuousOn (fun t => deriv (Ht t) (s t)) U := by
    refine continuousOn_comp_joint (F := fun t x => deriv (Ht t) x) hU_sub ?_ hsContU
    simpa only [iteratedDeriv_one] using hHt.joint 1 (by omega)
  have hContK : ContinuousOn k U := continuousOn_comp_joint (F := labelCurvature H) hU_sub hCurvCont hsContU
  have hContDs : ContinuousOn ds U :=
    (hContHt1.div hContK fun t ht => (hU_prop t ht).2.ne').neg
  have hContHt0 : ContinuousOn (fun t => Ht t (s t)) U := by
    refine continuousOn_comp_joint (F := Ht) hU_sub ?_ hsContU
    simpa only [iteratedDeriv_zero] using hHt.joint 0 (Nat.zero_le _)
  have hContSlope : ContinuousOn (fun t => labelSlope H t (s t)) U := by
    refine continuousOn_comp_joint (F := labelSlope H) hU_sub ?_ hsContU
    simpa only [labelSlope, iteratedDeriv_one] using hH.joint 1 (by omega)
  have hContDm : ContinuousOn dm U := hContHt0.add (hContSlope.mul hContDs)
  have hContM : ContinuousOn m U := by
    refine continuousOn_comp_joint (F := H) hU_sub ?_ hsContU
    simpa only [iteratedDeriv_zero] using hH.joint 0 (Nat.zero_le _)
  have hContHt2 : ContinuousOn (fun t => iteratedDeriv 2 (Ht t) (s t)) U :=
    continuousOn_comp_joint (F := fun t x => iteratedDeriv 2 (Ht t) x) hU_sub (hHt.joint 2 (by omega)) hsContU
  have hContH3 : ContinuousOn (fun t => iteratedDeriv 3 (H t) (s t)) U :=
    continuousOn_comp_joint (F := fun t x => iteratedDeriv 3 (H t) x) hU_sub (hH.joint 3 (by omega)) hsContU
  have hContDk : ContinuousOn dk U := hContHt2.add (hContH3.mul hContDs)
  have hmPosU : ∀ t ∈ U, 0 < m t := fun t ht => S.positive (t := t) ht.1 _
  have hContL : ContinuousOn l U :=
    ((hContM.mul continuousOn_const).div hContK fun t ht => (hU_prop t ht).2.ne').sqrt
  have hlPosU : ∀ t ∈ U, 0 < l t := fun t ht =>
    Real.sqrt_pos_of_pos (div_pos (mul_pos (hmPosU t ht) hcPos) (hU_prop t ht).2)
  have hContDl : ContinuousOn dl U :=
    ((((hContDm.mul continuousOn_const).mul hContK).sub ((hContM.mul continuousOn_const).mul hContDk)).div
      (hContK.pow 2) fun t ht => pow_ne_zero 2 (hU_prop t ht).2.ne').div
      (continuousOn_const.mul hContL) fun t ht => (mul_pos two_pos (hlPosU t ht)).ne'
  refine ⟨s, hsEq, hsCont, hsMin, ⟨U, hU_nhds, ds, dm, dl, hContDs, hContDm, hContDl, hDerivU⟩,
    fun htPos => ?_⟩
  let V : Set ℝ := U ∩ Ioi 0
  have hV_nhds : V ∈ 𝓝 t₀ := inter_mem
    (inter_mem (mem_nhds_lifespan_of_pos ht₀ htPos) (Metric.ball_mem_nhds t₀ hρ))
    (Ioi_mem_nhds htPos)
  have hV_sub : V ⊆ U := inter_subset_left
  have hDerivV : ∀ t ∈ V, HasDerivAt s (ds t) t ∧ HasDerivAt m (dm t) t ∧ HasDerivAt l (dl t) t := by
    intro t ht
    have hDN : D ∈ 𝓝 t := mem_nhds_lifespan_of_pos (hU_sub (hV_sub ht)) ht.2
    obtain ⟨hsD, hmD, hlD⟩ := hDerivU t (hV_sub ht)
    exact ⟨hsD.hasDerivAt hDN, hmD.hasDerivAt hDN, hlD.hasDerivAt hDN⟩
  exact ⟨contDiffAt_one_of_continuousOn_hasDerivAt hV_nhds (hContDs.mono hV_sub)
      fun t ht => (hDerivV t ht).1,
    contDiffAt_one_of_continuousOn_hasDerivAt hV_nhds (hContDm.mono hV_sub)
      fun t ht => (hDerivV t ht).2.1,
    contDiffAt_one_of_continuousOn_hasDerivAt hV_nhds (hContDl.mono hV_sub)
      fun t ht => (hDerivV t ht).2.2⟩

end Persistence

section Prefix

private theorem rpow_nine_halves_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    x ^ ((9 : ℝ) / 2) = 0 := by
  rcases hx.eq_or_lt with rfl | hxlt
  · simp
  · rw [Real.rpow_def_of_neg hxlt]
    have hcos : Real.cos (9 / 2 * Real.pi) = 0 := by
      have h1 : 9 / 2 * Real.pi = (Real.pi / 2 + 2 * Real.pi) + 2 * Real.pi := by ring
      rw [h1, Real.cos_add_two_pi, Real.cos_add_two_pi, Real.cos_pi_div_two]
    rw [hcos, mul_zero]

private theorem prefix_center_and_neck {L : ℝ} [Fact (0 < L)]
    (S : AppF.Lemma05Statement.Setting L)
    (hFix : FixedCylinderData (lifespan S.T) S.h S.u S.π)
    {δ a b' tb : ℝ} (hδ : 2 < δ) (htb : tb ∈ lifespan S.T)
    {center : ℝ → ℝ}
    (hReg : RegularNeck (Icc 0 tb) (labelHeight S.h S.Z) center a b')
    (hMin : ∀ t ∈ Icc 0 tb, ∀ s, minimumHeight S.h S.Z center t ≤ labelHeight S.h S.Z t s) :
    let H := labelHeight S.h S.Z
    let U := Icc 0 tb
    let m := minimumHeight S.h S.Z center
    let l := curvatureLength δ hδ H center m
    (∃ dc dm dl, ContinuousOn dc U ∧ ContinuousOn dm U ∧ ContinuousOn dl U ∧
      ∀ t ∈ U, HasDerivWithinAt center (dc t) U t ∧
        HasDerivWithinAt m (dm t) U t ∧ HasDerivWithinAt l (dl t) U t) ∧
    (∀ t ∈ Ioo 0 tb, ContDiffAt ℝ 1 center t ∧ ContDiffAt ℝ 1 m t ∧ ContDiffAt ℝ 1 l t) ∧
    ContinuousOn center U ∧ ContinuousOn m U ∧ ContinuousOn l U ∧
    PhysicalNeckGeometry U a b' H center m l ∧
    PhysicalNeckJets U δ a b' H center m l := by
  obtain ⟨_, hH, hHt, hTime⟩ := labelEvolution_of_fixedCylinder S hFix
  let D := lifespan S.T
  let H := labelHeight S.h S.Z
  let Ht := fun t s => 1 / 6 * (1 - (tension 1 1 S.h S.u S.π t -
    labelError 1 1 S.h S.u S.π S.Z t s) / H t s)
  let U := Icc 0 tb
  let m := minimumHeight S.h S.Z center
  let l := curvatureLength δ hδ H center m
  have hOrdD := ordConnected_lifespan S.T
  have hU_sub : U ⊆ D := fun _ ht => ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt htb.2⟩
  have hab : a < b' := by
    have h0 := hReg.interior 0 ⟨le_rfl, htb.1⟩
    linarith [h0.1, h0.2]
  have hHU := jointSpatialJets_restrict hU_sub (hH.of_le (by omega : 6 ≤ 10))
  have hH_fullU := jointSpatialJets_restrict hU_sub hH
  have hSliceCont : ∀ t ∈ U, ContinuousOn (H t) (Icc a b') := fun t ht =>
    (hH.slices ⟨t, hU_sub ht⟩).continuous.continuousOn
  have hUnif : ∀ t ∈ U, TendstoUniformlyOn H (H t) (𝓝[U] t) (Icc a b') := fun t ht =>
    tendstoUniformlyOn_of_joint_continuous ht isCompact_Icc (hH_fullU.joint 0 (Nat.zero_le _))
  have hSlopeDerivD : ∀ (t : D) (x : ℝ),
      HasDerivWithinAt (fun τ => labelSlope H τ x) (deriv (Ht t.1) x) D t.1 := by
    intro t x
    simpa only [labelSlope, ← iteratedDeriv_one] using
      hasDerivWithinAt_iteratedDeriv_of_timeDerivative hOrdD (n := 1) (hH.of_le (by omega))
        (hHt.of_le (by omega)) (fun u hu y => hTime ⟨u, hu⟩ y) t x
  have hSlopeDiff : ∀ t ∈ U, Differentiable ℝ (labelSlope H t) := fun t ht => by
    have hCD : ContDiff ℝ 9 (deriv (H t)) := ((hH.slices ⟨t, hU_sub ht⟩).of_le (by norm_num)).deriv'
    exact hCD.differentiable (by norm_num)
  have hCurvCont : Continuous (fun p : D × ℝ => labelCurvature H p.1.1 p.2) :=
    (hH.joint 2 (by omega)).congr fun p => by
      change iteratedDeriv 2 (H p.1.1) p.2 = labelCurvature H p.1.1 p.2
      rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
  have hCurvAt : ∀ t ∈ U, ContinuousWithinAt (fun p : ℝ × ℝ => labelCurvature H p.1 p.2)
      (U ×ˢ univ) (t, center t) := by
    intro t ht
    have hOn : ContinuousOn (fun p : ℝ × ℝ => labelCurvature H p.1 p.2) (D ×ˢ univ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hCurvCont.comp ((Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val)
        fun p => p.2.1).prodMk (continuous_snd.comp continuous_subtype_val))
    exact (hOn (t, center t) ⟨hU_sub ht, mem_univ _⟩).mono (prod_mono_left hU_sub)
  have hcContU : ContinuousOn center U := by
    intro t ht
    obtain ⟨s', _, hs'Cont, hs'Min, _⟩ := exists_hasDerivWithinAt_minimizingLabel
      ht isCompact_Icc ((interior_Icc (a := a) (b := b')).symm ▸ hReg.interior t ht)
      hSliceCont (hReg.uniqueMinimum t ht)
      (hUnif t ht) ((hSlopeDerivD ⟨t, hU_sub ht⟩ (center t)).mono hU_sub)
      hSlopeDiff (hCurvAt t ht) (hReg.nondegenerate t ht)
    have hEqC : ∀ᶠ τ in 𝓝[U] t, center τ = s' τ := by
      filter_upwards [self_mem_nhdsWithin, hs'Min] with τ hτ hMin'
      exact hMin'.2.2 (center τ) (Ioo_subset_Icc_self (hReg.interior τ hτ))
        fun y _ => hMin τ hτ y
    exact hs'Cont.congr_of_eventuallyEq hEqC (hEqC.self_of_nhdsWithin ht)
  let c := deriv (deriv (Similarity.profile δ hδ)) 0
  have hcPos : 0 < c := by
    dsimp [c]
    rw [Similarity.profile_curvature]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  let dc : ℝ → ℝ := fun t => -(deriv (Ht t) (center t) / labelCurvature H t (center t))
  let dm : ℝ → ℝ := fun t => Ht t (center t) + labelSlope H t (center t) * dc t
  let k : ℝ → ℝ := fun t => labelCurvature H t (center t)
  let dk : ℝ → ℝ := fun t => iteratedDeriv 2 (Ht t) (center t) + iteratedDeriv 3 (H t) (center t) * dc t
  let dl : ℝ → ℝ := fun t => ((dm t * c * k t - m t * c * dk t) / k t ^ 2) / (2 * l t)
  have hStatU : ∀ t ∈ U, deriv (H t) (center t) = 0 := fun t ht =>
    (IsMinOn.isLocalMin (show IsMinOn (H t) univ (center t) from fun y _ => hMin t ht y)
      univ_mem).deriv_eq_zero
  have hmPosU : ∀ t ∈ U, 0 < m t := fun t ht => S.positive (t := t) (hU_sub ht) _
  have hDerivU : ∀ t ∈ U, HasDerivWithinAt center (dc t) U t ∧
      HasDerivWithinAt m (dm t) U t ∧ HasDerivWithinAt l (dl t) U t := by
    intro t ht
    have hSlopeZero : ∀ τ ∈ U, labelSlope H τ (center τ) = 0 := fun τ hτ => hStatU τ hτ
    have hsDeriv := hasDerivWithinAt_criticalLabel (hcContU t ht)
      (Filter.eventually_of_mem self_mem_nhdsWithin hSlopeZero) (hStatU t ht)
      ((hSlopeDerivD ⟨t, hU_sub ht⟩ (center t)).mono hU_sub)
      (eventually_nhdsWithin_of_forall hSlopeDiff) (hCurvAt t ht) (hReg.nondegenerate t ht)
    have hFH := (hasFDerivWithinAt_iteratedDeriv_of_partial hOrdD (Gt := Ht) (n := 0)
      (hH.of_le (by omega)) (hHt.of_le (by omega)) (fun u hu y => hTime ⟨u, hu⟩ y)
      (hU_sub ht) (center t)).mono (prod_mono_left hU_sub)
    have hFC := (hasFDerivWithinAt_iteratedDeriv_of_partial hOrdD (Gt := Ht) (n := 2)
      (hH.of_le (by omega)) (hHt.of_le (by omega)) (fun u hu y => hTime ⟨u, hu⟩ y)
      (hU_sub ht) (center t)).mono (prod_mono_left hU_sub)
    have hFHeq : HasFDerivWithinAt (fun p : ℝ × ℝ => H p.1 p.2)
        (Ht t (center t) • fst ℝ ℝ ℝ + labelSlope H t (center t) • snd ℝ ℝ ℝ) (U ×ˢ univ) (t, center t) := by
      refine (hFH.congr_of_eventuallyEq (Eventually.of_forall fun p => by
        change H p.1 p.2 = iteratedDeriv 0 (H p.1) p.2; simp [iteratedDeriv_zero])
        (by change H t (center t) = iteratedDeriv 0 (H t) (center t); simp [iteratedDeriv_zero])).congr_fderiv ?_
      change _ = Ht t (center t) • fst ℝ ℝ ℝ + deriv (H t) (center t) • snd ℝ ℝ ℝ
      rw [iteratedDeriv_zero, Nat.zero_add, iteratedDeriv_one]
    have hFCeq : HasFDerivWithinAt (fun p : ℝ × ℝ => labelCurvature H p.1 p.2)
        (iteratedDeriv 2 (Ht t) (center t) • fst ℝ ℝ ℝ +
          iteratedDeriv 3 (H t) (center t) • snd ℝ ℝ ℝ) (U ×ˢ univ) (t, center t) := by
      refine hFC.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_) ?_
      · change labelCurvature H p.1 p.2 = iteratedDeriv 2 (H p.1) p.2
        rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
      · change labelCurvature H t (center t) = iteratedDeriv 2 (H t) (center t)
        rw [iteratedDeriv_succ, iteratedDeriv_one]; rfl
    obtain ⟨hmD, hlD⟩ := hasDerivWithinAt_minimumHeight_normalizedLength hδ hsDeriv hFHeq hFCeq
      (hmPosU t ht) (hReg.nondegenerate t ht)
    refine ⟨hsDeriv, hmD.congr_deriv ?_, hlD.congr_deriv ?_⟩
    · dsimp [dm, dc]; simp [smul_eq_mul]
    · dsimp [dl, dm, dk, k, dc, l, c, m, minimumHeight, curvatureLength, H]; simp [smul_eq_mul]
  have hContHt1 : ContinuousOn (fun t => deriv (Ht t) (center t)) U := by
    refine continuousOn_comp_joint (F := fun t x => deriv (Ht t) x) hU_sub ?_ hcContU
    simpa only [iteratedDeriv_one] using hHt.joint 1 (by omega)
  have hContK : ContinuousOn k U := continuousOn_comp_joint (F := labelCurvature H) hU_sub hCurvCont hcContU
  have hContDc : ContinuousOn dc U :=
    (hContHt1.div hContK fun t ht => (hReg.nondegenerate t ht).ne').neg
  have hContHt0 : ContinuousOn (fun t => Ht t (center t)) U := by
    refine continuousOn_comp_joint (F := Ht) hU_sub ?_ hcContU
    simpa only [iteratedDeriv_zero] using hHt.joint 0 (Nat.zero_le _)
  have hContSlope : ContinuousOn (fun t => labelSlope H t (center t)) U := by
    refine continuousOn_comp_joint (F := labelSlope H) hU_sub ?_ hcContU
    simpa only [labelSlope, iteratedDeriv_one] using hH.joint 1 (by omega)
  have hContDm : ContinuousOn dm U := hContHt0.add (hContSlope.mul hContDc)
  have hContM : ContinuousOn m U := by
    change ContinuousOn (fun t => H t (center t)) U
    refine continuousOn_comp_joint (F := H) hU_sub ?_ hcContU
    simpa only [iteratedDeriv_zero] using hH.joint 0 (Nat.zero_le _)
  have hContHt2 : ContinuousOn (fun t => iteratedDeriv 2 (Ht t) (center t)) U :=
    continuousOn_comp_joint (F := fun t x => iteratedDeriv 2 (Ht t) x) hU_sub (hHt.joint 2 (by omega)) hcContU
  have hContH3 : ContinuousOn (fun t => iteratedDeriv 3 (H t) (center t)) U :=
    continuousOn_comp_joint (F := fun t x => iteratedDeriv 3 (H t) x) hU_sub (hH.joint 3 (by omega)) hcContU
  have hContDk : ContinuousOn dk U := hContHt2.add (hContH3.mul hContDc)
  have hContL : ContinuousOn l U :=
    ((hContM.mul continuousOn_const).div hContK fun t ht => (hReg.nondegenerate t ht).ne').sqrt
  have hlPosU : ∀ t ∈ U, 0 < l t := fun t ht =>
    Real.sqrt_pos_of_pos (div_pos (mul_pos (hmPosU t ht) hcPos) (hReg.nondegenerate t ht))
  have hContDl : ContinuousOn dl U :=
    ((((hContDm.mul continuousOn_const).mul hContK).sub ((hContM.mul continuousOn_const).mul hContDk)).div
      (hContK.pow 2) fun t ht => pow_ne_zero 2 (hReg.nondegenerate t ht).ne').div
      (continuousOn_const.mul hContL) fun t ht => (mul_pos two_pos (hlPosU t ht)).ne'
  have hCD : ∀ t ∈ Ioo 0 tb, ContDiffAt ℝ 1 center t ∧ ContDiffAt ℝ 1 m t ∧ ContDiffAt ℝ 1 l t := by
    intro t ht
    have hIooN : Ioo 0 tb ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
    have hSubIoo : Ioo 0 tb ⊆ U := Ioo_subset_Icc_self
    have hDerivIoo : ∀ τ ∈ Ioo 0 tb,
        HasDerivAt center (dc τ) τ ∧ HasDerivAt m (dm τ) τ ∧ HasDerivAt l (dl τ) τ := by
      intro τ hτ
      have hUN : U ∈ 𝓝 τ := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hτ) hSubIoo
      obtain ⟨hcD, hmD, hlD⟩ := hDerivU τ (hSubIoo hτ)
      exact ⟨hcD.hasDerivAt hUN, hmD.hasDerivAt hUN, hlD.hasDerivAt hUN⟩
    exact ⟨contDiffAt_one_of_continuousOn_hasDerivAt hIooN (hContDc.mono hSubIoo)
        fun τ hτ => (hDerivIoo τ hτ).1,
      contDiffAt_one_of_continuousOn_hasDerivAt hIooN (hContDm.mono hSubIoo)
        fun τ hτ => (hDerivIoo τ hτ).2.1,
      contDiffAt_one_of_continuousOn_hasDerivAt hIooN (hContDl.mono hSubIoo)
        fun τ hτ => (hDerivIoo τ hτ).2.2⟩
  have hGeom : PhysicalNeckGeometry U a b' H center m l :=
    { heightJets := hHU
      centerContinuous := hcContU
      lengthContinuous := hContL
      centerInterior := hReg.interior
      mass_eq := fun _ _ => rfl
      massPositive := hmPosU
      lengthPositive := hlPosU
      globalMinimum := hMin
      strictNeckMinimum := hReg.uniqueMinimum
      stationary := hStatU
      curvaturePositive := hReg.nondegenerate
      noncritical := fun t ht s hs hne => by
        rcases lt_trichotomy s (center t) with hlt | rfl | hgt
        · exact (hReg.decreasing t ht s ⟨hs.1, hlt⟩).ne
        · exact (hne rfl).elim
        · exact (hReg.increasing t ht s ⟨hgt, hs.2⟩).ne' }
  exact ⟨⟨dc, dm, dl, hContDc, hContDm, hContDl, hDerivU⟩, hCD,
    hcContU, hContM, hContL, hGeom, continuous_physicalNeckJets isCompact_Icc hδ hab hGeom⟩

theorem evolution_prefixConclusion {L : ℝ} [Fact (0 < L)]
    (S : AppF.Lemma05Statement.Setting L)
    (hFix : FixedCylinderData (lifespan S.T) S.h S.u S.π) :
    ∀ (P : Parameters) (hδ : 2 < P.δ) (a b' tb : ℝ) (center : ℝ → ℝ),
      PrefixConclusion S P hδ a b' tb center := by
  intro P hδ a b' tb center htb hReg hMin
  have : Fact (0 < volumePeriod S.h 0) := fact_volumePeriod_pos S
  obtain ⟨_, hH, _, _⟩ := labelEvolution_of_fixedCylinder S hFix
  have hLab := physicalLabelJets S.hRed hFix
  let D := lifespan S.T
  let U := Icc 0 tb
  let H := labelHeight S.h S.Z
  let E := labelError 1 1 S.h S.u S.π S.Z
  let m := minimumHeight S.h S.Z center
  let l := curvatureLength P.δ hδ H center m
  let C := physicalFields S.hRed P hδ a b' center
  have hU_sub : U ⊆ D := fun _ ht => ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt htb.2⟩
  obtain ⟨hDerivTriple, hCD, hcContU, hmContU, hlContU, hGeom, hNeckJets⟩ :=
    prefix_center_and_neck S hFix hδ htb hReg hMin
  have hSignedJets : ContinuousSpatialJetsOn 4
      (fun (t : U) => signedForward P.δ H center m t.1) (univ ×ˢ Icc a b') := by
    have hCenterU : Continuous (fun t : U => center t.1) :=
      continuousOn_iff_continuous_domRestrict.mp hcContU
    have hmContSub : Continuous (fun t : U => m t.1) :=
      continuousOn_iff_continuous_domRestrict.mp hmContU
    have hmPosSub : ∀ t : U, 0 < m t.1 := fun t => hGeom.massPositive t.1 t.2
    have hXU : JointSpatialJets 6 (fun (t : U) s => H t.1 s / m t.1) :=
      jointSpatialJets_div_time (jointSpatialJets_restrict hU_sub (hH.of_le (by omega)))
        hmContSub hmPosSub
    have hStatSub : ∀ t : U, deriv (fun s => H t.1 s / m t.1) (center t.1) = 0 := fun t => by
      rw [show (fun s => H t.1 s / m t.1) = fun s => H t.1 s / m t.1 from rfl,
        deriv_div_const, hGeom.stationary t.1 t.2, zero_div]
    have hCurvSub : ∀ t : U, 0 < deriv (deriv (fun s => H t.1 s / m t.1)) (center t.1) := fun t => by
      rw [show deriv (fun s => H t.1 s / m t.1) = fun s => deriv (H t.1) s / m t.1 from
        funext fun _ => deriv_div_const _, deriv_div_const]
      exact div_pos (hGeom.curvaturePositive t.1 t.2) (hmPosSub t)
    exact signedChart_continuousSpatialJetsOn hδ hCenterU hXU
      (fun t s => (one_le_div (hmPosSub t)).mpr (hMin t.1 t.2 s))
      (fun t => div_self (hmPosSub t).ne')
      hStatSub hCurvSub
      fun p hp hne => (one_lt_div (hmPosSub p.1)).mpr (hReg.uniqueMinimum p.1.1 p.1.2 p.2 hp.2 hne)
  have hCeCont : ContinuousOn C.centerError U := by
    change ContinuousOn (fun t => E t (center t)) U
    refine continuousOn_comp_joint (F := E) hU_sub ?_ hcContU
    simpa only [iteratedDeriv_zero] using hLab.2.2.2.1.joint 0 (Nat.zero_le _)
  have hpCont : ContinuousOn C.toFields.p U := by
    have hTenCont : ContinuousOn (tension 1 1 S.h S.u S.π) D :=
      continuousOn_iff_continuous_domRestrict.mpr hLab.1
    change ContinuousOn (fun t => (tension 1 1 S.h S.u S.π t - C.centerError t) / m t -
      Similarity.qOfDelta P.δ) U
    exact (((hTenCont.mono hU_sub).sub hCeCont).div hmContU
      fun t ht => (hGeom.massPositive t ht).ne').sub continuousOn_const
  have hEJetsU : JointSpatialJets 2 (fun (t : U) => E t.1) :=
    jointSpatialJets_restrict hU_sub (hLab.2.2.2.1.of_le (by omega : 2 ≤ 8))
  obtain ⟨hM0Cont, hM1Cont⟩ := continuousOn_modulation_of_neck hδ hGeom hNeckJets hEJetsU hmContU
  refine ⟨hDerivTriple, hCD, hSignedJets, hNeckJets, hCeCont, hpCont, hM0Cont, hM1Cont, ?_⟩
  intro hGlobalMin hCutoff hRad
  let P₁ : Parameters := { P with ε := 1 }
  have hPer₁ : PeriodContinuity P₁ (physicalFields S.hRed P₁ hδ a b' center) D :=
    periodContinuity_physicalFields S.hRed hFix (P := P₁) zero_lt_one hδ a b' center
  have hmContD : ContinuousOn m D := continuousOn_minimumHeight S.hRed (P := P₁) hδ a b' hPer₁ hGlobalMin
  have hmPosD : ∀ t ∈ D, 0 < m t := fun t ht => S.positive (t := t) ht _
  have hClk := clock_on_prefix htb.1 hmContU hGeom.massPositive
  have hInv := inverseMinimumClock_on_prefix htb hmContD hmPosD
  have hsMax : 0 ≤ logarithmicTime m tb := by
    have h0Mem : (0 : ℝ) ∈ U := ⟨le_rfl, htb.1⟩
    have hLog0 : logarithmicTime m 0 = 0 := by simp [logarithmicTime]
    have h0Img : logarithmicTime m 0 ∈ Icc 0 (logarithmicTime m tb) :=
      hClk.2.2 ▸ mem_image_of_mem _ h0Mem
    simpa only [hLog0] using h0Img.2
  have hM1Log : ContinuousOn C.toFields.M₁ (Icc 0 (logarithmicTime m tb)) :=
    hM1Cont.comp hInv.1 hInv.2
  have hΛhatCont : ContinuousOn C.toFields.Λhat U :=
    continuous_max.comp_continuousOn
      (hNeckJets.leftContinuous.abs.prodMk hNeckJets.rightContinuous.abs)
  have hScalar : ContinuousOn (fun z : ℝ × AddCircle (volumePeriod S.h 0) =>
      scalarResidual P.ηp P.μ P.η₀ P.εM P.κT P.γ₀ P.a₀ P.Λbar
        C.toFields.σ C.toFields.p C.toFields.e C.toFields.Λhat C.toFields.M₁ z.1 z.2)
      (U ×ˢ univ) :=
    continuousOn_scalarResidual_reached P.ηp P.μ P.η₀ P.εM P.κT P.γ₀ P.a₀ P.Λbar hsMax
      hClk.1 (fun t ht => hClk.2.2 ▸ mem_image_of_mem _ ht) hpCont
      (hPer₁.relativeError.mono (prod_mono_left hU_sub)) hΛhatCont hM1Log
  have hNeck : ContinuousOn (fun z : ℝ × ℝ =>
      neckResidual C.toFields.left C.toFields.right (C.toFields.Sjet 1) C.toFields.Sjet
        C.toFields.Xjet P.V P.xStar P.cutoff P.radius z.1 z.2) (U ×ˢ Icc 0 1) :=
    hNeckJets.continuousOn_neckResidual hCutoff hRad
  have hJet : ContinuousOn (fun z : ℝ × (Fin 4 × AddCircle (volumePeriod S.h 0)) =>
      jetResidual C.toFields.a P.B P.ε z.1 z.2) (U ×ˢ univ) := by
    have hJetsU : ∀ j ∈ Icc 1 4, ContinuousOn
        (fun p : ℝ × AddCircle (volumePeriod S.h 0) => C.toFields.a p.1 j p.2) (U ×ˢ univ) :=
      fun j hj => (hPer₁.jets j hj).mono (prod_mono_left hU_sub)
    simpa only [univ_prod_univ] using continuousOn_jetResidual (B := P.B) (ε := P.ε) hJetsU
  have hPair : ContinuousOn (fun z : ℝ × (AddCircle (volumePeriod S.h 0) × AddCircle (volumePeriod S.h 0)) =>
      pairExcess P C.toFields z.1 z.2) (U ×ˢ univ) := by
    by_cases hε : 0 < P.ε
    · exact (periodContinuity_physicalFields S.hRed hFix hε hδ a b' center).pair.mono
        (prod_mono_left hU_sub)
    · have hPow : P.ε ^ ((9 : ℝ) / 2) = 0 := rpow_nine_halves_eq_zero_of_nonpos (le_of_not_gt hε)
      have hConst : ∀ z : ℝ × (AddCircle (volumePeriod S.h 0) × AddCircle (volumePeriod S.h 0)),
          pairExcess P C.toFields z.1 z.2 = -2 * P.pairTarget := fun z => by
        simp [pairExcess, naturalPairQuotient, AppE.Lemma01PairQuotient.pairScale, hPow]
      exact continuousOn_const.congr fun z _ => hConst z
  have hPC : PrefixContinuity P C U := ⟨hCeCont, hpCont, hM0Cont, hM1Cont, hScalar, hNeck, hJet, hPair⟩
  exact ⟨hPC, hΛhatCont,
    continuousOn_compact_supremum isCompact_univ univ_nonempty hScalar,
    hPC.neckSupremum,
    continuousOn_compact_supremum isCompact_univ univ_nonempty hJet,
    hPC.pairSupremum⟩

end Prefix

end

end DropFormation.Manuscript.AppF.Lemma05EvolutionContinuity
