import DropFormation.Manuscript.S01.Theorem01Bootstrap
import DropFormation.Manuscript.S08.Prop01ChartBridge
import DropFormation.Manuscript.S08.PhysicalChartLimits
import DropFormation.Manuscript.S08.ChartRadiusAdapter
import DropFormation.Manuscript.S08.SimilarityTail
import DropFormation.Manuscript.S08.TerminalContinuation
import DropFormation.Manuscript.AppG.Prop01StokesState

/-!
# Finite blow-up, global glued chart, and normalized similarity tail for Theorem 1.1

Implements `proof-bootstrap.tex`, lines 160–245:
1. Establishes overlap uniqueness (`PositiveStokesOverlapUnique`) and local
   continuation from `S07.Prop01Statement.statement`, then proves finiteness of
   the maximal lifespan `T = (T₁ : WithTop ℝ)` (`S08.TerminalMass.normalized_lifetime_le`),
   rules out a uniformly positive minimum (`S08.TerminalContinuation.not_uniformly_positive_minimum`),
   and extracts `S08.TerminalMass.result`.
2. Instantiates `S08.Prop01ChartBridge` together with `setup.hDecaying` and
   `setup.hCF_dec` on every closed bootstrap prefix `[0, tb] ⊂ [0, T₁)`, then glues
   monotonically shrinking regular-neck collars onto a single `S04.Prop02.Chart` on
   `Ici (0 : ℝ)`.
3. Invokes `S04.Prop02Selected.result` (`setup.hP2_result`),
   `S08.PhysicalChartLimits.physical_chart_limits`,
   `S08.ChartClockAgreement.chart_clock_agreement`,
   `S08.ChartRadiusAdapter.eventual_height_lower_of_prop02_chart`,
   `AppG.Prop01StokesState.exists_volumeEvolution`, and
   `S08.SimilarityTail.pinchRate_and_similarity_of_volume_asymptotics`.
-/

noncomputable section

namespace DropFormation.Manuscript.S01.Theorem01Terminal

open Filter MeasureTheory Set Similarity
open scoped ContDiff Topology
open Theorem01SobolevInputs Theorem01Initial Theorem01Bootstrap
open S02.Prop01 (VolumeLabelReduction tension)
open S03.Prop01 (deltaZero two_lt_deltaZero deltaZero_bounds)
open S04.Prop02 (Chart ChartHypotheses InitialHypotheses)
open S04.Prop02Selected (weight weight_spec)
open S06.Prop01 (neckParameter signedRadius)
open S06.Prop01Tension (labelBracket)
open S08.BootstrapContinuation (lifespan)
open S08.BootstrapContinuationAssembly (Bounds)
open S08.BootstrapForcingBudgetMonotone (forcingBounds_mono)
open S08.BootstrapForcingPrefix (ForcingBounds)
open S08.BootstrapMinimumLaw (hasDerivAt_minimum_of_label_law)
open S08.BootstrapNeckDecay (gammaC gammaC_pos)
open S08.BootstrapScalarBounds (scalar_tension_and_rate)
open S08.BootstrapScalarParameters (parameters thetaW weight_lt_gammaC)
open S08.Prop01Bootstrap (alphaStar pairExponent targets targets_delta xStarTarget)
open S08.Prop01ChartBridge
  (chartHypotheses_physicalChart collar_neck_identities collar_of_regularNeck
   exterior_forcing_budget_of_pointClosure global_minimum_tension_height_cap
   initialHypotheses_physicalChart inverseMinimumClock_deriv_on_prefix physicalChart
   physicalChart_core_in_domain physicalChart_period_relations provisionalPrefix_physicalChart
   s06Hypotheses_of_closure scale_ratio_lower_on_prefix)
open AppF (PositiveInitialNeckClass)
open AppF.Lemma04Statement
  (ClosureEstimates GradedJets PointClosure RemainderClosure kappa localScale omega)
open AppF.Lemma05BootstrapFields
  (FixedCylinderData minimumHeight physicalFields)
open AppF.Lemma05BootstrapMinimum (curvatureLength)
open AppF.Lemma05BootstrapNeck
  (PhysicalNeckJets normalizedNeckInverse rawNeckInverse signedForward signedLeft signedRight)
open AppF.Lemma05BootstrapPeriod
  (circleField_coe labelError labelHeight labelHeight_periodic labelJet labelRemainder
   volumePeriod)
open AppF.Lemma05Statement (RegularNeck Setting)
open AppG.Prop01Assembly (VolumeEvolution)
open AppG.Prop01InverseLift (periodicOrbit)

/-! ### Helper lemmas: sign-agnostic closure estimates, overlap uniqueness, surjectivity -/

private theorem closureEstimates_abs {C₅ CR0 ΨR Cσ ε Tc : ℝ} {H E R : ℝ → ℝ}
    {a : ℕ → ℝ → ℝ} (hε : 0 ≤ ε) (hH_pos : ∀ s : ℝ, 0 < H s)
    (hClos : ClosureEstimates C₅ CR0 ΨR Cσ ε Tc H E R a) :
    ClosureEstimates |C₅| |CR0| |ΨR| |Cσ| ε Tc H E R a := by
  have hw_abs (s : ℝ) : |localScale Cσ ε (H s)| = localScale |Cσ| ε (H s) := by
    change |Cσ * ε * min 1 (H s) ^ omega| = |Cσ| * ε * min 1 (H s) ^ omega
    have hMin_nn : 0 ≤ min 1 (H s) ^ omega :=
      Real.rpow_nonneg (le_min zero_le_one (hH_pos s).le) _
    rw [abs_mul, abs_mul, abs_of_nonneg hε, abs_of_nonneg hMin_nn]
  refine ⟨?_, ?_, ?_⟩
  · intro s j hj
    have hG := hClos.1 s j hj
    refine hG.trans ?_
    calc C₅ * localScale Cσ ε (H s)
        ≤ |C₅ * localScale Cσ ε (H s)| := le_abs_self _
      _ = |C₅| * localScale |Cσ| ε (H s) := by rw [abs_mul, hw_abs s]
  · intro s
    have hP := hClos.2.1 s
    let S := sSup (range fun s' => |Tc / H s'|)
    have hSq : localScale Cσ ε (H s) ^ 2 = localScale |Cσ| ε (H s) ^ 2 := by
      rw [← sq_abs (localScale Cσ ε (H s)), hw_abs s]
    have hS_nn : 0 ≤ 1 + S := by
      by_cases hBdd : BddAbove (range fun s' => |Tc / H s'|)
      · have hge : 0 ≤ S := le_csSup_of_le hBdd ⟨0, rfl⟩ (abs_nonneg _)
        linarith only [hge]
      · have h0 : S = 0 := Real.sSup_of_not_bddAbove hBdd
        linarith only [h0]
    have hCR_abs : CR0 * (1 + S) * localScale Cσ ε (H s) ^ 2 ≤
        |CR0| * (1 + S) * localScale |Cσ| ε (H s) ^ 2 := by
      rw [hSq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self CR0) hS_nn) (sq_nonneg _)
    have hP2_abs : |CR0| * (1 + S) * localScale |Cσ| ε (H s) ^ 2 ≤ 0.0025 := by
      by_cases hw0 : localScale Cσ ε (H s) = 0
      · have hw_abs0 : localScale |Cσ| ε (H s) = 0 := by rw [← hw_abs s, hw0, abs_zero]
        rw [hw_abs0]
        norm_num
      · have hWpos : 0 < (1 + S) * localScale Cσ ε (H s) ^ 2 := by
          have hS1 : 0 < 1 + S := by
            by_cases hBdd : BddAbove (range fun s' => |Tc / H s'|)
            · rw [show S = sSup (range fun s' => |Tc / H s'|) from rfl] at *
              exact lt_of_lt_of_le zero_lt_one (by linarith only [le_csSup_of_le hBdd ⟨0, rfl⟩ (abs_nonneg _)])
            · have hS0 : S = 0 := Real.sSup_of_not_bddAbove hBdd
              linarith only [hS0]
          exact mul_pos hS1 (sq_pos_of_ne_zero hw0)
        have hCR_nn : 0 ≤ CR0 := by
          have hProd : 0 ≤ CR0 * ((1 + S) * localScale Cσ ε (H s) ^ 2) := by
            calc 0 ≤ |E s / H s| := abs_nonneg _
              _ ≤ CR0 * (1 + S) * localScale Cσ ε (H s) ^ 2 := hP.1
              _ = CR0 * ((1 + S) * localScale Cσ ε (H s) ^ 2) := by ring
          exact nonneg_of_mul_nonneg_left hProd hWpos
        rw [abs_of_nonneg hCR_nn, ← hSq]
        exact hP.2
    exact ⟨hP.1.trans hCR_abs, hP2_abs⟩
  · intro s j hj
    have hR := hClos.2.2 s j hj
    refine hR.trans ?_
    have hMin_nn : 0 ≤ min 1 (H s) ^ omega :=
      Real.rpow_nonneg (le_min zero_le_one (hH_pos s).le) _
    by_cases hCσ_nn : 0 ≤ Cσ
    · have hSc_eq : localScale |Cσ| ε (H s) = localScale Cσ ε (H s) := by
        change |Cσ| * ε * min 1 (H s) ^ omega = Cσ * ε * min 1 (H s) ^ omega
        rw [abs_of_nonneg hCσ_nn]
      rw [hSc_eq]
      exact mul_le_mul_of_nonneg_right (le_abs_self ΨR)
        (Real.rpow_nonneg (mul_nonneg (mul_nonneg hCσ_nn hε) hMin_nn) _)
    · have hCσ_lt : Cσ < 0 := lt_of_not_ge hCσ_nn
      have hw_le : localScale Cσ ε (H s) ≤ 0 := by
        change Cσ * ε * min 1 (H s) ^ omega ≤ 0
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hCσ_lt.le hε) hMin_nn
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · have hMin_eq : min (4 + ((0 : ℕ) : ℝ)) kappa = (4 : ℝ) := by
          norm_num [kappa, AppF.Lemma04Statement.alphaStar]
        rw [hMin_eq]
        have hP4 : localScale Cσ ε (H s) ^ (4 : ℝ) = localScale |Cσ| ε (H s) ^ (4 : ℝ) := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
            ← (by decide : Even 4).pow_abs, hw_abs s]
        rw [hP4]
        exact mul_le_mul_of_nonneg_right (le_abs_self ΨR)
          (Real.rpow_nonneg (mul_nonneg (mul_nonneg (abs_nonneg Cσ) hε) hMin_nn) _)
      · have hk : kappa = (9 / 2 : ℝ) := by unfold kappa AppF.Lemma04Statement.alphaStar; norm_num
        have hMin_eq : min (4 + (j : ℝ)) kappa = (9 / 2 : ℝ) := by
          rw [hk]
          have hj4 : (9 / 2 : ℝ) ≤ 4 + (j : ℝ) := by
            have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj_pos
            linarith only [hj1]
          exact min_eq_right hj4
        rw [hMin_eq]
        rcases eq_or_lt_of_le hw_le with hw0 | hw_neg
        · rw [hw0, Real.zero_rpow (by norm_num), mul_zero]
          exact mul_nonneg (abs_nonneg _)
            (Real.rpow_nonneg (mul_nonneg (mul_nonneg (abs_nonneg Cσ) hε) hMin_nn) _)
        · have hCos : Real.cos ((9 / 2 : ℝ) * Real.pi) = 0 := by
            rw [show (9 / 2 : ℝ) * Real.pi = Real.pi / 2 + (2 : ℤ) * (2 * Real.pi) by ring]
            rw [Real.cos_add_int_mul_two_pi, Real.cos_pi_div_two]
          have hZero : localScale Cσ ε (H s) ^ (9 / 2 : ℝ) = 0 := by
            rw [Real.rpow_def_of_neg hw_neg, hCos, mul_zero]
          rw [hZero, mul_zero]
          exact mul_nonneg (abs_nonneg _)
            (Real.rpow_nonneg (mul_nonneg (mul_nonneg (abs_nonneg Cσ) hε) hMin_nn) _)

theorem overlapUnique_of_s07 {L : ℝ} [Fact (0 < L)]
    (hS07 : S07.Prop01Statement.statement) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    S07.Prop01ContinuationMaximal.PositiveStokesOverlapUnique (L := L) 1 1 α := by
  intro T S h₀ h g he ge
  by_cases hMinPos : 0 < min T S
  · have hT : 0 < T := hMinPos.trans_le (min_le_left _ _)
    have hS : 0 < S := hMinPos.trans_le (min_le_right _ _)
    obtain ⟨valuesHi, _, _, _, _, _, hValues, _⟩ := he.2.2.1
    have h0_mem : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
    have h0_eq : (fun z => (valuesHi 0 : AddCircle L → ℝ) z) = h₀ := by
      funext z
      exact (congrFun (hValues 0 h0_mem).1 z).trans (congrFun he.1 z)
    have hPos0 : ∀ z, 0 < valuesHi 0 z := fun z => by
      have hEz := congrFun (hValues 0 h0_mem).1 z
      change (valuesHi 0 : AddCircle L → ℝ) z = h 0 z at hEz
      rw [hEz]
      exact he.2.1 0 h0_mem z
    obtain ⟨Tmax, w, hMax, _⟩ := (hS07 L 1 1 zero_lt_one zero_lt_one α hα₀ hα₁).1 (valuesHi 0) hPos0
    rw [show (fun z => (valuesHi 0 : AddCircle L → ℝ) z) = h₀ from h0_eq] at hMax
    have hw1 : EqOn h w (Ico 0 T) := (hMax.2.2 T hT h he).2
    have hw2 : EqOn g w (Ico 0 S) := (hMax.2.2 S hS g ge).2
    intro t ht
    exact (hw1 ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩).trans
      (hw2 ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩).symm
  · intro t ht
    exfalso
    exact hMinPos (ht.1.trans_lt ht.2)

private theorem localExistence_of_s07 {L : ℝ} [Fact (0 < L)]
    (hS07 : S07.Prop01Statement.statement) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (g₀ : LittleHolder L 3 α) (hg₀ : ∀ z, 0 < g₀ z) :
    ∃ (U : Set (LittleHolder L 3 α)) (S : ℝ), IsOpen U ∧ g₀ ∈ U ∧ 0 < S ∧
      ∀ g ∈ U, (∀ z, 0 < g z) →
        ∃ w, IsPositiveStokesEvolution 1 1 α S (fun z => g z) w := by
  obtain ⟨T₀, hT₀, U, _, _, hU_open, hg₀_mem, _, _, hAfter⟩ :=
    (hS07 L 1 1 zero_lt_one zero_lt_one α hα₀ hα₁).2.1 g₀ hg₀
  refine ⟨U, T₀, hU_open, hg₀_mem, hT₀, fun g hg _ => ?_⟩
  obtain ⟨T₁, w, hT₀T₁, hw, _⟩ := (hAfter g hg).2
  have hSub : Ico (0 : ℝ) T₀ ⊆ Ico 0 T₁ := Ico_subset_Ico_right hT₀T₁.le
  obtain ⟨hwInit, hwPos, ⟨v₃, v₂, d₂, hc₃, hc₂, hd₂, hvals, hder⟩, u, p, hSt, hKin⟩ := hw
  refine ⟨w, hwInit, fun t ht => hwPos t (hSub ht),
    ⟨v₃, v₂, d₂, hc₃.mono hSub, hc₂.mono hSub, hd₂.mono hSub,
      fun t ht => hvals t (hSub ht), fun t ht => (hder t (hSub ht)).mono hSub⟩,
    u, p, fun t ht => hSt t (hSub ht), hKin.mono hSub⟩

private theorem isUniqueMaximalStokesEvolution_of_withTop {L η γ α T₁ : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} {h : ℝ → AddCircle L → ℝ} (hT₁ : 0 < T₁)
    (hMax : S07.Prop01Statement.IsUniqueMaximalPositiveEvolution η γ α (T₁ : WithTop ℝ) h₀ h) :
    IsPositiveStokesEvolution η γ α T₁ h₀ h ∧ IsUniqueMaximalStokesEvolution η γ α T₁ h₀ h := by
  refine ⟨hMax.2.1 T₁ hT₁ le_rfl, ?_⟩
  refine ⟨fun T' hT' g hg => ?_, ?_⟩
  · have hRes := hMax.2.2 T' hT' g hg
    have hLe : T' ≤ T₁ := WithTop.coe_le_coe.mp hRes.1
    rw [min_eq_right hLe]
    exact hRes.2
  · rintro ⟨T', hT', g, hg, _⟩
    have hRes := hMax.2.2 T' (hT₁.trans hT') g hg
    have hLe : T' ≤ T₁ := WithTop.coe_le_coe.mp hRes.1
    linarith only [hT', hLe]

private theorem zSlice_surjective {L : ℝ} [Fact (0 < L)] {T : WithTop ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {π : ℝ → Pressure L} {A Z : ℝ → ℝ → ℝ}
    (hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u π A Z)
    {t : ℝ} (ht : t ∈ lifespan T) {U : ℝ} (hU : 0 < U)
    (hPos : ∀ s : ℝ, 0 < labelHeight h Z t s)
    (hBound : ∀ s : ℝ, labelHeight h Z t s ≤ U) :
    Function.Surjective (fun s : ℝ => Z s t) := by
  let φ : ℝ → ℝ := fun s => Z s t
  have hD (s : ℝ) : HasDerivAt φ ((labelHeight h Z t s ^ 2)⁻¹) s := hRed.inverseAxial s t ht
  have hCont : Continuous φ := continuous_iff_continuousAt.mpr (fun s => (hD s).continuousAt)
  let c : ℝ := (U ^ 2)⁻¹
  have hc : 0 < c := inv_pos.mpr (sq_pos_of_pos hU)
  have hSlope (s : ℝ) : c ≤ deriv φ s := by
    rw [(hD s).deriv]
    exact (inv_le_inv₀ (sq_pos_of_pos hU) (sq_pos_of_pos (hPos s))).mpr
      ((sq_le_sq₀ (hPos s).le hU.le).mpr (hBound s))
  let ψ (s : ℝ) : ℝ := φ s - c * s
  have hψD (s : ℝ) : HasDerivAt ψ (deriv φ s - c) s :=
    ((hD s).fun_sub ((hasDerivAt_id s).const_mul c)).congr_deriv (by
      rw [(hD s).deriv]; simp only [mul_one])
  have hψMono : Monotone ψ := monotone_of_deriv_nonneg (fun s => (hψD s).differentiableAt)
    (fun s => by rw [(hψD s).deriv]; exact sub_nonneg.mpr (hSlope s))
  have hTop : Tendsto φ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨max 0 ((B - φ 0) / c), fun s hs => ?_⟩
    have h1 : ψ 0 ≤ ψ s := hψMono ((le_max_left 0 _).trans hs)
    have hcs : B - φ 0 ≤ c * s := by
      have := (div_le_iff₀' hc).mp ((le_max_right 0 _).trans hs)
      linarith only [this]
    change φ 0 - c * 0 ≤ φ s - c * s at h1
    linarith only [h1, hcs]
  have hBot : Tendsto φ atBot atBot := by
    rw [tendsto_atBot_atBot]
    intro B
    refine ⟨min 0 ((B - φ 0) / c), fun s hs => ?_⟩
    have h1 : ψ s ≤ ψ 0 := hψMono (hs.trans (min_le_left 0 _))
    have hcs : c * s ≤ B - φ 0 := by
      have := (le_div_iff₀' hc).mp (hs.trans (min_le_right 0 _))
      linarith only [this]
    change φ s - c * s ≤ φ 0 - c * 0 at h1
    linarith only [h1, hcs]
  intro z
  obtain ⟨R₁, hR₁⟩ := (tendsto_atTop_atTop.mp hTop) z
  obtain ⟨R₂, hR₂⟩ := (tendsto_atBot_atBot.mp hBot) z
  let a := min R₂ 0
  let b := max R₁ 0
  have hab : a ≤ b := (min_le_right _ _).trans (le_max_right _ _)
  have hFa : φ a ≤ z := hR₂ a (min_le_left _ _)
  have hFb : z ≤ φ b := hR₁ b (le_max_left _ _)
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc hab hCont.continuousOn ⟨hFa, hFb⟩
  exact ⟨s, hs⟩

private theorem hasFDerivAt_of_continuous_partials_loc {F : ℝ × ℝ → ℝ}
    {dt dx : ℝ → ℝ → ℝ} {t₀ s₀ a b : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hSpace : ∀ t ∈ Ioo a b, ∀ s : ℝ, HasDerivAt (fun x => F (t, x)) (dx t s) s)
    (hTime : ∀ t ∈ Ioo a b, HasDerivAt (fun τ => F (τ, s₀)) (dt t s₀) t)
    (hdxCont : ContinuousOn (fun q : ℝ × ℝ => dx q.1 q.2) (Ioo a b ×ˢ univ)) :
    HasFDerivAt F
      (dt t₀ s₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + dx t₀ s₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (t₀, s₀) := by
  have hL : ContinuousLinearMap.fst ℝ ℝ ℝ (1, 0) = 1 ∧
      ContinuousLinearMap.snd ℝ ℝ ℝ (0, 1) = 1 := ⟨rfl, rfl⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hε₂ : 0 < ε / 2 := half_pos hε
  have hTimeDiff := (hasDerivAt_iff_isLittleO.mp (hTime t₀ ht₀)).bound hε₂
  obtain ⟨δT, hδT, hBT⟩ := Metric.mem_nhds_iff.mp hTimeDiff
  have hContAt : ContinuousAt (fun q : ℝ × ℝ => dx q.1 q.2) (t₀, s₀) :=
    hdxCont.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ s₀⟩)
  have hdxNear := Metric.continuousAt_iff'.mp hContAt (ε / 2) hε₂
  have hDom : Ioo a b ×ˢ (univ : Set ℝ) ∈ 𝓝 (t₀, s₀) :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ s₀⟩
  obtain ⟨δ₀, hδ₀, hBall₀⟩ := Metric.mem_nhds_iff.mp (hdxNear.and hDom)
  let δ := min δ₀ δT
  have hδ : 0 < δ := lt_min hδ₀ hδT
  have hBall (q : ℝ × ℝ) (hq : q ∈ Metric.ball (t₀, s₀) δ) :
      dist (dx q.1 q.2) (dx t₀ s₀) < ε / 2 ∧ q ∈ Ioo a b ×ˢ (univ : Set ℝ) :=
    hBall₀ (Metric.ball_subset_ball (min_le_left _ _) hq)
  have hBall_nhds : Metric.ball (0 : ℝ × ℝ) δ ∈ 𝓝 (0 : ℝ × ℝ) := Metric.ball_mem_nhds 0 hδ
  filter_upwards [hBall_nhds] with q hqBall
  have htq : (t₀ + q.1, s₀ + q.2) ∈ Metric.ball (t₀, s₀) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left,
      add_sub_cancel_left]
    simpa only [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] using hqBall
  have hqT : ‖F (t₀ + q.1, s₀) - F (t₀, s₀) - q.1 * dt t₀ s₀‖ ≤ ε / 2 * ‖q.1‖ := by
    have hq1_lt : t₀ + q.1 ∈ Metric.ball t₀ δT := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
      have hq12 : max |q.1| |q.2| < δ := by
        simpa only [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] using hqBall
      exact ((le_max_left _ _).trans_lt hq12).trans_le (min_le_right _ _)
    have hB := hBT hq1_lt
    change ‖F (t₀ + q.1, s₀) - F (t₀, s₀) - (t₀ + q.1 - t₀) • dt t₀ s₀‖ ≤
      ε / 2 * ‖t₀ + q.1 - t₀‖ at hB
    simpa only [add_sub_cancel_left, smul_eq_mul] using hB
  have hMvt : ∀ s ∈ Icc (min s₀ (s₀ + q.2)) (max s₀ (s₀ + q.2)),
      HasDerivAt (fun x => F (t₀ + q.1, x)) (dx (t₀ + q.1) s) s := fun s _ =>
    hSpace (t₀ + q.1) (hBall _ htq).2.1 s
  have hInt : ∀ s ∈ Icc (min s₀ (s₀ + q.2)) (max s₀ (s₀ + q.2)),
      |dx (t₀ + q.1) s - dx t₀ s₀| ≤ ε / 2 := fun s hs => by
    have hDist_s : |s - s₀| ≤ |q.2| := by
      rcases le_total s₀ (s₀ + q.2) with hle | hge
      · rw [min_eq_left hle, max_eq_right hle] at hs
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (by linarith only [hle])]
        linarith only [hs.2]
      · rw [min_eq_right hge, max_eq_left hge] at hs
        rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos (by linarith only [hge])]
        linarith only [hs.1]
    have hInBall : (t₀ + q.1, s) ∈ Metric.ball (t₀, s₀) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
      have hq12 : max |q.1| |q.2| < δ := by
        simpa only [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] using hqBall
      exact max_lt ((le_max_left _ _).trans_lt hq12) (hDist_s.trans_lt ((le_max_right _ _).trans_lt hq12))
    exact (hBall _ hInBall).1.le
  have hMVT_res : ∃ ξ ∈ Icc (min s₀ (s₀ + q.2)) (max s₀ (s₀ + q.2)),
      F (t₀ + q.1, s₀ + q.2) - F (t₀ + q.1, s₀) = q.2 * dx (t₀ + q.1) ξ := by
    by_cases hq2 : q.2 = 0
    · refine ⟨s₀, ⟨min_le_left _ _, le_max_left _ _⟩, ?_⟩
      simp [hq2]
    · rcases lt_or_gt_of_ne hq2 with hneg | hpos
      · have hlt : s₀ + q.2 < s₀ := by linarith only [hneg]
        obtain ⟨ξ, hξ, hSl⟩ := exists_hasDerivAt_eq_slope (fun x => F (t₀ + q.1, x))
          (dx (t₀ + q.1)) hlt
          (fun x hx => (hMvt x (by rw [min_eq_right hlt.le, max_eq_left hlt.le]; exact hx)).continuousAt.continuousWithinAt)
          (fun x hx => hMvt x (by rw [min_eq_right hlt.le, max_eq_left hlt.le]; exact Ioo_subset_Icc_self hx))
        refine ⟨ξ, ?_, ?_⟩
        · rw [min_eq_right hlt.le, max_eq_left hlt.le]
          exact Ioo_subset_Icc_self hξ
        · have hSub : F (t₀ + q.1, s₀) - F (t₀ + q.1, s₀ + q.2) =
              (s₀ - (s₀ + q.2)) * dx (t₀ + q.1) ξ := by
            rw [hSl, mul_div_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
          linarith only [hSub]
      · have hlt : s₀ < s₀ + q.2 := by linarith only [hpos]
        obtain ⟨ξ, hξ, hSl⟩ := exists_hasDerivAt_eq_slope (fun x => F (t₀ + q.1, x))
          (dx (t₀ + q.1)) hlt
          (fun x hx => (hMvt x (by rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact hx)).continuousAt.continuousWithinAt)
          (fun x hx => hMvt x (by rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact Ioo_subset_Icc_self hx))
        refine ⟨ξ, ?_, ?_⟩
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
          exact Ioo_subset_Icc_self hξ
        · have hSub : F (t₀ + q.1, s₀ + q.2) - F (t₀ + q.1, s₀) =
              (s₀ + q.2 - s₀) * dx (t₀ + q.1) ξ := by
            rw [hSl, mul_div_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
          linarith only [hSub]
  obtain ⟨ξ, hξ, hEq⟩ := hMVT_res
  have hDiff_norm : ‖F (t₀ + q.1, s₀ + q.2) - F (t₀, s₀) -
      (q.1 * dt t₀ s₀ + q.2 * dx t₀ s₀)‖ ≤ ε * ‖q‖ := by
    have hSplit : F (t₀ + q.1, s₀ + q.2) - F (t₀, s₀) - (q.1 * dt t₀ s₀ + q.2 * dx t₀ s₀) =
        (F (t₀ + q.1, s₀) - F (t₀, s₀) - q.1 * dt t₀ s₀) +
          q.2 * (dx (t₀ + q.1) ξ - dx t₀ s₀) := by linarith only [hEq]
    rw [hSplit]
    refine (norm_add_le _ _).trans ?_
    have hSpace_bd : ‖q.2 * (dx (t₀ + q.1) ξ - dx t₀ s₀)‖ ≤ ε / 2 * ‖q.2‖ := by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hInt ξ hξ) (abs_nonneg q.2)
    have hq1_le : ‖q.1‖ ≤ ‖q‖ := by
      simpa only [Prod.norm_def] using le_max_left ‖q.1‖ ‖q.2‖
    have hq2_le : ‖q.2‖ ≤ ‖q‖ := by
      simpa only [Prod.norm_def] using le_max_right ‖q.1‖ ‖q.2‖
    calc ‖F (t₀ + q.1, s₀) - F (t₀, s₀) - q.1 * dt t₀ s₀‖ +
          ‖q.2 * (dx (t₀ + q.1) ξ - dx t₀ s₀)‖
        ≤ ε / 2 * ‖q.1‖ + ε / 2 * ‖q.2‖ := add_le_add hqT hSpace_bd
      _ ≤ ε / 2 * ‖q‖ + ε / 2 * ‖q‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hq1_le hε₂.le)
            (mul_le_mul_of_nonneg_left hq2_le hε₂.le)
      _ = ε * ‖q‖ := by ring
  change ‖F (t₀ + q.1, s₀ + q.2) - F (t₀, s₀) -
      (dt t₀ s₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + dx t₀ s₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) q‖ ≤
    ε * ‖q‖
  simpa only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_comm (dt t₀ s₀), mul_comm (dx t₀ s₀)] using hDiff_norm

private theorem continuousOn_prefix_to_lifespan {T : WithTop ℝ} {φ : ℝ → ℝ}
    (hPre : ∀ tb ∈ lifespan T, ContinuousOn φ (Icc 0 tb)) :
    ContinuousOn φ (lifespan T) := by
  intro t ht
  obtain ⟨tb, htb0, htbT⟩ : ∃ tb : ℝ, t < tb ∧ (tb : WithTop ℝ) < T := by
    cases hEq : T with
    | top => exact ⟨t + 1, lt_add_one t, WithTop.coe_lt_top _⟩
    | coe T₁ =>
      have ht₁ : t < T₁ := WithTop.coe_lt_coe.mp (hEq ▸ ht.2)
      exact ⟨(t + T₁) / 2, by linarith only [ht₁], WithTop.coe_lt_coe.mpr (by linarith only [ht₁])⟩
  have htb_life : tb ∈ lifespan T := ⟨ht.1.trans htb0.le, htbT⟩
  have hNear : Icc (0 : ℝ) tb ∈ 𝓝[lifespan T] t := by
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Iio tb, Iio_mem_nhds htb0, ?_⟩
    rintro r ⟨hrIio, hrLife⟩
    exact ⟨hrLife.1, hrIio.le⟩
  exact ((hPre tb htb_life) t ⟨ht.1, htb0.le⟩).mono_of_mem_nhdsWithin hNear

private theorem jointSpatialJets_reindex {n : ℕ} {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {f : A → ℝ → ℝ} (hf : AppF.JointSpatialJets n f)
    {φ : B → A} (hφ : Continuous φ) : AppF.JointSpatialJets n (fun b => f (φ b)) :=
  ⟨fun b => hf.slices (φ b), fun j hj =>
    (hf.joint j hj).comp ((hφ.comp continuous_fst).prodMk continuous_snd)⟩

/-! ### Part 1: Finite blow-up time and terminal mass asymptotics -/

/-- Exact terminal data extracted from `Theorem01Bootstrap` + `S04.Prop02Selected` +
`S08.PhysicalChartLimits` + `S08.SimilarityTail`. -/
structure TerminalBundle {s : ℝ} (setup : BootstrapSetup s) [Fact (0 < 1 / setup.ε)]
    (f : PeriodicSobolev (1 / setup.ε) s) where
  p : PositiveInitialNeckClass (1 / setup.ε) s setup.c setup.κ
    (-((1 / setup.ε) / 2)) (-setup.b) (-setup.d) setup.d setup.b ((1 / setup.ε) / 2)
  hpf : p.val.val = f
  T₁ : ℝ
  hT₁ : 0 < T₁
  h : ℝ → AddCircle (1 / setup.ε) → ℝ
  u : ℝ → Velocity (1 / setup.ε)
  π : ℝ → Pressure (1 / setup.ε)
  A : ℝ → ℝ → ℝ
  Z : ℝ → ℝ → ℝ
  hRed : VolumeLabelReduction (L := 1 / setup.ε) 1 1 (Ico 0 T₁) 0 h u π A Z
  hEvo : IsPositiveStokesEvolution (L := 1 / setup.ε) 1 1 alphaStar T₁ f.continuousProfile h
  hMax : IsUniqueMaximalStokesEvolution (L := 1 / setup.ε) 1 1 alphaStar T₁ f.continuousProfile h
  hSmooth : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun tz : ℝ × ℝ => liftCircle (1 / setup.ε) (h tz.1) tz.2)
    {tz : ℝ × ℝ | 0 < tz.1 ∧ tz.1 < T₁}
  hS08Evo : S08.Prop01Statement.Evolution (L := 1 / setup.ε) (T₁ : WithTop ℝ)
    f.continuousProfile h u π
  S : Setting (1 / setup.ε)
  hST : S.T = (T₁ : WithTop ℝ)
  hSν : S.ν = alphaStar
  hSh : S.h = h
  hSu : S.u = u
  hSπ : S.π = π
  hSA : S.A = A
  hSZ : S.Z = Z
  hS_conc : AppF.Lemma05Statement.conclusion S
  origin : ℝ
  a : ℝ
  b' : ℝ
  center : ℝ → ℝ
  hS_per_pos : 0 < volumePeriod h 0
  Hout : ℝ
  hHout : Hout = setup.c + setup.Bd * 1 / 2 + 1
  hH_upper : ∀ t ∈ Ico 0 T₁, ∀ s : ℝ, labelHeight h Z t s ≤ Hout
  hTens_ratio : ∀ t ∈ Ico 0 T₁, ∀ s : ℝ,
    0 < tension 1 1 h u π t / labelHeight h Z t s ∧
    tension 1 1 h u π t / labelHeight h Z t s < 3 / 2
  hClos : ∀ t ∈ Ico 0 T₁,
    ClosureEstimates setup.C₅ setup.CR0 setup.ΨR setup.Cσ setup.ε
      (tension 1 1 h u π t) (labelHeight h Z t) (labelError 1 1 h u π Z t)
      (labelRemainder h u π Z t) (fun j => labelJet h Z t j)
  F : VolumeEvolution (volumePeriod h 0) (1 / setup.ε) 0 T₁
  hF_h : F.h = fun t => liftCircle (1 / setup.ε) (h t)
  hF_Z : ∀ t ∈ Ioo 0 T₁, ∀ s : ℝ, F.Z t s = Z s t
  hF_H : ∀ t ∈ Ioo 0 T₁, ∀ s : ℝ, F.H t s = labelHeight h Z t s
  sStar : ℝ
  lengthScale : ℝ
  hLengthScale : 0 < lengthScale
  Zlim : ℝ → ℝ
  Hlim : ℝ → ℝ
  hPinchRate : HasPinchRate h deltaZero 1 1 T₁
  hZlim : TendstoUniformly F.Z Zlim (𝓝[<] T₁)
  hSimLim : @HasSimilarityLimit (1 / setup.ε) h
    (Similarity.eulerianProfile deltaZero two_lt_deltaZero) deltaZero 1 1 T₁
    (Zlim sStar : AddCircle (1 / setup.ε)) lengthScale
  hHlim_per : Function.Periodic Hlim (1 / setup.ε)
  hHlim_pos : ∀ x ∈ (periodicOrbit (1 / setup.ε) (Zlim sStar))ᶜ, 0 < Hlim x
  hHlim_conv : TendstoLocallyUniformlyOn F.h Hlim (𝓝[<] T₁)
    (periodicOrbit (1 / setup.ε) (Zlim sStar))ᶜ
  hExtVel : ∀ K : Set ℝ, IsCompact K →
    K ⊆ (periodicOrbit (1 / setup.ε) (Zlim sStar))ᶜ →
    ∃ B : ℝ, ∀ᶠ t in 𝓝[<] T₁, ∀ x ∈ K, |F.Q t x / (Real.pi * F.h t x ^ 2)| ≤ B

/-! ### Auxiliary gluing lemma: overlapping collar charts agree on an open 2D neighborhood -/

private theorem regularNeck_shrink {D : Set ℝ} {H : ℝ → ℝ → ℝ} {center : ℝ → ℝ}
    {a b' r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hr : r₂ ≤ r₁)
    (hReg0 : RegularNeck D H center a b')
    (hReg : RegularNeck D H center (a - r₁) (b' + r₁)) :
    RegularNeck D H center (a - r₂) (b' + r₂) := by
  have hSubIcc : Icc (a - r₂) (b' + r₂) ⊆ Icc (a - r₁) (b' + r₁) := fun s hs =>
    ⟨by linarith only [hs.1, hr], by linarith only [hs.2, hr]⟩
  have hSubIco : ∀ t, Ico (a - r₂) (center t) ⊆ Ico (a - r₁) (center t) := fun t s hs =>
    ⟨by linarith only [hs.1, hr], hs.2⟩
  have hSubIoc : ∀ t, Ioc (center t) (b' + r₂) ⊆ Ioc (center t) (b' + r₁) := fun t s hs =>
    ⟨hs.1, by linarith only [hs.2, hr]⟩
  refine
    { interior := fun t ht =>
        ⟨by linarith only [(hReg0.interior t ht).1, hr₂],
         by linarith only [(hReg0.interior t ht).2, hr₂]⟩
      uniqueMinimum := fun t ht s hs hne => hReg.uniqueMinimum t ht s (hSubIcc hs) hne
      nondegenerate := hReg.nondegenerate
      decreasing := fun t ht s hs => hReg.decreasing t ht s (hSubIco t hs)
      increasing := fun t ht s hs => hReg.increasing t ht s (hSubIoc t hs) }

/-- On `[0, tb₁]` with `tb₁ ≤ tb₂` and `0 < r₂ ≤ r₁`, the larger-collar and smaller-collar
normalized inverse charts agree on `[signedLeft (a - r₂), signedRight (b' + r₂)]`. -/
private theorem collar_normalizedNeckInverse_eq {tb₁ tb₂ S_per a b' r₁ r₂ : ℝ}
    {H : ℝ → ℝ → ℝ} {center m : ℝ → ℝ}
    (htb₁ : 0 ≤ tb₁) (htb : tb₁ ≤ tb₂) (hS : 0 < S_per) (hb_gap : b' - a < S_per / 4)
    (hr₁ : 0 < r₁) (hr₁S : r₁ < S_per / 8) (hr₂ : 0 < r₂) (hr : r₂ ≤ r₁)
    (hH_jets₁ : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb₁ => H t))
    (hH_jets₂ : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb₂ => H t))
    (hPos₂ : ∀ t ∈ Icc 0 tb₂, ∀ s : ℝ, 0 < H t s)
    (hMin₂ : ∀ t ∈ Icc 0 tb₂, ∀ s : ℝ, H t (center t) ≤ H t s)
    (hm_eq₂ : ∀ t ∈ Icc 0 tb₂, m t = H t (center t))
    (hReg₂ : RegularNeck (Icc 0 tb₂) H center a b')
    (hCol₁ : RegularNeck (Icc 0 tb₁) H center (a - r₁) (b' + r₁))
    (hCol₂ : RegularNeck (Icc 0 tb₂) H center (a - r₂) (b' + r₂)) :
    let ℓ := curvatureLength deltaZero two_lt_deltaZero H center m
    ∀ t ∈ Icc 0 tb₁,
      ∀ y ∈ Icc (signedLeft deltaZero H center m (a - r₂) t)
                (signedRight deltaZero H center m (b' + r₂) t),
        normalizedNeckInverse deltaZero H center m ℓ (a - r₁) (b' + r₁) t y =
          normalizedNeckInverse deltaZero H center m ℓ (a - r₂) (b' + r₂) t y := by
  dsimp only
  let ℓ := curvatureLength deltaZero two_lt_deltaZero H center m
  have htb₂ : 0 ≤ tb₂ := htb₁.trans htb
  have hSub : Icc 0 tb₁ ⊆ Icc 0 tb₂ := Icc_subset_Icc_right htb
  have hReg₁ : RegularNeck (Icc 0 tb₁) H center a b' :=
    ⟨fun t ht => hReg₂.interior t (hSub ht),
     fun t ht s hs hne => hReg₂.uniqueMinimum t (hSub ht) s hs hne,
     fun t ht => hReg₂.nondegenerate t (hSub ht),
     fun t ht s hs => hReg₂.decreasing t (hSub ht) s hs,
     fun t ht s hs => hReg₂.increasing t (hSub ht) s hs⟩
  have hr₂S : r₂ < S_per / 8 := hr.trans_lt hr₁S
  have hColRes₁ := collar_neck_identities htb₁ hS hb_gap hr₁ hr₁S hH_jets₁
    (fun t ht => hPos₂ t (hSub ht)) (fun t ht => hMin₂ t (hSub ht))
    (fun t ht => hm_eq₂ t (hSub ht)) hReg₁ hCol₁
  have hColRes₂ := collar_neck_identities htb₂ hS hb_gap hr₂ hr₂S hH_jets₂
    hPos₂ hMin₂ hm_eq₂ hReg₂ hCol₂
  have hJets₁ : PhysicalNeckJets (Icc 0 tb₁) deltaZero (a - r₁) (b' + r₁) H center m ℓ :=
    hColRes₁.2.2.2.2.2.2.2.1
  have hJets₂ : PhysicalNeckJets (Icc 0 tb₂) deltaZero (a - r₂) (b' + r₂) H center m ℓ :=
    hColRes₂.2.2.2.2.2.2.2.1
  intro t ht y hy
  have ht₂ : t ∈ Icc 0 tb₂ := hSub ht
  have hMap₂ := hJets₂.rawMapsTo t ht₂ hy
  have hRight₂ := hJets₂.rawRightInverse t ht₂ hy
  have hIn₁ : rawNeckInverse deltaZero H center m (a - r₂) (b' + r₂) t y ∈ Icc (a - r₁) (b' + r₁) :=
    ⟨by linarith only [hMap₂.1, hr], by linarith only [hMap₂.2, hr]⟩
  have hCenter_col : center t ∈ Ioo (a - r₂) (b' + r₂) := hCol₂.interior t ht₂
  have hStrict₁ := hJets₁.strictMono t ht
  have hLeft_le : signedLeft deltaZero H center m (a - r₁) t ≤
      signedLeft deltaZero H center m (a - r₂) t := by
    have ha₁_in : a - r₁ ∈ Icc (a - r₁) (b' + r₁) :=
      ⟨le_rfl, by linarith only [hCenter_col.1, hCenter_col.2, hr]⟩
    have ha₂_in : a - r₂ ∈ Icc (a - r₁) (b' + r₁) :=
      ⟨by linarith only [hr], by linarith only [hCenter_col.1, hCenter_col.2, hr]⟩
    have h1 : signedLeft deltaZero H center m (a - r₁) t =
        signedForward deltaZero H center m t (a - r₁) := rfl
    have h2 : signedLeft deltaZero H center m (a - r₂) t =
        signedForward deltaZero H center m t (a - r₂) := rfl
    rw [h1, h2]
    exact hStrict₁.monotoneOn ha₁_in ha₂_in (by linarith only [hr])
  have hRight_le : signedRight deltaZero H center m (b' + r₂) t ≤
      signedRight deltaZero H center m (b' + r₁) t := by
    have hb₂_in : b' + r₂ ∈ Icc (a - r₁) (b' + r₁) :=
      ⟨by linarith only [hCenter_col.1, hCenter_col.2, hr], by linarith only [hr]⟩
    have hb₁_in : b' + r₁ ∈ Icc (a - r₁) (b' + r₁) :=
      ⟨by linarith only [hCenter_col.1, hCenter_col.2, hr], le_rfl⟩
    have h1 : signedRight deltaZero H center m (b' + r₂) t =
        signedForward deltaZero H center m t (b' + r₂) := rfl
    have h2 : signedRight deltaZero H center m (b' + r₁) t =
        signedForward deltaZero H center m t (b' + r₁) := rfl
    rw [h1, h2]
    exact hStrict₁.monotoneOn hb₂_in hb₁_in (by linarith only [hr])
  have hy₁ : y ∈ Icc (signedLeft deltaZero H center m (a - r₁) t)
      (signedRight deltaZero H center m (b' + r₁) t) :=
    ⟨hLeft_le.trans hy.1, hy.2.trans hRight_le⟩
  have hMap₁ := hJets₁.rawMapsTo t ht hy₁
  have hRight₁ := hJets₁.rawRightInverse t ht hy₁
  have hRawEq : rawNeckInverse deltaZero H center m (a - r₁) (b' + r₁) t y =
      rawNeckInverse deltaZero H center m (a - r₂) (b' + r₂) t y :=
    hStrict₁.injOn hMap₁ hIn₁ (hRight₁.trans hRight₂.symm)
  dsimp only [normalizedNeckInverse]
  rw [hRawEq]

private theorem continuousOn_signedCollarEdges {tb S_per a b' r : ℝ}
    {H : ℝ → ℝ → ℝ} {center m : ℝ → ℝ}
    (htb : 0 ≤ tb) (hS : 0 < S_per) (hb_gap : b' - a < S_per / 4) (hr : 0 < r) (hrS : r < S_per / 8)
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => H t))
    (hPos : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, 0 < H t s)
    (hMin : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, H t (center t) ≤ H t s)
    (hm_eq : ∀ t ∈ Icc 0 tb, m t = H t (center t))
    (hReg : RegularNeck (Icc 0 tb) H center a b')
    (hCol : RegularNeck (Icc 0 tb) H center (a - r) (b' + r)) :
    ContinuousOn (signedLeft deltaZero H center m (a - r)) (Icc 0 tb) ∧
      ContinuousOn (signedRight deltaZero H center m (b' + r)) (Icc 0 tb) := by
  have hColRes := collar_neck_identities htb hS hb_gap hr hrS hH_jets hPos hMin hm_eq hReg hCol
  have hJets := hColRes.2.2.2.2.2.2.2.1
  exact ⟨hJets.leftContinuous, hJets.rightContinuous⟩

private theorem prefix_data_helper {s : ℝ} (setup : BootstrapSetup s) [Fact (0 < 1 / setup.ε)]
    (p : PositiveInitialNeckClass (1 / setup.ε) s setup.c setup.κ
      (-((1 / setup.ε) / 2)) (-setup.b) (-setup.d) setup.d setup.b ((1 / setup.ε) / 2))
    (e : ℝ ≃o ℝ)
    (_hInitTight : AppF.Prop01.InitialBounds (L₁ := 1)
      (AppF.modelScalarParameters weight S08.Prop01Statement.weight_le)
      p e setup.ε setup.Bd setup.CF setup.cLambda setup.CLambda setup.bEnd setup.BEnd setup.ηp
      (min setup.stage (chiMin deltaZero * setup.c / 4)) (min setup.dStar setup.dStarP2))
    {T : WithTop ℝ} {h : ℝ → AddCircle (1 / setup.ε) → ℝ} {u : ℝ → Velocity (1 / setup.ε)}
    {π : ℝ → Pressure (1 / setup.ε)} {A Z : ℝ → ℝ → ℝ}
    (hRed0 : VolumeLabelReduction (L := 1 / setup.ε) 1 1 (lifespan T) 0 h u π A Z)
    (hEvo0 : S08.Prop01Statement.Evolution (L := 1 / setup.ε) T p.val.val.continuousProfile h u π)
    (S : Setting (1 / setup.ε)) (hS_conc : AppF.Lemma05Statement.conclusion S)
    (hST : S.T = T) (hSh : S.h = h) (hSu : S.u = u) (hSπ : S.π = π) (hSZ : S.Z = Z)
    {origin a b' : ℝ} {center : ℝ → ℝ}
    (hS_pos : 0 < volumePeriod h 0)
    (hm₀_eq : labelHeight h Z 0 (center 0) = p.val.minHeight)
    (hCenterProp : ∀ t ∈ lifespan T,
      center t ∈ Icc origin (origin + volumePeriod h 0) ∧
        ∀ x : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t x)
    (hInitNeck : S08.Prop01Bootstrap.IsInitialSublevelNeck (labelHeight h Z 0) setup.c
      origin (volumePeriod h 0) a b')
    (P : S08.BootstrapContinuationAssembly.Parameters)
    (hP_delta : 2 < P.δ) (hP_delta_eq : P.δ = deltaZero)
    (hP_mu : P.μ = weight) (hP_etap : P.ηp = setup.ηp)
    (hB_all : ∀ t ∈ lifespan T,
      RegularNeck (Icc 0 t) (labelHeight h Z) center a b' ∧
        (∀ r ∈ Icc 0 t,
          (physicalFields hRed0 P hP_delta a b' center).toFields.left r < -P.cutoff ∧
            P.cutoff < (physicalFields hRed0 P hP_delta a b' center).toFields.right r) ∧
        Bounds (fun x₁ x₂ => x₁ < x₂) P
          (physicalFields hRed0 P hP_delta a b' center).toFields t)
    (hRest_all : ∀ t ∈ lifespan T,
      ClosureEstimates setup.C₅ setup.CR0 setup.ΨR setup.Cσ setup.ε
        (tension 1 1 h u π t) (labelHeight h Z t) (labelError 1 1 h u π Z t)
        (labelRemainder h u π Z t) (fun j => labelJet h Z t j) ∧
      S08.Prop01Bootstrap.ScalarImprovement P
        (physicalFields hRed0 P hP_delta a b' center).toFields
        (physicalFields hRed0 P hP_delta a b' center).M₀
        (physicalFields hRed0 P hP_delta a b' center).physicalM₁ t ∧
      S08.Prop01Bootstrap.ImprovedBounds P
        (physicalFields hRed0 P hP_delta a b' center).toFields t)
    (hPer₀_lift : Function.Periodic (liftCircle (1 / setup.ε) (h 0)) (1 / setup.ε))
    (hDiff₀_lift : Differentiable ℝ (liftCircle (1 / setup.ε) (h 0)))
    (hInitSlope : ∀ z : ℝ, |deriv (liftCircle (1 / setup.ε) (h 0)) z| ≤ setup.Bd * setup.ε)
    (hOuter₀ : ∀ z : ℝ, liftCircle (1 / setup.ε) (h 0) z < setup.c + setup.Bd * 1 / 2 + 1)
    (hm₀_cap : p.val.minHeight < chiMin deltaZero * setup.c / 4)
    (hH_jets_life : AppF.JointSpatialJets 10 (fun (t : lifespan T) => labelHeight h Z t))
    (hTimeDeriv_life : ∀ r ∈ lifespan T, ∀ s : ℝ,
      HasDerivWithinAt (fun τ => labelHeight h Z τ s)
        ((1 / 6 : ℝ) * (1 - (tension 1 1 h u π r - labelError 1 1 h u π Z r s) /
          labelHeight h Z r s))
        (lifespan T) r)
    (tb : ℝ) (htb : tb ∈ lifespan T) :
    let H := labelHeight h Z
    let E := labelError 1 1 h u π Z
    let Tc := tension 1 1 h u π
    let m := minimumHeight h Z center
    let ℓ := curvatureLength deltaZero two_lt_deltaZero H center m
    let C := physicalFields hRed0 P hP_delta a b' center
    let Hout : ℝ := setup.c + setup.Bd * 1 / 2 + 1
    (∃ dc dm dl : ℝ → ℝ,
      ContinuousOn dc (Icc 0 tb) ∧ ContinuousOn dm (Icc 0 tb) ∧ ContinuousOn dl (Icc 0 tb) ∧
      ∀ t ∈ Icc 0 tb,
        HasDerivWithinAt center (dc t) (Icc 0 tb) t ∧
        HasDerivWithinAt m (dm t) (Icc 0 tb) t ∧
        HasDerivWithinAt ℓ (dl t) (Icc 0 tb) t) ∧
    (AntitoneOn m (Icc 0 tb) ∧
      (∀ t ∈ Icc 0 tb, (∀ s : ℝ, m t ≤ H t s) ∧
        1 ≤ Tc t / m t ∧ Tc t / m t < 3 / 2 ∧
        (∀ s : ℝ, 0 < Tc t / H t s ∧ Tc t / H t s < 3 / 2)) ∧
      (∀ t ∈ Icc 0 tb, ∀ s : ℝ,
        (s : AddCircle (volumePeriod h 0)) ∉ ((fun x : ℝ => (x : AddCircle (volumePeriod h 0))) '' Icc a b') →
        setup.c + (5 / 48 : ℝ) * t ≤ H t s) ∧
      (∀ t ∈ Icc 0 tb, ∀ s : ℝ, H t s ≤ Hout)) ∧
    ContinuousOn m (Icc 0 tb) ∧
    ContinuousOn C.toFields.p (Icc 0 tb) ∧
    (∀ t ∈ Icc 0 tb,
      |(Tc t - E t (center t)) / H t (center t) - qOfDelta deltaZero| ≤ 3 / 200 ∧
      ∀ s : ℝ, |E t s / H t s| ≤ 3 / 200) ∧
    (∀ t ∈ Ioo 0 tb, HasDerivAt m ((1 - (qOfDelta deltaZero + C.toFields.p t)) / 6) t) ∧
    ContinuousOn Tc (Icc 0 tb) ∧
    AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => H t) ∧
    AppF.JointSpatialJets 8 (fun t : Icc (0 : ℝ) tb => E t) ∧
    AppF.JointSpatialJets 8 (fun t : Icc (0 : ℝ) tb => labelRemainder h u π Z t) ∧
    (∀ (n : ℕ), n ≤ 8 → ∀ a₀ b₀ : ℝ, a₀ ≤ b₀ →
      let Ht (t s : ℝ) := (1 / 6 : ℝ) * (1 - (Tc t - E t s) / H t s)
      ∃ f g : ℝ → C(Icc a₀ b₀, ℝ),
        ContinuousOn f (lifespan T) ∧ ContinuousOn g (lifespan T) ∧
        (∀ t ∈ lifespan T, ∀ s : Icc a₀ b₀,
          f t s = iteratedDeriv n (H t) s ∧ g t s = iteratedDeriv n (Ht t) s) ∧
        ∀ t ∈ lifespan T, HasDerivWithinAt f (g t) (lifespan T) t) := by
  dsimp only
  let L : ℝ := 1 / setup.ε
  have hL_pos : 0 < L := div_pos zero_lt_one setup.hε
  let H := labelHeight h Z
  let E := labelError 1 1 h u π Z
  let Tc := tension 1 1 h u π
  let m := minimumHeight h Z center
  let ℓ := curvatureLength deltaZero two_lt_deltaZero H center m
  let C := physicalFields hRed0 P hP_delta a b' center
  let Hout : ℝ := setup.c + setup.Bd * 1 / 2 + 1
  let _ : Fact (0 < volumePeriod h 0) := ⟨hS_pos⟩
  have hm_pos : ∀ t ∈ lifespan T, 0 < m t := fun t ht => hEvo0.positive t ht _
  have hUD : Icc 0 tb ⊆ lifespan T := fun _ ht =>
    ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt htb.2⟩
  have hReg_tb := (hB_all tb htb).1
  have hPre := hS_conc.prefixConclusion P hP_delta a b' tb center
  have hPre_S : tb ∈ lifespan S.T := by rw [hST]; exact htb
  have hReg_S : RegularNeck (Icc 0 tb) (labelHeight S.h S.Z) center a b' := by
    rw [hSh, hSZ]; exact hReg_tb
  have hMin_S : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, minimumHeight S.h S.Z center t ≤ labelHeight S.h S.Z t s := by
    intro t ht s
    rw [hSh, hSZ]
    exact (hCenterProp t (hUD ht)).2 s
  have hPreRes := hPre hPre_S hReg_S hMin_S
  have hDeriv : ∃ dc dm dl : ℝ → ℝ,
      ContinuousOn dc (Icc 0 tb) ∧ ContinuousOn dm (Icc 0 tb) ∧ ContinuousOn dl (Icc 0 tb) ∧
      ∀ t ∈ Icc 0 tb,
        HasDerivWithinAt center (dc t) (Icc 0 tb) t ∧
        HasDerivWithinAt m (dm t) (Icc 0 tb) t ∧
        HasDerivWithinAt ℓ (dl t) (Icc 0 tb) t := by
    have hCurv_eq : curvatureLength P.δ hP_delta H center m = ℓ := by
      have hCongr : ∀ (δ₁ δ₂ : ℝ) (h₁ : 2 < δ₁) (h₂ : 2 < δ₂), δ₁ = δ₂ →
          curvatureLength δ₁ h₁ H center m = curvatureLength δ₂ h₂ H center m :=
        fun _ _ _ _ heq => by subst heq; rfl
      exact hCongr P.δ deltaZero hP_delta two_lt_deltaZero hP_delta_eq
    rcases hPreRes.1 with ⟨dc, dm, dl, hdc, hdm, hdl, hd⟩
    refine ⟨dc, dm, dl, hdc, hdm, hdl, fun t ht => ?_⟩
    have hdt := hd t ht
    rw [hSh, hSZ, hCurv_eq] at hdt
    exact hdt
  have hm_c_tb : ContinuousOn m (Icc 0 tb) := by
    obtain ⟨_, dm, _, _, _, _, hd⟩ := hDeriv
    exact fun t ht => (hd t ht).2.1.continuousWithinAt
  have hp_c_tb : ContinuousOn C.toFields.p (Icc 0 tb) := by
    have hp_S := hPreRes.2.2.2.2.2.1
    have hEqP : EqOn (physicalFields S.hRed P hP_delta a b' center).toFields.p
        C.toFields.p (Icc 0 tb) := by
      intro t ht
      change (tension 1 1 S.h S.u S.π t - labelError 1 1 S.h S.u S.π S.Z t (center t)) /
          minimumHeight S.h S.Z center t - qOfDelta P.δ =
        (Tc t - E t (center t)) / m t - qOfDelta P.δ
      rw [hSh, hSu, hSπ, hSZ]
    exact hp_S.congr (fun t ht => (hEqP ht).symm)
  have hProv_tb : ∀ t ∈ Icc 0 tb,
      |(Tc t - E t (center t)) / H t (center t) - qOfDelta deltaZero| ≤ 3 / 200 ∧
      ∀ s : ℝ, |E t s / H t s| ≤ 3 / 200 := by
    intro t ht
    have ht_life : t ∈ lifespan T := hUD ht
    have hB_t := (hB_all t ht_life).2.2
    have hP_lt : |C.toFields.p t| < P.ηp * Real.exp (-P.μ * C.toFields.σ t) := hB_t.1.1
    have hσ_nn : 0 ≤ C.toFields.σ t := by
      change 0 ≤ ∫ τ in (0 : ℝ)..t, (6 * m τ)⁻¹
      exact intervalIntegral.integral_nonneg ht.1 fun τ hτ =>
        inv_nonneg.mpr (mul_nonneg (by norm_num)
          (hm_pos τ (hUD ⟨hτ.1, hτ.2.trans ht.2⟩)).le)
    have hPμ : 0 ≤ P.μ := by rw [hP_mu]; exact weight_spec.1.le
    have hExp_le : Real.exp (-P.μ * C.toFields.σ t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hPμ) hσ_nn)
    have hηp_le : P.ηp ≤ 3 / 200 := by
      rw [hP_etap]
      have := setup.hηp_mem.2
      linarith only [this, weight_spec.2.1]
    have hηp_nn : 0 ≤ P.ηp := by rw [hP_etap]; exact setup.hηp_mem.1.le
    have hp_eq : C.toFields.p t = (Tc t - E t (center t)) / H t (center t) - qOfDelta deltaZero := by
      change (Tc t - E t (center t)) / m t - qOfDelta P.δ =
        (Tc t - E t (center t)) / H t (center t) - qOfDelta deltaZero
      rw [hP_delta_eq]
      rfl
    have hp_small : |(Tc t - E t (center t)) / H t (center t) - qOfDelta deltaZero| ≤ 3 / 200 := by
      rw [← hp_eq]
      exact hP_lt.le.trans ((mul_le_of_le_one_right hηp_nn hExp_le).trans hηp_le)
    have hClos_t := (hRest_all t ht_life).1
    have he_small : ∀ s : ℝ, |E t s / H t s| ≤ 3 / 200 := fun s =>
      ((hClos_t.2.1 s).1.trans (hClos_t.2.1 s).2).trans (by norm_num)
    exact ⟨hp_small, he_small⟩
  have hm_d_tb : ∀ r ∈ Ioo 0 tb, HasDerivAt m ((1 - (qOfDelta deltaZero + C.toFields.p r)) / 6) r := by
    intro r hr
    have hrD : r ∈ lifespan T := hUD (Ioo_subset_Icc_self hr)
    obtain ⟨dc, _, _, _, _, _, hd⟩ := hDeriv
    have hCentreD : HasDerivAt center (dc r) r :=
      (hd r (Ioo_subset_Icc_self hr)).1.hasDerivAt (Icc_mem_nhds hr.1 hr.2)
    have hTimeD : HasDerivAt (fun τ => H τ (center r))
        ((1 / 6 : ℝ) * (1 - (Tc r - E r (center r)) / H r (center r))) r :=
      ((hTimeDeriv_life r hrD (center r)).mono hUD).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
    have hSpace : ∀ t ∈ Ioo 0 tb, ∀ s : ℝ, HasDerivAt (H t) (deriv (H t) s) s := fun t ht s =>
      ((hH_jets_life.slices ⟨t, hUD (Ioo_subset_Icc_self ht)⟩).of_le
        (by norm_num : (2 : ℕ∞ω) ≤ 10) |>.differentiable (by norm_num) s).hasDerivAt
    have hTimeAll : ∀ t ∈ Ioo 0 tb, HasDerivAt (fun τ => H τ (center r))
        ((1 / 6 : ℝ) * (1 - (Tc t - E t (center r)) / H t (center r))) t := fun t ht =>
      ((hTimeDeriv_life t (hUD (Ioo_subset_Icc_self ht)) (center r)).mono hUD).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
    have hdxCont : ContinuousOn (fun q : ℝ × ℝ => deriv (H q.1) q.2) (Ioo 0 tb ×ˢ univ) := by
      have hSub : Ioo 0 tb ×ˢ (univ : Set ℝ) ⊆ lifespan T ×ˢ univ :=
        prod_mono (Ioo_subset_Icc_self.trans hUD) Subset.rfl
      refine (continuousOn_iff_continuous_domRestrict.mpr ?_).mono hSub
      let lift : (lifespan T ×ˢ (univ : Set ℝ)) → lifespan T × ℝ := fun q => (⟨q.1.1, q.2.1⟩, q.1.2)
      have hLift : Continuous lift :=
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val)
      have hJ := (hH_jets_life.joint 1 (by decide)).comp hLift
      exact hJ.congr fun q => by simp only [lift, iteratedDeriv_one]; rfl
    have hF := hasFDerivAt_of_continuous_partials_loc
      (F := fun q : ℝ × ℝ => H q.1 q.2)
      (dt := fun t _ => (1 / 6 : ℝ) * (1 - (Tc t - E t (center r)) / H t (center r)))
      (dx := fun t s => deriv (H t) s)
      hr hSpace hTimeAll hdxCont
    have hCrit : HasDerivAt (H r) 0 (center r) := by
      have hd0 : deriv (H r) (center r) = 0 :=
        IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => (hCenterProp r hrD).2 s)
      simpa only [hd0] using hSpace r hr (center r)
    have hLin : 6 * ((1 / 6 : ℝ) * (1 - (Tc r - E r (center r)) / H r (center r))) =
        1 - (Tc r - E r (center r)) / m r := by
      change 6 * ((1 / 6 : ℝ) * (1 - (Tc r - E r (center r)) / m r)) = _
      ring
    exact @hasDerivAt_minimum_of_label_law deltaZero H center m C.toFields.p
      Tc (fun τ => E τ (center r)) r (dc r)
      ((1 / 6 : ℝ) * (1 - (Tc r - E r (center r)) / H r (center r))) _
      hF hCentreD hTimeD hCrit rfl hLin (by
        change (Tc r - E r (center r)) / m r - qOfDelta P.δ =
          (Tc r - E r (center r)) / m r - qOfDelta deltaZero
        rw [hP_delta_eq])
  have hm_d_tb' : ∀ r ∈ Ioo 0 tb,
      HasDerivAt (fun τ => labelHeight h Z τ (center τ))
        ((1 - (qOfDelta deltaZero +
          ((Tc r - E r (center r)) / H r (center r) - qOfDelta deltaZero))) / 6) r := by
    intro r hr
    have hd := hm_d_tb r hr
    change HasDerivAt (fun τ => labelHeight h Z τ (center τ))
      ((1 - (qOfDelta deltaZero + ((Tc r - E r (center r)) / H r (center r) - qOfDelta P.δ))) / 6) r at hd
    rw [hP_delta_eq] at hd
    exact hd
  have hCap := global_minimum_tension_height_cap (L₁ := 1) (L := L) (ε := setup.ε)
    (c := setup.c) (Bd := setup.Bd) (stage := chiMin deltaZero * setup.c / 4) (tb := tb)
    zero_lt_one setup.hε rfl setup.hc setup.hc₁ setup.hBd.le le_rfl hRed0 htb
    hEvo0.positive hPer₀_lift hDiff₀_lift hInitSlope hOuter₀ hS_pos hInitNeck
    (by
      change labelHeight h Z 0 (center 0) < chiMin deltaZero * setup.c / 4
      rw [hm₀_eq]
      exact hm₀_cap)
    hReg_tb hm_c_tb hm_d_tb'
    (fun s => (fun t ht => ((hTimeDeriv_life t (hUD ht) s).mono hUD).continuousWithinAt))
    (fun s t ht => (hTimeDeriv_life t (hUD ht) s).mono hUD)
    hProv_tb
  have hTc_cont : ContinuousOn Tc (Icc 0 tb) := by
    have hT := hS_conc.tension_cont
    rw [hST, hSh, hSu, hSπ] at hT
    exact (continuousOn_iff_continuous_domRestrict.mpr hT).mono hUD
  have hφ_cont : Continuous (fun t : Icc (0 : ℝ) tb => (⟨t.1, hUD t.2⟩ : lifespan T)) :=
    continuous_subtype_val.subtype_mk (fun t => hUD t.2)
  have hH_jets_tb : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => H t) :=
    @jointSpatialJets_reindex 10 (lifespan T) (Icc 0 tb) _ _
      (fun t => H t.1) hH_jets_life (fun t => ⟨t.1, hUD t.2⟩) hφ_cont
  have hE_jets_tb : AppF.JointSpatialJets 8 (fun t : Icc (0 : ℝ) tb => E t) := by
    have hJ := hS_conc.error_jets
    rw [hST, hSh, hSu, hSπ, hSZ] at hJ
    exact @jointSpatialJets_reindex 8 (lifespan T) (Icc 0 tb) _ _
      (fun t => E t.1) hJ (fun t => ⟨t.1, hUD t.2⟩) hφ_cont
  have hR_jets_tb : AppF.JointSpatialJets 8 (fun t : Icc (0 : ℝ) tb => labelRemainder h u π Z t) := by
    have hJ := hS_conc.remainder_jets
    rw [hST, hSh, hSu, hSπ, hSZ] at hJ
    exact @jointSpatialJets_reindex 8 (lifespan T) (Icc 0 tb) _ _
      (fun t => labelRemainder h u π Z t.1) hJ (fun t => ⟨t.1, hUD t.2⟩) hφ_cont
  refine ⟨hDeriv, hCap, hm_c_tb, hp_c_tb, hProv_tb, hm_d_tb, hTc_cont,
    hH_jets_tb, hE_jets_tb, hR_jets_tb, ?_⟩
  intro n hn a₀ b₀ hab₀
  obtain ⟨f₀, g₀, hf₀, hg₀, hEq₀, hd₀⟩ := hS_conc.height_time_jets n hn a₀ b₀ hab₀
  rw [hST] at hf₀ hg₀ hEq₀ hd₀
  refine ⟨f₀, g₀, hf₀, hg₀, fun t ht s => ?_, hd₀⟩
  have h1 := hEq₀ t ht s
  rw [hSh, hSu, hSπ, hSZ] at h1
  exact h1

private structure Part1Bundle {s : ℝ} (setup : BootstrapSetup s) [Fact (0 < 1 / setup.ε)]
    (f : PeriodicSobolev (1 / setup.ε) s) where
  p : PositiveInitialNeckClass (1 / setup.ε) s setup.c setup.κ
    (-((1 / setup.ε) / 2)) (-setup.b) (-setup.d) setup.d setup.b ((1 / setup.ε) / 2)
  e : ℝ ≃o ℝ
  hpf : p.val.val = f
  hInit : AppF.Prop01.InitialBounds (L₁ := 1)
    (AppF.modelScalarParameters weight S08.Prop01Statement.weight_le)
    p e setup.ε setup.Bd setup.CF setup.cLambda setup.CLambda setup.bEnd setup.BEnd setup.ηp
    setup.stage setup.dStar
  hInitTight : AppF.Prop01.InitialBounds (L₁ := 1)
    (AppF.modelScalarParameters weight S08.Prop01Statement.weight_le)
    p e setup.ε setup.Bd setup.CF setup.cLambda setup.CLambda setup.bEnd setup.BEnd setup.ηp
    (min setup.stage (chiMin deltaZero * setup.c / 4)) (min setup.dStar setup.dStarP2)
  T₁ : ℝ
  hT₁ : 0 < T₁
  h : ℝ → AddCircle (1 / setup.ε) → ℝ
  u : ℝ → Velocity (1 / setup.ε)
  π : ℝ → Pressure (1 / setup.ε)
  A : ℝ → ℝ → ℝ
  Z : ℝ → ℝ → ℝ
  hRed0 : VolumeLabelReduction (L := 1 / setup.ε) 1 1 (lifespan (T₁ : WithTop ℝ)) 0 h u π A Z
  hRed_ico : VolumeLabelReduction (L := 1 / setup.ε) 1 1 (Ico 0 T₁) 0 h u π A Z
  hT_pos : (0 : WithTop ℝ) < (T₁ : WithTop ℝ)
  hMax0 : S07.Prop01Statement.IsUniqueMaximalPositiveEvolution (L := 1 / setup.ε) 1 1 alphaStar
    (T₁ : WithTop ℝ) p.val.val.continuousProfile h
  hEvoT₁ : IsPositiveStokesEvolution (L := 1 / setup.ε) 1 1 alphaStar T₁ p.val.val.continuousProfile h
  hMaxT₁ : IsUniqueMaximalStokesEvolution (L := 1 / setup.ε) 1 1 alphaStar T₁ p.val.val.continuousProfile h
  hSmooth0 : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun tz : ℝ × ℝ => liftCircle (1 / setup.ε) (h tz.1) tz.2)
    {tz : ℝ × ℝ | 0 < tz.1 ∧ (tz.1 : WithTop ℝ) < (T₁ : WithTop ℝ)}
  hEvo0 : S08.Prop01Statement.Evolution (L := 1 / setup.ε) (T₁ : WithTop ℝ)
    p.val.val.continuousProfile h u π
  S : Setting (1 / setup.ε)
  hST : S.T = (T₁ : WithTop ℝ)
  hSν : S.ν = alphaStar
  hSh : S.h = h
  hSu : S.u = u
  hSπ : S.π = π
  hSA : S.A = A
  hSZ : S.Z = Z
  hS_conc : AppF.Lemma05Statement.conclusion S
  hFix_T : AppF.Lemma05BootstrapFields.FixedCylinderData (lifespan (T₁ : WithTop ℝ)) h u π
  origin : ℝ
  a : ℝ
  b' : ℝ
  center : ℝ → ℝ
  hOr : origin = p.labelCentre - p.volumePeriod / 2
  ha : a = p.labelLeft
  hb' : b' = p.labelRight
  hc0 : center 0 = p.labelCentre
  hm₀_eq : labelHeight h Z 0 (center 0) = p.val.minHeight
  hl₀_eq : curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center
    (minimumHeight h Z center) 0 = p.val.curvatureScale deltaZero two_lt_deltaZero
  hCenterProp : ∀ t ∈ Ico 0 T₁,
    center t ∈ Icc origin (origin + volumePeriod h 0) ∧
      ∀ x : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t x
  hCenterProp_T : ∀ t ∈ lifespan (T₁ : WithTop ℝ),
    center t ∈ Icc origin (origin + volumePeriod h 0) ∧
      ∀ x : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t x
  hInitNeck : S08.Prop01Bootstrap.IsInitialSublevelNeck (labelHeight h Z 0) setup.c
    origin (volumePeriod h 0) a b'
  hPer0 : volumePeriod h 0 = p.volumePeriod
  hS_pos : 0 < volumePeriod h 0
  hGap_lt : b' - a < volumePeriod h 0 / 4
  P : S08.BootstrapContinuationAssembly.Parameters
  hP_eq : P = targets setup.ηp
    (setup.CF * (labelHeight h Z 0 (center 0) ^ 3 /
      curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center (minimumHeight h Z center) 0) ^ 2)
    (heightCoordinate deltaZero (setup.c / labelHeight h Z 0 (center 0))) setup.ζc setup.V
    xStarTarget setup.ε setup.B setup.K
  hP_delta : 2 < P.δ
  hP_delta_eq : P.δ = deltaZero
  hB_all : ∀ t ∈ Ico 0 T₁,
    RegularNeck (Icc 0 t) (labelHeight h Z) center a b' ∧
      (∀ r ∈ Icc 0 t,
        (physicalFields hRed0 P hP_delta a b' center).toFields.left r < -P.cutoff ∧
          P.cutoff < (physicalFields hRed0 P hP_delta a b' center).toFields.right r) ∧
      Bounds (fun x₁ x₂ => x₁ < x₂) P
        (physicalFields hRed0 P hP_delta a b' center).toFields t
  hAnti_m : AntitoneOn (minimumHeight h Z center) (Ico 0 T₁)
  hExt_lower : ∀ t ∈ Ico 0 T₁,
    ∀ r ∈ Icc origin (origin + volumePeriod h 0), r ∉ Ioo a b' →
      setup.c + (5 / 48 : ℝ) * t ≤ labelHeight h Z t r
  hRest_all : ∀ t ∈ Ico 0 T₁,
    ClosureEstimates setup.C₅ setup.CR0 setup.ΨR setup.Cσ setup.ε
      (tension 1 1 h u π t) (labelHeight h Z t) (labelError 1 1 h u π Z t)
      (labelRemainder h u π Z t) (fun j => labelJet h Z t j) ∧
    S08.Prop01Bootstrap.ScalarImprovement P
      (physicalFields hRed0 P hP_delta a b' center).toFields
      (physicalFields hRed0 P hP_delta a b' center).M₀
      (physicalFields hRed0 P hP_delta a b' center).physicalM₁ t ∧
    S08.Prop01Bootstrap.ImprovedBounds P
      (physicalFields hRed0 P hP_delta a b' center).toFields t
  hm₀_cap : p.val.minHeight < chiMin deltaZero * setup.c / 4
  hm₀_lt_c : minimumHeight h Z center 0 < setup.c
  hm_pos : ∀ t ∈ Ico 0 T₁, 0 < minimumHeight h Z center t
  hm_pos_T : ∀ t ∈ lifespan (T₁ : WithTop ℝ), 0 < minimumHeight h Z center t
  hm_cont_life : ContinuousOn (minimumHeight h Z center) (Ico 0 T₁)
  hm_cont_T : ContinuousOn (minimumHeight h Z center) (lifespan (T₁ : WithTop ℝ))
  hInitH_eq : h 0 = p.val.val.continuousProfile
  Hout : ℝ
  hHout_eq : Hout = setup.c + setup.Bd * 1 / 2 + 1
  hHout_pos : 0 < Hout
  hH_upper_life : ∀ t ∈ Ico 0 T₁, ∀ s : ℝ, labelHeight h Z t s ≤ Hout
  hLife_eq : lifespan (T₁ : WithTop ℝ) = Ico 0 T₁
  hP_decay : ∀ t ∈ Ico 0 T₁,
    |(physicalFields hRed0 P hP_delta a b' center).toFields.p t| ≤
      setup.ηp * Real.exp (-weight * S08.TerminalMass.logarithmicTime (minimumHeight h Z center) t)
  hTM_res : T₁ ≤ S08.TerminalMass.tauMin deltaZero (minimumHeight h Z center) 0 / 0.9647 ∧
    Tendsto (minimumHeight h Z center) (𝓝[<] T₁) (𝓝 0) ∧
    IntegrableOn (S08.TerminalMass.normalizedSlope deltaZero
      (physicalFields hRed0 P hP_delta a b' center).toFields.p) (Ico 0 T₁) volume ∧
    (∀ t ∈ Ico 0 T₁, S08.TerminalMass.tauMin deltaZero (minimumHeight h Z center) t =
      ∫ v in t..T₁, S08.TerminalMass.normalizedSlope deltaZero
        (physicalFields hRed0 P hP_delta a b' center).toFields.p v) ∧
    (∀ t ∈ Ico 0 T₁,
      0.9647 * (T₁ - t) ≤ S08.TerminalMass.tauMin deltaZero (minimumHeight h Z center) t ∧
      S08.TerminalMass.tauMin deltaZero (minimumHeight h Z center) t ≤ 1.0353 * (T₁ - t)) ∧
    Tendsto (S08.TerminalMass.logarithmicTime (minimumHeight h Z center)) (𝓝[<] T₁) atTop ∧
    Tendsto (physicalFields hRed0 P hP_delta a b' center).toFields.p (𝓝[<] T₁) (𝓝 0) ∧
    Tendsto (fun t => minimumHeight h Z center t / (T₁ - t)) (𝓝[<] T₁) (𝓝 (chiMin deltaZero))
  hH_jets_life : AppF.JointSpatialJets 10 (fun (t : lifespan (T₁ : WithTop ℝ)) => labelHeight h Z t)
  hTimeDeriv_life : ∀ r ∈ lifespan (T₁ : WithTop ℝ), ∀ s : ℝ,
    HasDerivWithinAt (fun τ => labelHeight h Z τ s)
      ((1 / 6 : ℝ) * (1 - (tension 1 1 h u π r - labelError 1 1 h u π Z r s) /
        labelHeight h Z r s))
      (lifespan (T₁ : WithTop ℝ)) r
  hPrefix_data : ∀ tb ∈ lifespan (T₁ : WithTop ℝ),
    (∃ dc dm dl : ℝ → ℝ,
      ContinuousOn dc (Icc 0 tb) ∧ ContinuousOn dm (Icc 0 tb) ∧ ContinuousOn dl (Icc 0 tb) ∧
      ∀ t ∈ Icc 0 tb,
        HasDerivWithinAt center (dc t) (Icc 0 tb) t ∧
        HasDerivWithinAt (minimumHeight h Z center) (dm t) (Icc 0 tb) t ∧
        HasDerivWithinAt (curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center
          (minimumHeight h Z center)) (dl t) (Icc 0 tb) t) ∧
    (AntitoneOn (minimumHeight h Z center) (Icc 0 tb) ∧
      (∀ t ∈ Icc 0 tb, (∀ s : ℝ, minimumHeight h Z center t ≤ labelHeight h Z t s) ∧
        1 ≤ tension 1 1 h u π t / minimumHeight h Z center t ∧
        tension 1 1 h u π t / minimumHeight h Z center t < 3 / 2 ∧
        (∀ s : ℝ, 0 < tension 1 1 h u π t / labelHeight h Z t s ∧
          tension 1 1 h u π t / labelHeight h Z t s < 3 / 2)) ∧
      (∀ t ∈ Icc 0 tb, ∀ s : ℝ,
        (s : AddCircle (volumePeriod h 0)) ∉ ((fun x : ℝ => (x : AddCircle (volumePeriod h 0))) '' Icc a b') →
        setup.c + (5 / 48 : ℝ) * t ≤ labelHeight h Z t s) ∧
      (∀ t ∈ Icc 0 tb, ∀ s : ℝ, labelHeight h Z t s ≤ Hout)) ∧
    ContinuousOn (minimumHeight h Z center) (Icc 0 tb) ∧
    ContinuousOn (physicalFields hRed0 P hP_delta a b' center).toFields.p (Icc 0 tb) ∧
    (∀ t ∈ Icc 0 tb,
      |(tension 1 1 h u π t - labelError 1 1 h u π Z t (center t)) / labelHeight h Z t (center t) -
          qOfDelta deltaZero| ≤ 3 / 200 ∧
      ∀ s : ℝ, |labelError 1 1 h u π Z t s / labelHeight h Z t s| ≤ 3 / 200) ∧
    (∀ t ∈ Ioo 0 tb, HasDerivAt (minimumHeight h Z center)
      ((1 - (qOfDelta deltaZero + (physicalFields hRed0 P hP_delta a b' center).toFields.p t)) / 6) t) ∧
    ContinuousOn (tension 1 1 h u π) (Icc 0 tb) ∧
    AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t) ∧
    AppF.JointSpatialJets 8 (fun t : Icc (0 : ℝ) tb => labelError 1 1 h u π Z t) ∧
    AppF.JointSpatialJets 8 (fun t : Icc (0 : ℝ) tb => labelRemainder h u π Z t) ∧
    (∀ (n : ℕ), n ≤ 8 → ∀ a₀ b₀ : ℝ, a₀ ≤ b₀ →
      let Ht (t s : ℝ) := (1 / 6 : ℝ) * (1 - (tension 1 1 h u π t - labelError 1 1 h u π Z t s) /
        labelHeight h Z t s)
      ∃ f g : ℝ → C(Icc a₀ b₀, ℝ),
        ContinuousOn f (lifespan (T₁ : WithTop ℝ)) ∧ ContinuousOn g (lifespan (T₁ : WithTop ℝ)) ∧
        (∀ t ∈ lifespan (T₁ : WithTop ℝ), ∀ s : Icc a₀ b₀,
          f t s = iteratedDeriv n (labelHeight h Z t) s ∧ g t s = iteratedDeriv n (Ht t) s) ∧
        ∀ t ∈ lifespan (T₁ : WithTop ℝ), HasDerivWithinAt f (g t) (lifespan (T₁ : WithTop ℝ)) t)

private theorem part1_terminal_mass {s : ℝ} (setup : BootstrapSetup s)
    (hS07 : S07.Prop01Statement.statement) (hF5 : AppF.Lemma05Statement.statement)
    {f : @PeriodicSobolev (1 / setup.ε) s setup.factPeriod} (hf : f ∈ setup.U) :
    Nonempty (@Part1Bundle s setup setup.factPeriod f) := by
  let _ : Fact (0 < 1 / setup.ε) := setup.factPeriod
  let L : ℝ := 1 / setup.ε
  have hL_pos : 0 < L := div_pos zero_lt_one setup.hε
  obtain ⟨p, e, hpf, hInit, hInitTight, T, h, u, π, A, Z, hRed0, hT_pos, hMax0, hSmooth0, hEvo0,
    S, hST, hSν, hSh, hSu, hSπ, hSA, hSZ, origin, a, b', center, hOr, ha, hb', hc0,
    hm₀_eq, hl₀_eq, hCenterProp, hInitNeck, hB_all, hAnti_m, hExt_lower, hRest_all⟩ :=
    bootstrap_closure_of_initial setup hS07 hF5 hf
  have hPer0 : volumePeriod h 0 = p.volumePeriod := by
    change S02.Prop01Labels.labelPeriod (fun x τ => liftCircle L (h τ) x) L 0 =
      AppF.Prop01Model.initialLabelPeriod p.val.val.continuousProfile
    simp only [L, S02.Prop01Labels.labelPeriod, AppF.Prop01Model.initialLabelPeriod, hEvo0.initial, hpf]
  have hS_conc : AppF.Lemma05Statement.conclusion S := hF5 hL_pos S
  have hS_pos : 0 < volumePeriod h 0 := hPer0 ▸ p.volumePeriod_pos
  let _ : Fact (0 < volumePeriod h 0) := ⟨hS_pos⟩
  let H := labelHeight h Z
  let E := labelError 1 1 h u π Z
  let Tc := tension 1 1 h u π
  let m := minimumHeight h Z center
  let ℓ := curvatureLength deltaZero two_lt_deltaZero H center m
  let m₀ := H 0 (center 0)
  let l₀ := curvatureLength deltaZero two_lt_deltaZero H center m 0
  let Λbar := heightCoordinate deltaZero (setup.c / m₀)
  let P := targets setup.ηp (setup.CF * (m₀ ^ 3 / l₀) ^ 2) Λbar setup.ζc setup.V xStarTarget
    setup.ε setup.B setup.K
  let C := physicalFields hRed0 P (targets_delta _ _ _ _ _ _ _ _ _) a b' center
  have hm₀_cap : p.val.minHeight < chiMin deltaZero * setup.c / 4 :=
    hInitTight.stage_height.trans_le (min_le_right _ _)
  have hm₀_lt_c : m 0 < setup.c := by
    change H 0 (center 0) < setup.c
    rw [show H 0 (center 0) = labelHeight h Z 0 (center 0) from rfl, hm₀_eq]
    have hChi : chiMin deltaZero < 1 := by
      unfold chiMin
      exact (div_lt_one (by linarith only [two_lt_deltaZero])).mpr (by linarith only [two_lt_deltaZero])
    linarith only [hm₀_cap, mul_le_of_le_one_left setup.hc.le hChi.le, setup.hc]
  have hm_pos : ∀ t ∈ lifespan T, 0 < m t := fun t ht => hEvo0.positive t ht _
  have hm_eq : ∀ t ∈ lifespan T, m t = H t (center t) := fun _ _ => rfl
  have hp_func (t : ℝ) : C.toFields.p t = (Tc t - E t (center t)) / m t - qOfDelta deltaZero := rfl
  have hPer₀_lift : Function.Periodic (liftCircle L (h 0)) L := fun z =>
    liftCircle_periodic (h 0) z
  have hInitH_eq : h 0 = p.val.val.continuousProfile := by rw [hEvo0.initial, hpf]
  have hDiff₀_lift : Differentiable ℝ (liftCircle L (h 0)) := by
    rw [show liftCircle L (h 0) = liftCircle L p.val.val.continuousProfile from
      funext fun z => by rw [hInitH_eq]]
    exact (p.val.val.contDiff_continuousProfile_lift 2
      (by norm_num; linarith only [setup.hs])).differentiable (by norm_num)
  have hInitSlope : ∀ z : ℝ, |deriv (liftCircle L (h 0)) z| ≤ setup.Bd * setup.ε := by
    intro z
    have hLiftEq : liftCircle L (h 0) = liftCircle L p.val.val.continuousProfile := by
      funext x; rw [hInitH_eq]
    rw [hLiftEq]
    have hJet := hInit.jets.2 1 (by decide) (by decide) z
    have hExp : AppF.Prop01Model.initialJetExponent (9 / 2) 1 = 1 := by
      norm_num [AppF.Prop01Model.initialJetExponent]
    rw [hExp, Real.rpow_one] at hJet
    have hMinLe : min 1 (liftCircle L p.val.val.continuousProfile z) ^ (3 - deltaZero) ≤ 1 :=
      Real.rpow_le_one (le_min zero_le_one (p.property _).le) (min_le_left _ _)
        (by linarith only [deltaZero_bounds.2])
    have hEnvLe : setup.ε * min 1 (liftCircle L p.val.val.continuousProfile z) ^ (3 - deltaZero) ≤
        setup.ε := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hMinLe setup.hε.le
    have hJetEq : AppF.Prop01Model.scaledEulerianJet (liftCircle L p.val.val.continuousProfile) 1 z =
        deriv (liftCircle L p.val.val.continuousProfile) z := by
      unfold AppF.Prop01Model.scaledEulerianJet
      simp only [Nat.sub_self, pow_zero, one_mul, iteratedDeriv_one]
    rw [hJetEq] at hJet
    exact hJet.le.trans (mul_le_mul_of_nonneg_left hEnvLe setup.hBd.le)
  have hOuter₀ : ∀ z : ℝ, liftCircle L (h 0) z < setup.c + setup.Bd * 1 / 2 + 1 := by
    intro z
    have hEdge := hInitNeck.inside (center 0) ((hB_all 0 ⟨le_rfl, hT_pos⟩).1.interior 0 ⟨le_rfl, le_rfl⟩)
    have hCap := S08.BootstrapHeightBound.initial_height_upper (L := L) (L₁ := 1) (ε := setup.ε)
      (B := setup.Bd) (b := setup.c) (z₀ := Z (center 0) 0) hL_pos
      (by dsimp [L]; field_simp [setup.hε.ne']) setup.hBd.le setup.hε.le hPer₀_lift hDiff₀_lift hInitSlope
      (by change labelHeight h Z 0 (center 0) ≤ setup.c; exact hEdge.le) z
    linarith only [hCap]
  let Hout : ℝ := setup.c + setup.Bd * 1 / 2 + 1
  have hHout_pos : 0 < Hout := by
    have hc := setup.hc
    have hBd := setup.hBd
    dsimp [Hout]
    positivity
  have hGap_lt : b' - a < volumePeriod h 0 / 4 := by
    rw [ha, hb', hPer0]
    linarith only [hInit.label_neck.1, hInit.label_neck.2]
  have hH_jets_life : AppF.JointSpatialJets 10 (fun (t : lifespan T) => H t) := by
    have hJ := hS_conc.height_jets
    rw [hST, hSh, hSZ] at hJ
    exact hJ
  have hTimeDeriv_life : ∀ r ∈ lifespan T, ∀ s : ℝ,
      HasDerivWithinAt (fun τ => H τ s)
        ((1 / 6 : ℝ) * (1 - (Tc r - E r s) / H r s)) (lifespan T) r := by
    intro r hr s
    dsimp only [H, Tc, E, labelHeight, labelError]
    simpa only [one_mul, mul_one] using hRed0.radiusLaw s r hr
  have hPrefix_data (tb : ℝ) (htb : tb ∈ lifespan T) :
      (∃ dc dm dl : ℝ → ℝ,
        ContinuousOn dc (Icc 0 tb) ∧ ContinuousOn dm (Icc 0 tb) ∧ ContinuousOn dl (Icc 0 tb) ∧
        ∀ t ∈ Icc 0 tb,
          HasDerivWithinAt center (dc t) (Icc 0 tb) t ∧
          HasDerivWithinAt m (dm t) (Icc 0 tb) t ∧
          HasDerivWithinAt ℓ (dl t) (Icc 0 tb) t) ∧
      (AntitoneOn m (Icc 0 tb) ∧
        (∀ t ∈ Icc 0 tb, (∀ s : ℝ, m t ≤ H t s) ∧
          1 ≤ Tc t / m t ∧ Tc t / m t < 3 / 2 ∧
          (∀ s : ℝ, 0 < Tc t / H t s ∧ Tc t / H t s < 3 / 2)) ∧
        (∀ t ∈ Icc 0 tb, ∀ s : ℝ,
          (s : AddCircle (volumePeriod h 0)) ∉ ((fun x : ℝ => (x : AddCircle (volumePeriod h 0))) '' Icc a b') →
          setup.c + (5 / 48 : ℝ) * t ≤ H t s) ∧
        (∀ t ∈ Icc 0 tb, ∀ s : ℝ, H t s ≤ Hout)) ∧
      ContinuousOn m (Icc 0 tb) ∧
      ContinuousOn C.toFields.p (Icc 0 tb) ∧
      (∀ t ∈ Icc 0 tb,
        |(Tc t - E t (center t)) / H t (center t) - qOfDelta deltaZero| ≤ 3 / 200 ∧
        ∀ s : ℝ, |E t s / H t s| ≤ 3 / 200) ∧
      (∀ t ∈ Ioo 0 tb, HasDerivAt m ((1 - (qOfDelta deltaZero + C.toFields.p t)) / 6) t) ∧
      ContinuousOn Tc (Icc 0 tb) ∧
      AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => H t) ∧
      AppF.JointSpatialJets 8 (fun t : Icc (0 : ℝ) tb => E t) ∧
      AppF.JointSpatialJets 8 (fun t : Icc (0 : ℝ) tb => labelRemainder h u π Z t) ∧
      (∀ (n : ℕ), n ≤ 8 → ∀ a₀ b₀ : ℝ, a₀ ≤ b₀ →
        let Ht (t s : ℝ) := (1 / 6 : ℝ) * (1 - (Tc t - E t s) / H t s)
        ∃ f g : ℝ → C(Icc a₀ b₀, ℝ),
          ContinuousOn f (lifespan T) ∧ ContinuousOn g (lifespan T) ∧
          (∀ t ∈ lifespan T, ∀ s : Icc a₀ b₀,
            f t s = iteratedDeriv n (H t) s ∧ g t s = iteratedDeriv n (Ht t) s) ∧
          ∀ t ∈ lifespan T, HasDerivWithinAt f (g t) (lifespan T) t) :=
    prefix_data_helper setup p e hInitTight hRed0 hEvo0 S hS_conc hST hSh hSu hSπ hSZ
      hS_pos hm₀_eq hCenterProp hInitNeck P (targets_delta _ _ _ _ _ _ _ _ _) rfl rfl rfl
      hB_all hRest_all hPer₀_lift hDiff₀_lift hInitSlope hOuter₀ hm₀_cap hH_jets_life
      hTimeDeriv_life tb htb
  -- Finite blow-up time `T = (T₁ : WithTop ℝ)`
  have hm_cont_life : ContinuousOn m (lifespan T) :=
    continuousOn_prefix_to_lifespan (fun tb htb => (hPrefix_data tb htb).2.2.1)
  have hp_cont_life : ContinuousOn C.toFields.p (lifespan T) :=
    continuousOn_prefix_to_lifespan (fun tb htb => (hPrefix_data tb htb).2.2.2.1)
  have hm_deriv_life : ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T →
      HasDerivAt m ((1 - (qOfDelta deltaZero + C.toFields.p t)) / 6) t := by
    intro t ht0 htT
    obtain ⟨tb, htb, htbT⟩ : ∃ tb : ℝ, t < tb ∧ (tb : WithTop ℝ) < T := by
      cases T with
      | top => exact ⟨t + 1, lt_add_one t, WithTop.coe_lt_top _⟩
      | coe T₁ =>
        have ht₁ : t < T₁ := WithTop.coe_lt_coe.mp htT
        exact ⟨(t + T₁) / 2, by linarith only [ht₁], WithTop.coe_lt_coe.mpr (by linarith only [ht₁])⟩
    exact (hPrefix_data tb ⟨ht0.le.trans htb.le, htbT⟩).2.2.2.2.2.1 t ⟨ht0, htb⟩
  have hSlope_life : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T →
      0.9647 ≤ S08.TerminalMass.normalizedSlope deltaZero C.toFields.p t ∧
      S08.TerminalMass.normalizedSlope deltaZero C.toFields.p t ≤ 1.0353 := by
    intro t ht0 htT
    have ht : t ∈ lifespan T := ⟨ht0, htT⟩
    have hPr := (hPrefix_data t ht).2.2.2.2.1 t ⟨ht0, le_rfl⟩
    have hT_eq : Tc t / m t = qOfDelta deltaZero + C.toFields.p t + E t (center t) / H t (center t) := by
      have hm0 : H t (center t) ≠ 0 := (hm_pos t ht).ne'
      change Tc t / H t (center t) = qOfDelta deltaZero +
        ((Tc t - E t (center t)) / H t (center t) - qOfDelta deltaZero) + E t (center t) / H t (center t)
      field_simp [hm0]
      ring
    have hSt := scalar_tension_and_rate (hm_pos t ht) rfl hPr.1 (hPr.2 (center t)) hT_eq
    exact ⟨hSt.1, hSt.2.1⟩
  have hT_le := S08.TerminalMass.normalized_lifetime_le two_lt_deltaZero hT_pos
    (fun t ht0 htT => hm_pos t ⟨ht0, htT⟩) hm_cont_life hm_deriv_life
    (fun t ht0 htT => hSlope_life t ht0.le htT)
  obtain ⟨T₁, hT₁_eq⟩ : ∃ T₁ : ℝ, T = (T₁ : WithTop ℝ) := by
    cases hEq : T with
    | top =>
      rw [hEq] at hT_le
      exact False.elim (not_le_of_gt (WithTop.coe_lt_top _) hT_le)
    | coe T₁ => exact ⟨T₁, rfl⟩
  subst hT₁_eq
  have hT₁ : 0 < T₁ := WithTop.coe_pos.mp hT_pos
  have hLife_eq : lifespan (T₁ : WithTop ℝ) = Ico 0 T₁ := by
    ext t
    simp only [lifespan, mem_ofPred_eq, mem_Ico, WithTop.coe_lt_coe]
  have hCenterProp_T : ∀ t ∈ lifespan (T₁ : WithTop ℝ),
      center t ∈ Icc origin (origin + volumePeriod h 0) ∧
        ∀ x : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t x := hCenterProp
  rw [hLife_eq] at hB_all hAnti_m hExt_lower hRest_all hm_pos hm_eq
  rw [hLife_eq] at hm_cont_life hp_cont_life hCenterProp
  have hm_cont_T : ContinuousOn m (lifespan (T₁ : WithTop ℝ)) := hLife_eq.symm ▸ hm_cont_life
  have hm_pos_T : ∀ t ∈ lifespan (T₁ : WithTop ℝ), 0 < m t := hLife_eq.symm ▸ hm_pos
  have hRed_ico : VolumeLabelReduction (L := L) 1 1 (Ico 0 T₁) 0 h u π A Z := hLife_eq ▸ hRed0
  have hFix_T : AppF.Lemma05BootstrapFields.FixedCylinderData (lifespan (T₁ : WithTop ℝ)) h u π := by
    have h0 := hS_conc.fixedCylinder
    rw [hST, hSh, hSu, hSπ] at h0
    exact h0
  have hH_upper_life : ∀ t ∈ Ico 0 T₁, ∀ s : ℝ, H t s ≤ Hout := fun t ht s =>
    (hPrefix_data t (hLife_eq ▸ ht)).2.1.2.2.2 t ⟨ht.1, le_rfl⟩ s
  -- Exclude a uniformly positive minimum via `not_uniformly_positive_minimum`
  obtain ⟨hEvoT₁, hMaxT₁⟩ := isUniqueMaximalStokesEvolution_of_withTop hT₁ hMax0
  have hMin_Ioo : ∀ t ∈ Ioo 0 T₁, ∀ z : AddCircle L, m t ≤ h t z := by
    intro t ht z
    have ht_life : t ∈ Ico 0 T₁ := Ioo_subset_Ico_self ht
    obtain ⟨zr, rfl⟩ := Quotient.exists_rep z
    obtain ⟨s, rfl⟩ := zSlice_surjective hRed0 (hLife_eq ▸ ht_life) hHout_pos
      (fun s => hEvo0.positive t (hLife_eq ▸ ht_life) _) (hH_upper_life t ht_life) zr
    exact (hCenterProp t ht_life).2 s
  have hBound_Ioo : ∃ U, ∀ t ∈ Ioo 0 T₁, ∀ z : AddCircle L, h t z ≤ U := by
    refine ⟨Hout, fun t ht z => ?_⟩
    have ht_life : t ∈ Ico 0 T₁ := Ioo_subset_Ico_self ht
    obtain ⟨zr, rfl⟩ := Quotient.exists_rep z
    obtain ⟨s, rfl⟩ := zSlice_surjective hRed0 (hLife_eq ▸ ht_life) hHout_pos
      (fun s => hEvo0.positive t (hLife_eq ▸ ht_life) _) (hH_upper_life t ht_life) zr
    exact hH_upper_life t ht_life s
  have hGraded_Ioo : ∃ B ≥ 0, ∀ t ∈ Ioo 0 T₁, ∀ z j, 1 ≤ j → j ≤ 4 →
      |AppF.Lemma03.jet (liftCircle L (h t)) j z| ≤ B := by
    let B₄ : ℝ := max 1 (|setup.C₅| * (|setup.Cσ| * setup.ε)) ^ (4 : ℕ)
    refine ⟨B₄, by positivity, fun t ht z j hj1 hj4 => ?_⟩
    have ht_life : t ∈ Ico 0 T₁ := Ioo_subset_Ico_self ht
    obtain ⟨s, rfl⟩ := zSlice_surjective hRed0 (hLife_eq ▸ ht_life) hHout_pos
      (fun s => hEvo0.positive t (hLife_eq ▸ ht_life) _) (hH_upper_life t ht_life) z
    have hAbs := closureEstimates_abs setup.hε.le
      (fun s' => hEvo0.positive t (hLife_eq ▸ ht_life) _) (hRest_all t ht_life).1
    have hGr := hAbs.1 s j ⟨hj1, hj4.trans (by decide)⟩
    have hMin_eq : min (j : ℝ) kappa = (j : ℝ) := by
      apply min_eq_left
      have : (j : ℝ) ≤ 4 := by exact_mod_cast hj4
      change (j : ℝ) ≤ 4 + 1 / 2
      linarith only [this]
    rw [hMin_eq] at hGr
    have hLS_le : localScale |setup.Cσ| setup.ε (H t s) ≤ |setup.Cσ| * setup.ε := by
      have hω : 0 ≤ omega := by change 0 ≤ 3 - deltaZero; linarith only [deltaZero_bounds.2]
      have hM1 : min 1 (H t s) ^ omega ≤ 1 :=
        Real.rpow_le_one (le_min zero_le_one (hEvo0.positive t (hLife_eq ▸ ht_life) _).le)
          (min_le_left _ _) hω
      simpa only [localScale, AppF.Lemma03.envelope, mul_one] using
        mul_le_mul_of_nonneg_left hM1 (mul_nonneg (abs_nonneg _) setup.hε.le)
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast lt_of_lt_of_le zero_lt_one hj1
    have hPow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _)
      (hGr.trans (mul_le_mul_of_nonneg_left hLS_le (abs_nonneg _))) hj_pos.le
    rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hj_pos.ne', Real.rpow_one,
      Real.rpow_natCast] at hPow
    have hε0 := setup.hε.le
    exact hPow.trans ((pow_le_pow_left₀ (by positivity) (le_max_right 1 _) j).trans
      (pow_le_pow_right₀ (le_max_left (1 : ℝ) _) hj4))
  have hAlpha_mem : alphaStar ∈ Ioo (0 : ℝ) 1 := by
    change (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1; norm_num
  have hNoLower : ¬ ∃ c > 0, ∀ t ∈ Ico 0 T₁, c ≤ m t := by
    refine S08.TerminalContinuation.not_uniformly_positive_minimum hT₁ hAlpha_mem hEvoT₁ hMaxT₁
      (hSmooth0.mono (by
        rintro ⟨t, z⟩ ⟨ht, _⟩
        exact ⟨ht.1, WithTop.coe_lt_coe.mpr ht.2⟩))
      hMin_Ioo hBound_Ioo hGraded_Ioo (overlapUnique_of_s07 hS07 hAlpha_mem.1 hAlpha_mem.2)
      (localExistence_of_s07 hS07 hAlpha_mem.1 hAlpha_mem.2)
  have hP_decay : ∀ t ∈ Ico 0 T₁,
      |C.toFields.p t| ≤ setup.ηp * Real.exp (-weight * S08.TerminalMass.logarithmicTime m t) := by
    intro t ht
    exact (hB_all t ht).2.2.1.1.le
  have hTM_res := S08.TerminalMass.result two_lt_deltaZero hT₁ weight_spec.1
    hm_pos hm_cont_life hp_cont_life (fun t ht => hm_deriv_life t ht.1 (WithTop.coe_lt_coe.mpr ht.2))
    (fun t ht => hSlope_life t ht.1 (WithTop.coe_lt_coe.mpr ht.2)) hNoLower hP_decay
  exact ⟨{
    p := p
    e := e
    hpf := hpf
    hInit := hInit
    hInitTight := hInitTight
    T₁ := T₁
    hT₁ := hT₁
    h := h
    u := u
    π := π
    A := A
    Z := Z
    hRed0 := hRed0
    hRed_ico := hRed_ico
    hT_pos := hT_pos
    hMax0 := hMax0
    hEvoT₁ := hEvoT₁
    hMaxT₁ := hMaxT₁
    hSmooth0 := hSmooth0
    hEvo0 := hEvo0
    S := S
    hST := hST
    hSν := hSν
    hSh := hSh
    hSu := hSu
    hSπ := hSπ
    hSA := hSA
    hSZ := hSZ
    hS_conc := hS_conc
    hFix_T := hFix_T
    origin := origin
    a := a
    b' := b'
    center := center
    hOr := hOr
    ha := ha
    hb' := hb'
    hc0 := hc0
    hm₀_eq := hm₀_eq
    hl₀_eq := hl₀_eq
    hCenterProp := hCenterProp
    hCenterProp_T := hCenterProp_T
    hInitNeck := hInitNeck
    hPer0 := hPer0
    hS_pos := hS_pos
    hGap_lt := hGap_lt
    P := P
    hP_eq := rfl
    hP_delta := targets_delta _ _ _ _ _ _ _ _ _
    hP_delta_eq := rfl
    hB_all := hB_all
    hAnti_m := hAnti_m
    hExt_lower := hExt_lower
    hRest_all := hRest_all
    hm₀_cap := hm₀_cap
    hm₀_lt_c := hm₀_lt_c
    hm_pos := hm_pos
    hm_pos_T := hm_pos_T
    hm_cont_life := hm_cont_life
    hm_cont_T := hm_cont_T
    hInitH_eq := hInitH_eq
    Hout := Hout
    hHout_eq := rfl
    hHout_pos := hHout_pos
    hH_upper_life := hH_upper_life
    hLife_eq := hLife_eq
    hP_decay := hP_decay
    hTM_res := hTM_res
    hH_jets_life := hH_jets_life
    hTimeDeriv_life := hTimeDeriv_life
    hPrefix_data := hPrefix_data
  }⟩

-- Part 2 helper: `ChartHypotheses` on a prefix `[0, tb]` with collar `r`
private theorem prefix_chart_helper {s : ℝ} (setup : BootstrapSetup s) [Fact (0 < 1 / setup.ε)]
    {f : PeriodicSobolev (1 / setup.ε) s} (b1 : Part1Bundle setup f)
    (tb : ℝ) (htb_mem : tb ∈ Ico 0 b1.T₁) (r : ℝ) (hr : 0 < r)
    (hrS : r < volumePeriod b1.h 0 / 8) (_hr1 : r < 1)
    (hCol_tb : RegularNeck (Icc 0 tb) (labelHeight b1.h b1.Z) b1.center (b1.a - r) (b1.b' + r)) :
    let phys := physicalChart (b1.T₁ : WithTop ℝ) b1.h b1.u b1.π b1.Z b1.center
      (volumePeriod b1.h 0) b1.a b1.b' r setup.c setup.ε setup.CF
    let σ := S08.TerminalMass.logarithmicTime (minimumHeight b1.h b1.Z b1.center) tb
    InitialHypotheses (μ := weight) phys ∧
      phys.endpointBudget parameters < 1 ∧
      phys.εM < parameters.κ / 2 ∧
      phys.smallness weight < setup.dStarP2 ∧
      ChartHypotheses phys parameters (Icc 0 σ) := by
  obtain ⟨p, e, hpf, hInit, hInitTight, T₁, hT₁, h, u, π, A, Z, hRed0, hRed_ico, hT_pos, hMax0,
    hEvoT₁, hMaxT₁, hSmooth0, hEvo0, S, hST, hSν, hSh, hSu, hSπ, hSA, hSZ, hS_conc, hFix_T,
    origin, a, b', center, hOr, ha, hb', hc0, hm₀_eq, hl₀_eq, hCenterProp, hCenterProp_T,
    hInitNeck, hPer0, hS_pos, hGap_lt, P, hP_eq, hP_delta, hP_delta_eq, hB_all, hAnti_m,
    hExt_lower, hRest_all, hm₀_cap, hm₀_lt_c, hm_pos, hm_pos_T, hm_cont_life, hm_cont_T,
    hInitH_eq, Hout, hHout_eq, hHout_pos, hH_upper_life, hLife_eq, hP_decay, hTM_res,
    hH_jets_life, hTimeDeriv_life, hPrefix_data⟩ := b1
  let L : ℝ := 1 / setup.ε
  let _ : Fact (0 < volumePeriod h 0) := ⟨hS_pos⟩
  let H := labelHeight h Z
  let E := labelError 1 1 h u π Z
  let Tc := tension 1 1 h u π
  let m := minimumHeight h Z center
  let ℓ := curvatureLength deltaZero two_lt_deltaZero H center m
  let C := physicalFields hRed0 P hP_delta a b' center
  have htb : tb ∈ lifespan (T₁ : WithTop ℝ) := hLife_eq ▸ htb_mem
  obtain ⟨_, hCap_tb, _, _, _, _, hTc_cont, hH_jets_tb, hE_jets_tb, hR_jets_tb, hHeightTime⟩ :=
    hPrefix_data tb htb
  have hUD : Icc 0 tb ⊆ Ico 0 T₁ := Icc_subset_Ico_right htb_mem.2
  have hPos_tb : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, 0 < H t s := fun t ht s =>
    hEvo0.positive t (hLife_eq ▸ hUD ht) _
  have hMin_tb : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, H t (center t) ≤ H t s := fun t ht s =>
    (hCenterProp t (hUD ht)).2 s
  have hReg_tb := (hB_all tb htb_mem).1
  have hInit_phys := initialHypotheses_physicalChart (L₁ := 1) (S_per := volumePeriod h 0)
    (tb := tb) (a := a) (b' := b') (r := r) p setup.hs setup.hκ setup.hc setup.hCF.le setup.hε e
    hInitTight hRed0 hInitH_eq htb rfl hS_pos hInitNeck
    hReg_tb hm_cont_T hm_pos_T (fun _ _ => rfl) hr hrS hH_jets_tb hPos_tb hMin_tb hCol_tb
  have hPer_rel := physicalChart_period_relations (L₁ := 1) (S_per := volumePeriod h 0)
    (tb := tb) (a := a) (b' := b') (r := r) (c := setup.c) (CF := setup.CF)
    zero_lt_one setup.hε htb_mem.1 hS_pos hRed0 hFix_T htb rfl center
    hm_cont_T hm_pos_T hH_jets_tb hE_jets_tb hPos_tb
  let phys := physicalChart (T₁ : WithTop ℝ) h u π Z center (volumePeriod h 0) a b' r
    setup.c setup.ε setup.CF
  let σ := S08.TerminalMass.logarithmicTime m tb
  have hClock := inverseMinimumClock_deriv_on_prefix htb hm_cont_T hm_pos_T
  have hτ0 : AppF.Lemma05BootstrapClock.inverseMinimumClock (T₁ : WithTop ℝ) m 0 = 0 :=
    hClock.2.2.2.2.2.2.2.1
  have hCol := collar_neck_identities (m := m) htb_mem.1 hS_pos hGap_lt hr hrS hH_jets_tb
    hPos_tb hMin_tb (fun _ _ => rfl) hReg_tb hCol_tb
  have hProv_phys := provisionalPrefix_physicalChart (L₁ := 1) (S_per := volumePeriod h 0)
    (tb := tb) (a := a) (b' := b') (r := r) (c := setup.c) (CF := setup.CF)
    (ηp := setup.ηp) (ζc := setup.ζc) (V := setup.V) (xStar := xStarTarget)
    (B := setup.B) (K := setup.K) zero_lt_one setup.hε htb_mem.1 hS_pos hGap_lt hr hrS
    hRed0 htb center hm_cont_T hm_pos_T (fun _ _ => rfl) hH_jets_tb hE_jets_tb hTc_cont
    hPos_tb hMin_tb hReg_tb hCol_tb hHeightTime ⟨hS_pos⟩ (fun t ht => by
      have hB_t := (hB_all t (hUD ht)).2.2
      have hP_phys_eq : targets setup.ηp phys.εM phys.Lb setup.ζc setup.V xStarTarget
          setup.ε setup.B setup.K = P := hP_eq.symm
      have hCongr : ∀ (P₁ P₂ : S08.BootstrapContinuationAssembly.Parameters)
          (h₁ : 2 < P₁.δ) (h₂ : 2 < P₂.δ), P₁ = P₂ →
          Bounds (fun x₁ x₂ => x₁ < x₂) P₂ (physicalFields hRed0 P₂ h₂ a b' center).toFields t →
          Bounds (fun x₁ x₂ => x₁ < x₂) P₁ (physicalFields hRed0 P₁ h₁ a b' center).toFields t :=
        fun _ _ _ _ heq hB => by subst heq; exact hB
      have hB_t' := hCongr _ P (targets_delta _ _ _ _ _ _ _ _ _) hP_delta hP_phys_eq hB_t
      exact ⟨⟨hB_t'.1.1.le, fun x hx => (hB_t'.1.2.1 x hx).le, hB_t'.1.2.2.1.le, hB_t'.1.2.2.2.le⟩,
        ⟨fun y hy => ⟨(hB_t'.2.1.1 y hy).1.le, (hB_t'.2.1.1 y hy).2.le⟩,
         fun j hj y hy hyc => (hB_t'.2.1.2.1 j hj y hy hyc).le,
         fun j hj z hz => (hB_t'.2.1.2.2 j hj z hz).le⟩,
        fun j hj x => (hB_t'.2.2.1 j hj x).le,
        fun x y => (hB_t'.2.2.2 x y).le⟩)
  have hScaleInit : setup.cLambda * setup.ε ≤ phys.m 0 ^ deltaZero / phys.l 0 := by
    change setup.cLambda * setup.ε ≤ m (AppF.Lemma05BootstrapClock.inverseMinimumClock (T₁ : WithTop ℝ) m 0) ^ deltaZero /
      ℓ (AppF.Lemma05BootstrapClock.inverseMinimumClock (T₁ : WithTop ℝ) m 0)
    rw [hτ0]
    have hSc := hInit.inverse_scale.1.le
    change setup.cLambda * setup.ε ≤ p.val.minHeight ^ deltaZero / p.val.curvatureScale deltaZero two_lt_deltaZero at hSc
    rw [show m 0 = p.val.minHeight from hm₀_eq, show ℓ 0 = p.val.curvatureScale deltaZero two_lt_deltaZero from hl₀_eq]
    exact hSc
  have hScaleLow := scale_ratio_lower_on_prefix hProv_phys setup.hηp_mem.2
    (by
      change phys.εM ≤ (2 * gammaC) / 2
      have hK_eq : parameters.κ = 2 * gammaC := rfl
      rw [← hK_eq]
      exact hInit_phys.2.2.2.2.2.2.2.1.le)
    (fun u hu => hm_pos _ (hUD (hClock.2.2.2.2.1 hu)))
    (fun u hu => hCol.2.2.2.1 _ (hClock.2.2.2.2.1 hu) |>.2)
    hScaleInit
  have hExt_low_tb : ∀ t ∈ Icc 0 tb, ∀ s ∈ Icc (a - volumePeriod h 0 / 4)
      (a - volumePeriod h 0 / 4 + volumePeriod h 0) \ Icc a b',
      setup.c ≤ H t s := by
    intro t ht s hs
    have hNotImg : (s : AddCircle (volumePeriod h 0)) ∉
        ((fun x : ℝ => (x : AddCircle (volumePeriod h 0))) '' Icc a b') := by
      rintro ⟨x, hx, hEq⟩
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hEq)
      have hDiff : s - x = k • volumePeriod h 0 := by linarith only [hk]
      have hk0 : k = 0 := by
        by_contra hkne
        rcases Int.lt_trichotomy k 0 with hk_neg | hk0' | hk_pos
        · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
          have h1 : s - x ≤ -volumePeriod h 0 := by
            rw [hDiff, zsmul_eq_mul]; nlinarith only [hk_le, hS_pos]
          linarith only [h1, hs.1.1, hx.2, hGap_lt, hS_pos]
        · exact hkne hk0'
        · have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
          have h1 : volumePeriod h 0 ≤ s - x := by
            rw [hDiff, zsmul_eq_mul]; nlinarith only [hk_ge, hS_pos]
          linarith only [h1, hs.1.2, hx.1, hGap_lt, hS_pos]
      subst hk0
      simp only [zero_zsmul, sub_eq_zero] at hDiff
      exact hs.2 (hDiff ▸ hx)
    have hG := hCap_tb.2.2.1 t ht s hNotImg
    have ht0 : 0 ≤ (5 / 48 : ℝ) * t := mul_nonneg (by norm_num) ht.1
    linarith only [hG, ht0]
  have hCore_dom := physicalChart_core_in_domain (L₁ := 1) (S_per := volumePeriod h 0)
    (tb := tb) (a := a) (b' := b') (r := r) (c := setup.c) (CF := setup.CF)
    (u' := u) (π := π)
    zero_lt_one setup.hε htb_mem.1 hS_pos hGap_lt htb center
    hm_cont_T hm_pos_T hH_jets_tb hPos_tb hReg_tb hExt_low_tb
    (hAnti_m.mono hUD) hm₀_lt_c (by
      have hLh_eq := hInit_phys.2.2.2.2.1
      have hLh_ge : 8 < heightCoordinate deltaZero (setup.c / p.val.minHeight) :=
        (le_max_right _ _).trans_lt hInitTight.lower_endpoint
      rw [← hm₀_eq] at hLh_ge
      exact (by norm_num : (1 : ℝ) ≤ 8).trans hLh_ge.le)
  have hSlope_bd : ∀ t ∈ Icc 0 tb, ∀ y ∈ Icc
      (signedLeft deltaZero H center m a t)
      (signedRight deltaZero H center m b' t),
      (1 / 4 : ℝ) ≤ deriv (normalizedNeckInverse deltaZero H center m ℓ (a - r) (b' + r) t) y ∧
      deriv (normalizedNeckInverse deltaZero H center m ℓ (a - r) (b' + r) t) y ≤ 4 := by
    intro t ht y hy
    have hPt := hCol.2.2.2.2.2.2.2.2.2.1 t ht y hy
    have hEqOn : EqOn (normalizedNeckInverse deltaZero H center m ℓ (a - r) (b' + r) t)
        (normalizedNeckInverse deltaZero H center m ℓ a b' t)
        (Icc (signedLeft deltaZero H center m a t) (signedRight deltaZero H center m b' t)) := by
      intro y' hy'
      change (rawNeckInverse deltaZero H center m (a - r) (b' + r) t y' - center t) / ℓ t =
        (rawNeckInverse deltaZero H center m a b' t y' - center t) / ℓ t
      have hEq_raw := (hCol.2.2.2.2.2.2.2.2.2.1 t ht y' hy').2.2.2.1
      rw [hEq_raw]
    have hLtLR : signedLeft deltaZero H center m a t < signedRight deltaZero H center m b' t :=
      (hCol.2.2.2.2.2.2.2.2.1 t ht).2.1.trans (hCol.2.2.2.2.2.2.2.2.1 t ht).2.2.1
    have hUdiff := uniqueDiffOn_Icc hLtLR
    have hDer_eq : deriv (normalizedNeckInverse deltaZero H center m ℓ (a - r) (b' + r) t) y =
        C.toFields.Sjet 1 (t, y) := by
      have hd := (hPt.2.1.differentiableAt (by norm_num)).hasDerivAt
      have hdW := hd.hasDerivWithinAt (s := Icc (signedLeft deltaZero H center m a t)
        (signedRight deltaZero H center m b' t))
      have h1 := hdW.derivWithin (hUdiff y hy)
      rw [← iteratedDerivWithin_one] at h1
      rw [← h1, iteratedDerivWithin_congr hEqOn hy]
      have hCongrS : ∀ (δ₁ δ₂ : ℝ) (h₁ : 2 < δ₁) (h₂ : 2 < δ₂), δ₁ = δ₂ →
          iteratedDerivWithin 1 (normalizedNeckInverse δ₁ H center m
              (curvatureLength δ₁ h₁ H center m) a b' t)
            (Icc (signedLeft δ₁ H center m a t) (signedRight δ₁ H center m b' t)) y =
          iteratedDerivWithin 1 (normalizedNeckInverse δ₂ H center m
              (curvatureLength δ₂ h₂ H center m) a b' t)
            (Icc (signedLeft δ₂ H center m a t) (signedRight δ₂ H center m b' t)) y :=
        fun _ _ _ _ heq => by subst heq; rfl
      exact hCongrS deltaZero P.δ two_lt_deltaZero hP_delta hP_delta_eq.symm
    rw [hDer_eq]
    have hyC : y ∈ Icc (C.toFields.left t) (C.toFields.right t) := by
      change y ∈ Icc (signedLeft P.δ H center m a t) (signedRight P.δ H center m b' t)
      rwa [hP_delta_eq]
    have hNb := (hB_all t (hUD ht)).2.2.2.1.1 y hyC
    exact ⟨hNb.1.le, hNb.2.le⟩
  have hS06 : ∀ u ∈ Icc 0 σ, S06.Prop01.Hypotheses phys u setup.B_hyp (1 / 2) (1 / 4) 4 := by
    have hK_nn : 0 ≤ setup.K := by
      have hK0 := (AppF.Prop01Model.selectedInitialPairConstant_pos setup.hBd.le).le
      linarith only [setup.hK, hK0]
    have hB_pt : S08.Prop01Conversion.shapePointwiseBound
        (profile deltaZero two_lt_deltaZero 1)
        (|setup.C₅| * (|setup.Cσ| / setup.cLowEff) *
          profile deltaZero two_lt_deltaZero 1 ^ omega) ≤ setup.B_hyp := by
      rw [setup.hB_hyp, ← setup.hB_X]
      exact (le_max_left _ _).trans (le_max_left _ _)
    have hB_rem : |setup.ΨR| * max 1 ((|setup.Cσ| / setup.cLowEff) *
        profile deltaZero two_lt_deltaZero 1 ^ omega) ^ (4 + 1 / 2 : ℝ) ≤ setup.B_hyp := by
      rw [setup.hB_hyp]
      exact (le_max_left _ _).trans (le_max_right _ _)
    have hB_forc : 3 * |setup.CR0| * (|setup.Cσ| / setup.cLowEff) ^ 2 ≤ setup.B_hyp := by
      rw [setup.hB_hyp]
      exact (le_max_right _ _).trans (le_max_right _ _)
    have hcLow_pos : 0 < setup.cLowEff := by
      rw [setup.hcLowEff]
      exact mul_pos (Real.exp_pos _) setup.hcLambda
    have hHold_unif : ∀ {K_set : Set ℝ} {X : ℝ → ℝ},
        Convex ℝ K_set → K_set ⊆ Icc (-1) 1 → ContDiff ℝ 4 X →
        (∀ ζ ∈ K_set, 1 ≤ X ζ) →
        (∀ j ≤ 4, ∀ ζ ∈ K_set, |iteratedDeriv j X ζ| ≤
          S08.Prop01Conversion.shapePointwiseBound (profile deltaZero two_lt_deltaZero 1)
            (|setup.C₅| * (|setup.Cσ| / setup.cLowEff) *
              profile deltaZero two_lt_deltaZero 1 ^ omega)) →
        (∀ ζ ∈ K_set, |AppF.Lemma02NeckAlgebra.jetPolynomial 4 (X ζ)
          (fun i => iteratedDeriv (i.val + 1) X ζ)| ≤
          (|setup.C₅| * (|setup.Cσ| / setup.cLowEff) *
            profile deltaZero two_lt_deltaZero 1 ^ omega) ^ 4) →
        (∀ x ∈ K_set, ∀ y ∈ K_set,
          |AppF.Lemma02NeckAlgebra.jetPolynomial 4 (X y) (fun i => iteratedDeriv (i.val + 1) X y) -
            AppF.Lemma02NeckAlgebra.jetPolynomial 4 (X x) (fun i => iteratedDeriv (i.val + 1) X x)| ≤
            (2 * setup.K * setup.cLowEff⁻¹ ^ (4 + 1 / 2 : ℝ) *
              profile deltaZero two_lt_deltaZero 1 ^ pairExponent) * |y - x| ^ (1 / 2 : ℝ)) →
        ∀ x ∈ K_set, ∀ y ∈ K_set,
          |iteratedDeriv 4 X y - iteratedDeriv 4 X x| ≤ setup.B_hyp * |y - x| ^ (1 / 2 : ℝ) := by
      intro K_set X hc_K hsub hcd hlow hpt hpoly hinc x hx y hy
      rw [← setup.hB_X] at hpt
      have hBH_le : setup.B_H ≤ setup.B_hyp := by
        rw [setup.hB_hyp]
        exact (le_max_right _ _).trans (le_max_left _ _)
      exact (setup.hB_H_unif hc_K hsub hcd hlow hpt hpoly hinc x hx y hy).trans
        (mul_le_mul_of_nonneg_right hBH_le (Real.rpow_nonneg (abs_nonneg _) _))
    have hClos_abs : ∀ t ∈ Icc 0 tb,
        ClosureEstimates |setup.C₅| |setup.CR0| |setup.ΨR| |setup.Cσ| setup.ε (Tc t) (H t)
          (E t) (labelRemainder h u π Z t) (fun j => labelJet h Z t j) := fun t ht =>
      closureEstimates_abs setup.hε.le (hPos_tb t ht) (hRest_all t (hUD ht)).1
    have hPair_bd : ∀ t ∈ Icc 0 tb, ∀ x y : ℝ,
        |labelJet h Z t 4 x - labelJet h Z t 4 y| ≤
          2 * setup.K * AppE.Lemma01PairQuotient.pairScale setup.ε (9 / 2)
            pairExponent (1 / 2) (H t x) (H t y)
            (dist (x : AddCircle (volumePeriod h 0)) (y : AddCircle (volumePeriod h 0))) := by
      intro t ht x y
      have ht_life := hUD ht
      have hPx := (hB_all t ht_life).2.2.2.2.2 (x : AddCircle (volumePeriod h 0))
        (y : AddCircle (volumePeriod h 0))
      have ht_T : t ∈ lifespan (T₁ : WithTop ℝ) := hLife_eq ▸ ht_life
      have hxH : C.toFields.H t (x : AddCircle (volumePeriod h 0)) = H t x := by
        dsimp only [C, physicalFields]; exact circleField_coe _ _ ht_T x
      have hyH : C.toFields.H t (y : AddCircle (volumePeriod h 0)) = H t y := by
        dsimp only [C, physicalFields]; exact circleField_coe _ _ ht_T y
      have hxa : C.toFields.a t 4 (x : AddCircle (volumePeriod h 0)) = labelJet h Z t 4 x := by
        dsimp only [C, physicalFields]; exact circleField_coe _ _ ht_T x
      have hya : C.toFields.a t 4 (y : AddCircle (volumePeriod h 0)) = labelJet h Z t 4 y := by
        dsimp only [C, physicalFields]; exact circleField_coe _ _ ht_T y
      have hxPos : 0 < C.toFields.H t (x : AddCircle (volumePeriod h 0)) := by
        rw [hxH]; exact hPos_tb t ht x
      have hyPos : 0 < C.toFields.H t (y : AddCircle (volumePeriod h 0)) := by
        rw [hyH]; exact hPos_tb t ht y
      have hPε : P.ε = setup.ε := by rw [hP_eq]; rfl
      have hPK : P.pairTarget = setup.K := by rw [hP_eq]; rfl
      have hPT_nn : 0 ≤ 2 * P.pairTarget := by rw [hPK]; exact mul_nonneg (by norm_num) hK_nn
      have hLe := (S08.BootstrapContinuationPair.naturalPairQuotient_le_iff
        (hPε ▸ setup.hε) (by norm_num : (0 : ℝ) < 1 / 2) hxPos hyPos hPT_nn).mp hPx.le
      have hq_eq : 4 * (3 - deltaZero) - deltaZero / 2 = pairExponent := by
        dsimp only [pairExponent, omega, AppF.Lemma04Statement.alphaStar]; ring
      rw [hxH, hyH, hxa, hya, hP_delta_eq, hPε, hPK, hq_eq] at hLe
      exact hLe
    exact s06Hypotheses_of_closure (L₁ := 1) (ε := setup.ε) (tb := tb)
      (S_per := volumePeriod h 0) (a := a) (b' := b') (r := r) (c := setup.c) (CF := setup.CF)
      (C₅ := |setup.C₅|) (CR0 := |setup.CR0|) (ΨR := |setup.ΨR|) (Cσ := |setup.Cσ|)
      (cLowEff := setup.cLowEff) (K_pair := setup.K) (B_s06 := setup.B_hyp)
      zero_lt_one setup.hε htb_mem.1 setup.hc hS_pos hGap_lt hr hrS
      (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) hcLow_pos hK_nn
      hB_forc hB_rem hB_pt hHold_unif hRed0 hFix_T htb rfl center
      hm_cont_T hm_pos_T (fun _ _ => rfl) hH_jets_tb hE_jets_tb hR_jets_tb
      hPos_tb hMin_tb hReg_tb hCol_tb hSlope_bd hExt_low_tb hCore_dom
      (fun t ht => ⟨(hCap_tb.2.1 t ht).2.2.2, ⟨(hCap_tb.2.1 t ht).2.1,
        ((hCap_tb.2.1 t ht).2.2.1).le.trans (by norm_num)⟩⟩)
      hClos_abs hPair_bd
      (fun u hu => by
        have hSmallM : phys.εM ≤ (2 * gammaC) / 2 := by
          have hK_eq : parameters.κ = 2 * gammaC := rfl
          rw [← hK_eq]
          exact hInit_phys.2.2.2.2.2.2.2.1.le
        have hND := S08.BootstrapForcingPrefix.neck_decay_of_provisional_prefix
          (C := phys) (σ := σ) (μ := weight) (η := setup.ηp)
          hProv_phys weight_spec.1 setup.hηp_mem.2 hSmallM
          (fun r' hr_mem => hm_pos _ (hUD (hClock.2.2.2.2.1 hr_mem)))
          (fun r' hr_mem => hCol.2.2.2.1 _ (hClock.2.2.2.2.1 hr_mem) |>.2) hu
        have hExp1 : Real.exp (-gammaC * u) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr gammaC_pos.le) hu.1)
        have hN0 : Real.exp (4 / 5) * neckParameter phys 0 ≤ 1 := by
          have h0σ : (0 : ℝ) ∈ Icc 0 σ := ⟨le_rfl, hClock.1⟩
          have hm0_p : 0 < phys.m 0 := hm_pos _ (hUD (hClock.2.2.2.2.1 h0σ))
          have hl0_p : 0 < phys.l 0 := hCol.2.2.2.1 _ (hClock.2.2.2.2.1 h0σ) |>.2
          have hm0_val : phys.m 0 = m 0 := by
            change m (AppF.Lemma05BootstrapClock.inverseMinimumClock (T₁ : WithTop ℝ) m 0) = m 0; rw [hτ0]
          have hl0_val : phys.l 0 = ℓ 0 := by
            change ℓ (AppF.Lemma05BootstrapClock.inverseMinimumClock (T₁ : WithTop ℝ) m 0) = ℓ 0; rw [hτ0]
          have hChi : chiMin deltaZero ≤ 1 := by
            unfold chiMin
            exact (div_le_one (by linarith only [two_lt_deltaZero])).mpr (by linarith only [two_lt_deltaZero])
          have hm0_lt_q : phys.m 0 ≤ 1 / 4 := by
            rw [hm0_val, show m 0 = p.val.minHeight from hm₀_eq]
            have h1 := mul_le_mul_of_nonneg_left setup.hc₁ (div_nonneg zero_le_one (by norm_num : (0 : ℝ) ≤ 4))
            have h2 := mul_le_mul_of_nonneg_right hChi setup.hc.le
            linarith only [hm₀_cap, h1, h2]
          have hδ_lt : deltaZero < 9 / 4 := by linarith only [deltaZero_bounds.2]
          have hm_pow_q : phys.m 0 ^ ((3 : ℝ) - deltaZero) ≤ (1 / 4 : ℝ) ^ ((3 : ℝ) / 4) := by
            calc
              phys.m 0 ^ ((3 : ℝ) - deltaZero) ≤ phys.m 0 ^ ((3 : ℝ) / 4) :=
                Real.rpow_le_rpow_of_exponent_ge hm0_p (hm0_lt_q.trans (by norm_num)) (by linarith only [hδ_lt])
              _ ≤ (1 / 4 : ℝ) ^ ((3 : ℝ) / 4) :=
                Real.rpow_le_rpow hm0_p.le hm0_lt_q (by norm_num)
          have hExp_q : Real.exp (4 / 5) * (1 / 4 : ℝ) ^ ((3 : ℝ) / 4) ≤ 1 := by
            have hSq : (Real.exp (4 / 5) * (1 / 4 : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 ≤ 1 ^ 2 := by
              rw [mul_pow, ← Real.rpow_natCast ((1 / 4 : ℝ) ^ ((3 : ℝ) / 4)) 2,
                ← Real.rpow_mul (by norm_num)]
              have hExp25 : Real.exp (2 / 5 : ℝ) ≤ 5 / 3 := by
                have hAdd := Real.add_one_lt_exp (by norm_num : (-2 / 5 : ℝ) ≠ 0)
                have hInv : (3 / 5 : ℝ) < (Real.exp (2 / 5))⁻¹ := by
                  rw [← Real.exp_neg]; linarith only [hAdd]
                have hPos : 0 < Real.exp (2 / 5) := Real.exp_pos _
                rw [lt_inv_comm₀ (by norm_num) hPos] at hInv
                norm_num at hInv
                exact hInv.le
              have hExp45 : Real.exp (4 / 5 : ℝ) ≤ (5 / 3 : ℝ) ^ 2 := by
                rw [show (4 / 5 : ℝ) = (2 : ℕ) * (2 / 5 : ℝ) by norm_num, Real.exp_nat_mul]
                exact pow_le_pow_left₀ (Real.exp_nonneg _) hExp25 2
              have hPowQ : (1 / 4 : ℝ) ^ ((3 : ℝ) / 4 * ((2 : ℕ) : ℝ)) = 1 / 8 := by
                rw [show (3 : ℝ) / 4 * ((2 : ℕ) : ℝ) = (3 : ℝ) / 2 by norm_num,
                  one_div, Real.inv_rpow (by norm_num),
                  show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
                  ← Real.rpow_mul (by norm_num),
                  show ((2 : ℕ) : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                norm_num
              rw [hPowQ]
              have hSqE : Real.exp (4 / 5 : ℝ) ^ 2 ≤ ((5 / 3 : ℝ) ^ 2) ^ 2 :=
                pow_le_pow_left₀ (Real.exp_nonneg _) hExp45 2
              nlinarith only [hSqE]
            exact (sq_le_sq₀ (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (by norm_num) _)) zero_le_one).mp hSq
          have hInv_le1 : phys.m 0 ^ deltaZero / phys.l 0 ≤ 1 := by
            rw [hm0_val, hl0_val, show m 0 = p.val.minHeight from hm₀_eq,
              show ℓ 0 = p.val.curvatureScale deltaZero two_lt_deltaZero from hl₀_eq]
            exact hInit.inverse_scale.2.le.trans setup.hCLambda_eps
          have hDecomp : neckParameter phys 0 =
              phys.m 0 ^ ((3 : ℝ) - deltaZero) * (phys.m 0 ^ deltaZero / phys.l 0) := by
            dsimp only [neckParameter]
            rw [← mul_div_assoc, ← Real.rpow_add hm0_p, sub_add_cancel]
            norm_cast
          have hNP_q : neckParameter phys 0 ≤ (1 / 4 : ℝ) ^ ((3 : ℝ) / 4) := by
            rw [hDecomp]
            calc
              phys.m 0 ^ ((3 : ℝ) - deltaZero) * (phys.m 0 ^ deltaZero / phys.l 0)
                ≤ phys.m 0 ^ ((3 : ℝ) - deltaZero) * 1 :=
                  mul_le_mul_of_nonneg_left hInv_le1 (Real.rpow_nonneg hm0_p.le _)
              _ = phys.m 0 ^ ((3 : ℝ) - deltaZero) := mul_one _
              _ ≤ (1 / 4 : ℝ) ^ ((3 : ℝ) / 4) := hm_pow_q
          exact (mul_le_mul_of_nonneg_left hNP_q (Real.exp_nonneg _)).trans hExp_q
        have hNP_nn : 0 ≤ Real.exp (4 / 5) * neckParameter phys 0 :=
          mul_nonneg (Real.exp_nonneg _) (div_nonneg (pow_nonneg (hm_pos _ (hUD (hClock.2.2.2.2.1 ⟨le_rfl, hClock.1⟩))).le 3)
            (hCol.2.2.2.1 _ (hClock.2.2.2.2.1 ⟨le_rfl, hClock.1⟩) |>.2).le)
        exact hND.trans ((mul_le_of_le_one_right hNP_nn hExp1).trans hN0))
      (fun u hu => by
        simpa only [setup.hcLowEff] using hScaleLow u hu)
  have hBulk : ∀ u ∈ Icc 0 σ, ∀ s ∈ phys.periodSet, |phys.E u s / phys.H u s| ≤ setup.B_bulk * setup.ε ^ (2 : ℕ) := by
    intro u hu s _
    have ht := hClock.2.2.2.2.1 hu
    have hClos_abs := closureEstimates_abs setup.hε.le (hPos_tb _ ht) (hRest_all _ (hUD ht)).1
    have hExtB := exterior_forcing_budget_of_pointClosure (abs_nonneg _)
      (abs_nonneg _) setup.hε.le (hPos_tb _ ht) hClos_abs.2.1 (hCap_tb.2.1 _ ht).2.2.2 s
    rw [sq_abs, ← setup.hB_bulk] at hExtB
    exact hExtB
  have hForc_dec := (setup.hDecaying phys
    hProv_phys weight_spec.1 setup.hηp_mem.2 setup.hε
    (by
      have hK_eq : parameters.κ = 2 * gammaC := rfl
      rw [← hK_eq]
      exact hInit_phys.2.2.2.2.2.2.2.1.le)
    rfl
    (by
      change 0 ≤ heightCoordinate deltaZero (setup.c / m 0)
      exact heightCoordinate_nonneg two_lt_deltaZero
        ((one_le_div (hm_pos 0 ⟨le_rfl, hT₁⟩)).2 hm₀_lt_c.le))
    hS06
    (by simpa only using hInit_phys.2.2.2.2.2.2.2.2.2)
    hPer_rel.1
    (fun u hu s _ => (hCap_tb.2.2.2 _ (hClock.2.2.2.2.1 hu) s).trans_eq hHout_eq)
    hBulk).1
  have hm0_nn : 0 ≤ neckParameter phys 0 := div_nonneg (pow_pos (hm_pos _ (hUD (hClock.2.2.2.2.1 ⟨le_rfl, hClock.1⟩))) 3).le
    (hCol.2.2.2.1 _ (hClock.2.2.2.2.1 ⟨le_rfl, hClock.1⟩) |>.2).le
  have hForc := fun u hu => forcingBounds_mono setup.hCF_dec setup.hε.le hm0_nn (hForc_dec u hu)
  have hNeck0_eq : setup.CF * neckParameter phys 0 ^ (2 : ℕ) = phys.εM := by
    change setup.CF * (m (AppF.Lemma05BootstrapClock.inverseMinimumClock (T₁ : WithTop ℝ) m 0) ^ 3 /
      ℓ (AppF.Lemma05BootstrapClock.inverseMinimumClock (T₁ : WithTop ℝ) m 0)) ^ (2 : ℕ) =
      setup.CF * (m 0 ^ (3 : ℕ) / ℓ 0) ^ (2 : ℕ)
    rw [hτ0]
  have hNeck0_I : setup.CF * setup.ε * neckParameter phys 0 = phys.εI := by
    change setup.CF * setup.ε * (m (AppF.Lemma05BootstrapClock.inverseMinimumClock (T₁ : WithTop ℝ) m 0) ^ 3 /
      ℓ (AppF.Lemma05BootstrapClock.inverseMinimumClock (T₁ : WithTop ℝ) m 0)) =
      setup.CF * setup.ε * (m 0 ^ (3 : ℕ) / ℓ 0)
    rw [hτ0]
  have hεW : phys.εM = phys.εW := rfl
  have hChart := chartHypotheses_physicalChart (L₁ := 1) (ε := setup.ε) (tb := tb)
    (S_per := volumePeriod h 0) (a := a) (b' := b') (r := r) (c := setup.c) (CF := setup.CF)
    zero_lt_one setup.hε htb_mem.1 setup.hc hS_pos hGap_lt hr hrS hRed0 hFix_T
    htb rfl center hm_cont_T hm_pos_T (fun _ _ => rfl) hH_jets_tb hE_jets_tb hTc_cont
    hPos_tb hMin_tb hReg_tb hCol_tb hHeightTime
    hSlope_bd
    hExt_low_tb
    (fun u hu => by simpa only [hNeck0_eq, parameters] using (hForc u hu).1)
    (fun u hu => by simpa only [hNeck0_I, parameters] using (hForc u hu).2.2)
    (fun u hu y hy => by
      have hW := (hForc u hu).2.1 y hy
      rw [hNeck0_eq, hεW] at hW
      unfold labelBracket at hW
      exact hW)
  exact ⟨hInit_phys.2.2.2.2.2.1, hInit_phys.2.2.2.2.2.2.1, hInit_phys.2.2.2.2.2.2.2.1,
    hInit_phys.2.2.2.2.2.2.2.2.1.trans_le (min_le_right _ _), hChart⟩

private structure Part2Bundle {s : ℝ} (setup : BootstrapSetup s) [Fact (0 < 1 / setup.ε)]
    {f : PeriodicSobolev (1 / setup.ε) s} (b1 : Part1Bundle setup f) where
  sStar : ℝ
  lengthScale : ℝ
  hLS : 0 < lengthScale
  hl_pos : ∀ᶠ t in 𝓝[<] b1.T₁,
    0 < curvatureLength deltaZero two_lt_deltaZero (labelHeight b1.h b1.Z) b1.center
      (minimumHeight b1.h b1.Z b1.center) t
  hLenLim : Tendsto (fun t =>
      curvatureLength deltaZero two_lt_deltaZero (labelHeight b1.h b1.Z) b1.center
        (minimumHeight b1.h b1.Z b1.center) t / (b1.T₁ - t) ^ deltaZero)
    (𝓝[<] b1.T₁) (𝓝 lengthScale)
  hLocLim : TendstoLocallyUniformly
    (fun t y => labelHeight b1.h b1.Z t (sStar +
      curvatureLength deltaZero two_lt_deltaZero (labelHeight b1.h b1.Z) b1.center
        (minimumHeight b1.h b1.Z b1.center) t * y) / minimumHeight b1.h b1.Z b1.center t)
    (profile deltaZero two_lt_deltaZero) (𝓝[<] b1.T₁)
  cEnv : ℝ
  hcEnv : 0 < cEnv
  hEnv_phys : ∀ᶠ t in 𝓝[<] b1.T₁, ∀ s : ℝ,
    cEnv * ((minimumHeight b1.h b1.Z b1.center t / chiMin deltaZero) ^ deltaZero +
      dist (s : AddCircle (volumePeriod b1.h 0)) (sStar : AddCircle (volumePeriod b1.h 0))) ^
        (1 / deltaZero : ℝ) ≤ labelHeight b1.h b1.Z t s

private theorem part2_glued_limits {s : ℝ} (setup : BootstrapSetup s) [Fact (0 < 1 / setup.ε)]
    {f : PeriodicSobolev (1 / setup.ε) s} (b1 : Part1Bundle setup f) :
    Nonempty (Part2Bundle setup b1) := by
  let hPrefix_chart := prefix_chart_helper setup b1
  let L : ℝ := 1 / setup.ε
  let _ : Fact (0 < volumePeriod b1.h 0) := ⟨b1.hS_pos⟩
  obtain ⟨p, e, hpf, hInit, hInitTight, T₁, hT₁, h, u, π, A, Z, hRed0, hRed_ico, hT_pos, hMax0,
    hEvoT₁, hMaxT₁, hSmooth0, hEvo0, S, hST, hSν, hSh, hSu, hSπ, hSA, hSZ, hS_conc, hFix_T,
    origin, a, b', center, hOr, ha, hb', hc0, hm₀_eq, hl₀_eq, hCenterProp, hCenterProp_T,
    hInitNeck, hPer0, hS_pos, hGap_lt, P, hP_eq, hP_delta, hP_delta_eq, hB_all, hAnti_m,
    hExt_lower, hRest_all, hm₀_cap, hm₀_lt_c, hm_pos, hm_pos_T, hm_cont_life, hm_cont_T,
    hInitH_eq, Hout, hHout_eq, hHout_pos, hH_upper_life, hLife_eq, hP_decay, hTM_res,
    hH_jets_life, hTimeDeriv_life, hPrefix_data⟩ := b1
  let H := labelHeight h Z
  let E := labelError 1 1 h u π Z
  let Tc := tension 1 1 h u π
  let m := minimumHeight h Z center
  let ℓ := curvatureLength deltaZero two_lt_deltaZero H center m
  have hTendsto_log_top : Tendsto (S08.TerminalMass.logarithmicTime m) (𝓝[<] T₁) atTop :=
    hTM_res.2.2.2.2.2.1
  -- Monotone-collar sequence `(t_seq n, r_seq n)` and glued chart `C_all` on `Ici 0`
  let t_seq : ℕ → ℝ := fun n => T₁ * (1 - (1 / 2 : ℝ) ^ (n + 1))
  have ht_seq_mem (n : ℕ) : t_seq n ∈ Ioo 0 T₁ := by
    have hp_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    have hp_le : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 :=
      pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero n)
    refine ⟨mul_pos hT₁ (by linarith only [hp_le]), ?_⟩
    nlinarith only [hT₁, hp_pos]
  have ht_seq_mono : Monotone t_seq := by
    intro a b hab
    have hPow : (1 / 2 : ℝ) ^ (b + 1) ≤ (1 / 2 : ℝ) ^ (a + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hab 1)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hPow 1) hT₁.le
  have ht_seq_lim : Tendsto t_seq atTop (𝓝[<] T₁) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => (ht_seq_mem n).2⟩
    have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
    simpa only [t_seq, sub_zero, mul_one] using
      (tendsto_const_nhds (x := T₁)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
  let σ_seq : ℕ → ℝ := fun n => S08.TerminalMass.logarithmicTime m (t_seq n)
  have hσ_top : Tendsto σ_seq atTop atTop := hTendsto_log_top.comp ht_seq_lim
  have hσ_strict : StrictMonoOn (S08.TerminalMass.logarithmicTime m) (Ico 0 T₁) := by
    have hD := fun t (ht : t ∈ Ico 0 T₁) =>
      S08.ChartClockAgreement.hasDerivWithinAt_graph_logarithmicTime hm_cont_life hm_pos (t := t) ht
    exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico _ _)
      (fun t ht => (hD t ht).continuousWithinAt)
      (fun t ht => (hD t (interior_subset ht)).mono interior_subset)
      (fun t ht => inv_pos.mpr (mul_pos (by norm_num) (hm_pos t (interior_subset ht))))
  have hσ_pos (n : ℕ) : 0 < σ_seq n := by
    have h0 : S08.TerminalMass.logarithmicTime m 0 = 0 := by
      simp [S08.TerminalMass.logarithmicTime]
    rw [← h0]
    exact hσ_strict ⟨le_rfl, hT₁⟩ (Ioo_subset_Ico_self (ht_seq_mem n)) (ht_seq_mem n).1
  have hσ_mono : Monotone σ_seq := fun a b hab =>
    hσ_strict.monotoneOn (Ioo_subset_Ico_self (ht_seq_mem a)) (Ioo_subset_Ico_self (ht_seq_mem b))
      (ht_seq_mono hab)
  let raw_r (n : ℕ) : {r : ℝ // 0 < r ∧ r < volumePeriod h 0 / 8 ∧ r < 1 ∧
      RegularNeck (Icc 0 (t_seq n)) H center (a - r) (b' + r)} := by
    let tb := t_seq n
    have htb_mem : tb ∈ Ico 0 T₁ := Ioo_subset_Ico_self (ht_seq_mem n)
    have htb : tb ∈ lifespan (T₁ : WithTop ℝ) := hLife_eq ▸ htb_mem
    have hEx := collar_of_regularNeck htb_mem.1 hS_pos hGap_lt
      (hPrefix_data tb htb).2.2.2.2.2.2.2.1 (hB_all tb htb_mem).1
    exact ⟨Classical.choose hEx, (Classical.choose_spec hEx).1,
      (Classical.choose_spec hEx).2.1, (Classical.choose_spec hEx).2.2.1,
      (Classical.choose_spec hEx).2.2.2.2.2⟩
  let r_pair : ℕ → Σ' r : ℝ, 0 < r ∧ r < volumePeriod h 0 / 8 ∧ r < 1 :=
    Nat.rec
      ⟨(raw_r 0).1, (raw_r 0).2.1, (raw_r 0).2.2.1, (raw_r 0).2.2.2.1⟩
      (fun k prev =>
        let cur := raw_r (k + 1)
        ⟨min prev.1 cur.1, lt_min prev.2.1 cur.2.1,
          (min_le_left _ _).trans_lt prev.2.2.1, (min_le_left _ _).trans_lt prev.2.2.2⟩)
  let r_seq (n : ℕ) : ℝ := (r_pair n).1
  have hr_pos (n : ℕ) : 0 < r_seq n := (r_pair n).2.1
  have hr_S (n : ℕ) : r_seq n < volumePeriod h 0 / 8 := (r_pair n).2.2.1
  have hr_1 (n : ℕ) : r_seq n < 1 := (r_pair n).2.2.2
  have hr_antitone : Antitone r_seq := antitone_nat_of_succ_le fun k => min_le_left _ _
  have hr_le_raw (n : ℕ) : r_seq n ≤ (raw_r n).1 := by
    cases n with
    | zero => exact le_rfl
    | succ k => exact min_le_right _ _
  have hCol_seq (n : ℕ) : RegularNeck (Icc 0 (t_seq n)) H center (a - r_seq n) (b' + r_seq n) :=
    regularNeck_shrink (hr_pos n) (hr_le_raw n)
      (hB_all (t_seq n) (Ioo_subset_Ico_self (ht_seq_mem n))).1 (raw_r n).2.2.2.2
  let phys_n (n : ℕ) : Chart :=
    physicalChart (T₁ : WithTop ℝ) h u π Z center (volumePeriod h 0) a b' (r_seq n)
      setup.c setup.ε setup.CF
  have hPhys_n (n : ℕ) :
      InitialHypotheses (μ := weight) (phys_n n) ∧
        (phys_n n).endpointBudget parameters < 1 ∧
        (phys_n n).εM < parameters.κ / 2 ∧
        (phys_n n).smallness weight < setup.dStarP2 ∧
        ChartHypotheses (phys_n n) parameters (Icc 0 (σ_seq n)) :=
    hPrefix_chart (t_seq n) (Ioo_subset_Ico_self (ht_seq_mem n)) (r_seq n) (hr_pos n) (hr_S n)
      (hr_1 n) (hCol_seq n)
  have hkOf_ex (x : ℝ) : ∃ n : ℕ, x < σ_seq n := by
    obtain ⟨n, hn⟩ := (tendsto_atTop_atTop.mp hσ_top) (x + 1)
    exact ⟨n, by linarith only [hn n le_rfl]⟩
  let kOf (x : ℝ) : ℕ := Nat.find (hkOf_ex x)
  have hkOf_gt (x : ℝ) : x < σ_seq (kOf x) := Nat.find_spec (hkOf_ex x)
  have hkOf_le {x : ℝ} {n : ℕ} (hx : x < σ_seq n) : kOf x ≤ n := Nat.find_min' _ hx
  have hkOf_zero : kOf 0 = 0 := Nat.eq_zero_of_le_zero (hkOf_le (hσ_pos 0))
  let base_all : Chart :=
    { (phys_n 0) with
      S := fun u y => (phys_n (kOf u)).S u y
      slope := fun u y => (phys_n (kOf u)).slope u y }
  let C_all : Chart :=
    { base_all with
      W := fun u y => S06.Prop01.modulationProduct base_all u y - base_all.M₀ u - base_all.M₁ u * base_all.S u y }
  have hDom_eq (u : ℝ) (n : ℕ) : C_all.domain u = (phys_n n).domain u := rfl
  have hCall_point (u : ℝ) :
      C_all.S u = (phys_n (kOf u)).S u ∧
      C_all.slope u = (phys_n (kOf u)).slope u ∧
      C_all.W u = (phys_n (kOf u)).W u ∧
      C_all.coordinate u = (phys_n (kOf u)).coordinate u := by
    refine ⟨rfl, rfl, ?_, rfl⟩
    funext y
    change S06.Prop01.modulationProduct base_all u y - base_all.M₀ u - base_all.M₁ u * base_all.S u y =
      S06.Prop01.modulationProduct (phys_n (kOf u)) u y - (phys_n (kOf u)).M₀ u -
        (phys_n (kOf u)).M₁ u * (phys_n (kOf u)).S u y
    have hProd : S06.Prop01.modulationProduct base_all u y =
        S06.Prop01.modulationProduct (phys_n (kOf u)) u y := by
      unfold S06.Prop01.modulationProduct S04.Prop02ForcingCoordinates.chartSignedForcing
        S04.Prop02ForcingCoordinates.chartForcingInput
      rfl
    rw [hProd]
    rfl
  -- Local 2D neighborhood agreement with `phys_n n` for any `u₀ ∈ Ici 0`, `y₀ ∈ C_all.domain u₀`
  let τ := AppF.Lemma05BootstrapClock.inverseMinimumClock (T₁ : WithTop ℝ) m
  have hAgree_zero : ∀ u ∈ Ico 0 (σ_seq 0),
      C_all.S u = (phys_n 0).S u ∧ C_all.slope u = (phys_n 0).slope u ∧
      C_all.W u = (phys_n 0).W u := by
    intro u hu
    have hk : kOf u = 0 := Nat.eq_zero_of_le_zero (hkOf_le hu.2)
    have hPt := hCall_point u
    rw [hk] at hPt
    exact ⟨hPt.1, hPt.2.1, hPt.2.2.1⟩
  have hAgree_open (n : ℕ) :
      let U₂ : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 ∈ Ioo 0 (σ_seq n) ∧
        signedLeft deltaZero H center m (a - r_seq n) (τ z.1) < z.2 ∧
        z.2 < signedRight deltaZero H center m (b' + r_seq n) (τ z.1)}
      IsOpen U₂ ∧
      (∀ z : ℝ × ℝ, z ∈ U₂ →
        C_all.S z.1 z.2 = (phys_n n).S z.1 z.2 ∧
        C_all.slope z.1 z.2 = (phys_n n).slope z.1 z.2 ∧
        C_all.W z.1 z.2 = (phys_n n).W z.1 z.2) ∧
      (∀ u₀ ∈ Ioo 0 (σ_seq n), ∀ y₀ ∈ C_all.domain u₀, (u₀, y₀) ∈ U₂) := by
    let tb := t_seq n
    have htb_mem : tb ∈ Ico 0 T₁ := Ioo_subset_Ico_self (ht_seq_mem n)
    have htb : tb ∈ lifespan (T₁ : WithTop ℝ) := hLife_eq ▸ htb_mem
    have hH_jets_n := (hPrefix_data tb htb).2.2.2.2.2.2.2.1
    have hPos_n : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, 0 < H t s := fun t ht s =>
      hEvo0.positive t (hLife_eq ▸ Icc_subset_Ico_right htb_mem.2 ht) _
    have hMin_n : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, H t (center t) ≤ H t s := fun t ht s =>
      (hCenterProp t (Icc_subset_Ico_right htb_mem.2 ht)).2 s
    have hReg_n := (hB_all tb htb_mem).1
    have hClock := inverseMinimumClock_deriv_on_prefix htb hm_cont_T hm_pos_T
    have hEdgesC := continuousOn_signedCollarEdges htb_mem.1 hS_pos hGap_lt (hr_pos n) (hr_S n)
      hH_jets_n hPos_n hMin_n (fun _ _ => rfl) hReg_n (hCol_seq n)
    have hτC : ContinuousOn τ (Icc 0 (σ_seq n)) := hClock.2.2.1
    have hLC : ContinuousOn (fun u => signedLeft deltaZero H center m (a - r_seq n) (τ u))
        (Ioo 0 (σ_seq n)) :=
      hEdgesC.1.comp (hτC.mono Ioo_subset_Icc_self) (fun u hu => hClock.2.2.2.2.1 (Ioo_subset_Icc_self hu))
    have hRC : ContinuousOn (fun u => signedRight deltaZero H center m (b' + r_seq n) (τ u))
        (Ioo 0 (σ_seq n)) :=
      hEdgesC.2.comp (hτC.mono Ioo_subset_Icc_self) (fun u hu => hClock.2.2.2.2.1 (Ioo_subset_Icc_self hu))
    have hOpen1 : IsOpen {z : ℝ × ℝ | z.1 ∈ Ioo 0 (σ_seq n) ∧
        signedLeft deltaZero H center m (a - r_seq n) (τ z.1) < z.2} := by
      rw [isOpen_iff_mem_nhds]
      rintro ⟨u, y⟩ ⟨hu, hy⟩
      have hNearU : (fun z : ℝ × ℝ => z.1) ⁻¹' Ioo 0 (σ_seq n) ∈ 𝓝 (u, y) :=
        continuousAt_fst.preimage_mem_nhds (Ioo_mem_nhds hu.1 hu.2)
      have hSub : Tendsto (fun z : ℝ × ℝ => z.2 - signedLeft deltaZero H center m (a - r_seq n) (τ z.1))
          (𝓝 (u, y)) (𝓝 (y - signedLeft deltaZero H center m (a - r_seq n) (τ u))) :=
        continuousAt_snd.tendsto.sub (((hLC u hu).continuousAt (Ioo_mem_nhds hu.1 hu.2)).tendsto.comp
          continuousAt_fst.tendsto)
      have hPos_sub : {z : ℝ × ℝ | 0 < z.2 - signedLeft deltaZero H center m (a - r_seq n) (τ z.1)} ∈
          𝓝 (u, y) := hSub (Ioi_mem_nhds (sub_pos.mpr hy))
      filter_upwards [hNearU, hPos_sub] with z hz1 hz2
      exact ⟨hz1, sub_pos.mp hz2⟩
    have hOpen2 : IsOpen {z : ℝ × ℝ | z.1 ∈ Ioo 0 (σ_seq n) ∧
        z.2 < signedRight deltaZero H center m (b' + r_seq n) (τ z.1)} := by
      rw [isOpen_iff_mem_nhds]
      rintro ⟨u, y⟩ ⟨hu, hy⟩
      have hNearU : (fun z : ℝ × ℝ => z.1) ⁻¹' Ioo 0 (σ_seq n) ∈ 𝓝 (u, y) :=
        continuousAt_fst.preimage_mem_nhds (Ioo_mem_nhds hu.1 hu.2)
      have hSub : Tendsto (fun z : ℝ × ℝ => signedRight deltaZero H center m (b' + r_seq n) (τ z.1) - z.2)
          (𝓝 (u, y)) (𝓝 (signedRight deltaZero H center m (b' + r_seq n) (τ u) - y)) :=
        (((hRC u hu).continuousAt (Ioo_mem_nhds hu.1 hu.2)).tendsto.comp
          continuousAt_fst.tendsto).sub continuousAt_snd.tendsto
      have hPos_sub : {z : ℝ × ℝ | 0 < signedRight deltaZero H center m (b' + r_seq n) (τ z.1) - z.2} ∈
          𝓝 (u, y) := hSub (Ioi_mem_nhds (sub_pos.mpr hy))
      filter_upwards [hNearU, hPos_sub] with z hz1 hz2
      exact ⟨hz1, sub_pos.mp hz2⟩
    have hU_eq : {z : ℝ × ℝ | z.1 ∈ Ioo 0 (σ_seq n) ∧
          signedLeft deltaZero H center m (a - r_seq n) (τ z.1) < z.2 ∧
          z.2 < signedRight deltaZero H center m (b' + r_seq n) (τ z.1)} =
        {z : ℝ × ℝ | z.1 ∈ Ioo 0 (σ_seq n) ∧
          signedLeft deltaZero H center m (a - r_seq n) (τ z.1) < z.2} ∩
        {z : ℝ × ℝ | z.1 ∈ Ioo 0 (σ_seq n) ∧
          z.2 < signedRight deltaZero H center m (b' + r_seq n) (τ z.1)} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    refine ⟨hU_eq ▸ hOpen1.inter hOpen2, ?_, ?_⟩
    · rintro ⟨u, y⟩ ⟨hu, hyL, hyR⟩
      have hk : kOf u ≤ n := hkOf_le hu.2
      have hk_mem : u ∈ Icc 0 (σ_seq (kOf u)) := ⟨hu.1.le, (hkOf_gt u).le⟩
      have hτ_k : τ u ∈ Icc 0 (t_seq (kOf u)) := by
        have hClock_k := inverseMinimumClock_deriv_on_prefix
          (hLife_eq ▸ Ioo_subset_Ico_self (ht_seq_mem (kOf u))) hm_cont_T hm_pos_T
        exact hClock_k.2.2.2.2.1 hk_mem
      have hr_kn : r_seq n ≤ r_seq (kOf u) := hr_antitone hk
      have htb_k := hLife_eq ▸ Ioo_subset_Ico_self (ht_seq_mem (kOf u))
      have hS_eq_fib : ∀ y' ∈ Ioo (signedLeft deltaZero H center m (a - r_seq n) (τ u))
          (signedRight deltaZero H center m (b' + r_seq n) (τ u)),
          (phys_n (kOf u)).S u y' = (phys_n n).S u y' := fun y' hy' =>
        collar_normalizedNeckInverse_eq (ht_seq_mem (kOf u)).1.le (ht_seq_mono hk) hS_pos hGap_lt
          (hr_pos (kOf u)) (hr_S (kOf u)) (hr_pos n) hr_kn
          (hPrefix_data (t_seq (kOf u)) htb_k).2.2.2.2.2.2.2.1 hH_jets_n
          hPos_n hMin_n (fun _ _ => rfl) hReg_n (hCol_seq (kOf u)) (hCol_seq n)
          (τ u) hτ_k y' (Ioo_subset_Icc_self hy')
      have hS_xy : C_all.S u y = (phys_n n).S u y := hS_eq_fib y ⟨hyL, hyR⟩
      have hEv_y : (phys_n (kOf u)).S u =ᶠ[𝓝 y] (phys_n n).S u :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hyL hyR) hS_eq_fib
      have hSlope_xy : C_all.slope u y = (phys_n n).slope u y := by
        change deriv ((phys_n (kOf u)).S u) y = deriv ((phys_n n).S u) y
        exact hEv_y.deriv_eq
      have hW_xy : C_all.W u y = (phys_n n).W u y := by
        rw [(hCall_point u).2.2.1]
        change S06.Prop01.modulationProduct (phys_n (kOf u)) u y - (phys_n (kOf u)).M₀ u -
            (phys_n (kOf u)).M₁ u * (phys_n (kOf u)).S u y =
          S06.Prop01.modulationProduct (phys_n n) u y - (phys_n n).M₀ u -
            (phys_n n).M₁ u * (phys_n n).S u y
        have hProd : S06.Prop01.modulationProduct (phys_n (kOf u)) u y =
            S06.Prop01.modulationProduct (phys_n n) u y := by
          unfold S06.Prop01.modulationProduct S04.Prop02ForcingCoordinates.chartSignedForcing
            S04.Prop02ForcingCoordinates.chartForcingInput
          change S04.Prop02ForcingCoordinates.forcingFactor deltaZero two_lt_deltaZero y *
              dslope (fun y' => (phys_n (kOf u)).E u ((phys_n (kOf u)).coordinate u y') /
                (phys_n (kOf u)).m u) 0 y * (phys_n (kOf u)).slope u y =
            S04.Prop02ForcingCoordinates.forcingFactor deltaZero two_lt_deltaZero y *
              dslope (fun y' => (phys_n n).E u ((phys_n n).coordinate u y') /
                (phys_n n).m u) 0 y * (phys_n n).slope u y
          have hIn_ev : (fun y' => (phys_n (kOf u)).E u ((phys_n (kOf u)).coordinate u y') /
              (phys_n (kOf u)).m u) =ᶠ[𝓝 0]
              (fun y' => (phys_n n).E u ((phys_n n).coordinate u y') / (phys_n n).m u) := by
            have hColRes := collar_neck_identities htb_mem.1 hS_pos hGap_lt (hr_pos n) (hr_S n)
              hH_jets_n hPos_n hMin_n (fun _ _ => rfl) hReg_n (hCol_seq n)
            have h0_mem : (0 : ℝ) ∈ Ioo (signedLeft deltaZero H center m (a - r_seq n) (τ u))
                (signedRight deltaZero H center m (b' + r_seq n) (τ u)) := by
              have hOrd := hColRes.2.2.2.2.2.2.2.2.1 (τ u) (hClock.2.2.2.2.1 ⟨hu.1.le, hu.2.le⟩)
              exact ⟨hOrd.1.trans hOrd.2.1, hOrd.2.2.1.trans hOrd.2.2.2⟩
            filter_upwards [Ioo_mem_nhds h0_mem.1 h0_mem.2] with y' hy'
            change E (τ u) (center (τ u) + ℓ (τ u) * (phys_n (kOf u)).S u y') / m (τ u) =
              E (τ u) (center (τ u) + ℓ (τ u) * (phys_n n).S u y') / m (τ u)
            rw [hS_eq_fib y' hy']
          have h0_eq : (phys_n (kOf u)).E u ((phys_n (kOf u)).coordinate u 0) / (phys_n (kOf u)).m u =
              (phys_n n).E u ((phys_n n).coordinate u 0) / (phys_n n).m u := hIn_ev.eq_of_nhds
          have hd_eq : dslope (fun y' => (phys_n (kOf u)).E u ((phys_n (kOf u)).coordinate u y') /
              (phys_n (kOf u)).m u) 0 y =
              dslope (fun y' => (phys_n n).E u ((phys_n n).coordinate u y') /
                (phys_n n).m u) 0 y := by
            by_cases hy0 : y = 0
            · subst hy0; rw [dslope_same, dslope_same]; exact hIn_ev.deriv_eq
            · rw [dslope_of_ne _ hy0, dslope_of_ne _ hy0, slope_def_field, slope_def_field,
                h0_eq]
              change ((E (τ u) (center (τ u) + ℓ (τ u) * (phys_n (kOf u)).S u y) / m (τ u) -
                  (phys_n n).E u ((phys_n n).coordinate u 0) / (phys_n n).m u) / (y - 0)) =
                ((E (τ u) (center (τ u) + ℓ (τ u) * (phys_n n).S u y) / m (τ u) -
                  (phys_n n).E u ((phys_n n).coordinate u 0) / (phys_n n).m u) / (y - 0))
              rw [show (phys_n (kOf u)).S u y = (phys_n n).S u y from hS_xy]
          rw [hd_eq, show (phys_n (kOf u)).slope u y = (phys_n n).slope u y from hSlope_xy]
        rw [hProd, show (phys_n (kOf u)).S u y = (phys_n n).S u y from hS_xy]
        rfl
      exact ⟨hS_xy, hSlope_xy, hW_xy⟩
    · intro u₀ hu₀ y₀ hy₀
      have hColRes := collar_neck_identities htb_mem.1 hS_pos hGap_lt (hr_pos n) (hr_S n)
        hH_jets_n hPos_n hMin_n (fun _ _ => rfl) hReg_n (hCol_seq n)
      have hOrd := hColRes.2.2.2.2.2.2.2.2.1 (τ u₀) (hClock.2.2.2.2.1 ⟨hu₀.1.le, hu₀.2.le⟩)
      exact ⟨hu₀, hOrd.1.trans_le hy₀.1, hy₀.2.trans_lt hOrd.2.2.2⟩
  -- `InitialHypotheses C_all` and `ChartHypotheses C_all parameters (Ici 0)`
  have hInit_all : InitialHypotheses (μ := weight) C_all := by
    have hI0 := (hPhys_n 0).1
    have hEq0 : C_all.slope 0 = (phys_n 0).slope 0 := (hAgree_zero 0 ⟨le_rfl, hσ_pos 0⟩).2.1
    refine
      { period_pos := hI0.period_pos
        neck_subset := hI0.neck_subset
        core_lower := hI0.core_lower
        initial_core := hI0.initial_core
        initial_box := hI0.initial_box
        exterior_height_pos := hI0.exterior_height_pos
        modulation_nonneg := hI0.modulation_nonneg
        forcing_nonneg := hI0.forcing_nonneg
        forcing_moment_nonneg := hI0.forcing_moment_nonneg
        finite_initial_defect := by
          simpa only [Chart.initialSlopeDefectSet, hEq0] using hI0.finite_initial_defect }
  have hChart_all : ChartHypotheses C_all parameters (Ici 0) := by
    have hCont_pref {φ : ℝ → ℝ} (hPre : ∀ n : ℕ, ContinuousOn φ (Icc 0 (σ_seq n))) :
        ContinuousOn φ (Ici 0) := by
      intro u hu
      let n := kOf u
      have hu_lt : u < σ_seq n := hkOf_gt u
      have hNear : Icc (0 : ℝ) (σ_seq n) ∈ 𝓝[Ici 0] u := by
        refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Iio (σ_seq n), Iio_mem_nhds hu_lt, ?_⟩
        rintro r ⟨hr1, hr2⟩
        exact ⟨hr2, hr1.le⟩
      exact ((hPre n) u ⟨hu, hu_lt.le⟩).mono_of_mem_nhdsWithin hNear
    have hD_prod {F : Chart → ℝ → ℝ → ℝ}
        (hF_cont : ∀ n : ℕ, ContinuousOn (fun z : ℝ × ℝ => F (phys_n n) z.1 z.2)
          {z | z.1 ∈ Icc 0 (σ_seq n) ∧ z.2 ∈ (phys_n n).domain z.1})
        (hF_zero : ∀ u ∈ Ico 0 (σ_seq 0), ∀ y, F C_all u y = F (phys_n 0) u y)
        (hF_open : ∀ (n : ℕ) (z : ℝ × ℝ),
          z.1 ∈ Ioo 0 (σ_seq n) →
          signedLeft deltaZero H center m (a - r_seq n) (τ z.1) < z.2 →
          z.2 < signedRight deltaZero H center m (b' + r_seq n) (τ z.1) →
          F C_all z.1 z.2 = F (phys_n n) z.1 z.2) :
        ContinuousOn (fun z : ℝ × ℝ => F C_all z.1 z.2)
          {z | z.1 ∈ Ici 0 ∧ z.2 ∈ C_all.domain z.1} := by
      rintro ⟨u₀, y₀⟩ ⟨hu₀, hy₀⟩
      rcases eq_or_lt_of_le (mem_Ici.mp hu₀) with rfl | hu₀_pos
      · have hNear : {z : ℝ × ℝ | z.1 ∈ Icc 0 (σ_seq 0) ∧ z.2 ∈ (phys_n 0).domain z.1} ∩
            ((Iio (σ_seq 0)) ×ˢ univ) ⊆ {z : ℝ × ℝ | F C_all z.1 z.2 = F (phys_n 0) z.1 z.2} := by
          rintro ⟨u, y⟩ ⟨⟨hu0, _⟩, hu_lt, _⟩
          exact hF_zero u ⟨hu0.1, hu_lt⟩ y
        have hMem : {z : ℝ × ℝ | z.1 ∈ Icc 0 (σ_seq 0) ∧ z.2 ∈ (phys_n 0).domain z.1} ∩
            ((Iio (σ_seq 0)) ×ˢ univ) ∈
            𝓝[{z : ℝ × ℝ | z.1 ∈ Ici 0 ∧ z.2 ∈ C_all.domain z.1}] (0, y₀) := by
          refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
            ⟨Iio (σ_seq 0) ×ˢ univ, (isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hσ_pos 0, mem_univ _⟩, ?_⟩
          rintro ⟨u, y⟩ ⟨⟨hu_lt, _⟩, hu_ge, hy⟩
          exact ⟨⟨⟨hu_ge, hu_lt.le⟩, hy⟩, hu_lt, mem_univ _⟩
        have hC0 : ContinuousWithinAt (fun z : ℝ × ℝ => F (phys_n 0) z.1 z.2)
            {z | z.1 ∈ Ici 0 ∧ z.2 ∈ C_all.domain z.1} (0, y₀) :=
          ((hF_cont 0) (0, y₀) ⟨⟨le_rfl, (hσ_pos 0).le⟩, hy₀⟩).mono_of_mem_nhdsWithin
            (Filter.mem_of_superset hMem inter_subset_left)
        exact hC0.congr_of_eventuallyEq (eventually_of_mem hMem hNear)
          (hF_zero 0 ⟨le_rfl, hσ_pos 0⟩ y₀)
      · let n := kOf u₀
        have hOp := hAgree_open n
        have hu₀_in : u₀ ∈ Ioo 0 (σ_seq n) := ⟨hu₀_pos, hkOf_gt u₀⟩
        have hz₀_in := hOp.2.2 u₀ hu₀_in y₀ hy₀
        have hNear_mem : {z : ℝ × ℝ | z.1 ∈ Ioo 0 (σ_seq n) ∧
            signedLeft deltaZero H center m (a - r_seq n) (τ z.1) < z.2 ∧
            z.2 < signedRight deltaZero H center m (b' + r_seq n) (τ z.1)} ∩
            {z | z.1 ∈ Icc 0 (σ_seq n) ∧ z.2 ∈ (phys_n n).domain z.1} ∈
            𝓝[{z : ℝ × ℝ | z.1 ∈ Ici 0 ∧ z.2 ∈ C_all.domain z.1}] (u₀, y₀) := by
          refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
            ⟨_, hOp.1.mem_nhds hz₀_in, ?_⟩
          rintro ⟨u, y⟩ ⟨hz_op, hz_ge, hy⟩
          exact ⟨hz_op, ⟨hz_op.1.1.le, hz_op.1.2.le⟩, hy⟩
        have hCn : ContinuousWithinAt (fun z : ℝ × ℝ => F (phys_n n) z.1 z.2)
            {z | z.1 ∈ Ici 0 ∧ z.2 ∈ C_all.domain z.1} (u₀, y₀) :=
          ((hF_cont n) (u₀, y₀) ⟨⟨hu₀_pos.le, (hkOf_gt u₀).le⟩, hy₀⟩).mono_of_mem_nhdsWithin
            (Filter.mem_of_superset hNear_mem inter_subset_right)
        exact hCn.congr_of_eventuallyEq
          (eventually_of_mem hNear_mem fun ⟨u, y⟩ ⟨hz, _⟩ => hF_open n (u, y) hz.1 hz.2.1 hz.2.2)
          (hF_open n (u₀, y₀) hu₀_in hz₀_in.2.1 hz₀_in.2.2)
    refine
      { zero_mem := mem_Ici.mpr le_rfl
        nonnegative_time := fun _ hx => hx
        time_prefix := fun _ hx _ hy => hy.1
        mass_pos := fun σ hσ => (hPhys_n (kOf σ)).2.2.2.2.mass_pos σ ⟨hσ, (hkOf_gt σ).le⟩
        scale_pos := fun σ hσ => (hPhys_n (kOf σ)).2.2.2.2.scale_pos σ ⟨hσ, (hkOf_gt σ).le⟩
        mass_continuous := hCont_pref (fun n => (hPhys_n n).2.2.2.2.mass_continuous)
        scale_continuous := hCont_pref (fun n => (hPhys_n n).2.2.2.2.scale_continuous)
        centre_continuous := hCont_pref (fun n => (hPhys_n n).2.2.2.2.centre_continuous)
        tension_continuous := hCont_pref (fun n => (hPhys_n n).2.2.2.2.tension_continuous)
        left_continuous := hCont_pref (fun n => (hPhys_n n).2.2.2.2.left_continuous)
        right_continuous := hCont_pref (fun n => (hPhys_n n).2.2.2.2.right_continuous)
        M₀_continuous := hCont_pref (fun n => (hPhys_n n).2.2.2.2.M₀_continuous)
        M₁_continuous := hCont_pref (fun n => (hPhys_n n).2.2.2.2.M₁_continuous)
        left_negative := fun σ hσ => (hPhys_n (kOf σ)).2.2.2.2.left_negative σ ⟨hσ, (hkOf_gt σ).le⟩
        right_positive := fun σ hσ => (hPhys_n (kOf σ)).2.2.2.2.right_positive σ ⟨hσ, (hkOf_gt σ).le⟩
        chart_centre := fun σ hσ => (hPhys_n (kOf σ)).2.2.2.2.chart_centre σ ⟨hσ, (hkOf_gt σ).le⟩
        chart_slope_centre := fun σ hσ => (hPhys_n (kOf σ)).2.2.2.2.chart_slope_centre σ ⟨hσ, (hkOf_gt σ).le⟩
        chart_slope := fun σ hσ y hy => (hPhys_n (kOf σ)).2.2.2.2.chart_slope σ ⟨hσ, (hkOf_gt σ).le⟩ y hy
        chart_spatial_derivative := fun σ hσ y hy =>
          (hPhys_n (kOf σ)).2.2.2.2.chart_spatial_derivative σ ⟨hσ, (hkOf_gt σ).le⟩ y hy
        chart_slope_continuous := fun σ hσ =>
          (hPhys_n (kOf σ)).2.2.2.2.chart_slope_continuous σ ⟨hσ, (hkOf_gt σ).le⟩
        chart_joint_continuous := hD_prod (fun n => (hPhys_n n).2.2.2.2.chart_joint_continuous)
          (fun u hu y => congrFun (hAgree_zero u hu).1 y)
          (fun n z hz1 hz2 hz3 => ((hAgree_open n).2.1 z ⟨hz1, hz2, hz3⟩).1)
        forcing_continuous := hD_prod (fun n => (hPhys_n n).2.2.2.2.forcing_continuous)
          (fun u hu y => congrFun (hAgree_zero u hu).2.2 y)
          (fun n z hz1 hz2 hz3 => ((hAgree_open n).2.1 z ⟨hz1, hz2, hz3⟩).2.2)
        slope_joint_continuous := hD_prod (fun n => (hPhys_n n).2.2.2.2.slope_joint_continuous)
          (fun u hu y => congrFun (hAgree_zero u hu).2.1 y)
          (fun n z hz1 hz2 hz3 => ((hAgree_open n).2.1 z ⟨hz1, hz2, hz3⟩).2.1)
        chart_range := fun σ hσ => (hPhys_n (kOf σ)).2.2.2.2.chart_range σ ⟨hσ, (hkOf_gt σ).le⟩
        chart_inverse := fun σ hσ y hy => (hPhys_n (kOf σ)).2.2.2.2.chart_inverse σ ⟨hσ, (hkOf_gt σ).le⟩ y hy
        chart_material := fun σ₀ hσ₀ y₀ hy₀ => by
          have hσ₀_pos : 0 < σ₀ := by rwa [interior_Ici] at hσ₀
          let n := kOf σ₀
          have hσ₀_in : σ₀ ∈ Ioo 0 (σ_seq n) := ⟨hσ₀_pos, hkOf_gt σ₀⟩
          have hσ₀_int : σ₀ ∈ interior (Icc 0 (σ_seq n)) := by
            rw [interior_Icc]; exact hσ₀_in
          have hF₀ := (hPhys_n n).2.2.2.2.chart_material σ₀ hσ₀_int y₀ hy₀
          have hOp := hAgree_open n
          have hEv : (fun z : ℝ × ℝ => C_all.S z.1 z.2) =ᶠ[𝓝 (σ₀, y₀)]
              (fun z : ℝ × ℝ => (phys_n n).S z.1 z.2) :=
            Filter.eventuallyEq_of_mem (hOp.1.mem_nhds (hOp.2.2 σ₀ hσ₀_in y₀ hy₀))
              (fun z hz => (hOp.2.1 z hz).1)
          have hPt := hOp.2.1 (σ₀, y₀) (hOp.2.2 σ₀ hσ₀_in y₀ hy₀)
          rw [← hPt.1, ← hPt.2.1, ← hPt.2.2] at hF₀
          exact hF₀.congr_of_eventuallyEq hEv
        left_differentiable := fun σ hσ => by
          have hσ_pos' : 0 < σ := by rwa [interior_Ici] at hσ
          have hσ_int : σ ∈ interior (Icc 0 (σ_seq (kOf σ))) := by
            rw [interior_Icc]; exact ⟨hσ_pos', hkOf_gt σ⟩
          exact (hPhys_n (kOf σ)).2.2.2.2.left_differentiable σ hσ_int
        right_differentiable := fun σ hσ => by
          have hσ_pos' : 0 < σ := by rwa [interior_Ici] at hσ
          have hσ_int : σ ∈ interior (Icc 0 (σ_seq (kOf σ))) := by
            rw [interior_Icc]; exact ⟨hσ_pos', hkOf_gt σ⟩
          exact (hPhys_n (kOf σ)).2.2.2.2.right_differentiable σ hσ_int
        chart_left_edge := fun σ hσ => (hPhys_n (kOf σ)).2.2.2.2.chart_left_edge σ ⟨hσ, (hkOf_gt σ).le⟩
        chart_right_edge := fun σ hσ => (hPhys_n (kOf σ)).2.2.2.2.chart_right_edge σ ⟨hσ, (hkOf_gt σ).le⟩
        mass_law := fun σ hσ => by
          have hσ_pos' : 0 < σ := by rwa [interior_Ici] at hσ
          have hσ_int : σ ∈ interior (Icc 0 (σ_seq (kOf σ))) := by
            rw [interior_Icc]; exact ⟨hσ_pos', hkOf_gt σ⟩
          exact (hPhys_n (kOf σ)).2.2.2.2.mass_law σ hσ_int
        scale_law := fun σ hσ => by
          have hσ_pos' : 0 < σ := by rwa [interior_Ici] at hσ
          have hσ_int : σ ∈ interior (Icc 0 (σ_seq (kOf σ))) := by
            rw [interior_Icc]; exact ⟨hσ_pos', hkOf_gt σ⟩
          exact (hPhys_n (kOf σ)).2.2.2.2.scale_law σ hσ_int
        centre_law := fun σ hσ => by
          have hσ_pos' : 0 < σ := by rwa [interior_Ici] at hσ
          have hσ_int : σ ∈ interior (Icc 0 (σ_seq (kOf σ))) := by
            rw [interior_Icc]; exact ⟨hσ_pos', hkOf_gt σ⟩
          exact (hPhys_n (kOf σ)).2.2.2.2.centre_law σ hσ_int
        height_on_neck_continuous := fun σ hσ =>
          (hPhys_n (kOf σ)).2.2.2.2.height_on_neck_continuous σ ⟨hσ, (hkOf_gt σ).le⟩
        raw_height_measurable := fun σ hσ =>
          (hPhys_n (kOf σ)).2.2.2.2.raw_height_measurable σ ⟨hσ, (hkOf_gt σ).le⟩
        raw_error_integrable := fun σ hσ =>
          (hPhys_n (kOf σ)).2.2.2.2.raw_error_integrable σ ⟨hσ, (hkOf_gt σ).le⟩
        outside_height := fun σ hσ => (hPhys_n (kOf σ)).2.2.2.2.outside_height σ ⟨hσ, (hkOf_gt σ).le⟩
        physical_period := fun σ hσ => (hPhys_n (kOf σ)).2.2.2.2.physical_period σ ⟨hσ, (hkOf_gt σ).le⟩
        modulation_bound := fun σ hσ => (hPhys_n (kOf σ)).2.2.2.2.modulation_bound σ ⟨hσ, (hkOf_gt σ).le⟩
        forcing_moment_bound := fun σ hσ =>
          (hPhys_n (kOf σ)).2.2.2.2.forcing_moment_bound σ ⟨hσ, (hkOf_gt σ).le⟩
        forcing_bound := fun σ hσ y hy =>
          (hPhys_n (kOf σ)).2.2.2.2.forcing_bound σ ⟨hσ, (hkOf_gt σ).le⟩ y hy }
  have hP0 := hPhys_n 0
  have hSmall_all : C_all.smallness weight < setup.dStarP2 := by
    have hEq0 : C_all.slope 0 = (phys_n 0).slope 0 := (hAgree_zero 0 ⟨le_rfl, hσ_pos 0⟩).2.1
    have hSmall_eq : C_all.smallness weight = (phys_n 0).smallness weight := by
      unfold Chart.smallness Chart.initialSlopeDefect Chart.initialSlopeDefectSet
      rw [hEq0]
    rw [hSmall_eq]
    exact hP0.2.2.2.1
  have hLimits : C_all.Limits parameters.κ := setup.hP2_result C_all (Ici 0) hInit_all hChart_all
    hP0.2.2.1.le hP0.2.1 hSmall_all rfl
  have hClock_eq : C_all.T = C_all.T := rfl
  have hPdecay_all : ∀ σ ≥ 0, |C_all.tension σ| ≤ setup.ηp * Real.exp (-weight * σ) := by
    intro σ hσ
    have hσ_mem : σ ∈ Icc 0 (σ_seq (kOf σ)) := ⟨hσ, (hkOf_gt σ).le⟩
    have hτ_mem : τ σ ∈ Ico 0 T₁ := by
      have hC_k := inverseMinimumClock_deriv_on_prefix
        (hLife_eq ▸ Ioo_subset_Ico_self (ht_seq_mem (kOf σ))) hm_cont_T hm_pos_T
      exact Icc_subset_Ico_right (ht_seq_mem (kOf σ)).2 (hC_k.2.2.2.2.1 hσ_mem)
    have hEq_log : S08.TerminalMass.logarithmicTime m (τ σ) = σ := by
      have hC_k := inverseMinimumClock_deriv_on_prefix
        (hLife_eq ▸ Ioo_subset_Ico_self (ht_seq_mem (kOf σ))) hm_cont_T hm_pos_T
      exact hC_k.2.2.2.2.2.2.1 σ hσ_mem
    have hB := hP_decay (τ σ) hτ_mem
    rw [hEq_log] at hB
    change |C_all.tension σ| ≤ setup.ηp * Real.exp (-weight * σ)
    have hTeq : C_all.tension σ = (physicalFields hRed0 P hP_delta a b' center).toFields.p (τ σ) := by
      change (Tc (τ σ) - E (τ σ) (center (τ σ))) / m (τ σ) - qOfDelta deltaZero =
        (Tc (τ σ) - E (τ σ) (center (τ σ))) / m (τ σ) - qOfDelta P.δ
      rw [hP_delta_eq]
    rw [hTeq]
    exact hB
  have hκ_pos : 0 < parameters.κ := by
    change 0 < 2 * gammaC
    exact mul_pos (by norm_num) gammaC_pos
  have hPCL := S08.PhysicalChartLimits.physical_chart_limits weight_spec.1 hκ_pos hChart_all hLimits hPdecay_all
  have hm_int : IntegrableOn C_all.m (Ioi 0) := hLimits.1
  have hm_of_log : ∀ t ∈ Ico 0 T₁, C_all.m (S08.TerminalMass.logarithmicTime m t) = m t := by
    intro t ht
    obtain ⟨n, hn⟩ : ∃ n : ℕ, t ≤ t_seq n := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_nhdsWithin_iff.mp ht_seq_lim).1.eventually (Ioi_mem_nhds ht.2))
      exact ⟨N, (hN N le_rfl).le⟩
    have hC_k := inverseMinimumClock_deriv_on_prefix
      (hLife_eq ▸ Ioo_subset_Ico_self (ht_seq_mem n)) hm_cont_T hm_pos_T
    have hτ_inv := hC_k.2.2.2.2.2.1 t ⟨ht.1, hn⟩
    change m (τ (S08.TerminalMass.logarithmicTime m t)) = m t
    dsimp only [τ]
    rw [hτ_inv]
  have hAgree_clock := S08.ChartClockAgreement.chart_clock_agreement hT₁ hm_cont_life hm_pos
    hTendsto_log_top hm_int hChart_all.mass_continuous hChart_all.mass_pos hm_of_log
  have hT_phys_eq : S08.PhysicalClock.physicalTerminalTime C_all.m = T₁ := hAgree_clock.1
  have hσ_eqOn : EqOn (S08.PhysicalClock.logarithmicTime C_all.m)
      (S08.TerminalMass.logarithmicTime m) (Ico 0 T₁) := hAgree_clock.2
  have hPCL_T : 0 < T₁ ∧ (∀ᶠ t in 𝓝[<] T₁, 0 < C_all.l (S08.TerminalMass.logarithmicTime m t)) ∧
      Tendsto (fun t => C_all.tension (S08.TerminalMass.logarithmicTime m t)) (𝓝[<] T₁) (𝓝 0) ∧
      ∃ sStar lengthScale : ℝ, 0 < lengthScale ∧
        Tendsto (fun t => C_all.m (S08.TerminalMass.logarithmicTime m t) / (T₁ - t)) (𝓝[<] T₁)
          (𝓝 (chiMin deltaZero)) ∧
        Tendsto (fun t => C_all.l (S08.TerminalMass.logarithmicTime m t) / (T₁ - t) ^ deltaZero)
          (𝓝[<] T₁) (𝓝 lengthScale) ∧
        Tendsto (fun t => (sStar - C_all.centre (S08.TerminalMass.logarithmicTime m t)) /
          C_all.l (S08.TerminalMass.logarithmicTime m t)) (𝓝[<] T₁) (𝓝 0) ∧
        TendstoLocallyUniformly
          (fun t y => C_all.normalizedHeight (S08.TerminalMass.logarithmicTime m t)
            (sStar + C_all.l (S08.TerminalMass.logarithmicTime m t) * y))
          (profile deltaZero two_lt_deltaZero) (𝓝[<] T₁) := by
    have hLate : ∀ᶠ t in 𝓝[<] T₁, t ∈ Ico 0 T₁ := by
      filter_upwards [Ioo_mem_nhdsLT hT₁] with _ ht
      exact Ioo_subset_Ico_self ht
    rw [hT_phys_eq] at hPCL
    refine ⟨hPCL.1, ?_, ?_, ?_⟩
    · filter_upwards [hLate, hPCL.2.1] with t ht hlt
      rwa [← hσ_eqOn ht]
    · refine hPCL.2.2.1.congr' ?_
      filter_upwards [hLate] with t ht
      rw [hσ_eqOn ht]
    · obtain ⟨sStar, lengthScale, hLS, hMassLim, hLenLim, hCenLim, hLocLim⟩ := hPCL.2.2.2
      refine ⟨sStar, lengthScale, hLS, ?_, ?_, ?_, ?_⟩
      · refine hMassLim.congr' (hLate.mono fun t ht => by rw [hσ_eqOn ht])
      · refine hLenLim.congr' (hLate.mono fun t ht => by rw [hσ_eqOn ht])
      · refine hCenLim.congr' (hLate.mono fun t ht => by rw [hσ_eqOn ht])
      · intro u_unif hu_unif x
        obtain ⟨t_nhds, ht_nhds, hEv_u⟩ := hLocLim u_unif hu_unif x
        refine ⟨t_nhds, ht_nhds, ?_⟩
        filter_upwards [hEv_u, hLate] with t_v ht_u ht_late y hy
        rw [hσ_eqOn ht_late] at ht_u
        exact ht_u y hy
  obtain ⟨sStar, lengthScale, hLS, hMassLim, hLenLim, hCenLim, hLocLim⟩ := hPCL_T.2.2.2
  -- Height envelope lower bound via `S08.ChartRadiusAdapter.eventual_height_lower_of_prop02_chart`
  let cLowEff := setup.cLowEff
  have hcLow_pos : 0 < cLowEff := by
    dsimp only [cLowEff]
    rw [setup.hcLowEff]
    exact mul_pos (Real.exp_pos _) setup.hcLambda
  have hScale_low_all : ∀ σ ≥ 0, cLowEff * setup.ε ≤ C_all.m σ ^ deltaZero / C_all.l σ := by
    intro σ hσ
    let n := kOf σ
    have htb_mem := Ioo_subset_Ico_self (ht_seq_mem n)
    have htb := hLife_eq ▸ htb_mem
    have hσ_mem : σ ∈ Icc 0 (σ_seq n) := ⟨hσ, (hkOf_gt σ).le⟩
    have hClock := inverseMinimumClock_deriv_on_prefix htb hm_cont_T hm_pos_T
    have hτ_mem : τ σ ∈ Icc 0 (t_seq n) := hClock.2.2.2.2.1 hσ_mem
    have hUD : Icc 0 (t_seq n) ⊆ Ico 0 T₁ := Icc_subset_Ico_right htb_mem.2
    have hPos_tb : ∀ t ∈ Icc 0 (t_seq n), ∀ s : ℝ, 0 < H t s := fun t ht s =>
      hEvo0.positive t (hLife_eq ▸ hUD ht) _
    have hMin_tb : ∀ t ∈ Icc 0 (t_seq n), ∀ s : ℝ, H t (center t) ≤ H t s := fun t ht s =>
      (hCenterProp t (hUD ht)).2 s
    have hReg_tb := (hB_all (t_seq n) htb_mem).1
    have hPer_rel := physicalChart_period_relations (L₁ := 1) (S_per := volumePeriod h 0)
      (tb := t_seq n) (a := a) (b' := b') (r := r_seq n) (c := setup.c) (CF := setup.CF)
      zero_lt_one setup.hε htb_mem.1 hS_pos hRed0 hFix_T htb rfl center
      hm_cont_T hm_pos_T (hPrefix_data (t_seq n) htb).2.2.2.2.2.2.2.1
      (hPrefix_data (t_seq n) htb).2.2.2.2.2.2.2.2.1 hPos_tb
    have hProv_phys := provisionalPrefix_physicalChart (L₁ := 1) (S_per := volumePeriod h 0)
      (tb := t_seq n) (a := a) (b' := b') (r := r_seq n) (c := setup.c) (CF := setup.CF)
      (ηp := setup.ηp) (ζc := setup.ζc) (V := setup.V) (xStar := xStarTarget)
      (B := setup.B) (K := setup.K) zero_lt_one setup.hε htb_mem.1 hS_pos hGap_lt
      (hr_pos n) (hr_S n) hRed0 htb center hm_cont_T hm_pos_T (fun _ _ => rfl)
      (hPrefix_data (t_seq n) htb).2.2.2.2.2.2.2.1
      (hPrefix_data (t_seq n) htb).2.2.2.2.2.2.2.2.1
      (hPrefix_data (t_seq n) htb).2.2.2.2.2.2.1
      hPos_tb hMin_tb hReg_tb (hCol_seq n)
      (hPrefix_data (t_seq n) htb).2.2.2.2.2.2.2.2.2.2 ⟨hS_pos⟩ (fun t ht => by
        have hB_t := (hB_all t (hUD ht)).2.2
        have hP_n_eq : targets setup.ηp (phys_n n).εM (phys_n n).Lb setup.ζc setup.V xStarTarget
            setup.ε setup.B setup.K = P := hP_eq.symm
        have hCongr : ∀ (P₁ P₂ : S08.BootstrapContinuationAssembly.Parameters)
            (h₁ : 2 < P₁.δ) (h₂ : 2 < P₂.δ), P₁ = P₂ →
            Bounds (fun x₁ x₂ => x₁ < x₂) P₂ (physicalFields hRed0 P₂ h₂ a b' center).toFields t →
            Bounds (fun x₁ x₂ => x₁ < x₂) P₁ (physicalFields hRed0 P₁ h₁ a b' center).toFields t :=
          fun _ _ _ _ heq hB => by subst heq; exact hB
        have hB_t' := hCongr _ P (targets_delta _ _ _ _ _ _ _ _ _) hP_delta hP_n_eq hB_t
        exact ⟨⟨hB_t'.1.1.le, fun x hx => (hB_t'.1.2.1 x hx).le, hB_t'.1.2.2.1.le, hB_t'.1.2.2.2.le⟩,
          ⟨fun y hy => ⟨(hB_t'.2.1.1 y hy).1.le, (hB_t'.2.1.1 y hy).2.le⟩,
           fun j hj y hy hyc => (hB_t'.2.1.2.1 j hj y hy hyc).le,
           fun j hj z hz => (hB_t'.2.1.2.2 j hj z hz).le⟩,
          fun j hj x => (hB_t'.2.2.1 j hj x).le,
          fun x y => (hB_t'.2.2.2 x y).le⟩)
    have hInit_n := hPhys_n n
    have hScaleInit : setup.cLambda * setup.ε ≤ (phys_n n).m 0 ^ deltaZero / (phys_n n).l 0 := by
      have hτ0 : τ 0 = 0 := hClock.2.2.2.2.2.2.2.1
      change setup.cLambda * setup.ε ≤ m (τ 0) ^ deltaZero / ℓ (τ 0)
      rw [hτ0, show m 0 = p.val.minHeight from hm₀_eq,
        show ℓ 0 = p.val.curvatureScale deltaZero two_lt_deltaZero from hl₀_eq]
      exact hInit.inverse_scale.1.le
    have hSL := scale_ratio_lower_on_prefix hProv_phys setup.hηp_mem.2
      (by
        change (phys_n n).εM ≤ (2 * gammaC) / 2
        have hK_eq : parameters.κ = 2 * gammaC := rfl
        rw [← hK_eq]
        exact hInit_n.2.2.1.le)
      (fun u' hu' => hm_pos _ (hUD (hClock.2.2.2.2.1 hu')))
      (fun u' hu' => (hPhys_n n).2.2.2.2.scale_pos u' hu')
      hScaleInit σ hσ_mem
    change setup.cLowEff * setup.ε ≤ (phys_n (kOf σ)).m σ ^ deltaZero / (phys_n (kOf σ)).l σ
    rw [setup.hcLowEff]
    exact hSL
  -- Height envelope lower bound via `S08.ChartRadiusAdapter.eventual_height_lower_of_prop02_chart`
  let φ_t : ℝ → ℝ := S08.PhysicalClock.physicalTime C_all.m
  have hφ_lim : Tendsto φ_t atTop (𝓝[<] T₁) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa only [hT_phys_eq] using S08.PhysicalClock.tendsto_physicalTime hm_int
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with σ hσ
      change φ_t σ < T₁
      simpa only [φ_t, hT_phys_eq] using
        S08.PhysicalClock.physicalTime_lt_terminal hm_int hChart_all.mass_pos hσ
  have hCent_lim_σ : Tendsto (fun σ => (sStar - C_all.centre σ) / C_all.l σ) atTop (𝓝 0) := by
    have hComp := hCenLim.comp hφ_lim
    refine hComp.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with σ hσ
    have hφ_in : φ_t σ ∈ Ico 0 T₁ :=
      ⟨S08.PhysicalClock.physicalTime_nonneg hm_int hChart_all.mass_pos hσ,
       hT_phys_eq ▸ S08.PhysicalClock.physicalTime_lt_terminal hm_int hChart_all.mass_pos hσ⟩
    have hLogEq : S08.TerminalMass.logarithmicTime m (φ_t σ) = σ := by
      rw [← hσ_eqOn hφ_in]
      exact S08.PhysicalClock.logarithmicTime_physicalTime hm_int hChart_all.mass_pos hσ
    simp only [Function.comp_apply, hLogEq]
  have hCent_le : ∀ᶠ σ in atTop, |C_all.centre σ - sStar| ≤ C_all.l σ := by
    have hSmall : Tendsto (fun σ => |(sStar - C_all.centre σ) / C_all.l σ|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hCent_lim_σ.abs
    have hLt1 := hSmall.eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [eventually_ge_atTop (0 : ℝ), hLt1] with σ hσ hAbs
    have hl_pos := hChart_all.scale_pos σ hσ
    rw [abs_div, abs_of_pos hl_pos, div_lt_one hl_pos, abs_sub_comm] at hAbs
    exact hAbs.le
  have hMass_upper : ∀ σ ≥ 0, C_all.m σ ≤ max (C_all.m 0) 1 := by
    intro σ hσ
    let n := kOf σ
    have htb_mem := Ioo_subset_Ico_self (ht_seq_mem n)
    have htb := hLife_eq ▸ htb_mem
    have hClock := inverseMinimumClock_deriv_on_prefix htb hm_cont_T hm_pos_T
    have hτ0 : τ 0 = 0 := hClock.2.2.2.2.2.2.2.1
    have hτσ : τ σ ∈ Icc 0 (t_seq n) := hClock.2.2.2.2.1 ⟨hσ, (hkOf_gt σ).le⟩
    have hm_le : m (τ σ) ≤ m 0 := hAnti_m ⟨le_rfl, hT₁⟩
      (Icc_subset_Ico_right htb_mem.2 hτσ) hτσ.1
    change m (τ σ) ≤ max (m (τ 0)) 1
    rw [hτ0]
    exact hm_le.trans (le_max_left _ _)
  have hPer_chart : ∀ σ ≥ 0, Function.Periodic (C_all.H σ) C_all.period := by
    intro σ hσ
    let n := kOf σ
    have htb_mem := Ioo_subset_Ico_self (ht_seq_mem n)
    have htb := hLife_eq ▸ htb_mem
    have hClock := inverseMinimumClock_deriv_on_prefix htb hm_cont_T hm_pos_T
    have hτσ : τ σ ∈ Ico 0 T₁ := Icc_subset_Ico_right htb_mem.2 (hClock.2.2.2.2.1 ⟨hσ, (hkOf_gt σ).le⟩)
    exact labelHeight_periodic hRed0 (hLife_eq ▸ hτσ)
  have hEnv_chart := S08.ChartRadiusAdapter.eventual_height_lower_of_prop02_chart
    hInit_all hChart_all (M := max (C_all.m 0) 1) (K := (cLowEff * setup.ε)⁻¹) (sStar := sStar)
    (zero_lt_one.trans_le (le_max_right _ _)) (inv_pos.mpr (mul_pos hcLow_pos setup.hε))
    ((eventually_ge_atTop (0 : ℝ)).mono hPer_chart)
    (by
      filter_upwards [eventually_ge_atTop (0 : ℝ), hCent_le] with σ hσ hC_le
      have hl_pos := hChart_all.scale_pos σ hσ
      have hInv := hScale_low_all σ hσ
      have hl_le : C_all.l σ ≤ (cLowEff * setup.ε)⁻¹ * C_all.m σ ^ deltaZero := by
        have hcε : 0 < cLowEff * setup.ε := mul_pos hcLow_pos setup.hε
        have h1 := (le_div_iff₀ hl_pos).mp hInv
        calc
          C_all.l σ = (cLowEff * setup.ε)⁻¹ * ((cLowEff * setup.ε) * C_all.l σ) :=
            (inv_mul_cancel_left₀ hcε.ne' (C_all.l σ)).symm
          _ ≤ (cLowEff * setup.ε)⁻¹ * C_all.m σ ^ deltaZero :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hcε.le)
      exact ⟨hMass_upper σ hσ, hl_le, hC_le⟩)
  obtain ⟨cEnv, hcEnv, hEnv_atTop⟩ := hEnv_chart
  have hEnv_phys : ∀ᶠ t in 𝓝[<] T₁, ∀ s : ℝ,
      cEnv * ((m t / chiMin deltaZero) ^ deltaZero +
        dist (s : AddCircle (volumePeriod h 0)) (sStar : AddCircle (volumePeriod h 0))) ^
          (1 / deltaZero : ℝ) ≤ H t s := by
    have hEv_log := hTendsto_log_top.eventually hEnv_atTop
    filter_upwards [Ioo_mem_nhdsLT hT₁, hEv_log] with t ht hSig s
    have hσ_mem : S08.TerminalMass.logarithmicTime m t ∈ Icc 0 (σ_seq (kOf (S08.TerminalMass.logarithmicTime m t))) := by
      refine ⟨?_, (hkOf_gt _).le⟩
      change 0 ≤ ∫ τ in (0 : ℝ)..t, (6 * m τ)⁻¹
      exact intervalIntegral.integral_nonneg ht.1.le fun τ hτ =>
        inv_nonneg.mpr (mul_nonneg (by norm_num)
          (hm_pos τ (Icc_subset_Ico_right ht.2 hτ)).le)
    have hτ_inv : τ (S08.TerminalMass.logarithmicTime m t) = t := by
      -- Since `t ∈ Ico 0 T₁`, pick `n'` so both `t ≤ t_seq n'` and `logTime m t ≤ σ_seq n'`:
      obtain ⟨N, hN⟩ := (eventually_atTop.mp ((tendsto_nhdsWithin_iff.mp ht_seq_lim).1.eventually (Ioi_mem_nhds ht.2)))
      let m_idx := max N (kOf (S08.TerminalMass.logarithmicTime m t))
      have hm_le_t : t ≤ t_seq m_idx := (hN N le_rfl).le.trans (ht_seq_mono (le_max_left _ _))
      have hClock_m := inverseMinimumClock_deriv_on_prefix
        (hLife_eq ▸ Ioo_subset_Ico_self (ht_seq_mem m_idx)) hm_cont_T hm_pos_T
      exact hClock_m.2.2.2.2.2.1 t ⟨ht.1.le, hm_le_t⟩
    have hSimp := hSig s
    change cEnv * ((m (τ (S08.TerminalMass.logarithmicTime m t)) / chiMin deltaZero) ^ deltaZero +
        dist (s : AddCircle (volumePeriod h 0)) (sStar : AddCircle (volumePeriod h 0))) ^
          (1 / deltaZero : ℝ) ≤ H (τ (S08.TerminalMass.logarithmicTime m t)) s at hSimp
    rwa [hτ_inv] at hSimp
  exact ⟨{
    sStar := sStar
    lengthScale := lengthScale
    hLS := hLS
    hl_pos := by
      filter_upwards [Ioo_mem_nhdsLT hT₁, hPCL_T.2.1] with t ht hl
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_nhdsWithin_iff.mp ht_seq_lim).1.eventually (Ioi_mem_nhds ht.2))
      have hClock_m := inverseMinimumClock_deriv_on_prefix
        (hLife_eq ▸ Ioo_subset_Ico_self (ht_seq_mem N)) hm_cont_T hm_pos_T
      have hτ_inv := hClock_m.2.2.2.2.2.1 t ⟨ht.1.le, (hN N le_rfl).le⟩
      change 0 < ℓ (τ (S08.TerminalMass.logarithmicTime m t)) at hl
      dsimp only [τ] at hl
      rwa [hτ_inv] at hl
    hLenLim := by
      refine hLenLim.congr' (by
        filter_upwards [Ioo_mem_nhdsLT hT₁] with t ht
        obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_nhdsWithin_iff.mp ht_seq_lim).1.eventually (Ioi_mem_nhds ht.2))
        have hClock_m := inverseMinimumClock_deriv_on_prefix
          (hLife_eq ▸ Ioo_subset_Ico_self (ht_seq_mem N)) hm_cont_T hm_pos_T
        have hτ_inv := hClock_m.2.2.2.2.2.1 t ⟨ht.1.le, (hN N le_rfl).le⟩
        change ℓ (τ (S08.TerminalMass.logarithmicTime m t)) / (T₁ - t) ^ deltaZero = _
        dsimp only [τ]
        rw [hτ_inv])
    hLocLim := by
      intro u_unif hu_unif x
      obtain ⟨t_nhds, ht_nhds, hEv_u⟩ := hLocLim u_unif hu_unif x
      refine ⟨t_nhds, ht_nhds, ?_⟩
      filter_upwards [hEv_u, Ioo_mem_nhdsLT hT₁] with t ht_u ht y hy
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_nhdsWithin_iff.mp ht_seq_lim).1.eventually (Ioi_mem_nhds ht.2))
      have hClock_m := inverseMinimumClock_deriv_on_prefix
        (hLife_eq ▸ Ioo_subset_Ico_self (ht_seq_mem N)) hm_cont_T hm_pos_T
      have hτ_inv := hClock_m.2.2.2.2.2.1 t ⟨ht.1.le, (hN N le_rfl).le⟩
      have hU := ht_u y hy
      change (profile deltaZero two_lt_deltaZero y,
        H (τ (S08.TerminalMass.logarithmicTime m t))
          (sStar + ℓ (τ (S08.TerminalMass.logarithmicTime m t)) * y) /
          m (τ (S08.TerminalMass.logarithmicTime m t))) ∈ u_unif at hU
      dsimp only [τ] at hU
      rwa [hτ_inv] at hU
    cEnv := cEnv
    hcEnv := hcEnv
    hEnv_phys := hEnv_phys
  }⟩

theorem terminal_asymptotics_of_initial {s : ℝ} (setup : BootstrapSetup s)
    (hS07 : S07.Prop01Statement.statement) (hF5 : AppF.Lemma05Statement.statement)
    {f : @PeriodicSobolev (1 / setup.ε) s setup.factPeriod} (hf : f ∈ setup.U) :
    Nonempty (@TerminalBundle s setup setup.factPeriod f) := by
  let _ : Fact (0 < 1 / setup.ε) := setup.factPeriod
  let L : ℝ := 1 / setup.ε
  obtain ⟨b1⟩ := part1_terminal_mass setup hS07 hF5 hf
  obtain ⟨b2⟩ := part2_glued_limits setup b1
  let _ : Fact (0 < volumePeriod b1.h 0) := ⟨b1.hS_pos⟩
  obtain ⟨p, e, hpf, hInit, hInitTight, T₁, hT₁, h, u, π, A, Z, hRed0, hRed_ico, hT_pos, hMax0,
    hEvoT₁, hMaxT₁, hSmooth0, hEvo0, S, hST, hSν, hSh, hSu, hSπ, hSA, hSZ, hS_conc, hFix_T,
    origin, a, b', center, hOr, ha, hb', hc0, hm₀_eq, hl₀_eq, hCenterProp, hCenterProp_T,
    hInitNeck, hPer0, hS_pos, hGap_lt, P, hP_eq, hP_delta, hP_delta_eq, hB_all, hAnti_m,
    hExt_lower, hRest_all, hm₀_cap, hm₀_lt_c, hm_pos, hm_pos_T, hm_cont_life, hm_cont_T,
    hInitH_eq, Hout, hHout_eq, hHout_pos, hH_upper_life, hLife_eq, hP_decay, hTM_res,
    hH_jets_life, hTimeDeriv_life, hPrefix_data⟩ := b1
  obtain ⟨sStar, lengthScale, hLS, hl_pos, hLenLim, hLocLim, cEnv, hcEnv, hEnv_phys⟩ := b2
  let H := labelHeight h Z
  let E := labelError 1 1 h u π Z
  let Tc := tension 1 1 h u π
  let m := minimumHeight h Z center
  let ℓ := curvatureLength deltaZero two_lt_deltaZero H center m
  let C := physicalFields hRed0 P hP_delta a b' center
  -- VolumeEvolution on `(0, T₁)` anchored at `(Z 0 (T₁ / 2), T₁ / 2)`
  let t₀ : ℝ := T₁ / 2
  have ht₀ : t₀ ∈ Ioo 0 T₁ := ⟨half_pos hT₁, half_lt_self hT₁⟩
  let z₀ : ℝ := Z 0 t₀
  have hSmooth_Ioo : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun tz : ℝ × ℝ => liftCircle L (h tz.1) tz.2)
      (Ioo 0 T₁ ×ˢ univ) :=
    hSmooth0.mono (by
      rintro ⟨t, z⟩ ⟨ht, _⟩
      exact ⟨ht.1, WithTop.coe_lt_coe.mpr ht.2⟩)
  have hspace_5 : ∀ t ∈ Ioo 0 T₁, ContDiff ℝ 5 (liftCircle L (h t)) := by
    intro t ht
    have hS' : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (h t)) := by
      apply contDiff_iff_contDiffAt.mpr
      intro z
      have hDom : Ioo 0 T₁ ×ˢ (univ : Set ℝ) ∈ 𝓝 (t, z) :=
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ z⟩)
      exact (hSmooth_Ioo.contDiffAt hDom).comp z (contDiffAt_const.prodMk contDiffAt_id)
    exact hS'.of_le (by simp)
  have hjoint_1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => liftCircle L (h q.2) q.1) (univ ×ˢ Ioo 0 T₁) := by
    have hSwap : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun q : ℝ × ℝ => liftCircle L (h q.2) q.1)
        (univ ×ˢ Ioo 0 T₁) :=
      hSmooth_Ioo.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun _ hq => ⟨hq.2, mem_univ _⟩)
    exact hSwap.of_le (by simp)
  obtain ⟨label_F, inverse_F, F, hS_F, hlabel_eq, hRed_F, hF_h, _, hF_Z, hF_Ht⟩ :=
    AppG.Prop01StokesState.exists_volumeEvolution (L := L) (η := 1) (γ := 1)
      (a := 0) (T := T₁) (z₀ := z₀) (t₀ := t₀) zero_lt_one zero_lt_one ht₀
      (fun t ht => hEvo0.positive t (hLife_eq ▸ Ioo_subset_Ico_self ht)) hspace_5 hjoint_1
      (fun t ht => hEvo0.stokes t (hLife_eq ▸ Ioo_subset_Ico_self ht))
      (hEvo0.kinematic.mono (by intro t ht; exact hLife_eq ▸ Ioo_subset_Ico_self ht))
  have hS_F_eq : S02.Prop01Labels.labelPeriod (fun z τ => liftCircle L (h τ) z) L t₀ = volumePeriod h 0 := by
    have ht₀_life : t₀ ∈ Ico 0 T₁ := Ioo_subset_Ico_self ht₀
    simpa only [volumePeriod, S02.Prop01Labels.labelPeriod] using hRed_ico.conservedVolume t₀ ht₀_life
  -- Transport `F` onto `S = volumePeriod h 0` by `hS_F_eq` and prove `F.Z t s = Z s t`
  let F' : VolumeEvolution (volumePeriod h 0) L 0 T₁ := hS_F_eq ▸ F
  have hF_tr : F'.h = F.h ∧ F'.Z = F.Z := by
    have hGen : ∀ (S₁ S₂ : ℝ) (hEq : S₁ = S₂) (G : VolumeEvolution S₁ L 0 T₁),
        ((hEq ▸ G : VolumeEvolution S₂ L 0 T₁).h = G.h) ∧
        ((hEq ▸ G : VolumeEvolution S₂ L 0 T₁).Z = G.Z) := fun _ _ hEq G => by
      subst hEq; exact ⟨rfl, rfl⟩
    exact hGen _ _ hS_F_eq F
  have hLabel_eq : ∀ t ∈ Ioo 0 T₁, ∀ z : ℝ, label_F z t = A z t := by
    have hConst_t : ∀ t ∈ Ioo 0 T₁, ∃ ct : ℝ, ∀ z : ℝ, label_F z t - A z t = ct := by
      intro t ht
      have ht_life : t ∈ Ico 0 T₁ := Ioo_subset_Ico_self ht
      have hD0 (z : ℝ) : HasDerivAt (fun x => label_F x t - A x t) 0 z := by
        have h1 := hRed_F.labelAxial z t ht
        have h2 := hRed_ico.labelAxial z t ht_life
        simpa only [L, sub_self] using h1.fun_sub h2
      refine ⟨label_F z₀ t - A z₀ t, fun z => ?_⟩
      exact is_const_of_deriv_eq_zero (fun x => (hD0 x).differentiableAt) (fun x => (hD0 x).deriv) z z₀
    have hD_t : ∀ t ∈ Ioo 0 T₁, HasDerivWithinAt (fun τ => label_F z₀ τ - A z₀ τ) 0 (Ioo 0 T₁) t := by
      intro t ht
      have h1 := hRed_F.labelTime z₀ t ht
      have h2 := (hRed_ico.labelTime z₀ t (Ioo_subset_Ico_self ht)).mono Ioo_subset_Ico_self
      simpa only [sub_self] using h1.fun_sub h2
    have h0_diff : label_F z₀ t₀ - A z₀ t₀ = 0 := by
      have hLA : label_F z₀ t₀ = 0 := by
        rw [hlabel_eq]
        simp only [S02.Prop01Labels.volumeLabel, intervalIntegral.integral_same, mul_zero, sub_zero]
      have hAA : A z₀ t₀ = 0 := hRed_ico.inverseRight 0 t₀ (Ioo_subset_Ico_self ht₀)
      rw [hLA, hAA, sub_zero]
    intro t ht z
    obtain ⟨ct, hct⟩ := hConst_t t ht
    have hMono : MonotoneOn (fun τ => label_F z₀ τ - A z₀ τ) (Ioo 0 T₁) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
        (fun τ hτ => (hD_t τ hτ).continuousWithinAt)
        (fun τ hτ => (hD_t τ (interior_subset hτ)).mono interior_subset)
        (fun _ _ => le_rfl)
    have hAnti : AntitoneOn (fun τ => label_F z₀ τ - A z₀ τ) (Ioo 0 T₁) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo _ _)
        (fun τ hτ => (hD_t τ hτ).continuousWithinAt)
        (fun τ hτ => (hD_t τ (interior_subset hτ)).mono interior_subset)
        (fun _ _ => le_rfl)
    have hZero_t : label_F z₀ t - A z₀ t = label_F z₀ t₀ - A z₀ t₀ := by
      rcases le_total t t₀ with hle | hge
      · exact le_antisymm (hMono ht ht₀ hle) (hAnti ht ht₀ hle)
      · exact (le_antisymm (hMono ht₀ ht hge) (hAnti ht₀ ht hge)).symm
    have hDiff_z : label_F z t - A z t = 0 := by
      calc label_F z t - A z t = ct := hct z
        _ = label_F z₀ t - A z₀ t := (hct z₀).symm
        _ = label_F z₀ t₀ - A z₀ t₀ := hZero_t
        _ = 0 := h0_diff
    linarith only [hDiff_z]
  have hFZ_eq : ∀ t ∈ Ioo 0 T₁, ∀ s : ℝ, F'.Z t s = Z s t := by
    intro t ht s
    have hEq_F : F'.Z t s = inverse_F s t := by rw [hF_tr.2, hF_Z]
    rw [hEq_F]
    have ht_life := Ioo_subset_Ico_self ht
    calc inverse_F s t = Z (A (inverse_F s t) t) t := (hRed_ico.inverseLeft _ t ht_life).symm
      _ = Z (label_F (inverse_F s t) t) t := by rw [← hLabel_eq t ht _]
      _ = Z s t := by rw [hRed_F.inverseRight s t ht]
  have hFH_eq : ∀ t ∈ Ioo 0 T₁, ∀ s : ℝ, F'.H t s = H t s := by
    intro t ht s
    have hGr := F'.graph t ht s
    have hLift : F'.h = fun t => liftCircle L (h t) := by rw [hF_tr.1, hF_h]
    rw [← hGr, hLift, hFZ_eq t ht s]
    rfl
  have hFHt_eq : ∀ t ∈ Ioo 0 T₁, ∀ s : ℝ, F'.Ht t s = (1 / 6 : ℝ) * (1 - (Tc t - E t s) / F'.H t s) := by
    intro t ht s
    have h1 := F'.H_time t ht s
    have h2 := ((hTimeDeriv_life t (hLife_eq ▸ Ioo_subset_Ico_self ht) s).mono
      (fun _ hτ => hLife_eq ▸ Ioo_subset_Ico_self hτ)).hasDerivAt (Ioo_mem_nhds ht.1 ht.2)
    have hEq_H : (fun τ => F'.H τ s) =ᶠ[𝓝 t] (fun τ => H τ s) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) (fun τ hτ => hFH_eq τ hτ s)
    rw [h1.congr_of_eventuallyEq hEq_H.symm |>.unique h2, hFH_eq t ht s]
  have hBound_F : ∀ t ∈ Ioo 0 T₁, ∀ s : ℝ, |F'.Ht t s| + F'.H t s ≤ Hout + 2 := by
    intro t ht s
    have ht_life := Ioo_subset_Ico_self ht
    have hCap_t := (hPrefix_data t (hLife_eq ▸ ht_life)).2.1
    have hH_le : F'.H t s ≤ Hout := by
      rw [hFH_eq t ht s]
      exact hH_upper_life t ht_life s
    have hTc_bd := (hCap_t.2.1 t ⟨ht.1.le, le_rfl⟩).2.2.2 s
    have hE_bd := ((hPrefix_data t (hLife_eq ▸ ht_life)).2.2.2.2.1 t ⟨ht.1.le, le_rfl⟩).2 s
    have hHt_le : |F'.Ht t s| ≤ 2 := by
      rw [hFHt_eq t ht s, hFH_eq t ht s]
      have hFrac : Tc t / H t s - E t s / H t s = (Tc t - E t s) / H t s := by ring
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), ← hFrac]
      have hAbs1 : |1 - (Tc t / H t s - E t s / H t s)| ≤ 1 + (3 / 2 + 3 / 200) := by
        rw [abs_le]
        constructor <;> linarith only [hTc_bd.1, hTc_bd.2, (abs_le.mp hE_bd).1, (abs_le.mp hE_bd).2]
      linarith only [hAbs1]
    linarith only [hH_le, hHt_le]
  have hJets_F : ∀ J : Set ℝ, IsCompact J → J ⊆ (periodicOrbit (volumePeriod h 0) sStar)ᶜ →
      ∃ D ≥ 0, ∀ᶠ t in 𝓝[<] T₁, ∀ s ∈ J, ∀ j, 1 ≤ j → j ≤ 5 → |F'.jets t j s| ≤ D := by
    intro J _ _
    let D₅ : ℝ := max 1 (|setup.C₅| * (|setup.Cσ| * setup.ε)) ^ (5 : ℕ)
    refine ⟨D₅, by positivity, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hT₁] with t ht s _ j hj1 hj5
    have ht_life := Ioo_subset_Ico_self ht
    have hJet_eq : F'.jets t j s = labelJet h Z t j s := by
      rw [F'.jet_id t ht s j hj1 hj5]
      have hLift : F'.h = fun t => liftCircle L (h t) := by rw [hF_tr.1, hF_h]
      rw [hLift, hFZ_eq t ht s]
      rfl
    rw [hJet_eq]
    have hAbs := closureEstimates_abs setup.hε.le
      (fun s' => hEvo0.positive t (hLife_eq ▸ ht_life) _) (hRest_all t ht_life).1
    have hGr := hAbs.1 s j ⟨hj1, hj5.trans (by decide)⟩
    have hLS_le : localScale |setup.Cσ| setup.ε (H t s) ≤ |setup.Cσ| * setup.ε := by
      have hω : 0 ≤ omega := by change 0 ≤ 3 - deltaZero; linarith only [deltaZero_bounds.2]
      have hM1 : min 1 (H t s) ^ omega ≤ 1 :=
        Real.rpow_le_one (le_min zero_le_one (hEvo0.positive t (hLife_eq ▸ ht_life) _).le)
          (min_le_left _ _) hω
      simpa only [localScale, AppF.Lemma03.envelope, mul_one] using
        mul_le_mul_of_nonneg_left hM1 (mul_nonneg (abs_nonneg _) setup.hε.le)
    have hExp_pos : 0 < min (j : ℝ) kappa := by
      apply lt_min
      · exact_mod_cast lt_of_lt_of_le zero_lt_one hj1
      · norm_num [kappa, AppF.Lemma04Statement.alphaStar]
    have hExp_le : min (j : ℝ) kappa ≤ (5 : ℝ) :=
      (min_le_left _ _).trans (by exact_mod_cast hj5)
    have hBase := hGr.trans ((mul_le_mul_of_nonneg_left hLS_le (abs_nonneg _)).trans
      (le_max_right (1 : ℝ) _))
    have hPow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hBase hExp_pos.le
    rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hExp_pos.ne', Real.rpow_one] at hPow
    refine hPow.trans ?_
    calc (max 1 (|setup.C₅| * (|setup.Cσ| * setup.ε))) ^ min (j : ℝ) kappa
        ≤ (max 1 (|setup.C₅| * (|setup.Cσ| * setup.ε))) ^ (5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hExp_le
      _ = D₅ := by rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hω_pos : 0 < omega := by change 0 < 3 - deltaZero; linarith only [deltaZero_bounds.2]
  have hF_lift : F'.h = fun t => liftCircle L (h t) := by rw [hF_tr.1, hF_h]
  have hLate : ∀ᶠ t in 𝓝[<] T₁, t ∈ Ioo 0 T₁ := Ioo_mem_nhdsLT hT₁
  have hEll_F : ∀ᶠ t in 𝓝[<] T₁, 0 < ℓ t := hl_pos
  have hMass_F : Tendsto (fun t => m t / (T₁ - t)) (𝓝[<] T₁) (𝓝 (chiMin deltaZero)) := hTM_res.2.2.2.2.2.2.2
  have hLen_F : Tendsto (fun t => ℓ t / (T₁ - t) ^ deltaZero) (𝓝[<] T₁) (𝓝 lengthScale) := hLenLim
  have hLabel_F : TendstoLocallyUniformly (fun t y => F'.H t (sStar + ℓ t * y) / m t)
      (profile deltaZero two_lt_deltaZero) (𝓝[<] T₁) := by
    intro u_unif hu_unif x
    obtain ⟨t_nhds, ht_nhds, hEv_u⟩ := hLocLim u_unif hu_unif x
    refine ⟨t_nhds, ht_nhds, ?_⟩
    filter_upwards [hEv_u, hLate] with t ht_u ht y hy
    have hU := ht_u y hy
    change (profile deltaZero two_lt_deltaZero y, H t (sStar + ℓ t * y) / m t) ∈ u_unif at hU
    rwa [← hFH_eq t ht (sStar + ℓ t * y)] at hU
  have hE_F : ∀ᶠ t in 𝓝[<] T₁, Continuous (E t) := by
    filter_upwards [hLate] with t ht
    have hJ := hS_conc.error_jets
    rw [hST, hSh, hSu, hSπ, hSZ, hLife_eq] at hJ
    exact (hJ.slices ⟨t, Ioo_subset_Ico_self ht⟩).continuous
  have hLaw_F : ∀ᶠ t in 𝓝[<] T₁, ∀ s, F'.Ht t s = (1 / 6 : ℝ) * (1 - (Tc t - E t s) / F'.H t s) :=
    hLate.mono (fun t ht => hFHt_eq t ht)
  let B_err : ℝ := 3 * |setup.CR0| * setup.Cσ ^ 2 * setup.ε ^ 2
  have hErr_F : ∀ᶠ t in 𝓝[<] T₁, ∀ s, |E t s / F'.H t s| ≤ B_err * min 1 (F'.H t s) ^ (2 * omega) := by
    filter_upwards [hLate] with t ht s
    have ht_life := Ioo_subset_Ico_self ht
    rw [hFH_eq t ht s]
    have hAbs := closureEstimates_abs setup.hε.le
      (fun s' => hEvo0.positive t (hLife_eq ▸ ht_life) _) (hRest_all t ht_life).1
    have hPoint := (hAbs.2.1 s).1
    change |E t s / H t s| ≤ |setup.CR0| * (1 + sSup (range fun s' => |Tc t / H t s'|)) *
      localScale |setup.Cσ| setup.ε (H t s) ^ 2 at hPoint
    have hTens := (hPrefix_data t (hLife_eq ▸ ht_life)).2.1.2.1 t ⟨ht.1.le, le_rfl⟩ |>.2.2.2
    have hSup_le : sSup (range fun s' => |Tc t / H t s'|) ≤ 3 / 2 := by
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨s', rfl⟩
      exact (abs_of_pos (hTens s').1).le.trans (hTens s').2.le
    have hSup_nn : 0 ≤ sSup (range fun s' => |Tc t / H t s'|) :=
      le_csSup_of_le ⟨3 / 2, fun _ ⟨s', hs'⟩ => hs' ▸ (abs_of_pos (hTens s').1).le.trans (hTens s').2.le⟩
        ⟨0, rfl⟩ (abs_nonneg _)
    have hMin_nn : 0 ≤ min 1 (H t s) := le_min zero_le_one (hEvo0.positive t (hLife_eq ▸ ht_life) _).le
    have hLS_sq : localScale |setup.Cσ| setup.ε (H t s) ^ 2 =
        (setup.Cσ ^ 2 * setup.ε ^ 2) * min 1 (H t s) ^ (2 * omega) := by
      change (|setup.Cσ| * setup.ε * min 1 (H t s) ^ omega) ^ 2 = _
      rw [mul_pow, mul_pow, sq_abs, ← Real.rpow_natCast (min 1 (H t s) ^ omega) 2,
        ← Real.rpow_mul hMin_nn, show omega * ((2 : ℕ) : ℝ) = 2 * omega by ring]
    have hPow_nn : 0 ≤ setup.Cσ ^ 2 * setup.ε ^ 2 * min 1 (H t s) ^ (2 * omega) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.rpow_nonneg hMin_nn _)
    refine hPoint.trans ?_
    rw [hLS_sq]
    have hFirst : |setup.CR0| * (1 + sSup (range fun s' => |Tc t / H t s'|)) *
          (setup.Cσ ^ 2 * setup.ε ^ 2 * min 1 (H t s) ^ (2 * omega)) ≤
        |setup.CR0| * (1 + 3 / 2) * (setup.Cσ ^ 2 * setup.ε ^ 2 * min 1 (H t s) ^ (2 * omega)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right hSup_le 1) (abs_nonneg _)) hPow_nn
    refine hFirst.trans ?_
    have hNn : 0 ≤ |setup.CR0| * (setup.Cσ ^ 2 * setup.ε ^ 2) * min 1 (H t s) ^ (2 * omega) := by
      simpa only [mul_assoc] using mul_nonneg (abs_nonneg _) hPow_nn
    dsimp only [B_err]
    linarith only [hNn]
  have hMin_F : ∀ᶠ t in 𝓝[<] T₁, (∀ s, m t ≤ F'.H t s) ∧ F'.H t (center t) = m t := by
    filter_upwards [hLate] with t ht
    refine ⟨fun s => ?_, by rw [hFH_eq t ht]; rfl⟩
    rw [hFH_eq t ht s]
    exact (hCenterProp t (Ioo_subset_Ico_self ht)).2 s
  have hTens_F : ∀ᶠ t in 𝓝[<] T₁, C.toFields.p t = (Tc t - E t (center t)) / m t - qOfDelta deltaZero :=
    Eventually.of_forall fun _ => by
      change (Tc _ - E _ (center _)) / m _ - qOfDelta P.δ = _
      rw [hP_delta_eq]
  have hMod_F : Tendsto C.toFields.p (𝓝[<] T₁) (𝓝 0) := hTM_res.2.2.2.2.2.2.1
  have hEnv_phys' : ∀ᶠ t in 𝓝[<] T₁, ∀ s : ℝ,
      cEnv * ((m t / chiMin deltaZero) ^ deltaZero +
        dist (s : AddCircle (volumePeriod h 0)) (sStar : AddCircle (volumePeriod h 0))) ^
          (1 / deltaZero : ℝ) ≤ F'.H t s := by
    filter_upwards [hLate, hEnv_phys] with t ht hEv s
    exact (hEv s).trans_eq (hFH_eq t ht s).symm
  obtain ⟨hPinchRate, Zlim, Hlim, hZlim, hSimLim, hHlim_per, hHlim_pos, hHlim_conv⟩ :=
    @S08.SimilarityTail.pinchRate_and_similarity_of_volume_asymptotics
      (volumePeriod h 0) L 0 T₁ deltaZero (Hout + 2) cEnv lengthScale sStar B_err omega
      (qOfDelta deltaZero) ⟨hS_pos⟩ setup.factPeriod
      hT₁ two_lt_deltaZero (by linarith only [deltaZero_bounds.2]) (by positivity) hcEnv hLS (by positivity) hω_pos
      F' h E m ℓ Tc center C.toFields.p
      hF_lift hBound_F hEnv_phys' hJets_F hEll_F hMass_F hLen_F hLabel_F hE_F hLaw_F hErr_F
      hMin_F hTens_F hMod_F
  have hExtVel : ∀ K : Set ℝ, IsCompact K → K ⊆ (periodicOrbit L (Zlim sStar))ᶜ →
      ∃ B : ℝ, ∀ᶠ t in 𝓝[<] T₁, ∀ x ∈ K, |F'.Q t x / (Real.pi * F'.h t x ^ 2)| ≤ B := by
    let _ : Fact (0 < volumePeriod h 0) := ⟨hS_pos⟩
    have hm_pos_late : ∀ᶠ t in 𝓝[<] T₁, 0 < m t := by
      filter_upwards [hLate, hMin_F] with t ht hm
      rw [← hm.2]
      exact F'.H_pos t ht _
    have hChi : 0 < chiMin deltaZero := by
      unfold chiMin
      exact one_div_pos.mpr (mul_pos (by norm_num) (by linarith only [two_lt_deltaZero]))
    have hHeight_ext := S08.CentreRadiusLower.eventually_radius_ge_periodicDistance_of_massClock
      (zero_lt_two.trans two_lt_deltaZero) hcEnv hChi
      (hm_pos_late.mono fun _ ht => ht.le) hEnv_phys'
    obtain ⟨b_ext, hb_ext, hLateHeight_ext⟩ :=
      (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hT₁).mp hHeight_ext
    obtain ⟨Z_ext, _, _, _, _, hZlim_ext, _, _, _, _, _, hExtVel_raw⟩ :=
      AppG.Prop01.result (S := volumePeriod h 0) (L := L)
        (Fact.out : 0 < L) hb_ext.2 (by positivity : (0 : ℝ) < Hout + 2) hcEnv
        two_lt_deltaZero (F'.restrictLeft hb_ext.1) sStar
        (fun t ht s => hBound_F t (Ioo_subset_Ioo_left hb_ext.1 ht) s)
        (fun t ht => hLateHeight_ext ht) hJets_F
    have hZstar_eq : Z_ext sStar = Zlim sStar :=
      tendsto_nhds_unique (hZlim_ext.tendsto_at sStar) (hZlim.tendsto_at sStar)
    intro K hK hKU
    rw [← hZstar_eq] at hKU
    exact hExtVel_raw K hK hKU
  exact ⟨{
    p := p
    hpf := hpf
    T₁ := T₁
    hT₁ := hT₁
    h := h
    u := u
    π := π
    A := A
    Z := Z
    hRed := hLife_eq ▸ hRed0
    hEvo := hpf ▸ hEvoT₁
    hMax := hpf ▸ hMaxT₁
    hSmooth := by simpa only [WithTop.coe_lt_coe] using hSmooth0
    hS08Evo := hpf ▸ hEvo0
    S := S
    hST := hST
    hSν := hSν
    hSh := hSh
    hSu := hSu
    hSπ := hSπ
    hSA := hSA
    hSZ := hSZ
    hS_conc := hS_conc
    origin := origin
    a := a
    b' := b'
    center := center
    hS_per_pos := hS_pos
    Hout := Hout
    hHout := hHout_eq
    hH_upper := hH_upper_life
    hTens_ratio := fun t ht => (hPrefix_data t (hLife_eq ▸ ht)).2.1.2.1 t ⟨ht.1, le_rfl⟩ |>.2.2.2
    hClos := fun t ht => (hRest_all t ht).1
    F := F'
    hF_h := hF_lift
    hF_Z := hFZ_eq
    hF_H := hFH_eq
    sStar := sStar
    lengthScale := lengthScale
    hLengthScale := hLS
    Zlim := Zlim
    Hlim := Hlim
    hPinchRate := hPinchRate
    hZlim := hZlim
    hSimLim := hSimLim
    hHlim_per := hHlim_per
    hHlim_pos := hHlim_pos
    hHlim_conv := hHlim_conv
    hExtVel := hExtVel
  }⟩

end DropFormation.Manuscript.S01.Theorem01Terminal

