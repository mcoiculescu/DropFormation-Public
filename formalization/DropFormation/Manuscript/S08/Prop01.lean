import DropFormation.Manuscript.AppE.Lemma01
import DropFormation.Manuscript.AppF.Lemma04
import DropFormation.Manuscript.AppF.Lemma05
import DropFormation.Manuscript.S05.Prop01
import DropFormation.Manuscript.S05.Theorem02
import DropFormation.Manuscript.S07.Prop01
import DropFormation.Manuscript.S05.Prop01Statement
import DropFormation.Manuscript.S05.Theorem02Statement
import DropFormation.Manuscript.S07.Prop01Statement
import DropFormation.Manuscript.S08.Prop01AssemblyBridge
import DropFormation.Manuscript.S08.BootstrapScalarImprovement
import DropFormation.Manuscript.S08.Prop01Statement
import DropFormation.Manuscript.AppE.Lemma01Statement
import DropFormation.Manuscript.AppF.Lemma04Statement
import DropFormation.Manuscript.AppF.Lemma05Statement

/-!
# Proof of Proposition 8.1 (`Prop01.of_inputs`)

Assembles Proposition 8.1 (`reference/manuscript/proof-bootstrap.tex`, lines 64–200)
from the verified cited inputs (`S07.Prop01Statement`, `AppE.Lemma01Statement`,
`AppF.Lemma04Statement`, `AppF.Lemma05Statement`, and unused placeholders
`S05.Prop01Statement`, `S05.Theorem02Statement`) and the already-proved
`S04.Prop02`, `S06.Prop01`, `AppF.Lemma02`, `AppF.Lemma03`, `AppF.Prop01`
infrastructure via the `S08` bridge modules.
-/

noncomputable section

namespace DropFormation.Manuscript.S08.Prop01

open scoped ContDiff Topology
open Set Filter MeasureTheory
open Similarity
open S02.Prop01 (VolumeLabelReduction sectionError tension)
open S03.Prop01 (deltaZero two_lt_deltaZero deltaZero_bounds)
open S04.Prop02Selected (weight gain weight_spec)
open S08.BootstrapContinuation (lifespan)
open S08.BootstrapContinuationAssembly (Bounds)
open S08.BootstrapContinuationPair (forall_naturalPairQuotient_le_iff naturalPairQuotient)
open S08.BootstrapNeckDecay (gammaC gammaC_pos)
open S08.BootstrapPointwiseJets (neckJetTarget neckScaleCoefficient)
open S08.Prop01Bootstrap (ImprovedBounds IsInitialSublevelNeck ScalarImprovement
  targets targets_delta theta xStarTarget)
open S08.Prop01Statement (Evolution weight_le)
open S08.Prop01AssemblyBridge (center_extension_and_fields_eq core_forcing_uniform_of_s06
  f2_and_f4_closure_on_prefix f2_constants_of_provisional neck_scale_bounds_on_prefix
  provisionalNeckChart_at_slice sigma_nonneg_on_prefix)
open S08.TerminalMass (logarithmicTime)
open AppF (PositiveInitialNeckClass modelScalarParameters)
open AppF.Lemma03 (envelope jet naturalDistance)
open AppF.Lemma04Statement (alphaStar kappa localScale omega)
open AppF.Lemma05BootstrapClock (inverseMinimumClock)
open AppF.Lemma05BootstrapFields (minimumHeight physicalFields)
open AppF.Lemma05BootstrapMinimum (curvatureLength)
open AppF.Lemma05BootstrapPeriod (circleField circleField_coe labelError labelHeight
  labelHeight_periodic labelJet labelJet_periodic labelRemainder volumePeriod volumePeriod_pos)
open AppF.Lemma05Statement (RegularNeck)
open AppF.Prop01 (InitialBounds)

private theorem initialSublevelNeck_shift_origin {H₀ : ℝ → ℝ} {c origin S_per a b' : ℝ}
    (hInit : IsInitialSublevelNeck H₀ c origin S_per a b')
    (hPer : Function.Periodic H₀ S_per) (hS : 0 < S_per) (hb_gap : b' - a < S_per / 4) :
    IsInitialSublevelNeck H₀ c (a - S_per / 4) S_per a b' where
  order := hInit.order
  inLift := fun _ hs => ⟨by linarith only [hs.1, hS], by linarith only [hs.2, hb_gap, hS]⟩
  leftEnd := hInit.leftEnd
  rightEnd := hInit.rightEnd
  inside := hInit.inside
  outside := by
    intro s hs
    let k := toIcoDiv hS origin s
    let s' := toIcoMod hS origin s
    have hDiv : s' + k • S_per = s := toIcoMod_add_toIcoDiv_zsmul hS origin s
    have hs'_ico : s' ∈ Ico origin (origin + S_per) := toIcoMod_mem_Ico hS origin s
    have hs'_lift : s' ∈ Icc origin (origin + S_per) := Ico_subset_Icc_self hs'_ico
    have hs'_not : s' ∉ Icc a b' := by
      intro hs'_in
      by_cases hk0 : k = 0
      · rw [hk0, zero_zsmul, add_zero] at hDiv
        exact hs.2 (hDiv ▸ hs'_in)
      · rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
        · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
          have h1 : s = s' + (k : ℝ) * S_per := by rw [← hDiv, zsmul_eq_mul]
          have hMul : (k : ℝ) * S_per ≤ -1 * S_per := mul_le_mul_of_nonneg_right hk_le hS.le
          have hLt : s < a - S_per / 4 := by linarith only [h1, hMul, hs'_in.2, hb_gap, hS]
          linarith only [hLt, hs.1.1]
        · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
          have h1 : s = s' + (k : ℝ) * S_per := by rw [← hDiv, zsmul_eq_mul]
          have hMul : 1 * S_per ≤ (k : ℝ) * S_per := mul_le_mul_of_nonneg_right hk_ge hS.le
          have hGt : a - S_per / 4 + S_per < s := by linarith only [h1, hMul, hs'_in.1, hS]
          linarith only [hGt, hs.1.2]
    have hOut := hInit.outside s' ⟨hs'_lift, hs'_not⟩
    have hEq : H₀ s = H₀ s' := by
      rw [← hDiv]
      exact (hPer.zsmul k s')
    rwa [hEq]

private theorem rpow_le_of_sq_le {A C ε : ℝ}
    (hA : 0 ≤ A) (hC : 0 < C) (hε : 0 ≤ ε)
    (hSq : ε ≤ Real.sqrt (C / (A + 1))) :
    A * ε ^ (2 : ℕ) ≤ C := by
  have h1 : ε ^ (2 : ℕ) ≤ C / (A + 1) := by
    have hPos : 0 ≤ C / (A + 1) := div_nonneg hC.le (by positivity)
    rw [← Real.sq_sqrt hPos]
    exact pow_le_pow_left₀ hε hSq 2
  have h2 : A * ε ^ (2 : ℕ) ≤ (A + 1) * ε ^ (2 : ℕ) :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ε)
  calc
    A * ε ^ (2 : ℕ) ≤ (A + 1) * ε ^ (2 : ℕ) := h2
    _ ≤ (A + 1) * (C / (A + 1)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = C := mul_div_cancel₀ _ (by positivity)

private theorem half_power_le_of_le_sq {A B C ε : ℝ}
    (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 < C) (hε : 0 ≤ ε)
    (hBound : ε ≤ (C / (A + 1)) ^ (2 : ℕ) / B) :
    A * (B * ε) ^ (1 / 2 : ℝ) ≤ C := by
  have hProd : B * ε ≤ (C / (A + 1)) ^ (2 : ℕ) := by
    calc
      B * ε ≤ B * ((C / (A + 1)) ^ (2 : ℕ) / B) := mul_le_mul_of_nonneg_left hBound hB.le
      _ = (C / (A + 1)) ^ (2 : ℕ) := mul_div_cancel₀ _ hB.ne'
  have hSqrt : (B * ε) ^ (1 / 2 : ℝ) ≤ C / (A + 1) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.2 ⟨div_nonneg hC.le (by positivity), by simpa only [pow_two] using hProd⟩
  calc
    A * (B * ε) ^ (1 / 2 : ℝ) ≤ (A + 1) * (C / (A + 1)) :=
      mul_le_mul (by linarith) hSqrt (Real.rpow_nonneg (mul_nonneg hB.le hε) _) (by positivity)
    _ = C := mul_div_cancel₀ _ (by positivity)

private theorem hasDerivWithinAt_Icc_of_hasDerivAt_Ioo {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) :
    ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x := by
  intro x hx
  rcases hab.eq_or_lt with rfl | hab_lt
  · obtain rfl : x = a := le_antisymm hx.2 hx.1
    rw [Icc_self, hasDerivWithinAt_iff_tendsto_slope]
    simp
  · by_cases hx_int : x ∈ Ioo a b
    · exact (hd x hx_int).hasDerivWithinAt
    · rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hCont := (Metric.continuousWithinAt_iff.mp (hf' x hx)) ε hε
      rcases hCont with ⟨δ, hδ_pos, hδ⟩
      refine ⟨δ, hδ_pos, fun y hy hdist => ?_⟩
      have hy_mem : y ∈ Icc a b := hy.1
      have hy_ne : y ≠ x := fun hEq => hy.2 (mem_singleton_iff.mpr hEq)
      rw [slope_def_field]
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope f f' hxy
          (hf.mono (Icc_subset_Icc hx.1 hy_mem.2))
          fun z hz => hd z ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy_mem.2⟩
        have hξ_mem : ξ ∈ Icc a b := ⟨hx.1.trans hξ.1.le, hξ.2.le.trans hy_mem.2⟩
        have hξ_dist : dist ξ x < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)] at hdist
          linarith only [hξ.2, hdist]
        rw [← hEq]
        exact hδ hξ_mem hξ_dist
      · exact False.elim (hy_ne rfl)
      · obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope f f' hyx
          (hf.mono (Icc_subset_Icc hy_mem.1 hx.2))
          fun z hz => hd z ⟨hy_mem.1.trans_lt hz.1, hz.2.trans_le hx.2⟩
        have hξ_mem : ξ ∈ Icc a b := ⟨hy_mem.1.trans hξ.1.le, hξ.2.le.trans hx.2⟩
        have hξ_dist : dist ξ x < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2)]
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hyx)] at hdist
          linarith only [hξ.1, hdist]
        have hEq' : (f y - f x) / (y - x) = f' ξ := by
          rw [hEq]
          have hSub : x - y ≠ 0 := sub_ne_zero.mpr hyx.ne'
          have hSub' : y - x ≠ 0 := sub_ne_zero.mpr hyx.ne
          field_simp [hSub, hSub']
          ring
        rw [hEq']
        exact hδ hξ_mem hξ_dist

/-- Proposition 8.1 (`reference/manuscript/proof-bootstrap.tex`, lines 64–200) assembled
from the cited statements `S07.Prop01Statement`, `AppE.Lemma01Statement`,
`AppF.Lemma04Statement`, and `AppF.Lemma05Statement`. -/
theorem of_inputs
    (hS05_1 : S05.Prop01Statement.statement)
    (hS05_2 : S05.Theorem02Statement.statement)
    (hS07 : S07.Prop01Statement.statement)
    (hE1 : AppE.Lemma01Statement.statement)
    (hF4 : AppF.Lemma04Statement.statement)
    (hF5 : AppF.Lemma05Statement.statement) :
    Prop01Statement.statement := by
  let _ := @hS05_1
  let _ := @hS05_2
  intro L₁ hL₁ s hs
  obtain ⟨ηp, hηp_mem, dStar, hdStar, hScalarStep⟩ := BootstrapScalarImprovement.result
  refine ⟨ηp, hηp_mem, dStar, hdStar, ?_⟩
  intro c Bd cLambda CLambda bEnd BEnd hc hc₁ hBd hcLambda hCLambda hbEnd hBEnd
  let _ := hbEnd
  obtain ⟨ζ₀_core, hζ₀_core, hCoreImp⟩ := S08.Prop01CoreBridge.core_improvement_of_inputs
  obtain ⟨ζ₀_signed, hζ₀_signed, hSignedImp⟩ := S08.Prop01SignedBridge.signed_improvement_of_inputs
  let ζ₀ := min ζ₀_core (min ζ₀_signed 1)
  have hζ₀_pos : 0 < ζ₀ := lt_min hζ₀_core (lt_min hζ₀_signed one_pos)
  refine ⟨ζ₀, hζ₀_pos, ?_⟩
  intro ζc hζc
  have hζc_core : ζc ≤ ζ₀_core := hζc.2.trans (min_le_left _ _)
  have hζc_signed : ζc ≤ ζ₀_signed := hζc.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hζc_le1 : ζc ≤ 1 := hζc.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨V₀, hV₀_ge1, hSignedV⟩ := hSignedImp ζc ⟨hζc.1, hζc_signed⟩
  refine ⟨V₀, ?_⟩
  intro V hV
  have hV_nn : 0 ≤ V := (zero_le_one.trans hV₀_ge1).trans hV
  have hxstar_pos : 0 < xStarTarget := BootstrapCoreSources.target_pos _
    BootstrapCoreSources.selectedReferenceJetNorm_nonneg
  have hδ₃ : deltaZero ≤ 3 := by
    have hd := deltaZero_bounds.2
    linarith only [hd]
  obtain ⟨N, F, hN, hF, hNeckJetEst⟩ := S08.BootstrapPointwiseJets.exists_neck_jet_constants
    two_lt_deltaZero hδ₃ hζc.1 hζc_le1 hxstar_pos.le hV_nn hCLambda
  let Hout := c + Bd * L₁ / 2 + 1
  have hHout_ge1 : 1 ≤ Hout := by dsimp only [Hout]; linarith [hc, mul_pos hBd hL₁]
  have hHout_pos : 0 < Hout := zero_lt_one.trans_le hHout_ge1
  let B₀ := max (neckJetTarget deltaZero N F Hout) (Bd + 1)
  refine ⟨B₀, ?_⟩
  intro B hB
  have hNeckB : neckJetTarget deltaZero N F Hout ≤ B := (le_max_left _ _).trans hB
  have hBd1B : Bd + 1 ≤ B := (le_max_right _ _).trans hB
  have hB2_ge1 : 1 ≤ 2 * B := by linarith only [hBd1B, hBd]
  let Kinit := max 0 (AppF.Prop01Model.selectedInitialPairConstant Bd)
  obtain ⟨K₀, hK₀, hE1_const⟩ := S08.Prop01JetBridge.pair_constant_of_e1 (c₀ := c) (Bd := Bd)
    hE1 (le_max_left 0 _) hN hF
  refine ⟨K₀, ?_⟩
  intro K hK
  have hK_pos : 0 < K := hK₀.trans_le hK
  obtain ⟨Cσ, hCσ, ε_F2, hε_F2, C₄, hC₄, D_chart, _hD_chart, P_chart, _hP_chart,
      N_chart, _hN_chart, hShapeChart, hNeckEst, hF2⟩ :=
    f2_constants_of_provisional hc hcLambda hCLambda hζc.1 hζc_le1 hV_nn hB2_ge1 hK_pos.le
      hHout_ge1
  have hCσ_pos : 0 < Cσ := zero_lt_one.trans_le hCσ
  obtain ⟨C₅, CR0, ΨR, Ce, hC₅, hCR0, hΨR, hCe, hF4_sigma⟩ := hF4 hBd.le hC₄
  obtain ⟨ε_F4, hε_F4, hF4_concl⟩ := hF4_sigma hCσ
  let cLowEff := Real.exp (-1) * cLambda
  have hcLowEff : 0 < cLowEff := mul_pos (Real.exp_pos _) hcLambda
  obtain ⟨B_s06, hBs06_nn, _hMX, hBs06_forc, hBs06_rem, hBs06_pt, hBs06_hold⟩ :=
    S08.Prop01ChartBridge.exists_s06_uniform_constants (zero_le_one.trans hC₅)
      hCR0.le hΨR.le hCσ_pos.le hcLowEff hK_pos.le
  let B_s06' := max 1 B_s06
  have hBs06'_ge1 : 1 ≤ B_s06' := le_max_left _ _
  have hBs06'_nn : 0 ≤ B_s06' := zero_le_one.trans hBs06'_ge1
  obtain ⟨K_core, hKcore_nn, hCoreForcStep⟩ := S08.Prop01CoreBridge.exists_core_forcing_uniform_bound
    (zero_le_one.trans hC₅) hCR0.le hΨR.le hCσ_pos.le hcLowEff hBs06'_ge1
  let C_lam := CLambda * (2 * BEnd) ^ ((3 - deltaZero) / deltaZero)
  have hC_lam_pos : 0 < C_lam := mul_pos hCLambda (Real.rpow_pos_of_pos (by positivity) _)
  let forcingBound := 3 * CR0 * Cσ ^ 2
  obtain ⟨CF_decay, hCF_decay, hDecayingBudgets⟩ :=
    S08.BootstrapForcingPrefix.exists_decaying_budgets_on_prefix
      hBs06'_nn (by positivity : 0 ≤ forcingBound) hC_lam_pos.le hc hL₁ hHout_pos
  let forcingFloor := max 1 CF_decay
  refine ⟨Cσ, C₅, CR0, ΨR, forcingBound, forcingFloor, by dsimp only [forcingBound]; positivity, ?_⟩
  intro CF hCF hUnif
  let _ := hUnif
  have hCF_pos : 0 < CF := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hCF)
  have hCF_decay_le : CF_decay ≤ CF := (le_max_right _ _).trans hCF
  obtain ⟨C_W, hCW_nn, hSignedV_CW⟩ := hSignedV V hV hcLambda hCσ_pos.le hCe.le hBs06'_ge1
  let C_E1 : AppE.Lemma01Statement.Constants :=
    { Hout := Hout
      Hout_pos := hHout_pos
      BdInit := max Bd 0
      BdInit_nonneg := le_max_right _ _
      ηp := ηp
      μ := weight
      μ_pos := weight_spec.1
      μ_le := weight_le
      ηp_pos := hηp_mem.1
      ηp_le := hηp_mem.2
      Cσ := Cσ
      one_le_Cσ := hCσ
      C₄ := C₄
      C₄_nonneg := hC₄
      C₅ := C₅
      one_le_C₅ := hC₅
      Ce := Ce
      Ce_nonneg := hCe.le }
  have hE1_const_K : ∃ εE1 > 0, ∀ (S : AppE.Lemma01Statement.Setting Kinit
      (S08.BootstrapPointwiseJets.pairJetCoefficient deltaZero N F c Bd) C_E1),
      S.ε ≤ εE1 → AppE.Lemma01Statement.conclusion S K := by
    obtain ⟨εE1, hεE1, hConcl⟩ := hE1_const C_E1
    refine ⟨εE1, hεE1, fun S hS t ht s₁ s₂ => ?_⟩
    have hC0 := hConcl S hS t ht s₁ s₂
    have hScale_nn := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hC0) hK₀
    exact hC0.trans (mul_le_mul_of_nonneg_right hK hScale_nn)
  obtain ⟨stage, hStagePos, ε₁, hε₁, hStage_le, hWholeJetPair⟩ :=
    S08.Prop01JetBridge.whole_period_jets_and_pair_of_stage C_E1 (le_max_left 0 _) hN hF hc hBd.le
      (le_max_left _ _) hK_pos hNeckB hBd1B hE1_const_K
  let e45 := Real.exp (4 / 5) * C_lam
  have he45_pos : 0 < e45 := mul_pos (Real.exp_pos _) hC_lam_pos
  let A_scale := neckScaleCoefficient deltaZero CLambda * Hout ^ (3 - deltaZero)
  have hA_scale_pos : 0 < A_scale := by
    dsimp only [A_scale, neckScaleCoefficient]
    exact mul_pos (mul_pos hCLambda (Real.exp_pos _)) (Real.rpow_pos_of_pos hHout_pos _)
  let ε_c1 := 1 / e45
  let ε_c2 := Real.sqrt ((1 / 4) / (B_s06' * e45 ^ 2 + 4 * CF * C_lam ^ 2 + 1))
  let ε_c3 := Real.sqrt ((ζc / 4) / (CF * C_lam ^ 2 + 1))
  let ε_c4 := ((xStarTarget / 4) / (K_core + 1)) ^ (2 : ℕ) / e45
  let ε_s1 := 1 / A_scale
  let ε_s2a := Real.sqrt (((1 / 40) * (2 * gammaC)) / (CF * C_lam ^ 2 + 1))
  let ε_s2b := (((1 / 40) * ((1 / 2) * gammaC)) / (C_W + 1)) ^ (2 : ℕ) / e45
  let ε₀ := min ε₁ (min ε_F2 (min ε_F4 (min ε_c1 (min ε_c2 (min ε_c3 (min ε_c4
    (min ε_s1 (min ε_s2a ε_s2b))))))))
  have hε_c1 : 0 < ε_c1 := one_div_pos.mpr he45_pos
  have hε_c2 : 0 < ε_c2 := Real.sqrt_pos.mpr (div_pos (by norm_num) (by positivity))
  have hε_c3 : 0 < ε_c3 := Real.sqrt_pos.mpr (div_pos (by linarith only [hζc.1]) (by positivity))
  have hε_c4 : 0 < ε_c4 := div_pos (pow_pos (div_pos (by positivity) (by positivity)) 2) he45_pos
  have hε_s1 : 0 < ε_s1 := one_div_pos.mpr hA_scale_pos
  have hε_s2a : 0 < ε_s2a := Real.sqrt_pos.mpr
    (div_pos (mul_pos (by norm_num) (mul_pos (by norm_num) gammaC_pos)) (by positivity))
  have hε_s2b : 0 < ε_s2b := div_pos
    (pow_pos (div_pos (mul_pos (by norm_num) (mul_pos (by norm_num) gammaC_pos)) (by positivity)) 2)
    he45_pos
  have hε₀_pos : 0 < ε₀ := lt_min hε₁ (lt_min hε_F2 (lt_min hε_F4 (lt_min hε_c1
    (lt_min hε_c2 (lt_min hε_c3 (lt_min hε_c4 (lt_min hε_s1 (lt_min hε_s2a hε_s2b))))))))
  refine ⟨stage, hStagePos, ε₀, hε₀_pos, ?_⟩
  intro ε hε hε_lt
  have hL_pos : 0 < L₁ / ε := div_pos hL₁ hε
  have : Fact (0 < L₁ / ε) := ⟨hL_pos⟩
  intro κ b d f e hInit T h u π hEv A Z hRed origin a b' center hInitNeck
    H_loc m₀ l₀ P C tb htb_life hReg hBounds
  have htb : 0 ≤ tb := htb_life.1
  have h0_life : (0 : ℝ) ∈ lifespan T := ⟨le_rfl, (WithTop.coe_le_coe.mpr htb).trans_lt htb_life.2⟩
  have h0_Icc : (0 : ℝ) ∈ Icc 0 tb := ⟨le_rfl, htb⟩
  have hε₁_le : ε ≤ ε₁ := hε_lt.le.trans (min_le_left _ _)
  have hε_F2_le : ε ≤ ε_F2 := hε_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_F4_le : ε ≤ ε_F4 := hε_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_c1_le : ε ≤ ε_c1 := hε_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hε_c2_le : ε ≤ ε_c2 := hε_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hε_c3_le : ε ≤ ε_c3 := hε_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hε_c4_le : ε ≤ ε_c4 := hε_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))))))
  have hε_s1_le : ε ≤ ε_s1 := hε_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))))
  have hε_s2a_le : ε ≤ ε_s2a := hε_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))))
  have hε_s2b_le : ε ≤ ε_s2b := hε_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))))))
  -- Promote regularity via S07 and Lemma F.5
  obtain ⟨hSmooth, hReg7, _S_reg⟩ :=
    S08.Prop01AssemblyBridge.evolution_higher_regularity_of_s07 hs f hEv hRed htb_life hS07
  let _ := _S_reg
  have hT_pos : 0 < T := lt_of_le_of_lt (WithTop.coe_nonneg.mpr htb) htb_life.2
  let S_F5 : AppF.Lemma05Statement.Setting (L₁ / ε) :=
    { T := T
      T_pos := hT_pos
      ν := alphaStar
      hν₀ := by norm_num [alphaStar]
      hν₁ := by norm_num [alphaStar]
      h := h
      u := u
      π := π
      A := A
      Z := Z
      positive := hEv.positive
      regularity := hReg7
      stokes := hEv.stokes
      kinematic := hEv.kinematic
      hRed := hRed }
  have cF5 := hF5 hL_pos S_F5
  have hS_pos : 0 < volumePeriod h 0 :=
    volumePeriod_pos hL_pos (cF5.height_jets.slices ⟨0, h0_life⟩ |> fun _ =>
      (cF5.fixedCylinder.heightJets.slices ⟨0, h0_life⟩).continuous)
      (fun z => hEv.positive 0 h0_life z)
  -- Check initial neck gap b' - a < volumePeriod h 0 / 4 and shift origin
  have hInitAlign0 := S08.Prop01ChartBridge.initial_neck_alignment_uncond f hs hRed hEv.initial h0_life
    hInitNeck (hReg.interior 0 h0_Icc) (hReg.uniqueMinimum 0 h0_Icc)
  have hb_gap : b' - a < volumePeriod h 0 / 4 := by
    obtain ⟨hVolPer, _, _, ha_shift, hb_shift, hc_shift, _, _, _, _, _⟩ := hInitAlign0
    have hm : f.labelCentre - f.volumePeriod / 8 < f.labelLeft ∧
        f.labelRight < f.labelCentre + f.volumePeriod / 8 := hInit.label_neck
    rw [← ha_shift, ← hb_shift, ← hc_shift, ← hVolPer] at hm
    linarith only [hm.1, hm.2]
  have hInitNeck_shifted : IsInitialSublevelNeck (labelHeight h Z 0) c (a - volumePeriod h 0 / 4)
      (volumePeriod h 0) a b' :=
    initialSublevelNeck_shift_origin hInitNeck (labelHeight_periodic hRed h0_life) hS_pos hb_gap
  -- Build extended center' on lifespan T and identify physical fields on [0, tb]
  obtain ⟨hCenter_cont, _hm_cont, hm'_cont_life, hm'_pos_life, hm'_deriv, hProv', hC'_eq⟩ :=
    center_extension_and_fields_eq htb S_F5 htb_life cF5 hReg P
      (targets_delta _ _ _ _ _ _ _ _ _) rfl rfl hηp_mem.2 rfl hBounds
  let center' : ℝ → ℝ := fun t => if t ≤ tb then center t else center tb
  have hCenter'_eq : ∀ t ∈ Icc 0 tb, center' t = center t := fun t ht => by
    dsimp only [center']
    split_ifs with h
    · rfl
    · exact absurd ht.2 h
  have hReg' : RegularNeck (Icc 0 tb) (labelHeight h Z) center' a b' :=
    { interior := fun t ht => by rw [hCenter'_eq t ht]; exact hReg.interior t ht
      nondegenerate := fun t ht => by rw [hCenter'_eq t ht]; exact hReg.nondegenerate t ht
      uniqueMinimum := fun t ht s hs hne => by
        rw [hCenter'_eq t ht] at hne ⊢
        exact hReg.uniqueMinimum t ht s hs hne
      decreasing := fun t ht s hs => by
        have h1 : s < center t := by rw [← hCenter'_eq t ht]; exact hs.2
        exact hReg.decreasing t ht s ⟨hs.1, h1⟩
      increasing := fun t ht s hs => by
        have h1 : center t < s := by rw [← hCenter'_eq t ht]; exact hs.1
        exact hReg.increasing t ht s ⟨h1, hs.2⟩ }
  let embS : Icc (0 : ℝ) tb → lifespan S_F5.T := fun t =>
    ⟨t.1, ⟨t.2.1, (WithTop.coe_le_coe.mpr t.2.2).trans_lt htb_life.2⟩⟩
  have hEmbS : Continuous embS := continuous_subtype_val.subtype_mk _
  have hH_jets_tb : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t) :=
    ⟨fun t => by
       have hs := cF5.height_jets.slices (embS t)
       dsimp only [embS, S_F5] at hs
       exact hs,
     fun j hj => by
       have hCont0 := (cF5.height_jets.joint j hj).comp
         ((hEmbS.comp continuous_fst).prodMk continuous_snd)
       dsimp only [Function.comp_def] at hCont0
       have hEq : (fun p : Icc (0 : ℝ) tb × ℝ =>
           iteratedDeriv j (labelHeight S_F5.h S_F5.Z (embS p.1)) p.2) =
           (fun p : Icc (0 : ℝ) tb × ℝ => iteratedDeriv j (labelHeight h Z p.1) p.2) := by
         funext p; dsimp only [embS, S_F5]
       rwa [hEq] at hCont0⟩
  have hE_jets_tb : AppF.JointSpatialJets 8 (fun t : Icc (0 : ℝ) tb => labelError 1 1 h u π Z t) :=
    ⟨fun t => by
       have hs := cF5.error_jets.slices (embS t)
       dsimp only [embS, S_F5] at hs
       exact hs,
     fun j hj => by
       have hCont0 := (cF5.error_jets.joint j hj).comp
         ((hEmbS.comp continuous_fst).prodMk continuous_snd)
       dsimp only [Function.comp_def] at hCont0
       have hEq : (fun p : Icc (0 : ℝ) tb × ℝ =>
           iteratedDeriv j (labelError 1 1 S_F5.h S_F5.u S_F5.π S_F5.Z (embS p.1)) p.2) =
           (fun p : Icc (0 : ℝ) tb × ℝ => iteratedDeriv j (labelError 1 1 h u π Z p.1) p.2) := by
         funext p; dsimp only [embS, S_F5]
       rwa [hEq] at hCont0⟩
  have hTc_cont_tb : ContinuousOn (tension 1 1 h u π) (Icc 0 tb) := by
    have hTc0 : Continuous (fun t : Icc (0 : ℝ) tb => tension 1 1 S_F5.h S_F5.u S_F5.π (embS t)) :=
      cF5.tension_cont.comp hEmbS
    have hEq_fun : (fun t : Icc (0 : ℝ) tb => tension 1 1 S_F5.h S_F5.u S_F5.π (embS t)) =
        (Icc 0 tb).domRestrict (tension 1 1 h u π) := by
      funext t
      dsimp only [Set.domRestrict, embS, S_F5]
    rw [hEq_fun] at hTc0
    exact continuousOn_iff_continuous_domRestrict.mpr hTc0
  -- Collar radius and RegularNeck on [a - r, b' + r]
  obtain ⟨r, hr, hrS, _hr1, _, _, hReg_col'⟩ :=
    S08.Prop01ChartBridge.collar_of_regularNeck htb hS_pos hb_gap hH_jets_tb hReg'
  let S_per := volumePeriod h 0
  let phys := S08.Prop01ChartBridge.physicalChart T h u π Z center' S_per a b' r c ε CF
  let σ := logarithmicTime (minimumHeight h Z center') tb
  have hm'0_eq : minimumHeight h Z center' 0 = m₀ := by
    change labelHeight h Z 0 (center' 0) = H_loc 0 (center 0)
    rw [hCenter'_eq 0 h0_Icc]
  have hl'0_eq : curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center'
      (minimumHeight h Z center') 0 = l₀ := by
    unfold curvatureLength
    rw [hCenter'_eq 0 h0_Icc, hm'0_eq]
    rfl
  have hP_phys_eq : targets ηp phys.εM phys.Lb ζc V xStarTarget ε B K = P := by
    have hEpsM_eq : phys.εM = CF * (m₀ ^ 3 / l₀) ^ 2 := by
      change CF * (minimumHeight h Z center' 0 ^ 3 /
        curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center'
          (minimumHeight h Z center') 0) ^ 2 = _
      rw [hm'0_eq, hl'0_eq]
    have hLb_eq : phys.Lb = heightCoordinate deltaZero (c / m₀) := by
      change heightCoordinate deltaZero (c / minimumHeight h Z center' 0) = _
      rw [hm'0_eq]
    rw [hEpsM_eq, hLb_eq]
  let C' := physicalFields hRed P (targets_delta _ _ _ _ _ _ _ _ _) a b' center'
  have hBounds' : ∀ t ∈ Icc 0 tb, Bounds (· ≤ ·) P C'.toFields t := fun t ht => by
    obtain ⟨hσ_eq, hp_eq, he_eq, hH_eq, ha_eq, hL_eq, hR_eq, hSjet_eq, hXjet_eq, hΛ_eq,
      _hM₀_eq, _hM₁_eq, hModInt_eq⟩ := hC'_eq t ht
    have hB := hBounds t ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · change |C'.toFields.p t| ≤ _; rw [hp_eq, hσ_eq]; exact hB.1.1
      · intro s' _; rw [he_eq]; exact hB.1.2.1 s' (mem_univ _)
      · change S08.BootstrapContinuationScalar.modulationIntegral C'.toFields.M₁ (C'.toFields.σ t) ≤ _
        rw [hModInt_eq]; exact hB.1.2.2.1
      · change C'.toFields.Λhat t ≤ Real.exp (P.γ₀ * C'.toFields.σ t + P.a₀ + 1) * P.Λbar
        rw [hΛ_eq, hσ_eq]; exact hB.1.2.2.2
    · refine ⟨?_, ?_, ?_⟩
      · intro y hy; rw [hL_eq, hR_eq] at hy
        have h1 := hB.2.1.1 y hy; rw [hSjet_eq 1 y]; exact h1
      · intro j hj y hy hCut; rw [hL_eq, hR_eq] at hy
        have h1 := hB.2.1.2.1 j hj y hy hCut; rw [hSjet_eq j y]; exact h1
      · intro j hj z hz; rw [hXjet_eq j z]; exact hB.2.1.2.2 j hj z hz
    · intro j hj s'; rw [ha_eq]; exact hB.2.2.1 j hj s'
    · intro x y
      have hPQ := hB.2.2.2 x y
      change naturalPairQuotient P.ε (9 / 2) (4 * (3 - P.δ) - P.δ / 2) (1 / 2)
        (C'.toFields.H t) (C'.toFields.a t 4) x y ≤ 2 * P.pairTarget
      rw [hH_eq, ha_eq]; exact hPQ
  have hBounds'_phys : ∀ t ∈ Icc 0 tb,
      let P_p := targets ηp phys.εM phys.Lb ζc V xStarTarget ε B K
      let C_p := physicalFields hRed P_p two_lt_deltaZero a b' center'
      Bounds (· ≤ ·) P_p C_p.toFields t := fun t ht => by
    dsimp only
    have hTrans : ∀ {P₁ P₂ : BootstrapContinuationAssembly.Parameters} (hEq : P₁ = P₂)
        (h₁ : 2 < P₁.δ) (h₂ : 2 < P₂.δ),
        Bounds (· ≤ ·) P₂ (physicalFields hRed P₂ h₂ a b' center').toFields t →
        Bounds (· ≤ ·) P₁ (physicalFields hRed P₁ h₁ a b' center').toFields t := by
      rintro P₁ P₂ rfl h₁ h₂ hB0; exact hB0
    exact hTrans hP_phys_eq two_lt_deltaZero (targets_delta _ _ _ _ _ _ _ _ _) (hBounds' t ht)
  -- Derive global minimum, tension ratios, height cap, exterior lower bound on [0, tb]
  have hPos : ∀ t ∈ Icc 0 tb, ∀ x : ℝ, 0 < labelHeight h Z t x := fun t ht x =>
    hEv.positive t ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt htb_life.2⟩ _
  have hGlob0 : let S := volumePeriod h 0
      let H := labelHeight h Z
      let m := fun t => H t (center' t)
      let Tc := tension 1 1 h u π
      AntitoneOn m (Icc 0 tb) ∧
        (∀ t ∈ Icc 0 tb, (∀ s : ℝ, m t ≤ H t s) ∧
          1 ≤ Tc t / m t ∧ Tc t / m t < 3 / 2 ∧ (∀ s : ℝ, 0 < Tc t / H t s ∧ Tc t / H t s < 3 / 2)) ∧
        (∀ t ∈ Icc 0 tb, ∀ s : ℝ, (s : AddCircle S) ∉ ((fun x : ℝ => (x : AddCircle S)) '' Icc a b') →
          c + (5 / 48 : ℝ) * t ≤ H t s) ∧
        (∀ t ∈ Icc 0 tb, ∀ s : ℝ, H t s ≤ c + Bd * L₁ / 2 + 1) := by
    have hInitSlope : ∀ z : ℝ, |deriv (liftCircle (L₁ / ε) (h 0)) z| ≤ Bd * ε := fun z => by
      have hj1 := hInit.jets.2 1 (by decide) (by decide) z
      have h0_exp : AppF.Prop01Model.initialJetExponent (9 / 2) 1 = (1 : ℝ) := by
        simp only [AppF.Prop01Model.initialJetExponent, ite_eq_left (by decide : 1 ≤ 5), Nat.cast_one]
      rw [h0_exp, Real.rpow_one] at hj1
      have hPos0 : 0 ≤ f.val.val.continuousProfile (z : AddCircle (L₁ / ε)) :=
        (f.property (z : AddCircle (L₁ / ε))).le
      have hEnv_le : envelope ε (3 - deltaZero) (liftCircle (L₁ / ε) f.val.val.continuousProfile z) ≤ ε := by
        unfold envelope
        have hω : 0 ≤ 3 - deltaZero := by linarith only [deltaZero_bounds.2]
        have hMin1 : min 1 (liftCircle (L₁ / ε) f.val.val.continuousProfile z) ^ (3 - deltaZero) ≤ 1 := by
          calc min 1 (liftCircle (L₁ / ε) f.val.val.continuousProfile z) ^ (3 - deltaZero)
              ≤ (1 : ℝ) ^ (3 - deltaZero) := Real.rpow_le_rpow
                (le_min zero_le_one hPos0) (min_le_left _ _) hω
            _ = 1 := Real.one_rpow _
        calc ε * min 1 (liftCircle (L₁ / ε) f.val.val.continuousProfile z) ^ (3 - deltaZero)
            ≤ ε * 1 := mul_le_mul_of_nonneg_left hMin1 hε.le
          _ = ε := mul_one _
      have hJet1 : |deriv (liftCircle (L₁ / ε) (h 0)) z| =
          |AppF.Prop01Model.scaledEulerianJet (liftCircle (L₁ / ε) f.val.val.continuousProfile) 1 z| := by
        rw [hEv.initial, AppF.Prop01Model.scaledEulerianJet, Nat.sub_self, pow_zero, one_mul,
          iteratedDeriv_one]
      rw [hJet1]
      exact hj1.le.trans (mul_le_mul_of_nonneg_left hEnv_le hBd.le)
    have hOuter₀ : ∀ z : ℝ, liftCircle (L₁ / ε) (h 0) z < c + Bd * L₁ / 2 + 1 := fun z => by
      rw [hEv.initial]; exact hInit.outer_height z
    have hm₀_lt : labelHeight h Z 0 (center' 0) < stage := by
      rw [hCenter'_eq 0 h0_Icc]
      obtain ⟨_, _, _, _, _, _, hm0_eq, _, _, _, _⟩ := hInitAlign0
      rw [hm0_eq]; exact hInit.stage_height
    have hmc : ContinuousOn (fun t => labelHeight h Z t (center' t)) (Icc 0 tb) :=
      hm'_cont_life.mono (fun _ ht => ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt htb_life.2⟩)
    have hHc : ∀ s' : ℝ, ContinuousOn (fun t => labelHeight h Z t s') (Icc 0 tb) := fun s' =>
      continuousOn_iff_continuous_domRestrict.mpr
        (hH_jets_tb.continuous.comp (continuous_id.prodMk continuous_const))
    have hHd : ∀ s' : ℝ, ∀ t ∈ Icc 0 tb,
        HasDerivWithinAt (fun r => labelHeight h Z r s')
          ((1 / 6 : ℝ) * (1 - (tension 1 1 h u π t - labelError 1 1 h u π Z t s') /
            labelHeight h Z t s')) (Icc 0 tb) t := by
      intro s' t ht
      obtain ⟨φ, ψ, _, _, hEq, hDeriv⟩ := cF5.height_time_jets 0 (Nat.zero_le 8) s' s' le_rfl
      let s₀ : Icc s' s' := ⟨s', le_rfl, le_rfl⟩
      have ht_life : t ∈ lifespan T := ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt htb_life.2⟩
      have hSub : Icc 0 tb ⊆ lifespan T := fun _ hr =>
        ⟨hr.1, (WithTop.coe_le_coe.mpr hr.2).trans_lt htb_life.2⟩
      let eval : C(Icc s' s', ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ s₀
      have hEval : HasDerivWithinAt (fun r => eval (φ r)) (eval (ψ t)) (Icc 0 tb) t :=
        eval.hasFDerivAt.comp_hasDerivWithinAt t ((hDeriv t ht_life).mono hSub)
      have hPhi_eq : EqOn (fun r => labelHeight h Z r s') (fun r => eval (φ r)) (Icc 0 tb) :=
        fun r hr => by
          change labelHeight h Z r s' = (φ r) s₀
          simpa only [iteratedDeriv_zero] using (hEq r (hSub hr) s₀).1.symm
      have hPsi_eq : eval (ψ t) = (1 / 6 : ℝ) * (1 - (tension 1 1 h u π t -
          labelError 1 1 h u π Z t s') / labelHeight h Z t s') := by
        change (ψ t) s₀ = _
        simpa only [iteratedDeriv_zero] using (hEq t ht_life s₀).2
      rw [hPsi_eq] at hEval
      exact hEval.congr hPhi_eq (hPhi_eq ht)
    exact S08.Prop01ChartBridge.global_minimum_tension_height_cap hL₁ hε rfl hc hc₁ hBd.le
      hStage_le hRed htb_life hEv.positive (liftCircle_periodic (h 0))
      ((cF5.fixedCylinder.heightJets.slices ⟨0, h0_life⟩).differentiable (by norm_num))
      hInitSlope hOuter₀ hS_pos hInitNeck hm₀_lt hReg' hmc
      (fun t ht => (hm'_deriv t ht).congr_deriv (by ring)) hHc hHd hProv'
  have hMin : ∀ t ∈ Icc 0 tb, ∀ x : ℝ, labelHeight h Z t (center' t) ≤ labelHeight h Z t x :=
    fun t ht => (hGlob0.2.1 t ht).1
  -- Initial alignment and εM ≤ gammaC
  have hInitPhys := S08.Prop01ChartBridge.initialHypotheses_physicalChart_uncond
    (L₁ := L₁) (S_per := S_per) (a := a) (b' := b') (r := r)
    f hs hc hCF_pos.le hε e hInit hRed hEv.initial htb_life rfl hS_pos hInitNeck_shifted hReg'
    hm'_cont_life hm'_pos_life (fun _ _ => rfl) hr hrS hH_jets_tb hPos hMin hReg_col'
  have hTail_init : S06.Prop01.neckParameter phys 0 *
      S06.Prop01Tension.labelBracket phys.Lb ^ ((3 - deltaZero) / deltaZero) ≤ C_lam * ε :=
    hInitPhys.2.2.2.2.2.2.2.2.2
  have hClock' := S08.Prop01ChartBridge.inverseMinimumClock_deriv_on_prefix htb_life hm'_cont_life
    hm'_pos_life
  have hCol := S08.Prop01ChartBridge.collar_neck_identities htb hS_pos hb_gap hr hrS hH_jets_tb
    hPos hMin (fun _ _ => rfl) hReg' hReg_col'
  have hNeck0_le : S06.Prop01.neckParameter phys 0 ≤ C_lam * ε := by
    have hBr : 1 ≤ S06.Prop01Tension.labelBracket phys.Lb := by
      change 1 ≤ Real.sqrt (1 + phys.Lb ^ 2)
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + phys.Lb ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have hExp_nn : 0 ≤ (3 - deltaZero) / deltaZero := by
      have hd1 := deltaZero_bounds.1
      have hd2 := deltaZero_bounds.2
      norm_num at hd1 hd2
      exact div_nonneg (by linarith) (by linarith)
    have hPow_ge : 1 ≤ S06.Prop01Tension.labelBracket phys.Lb ^ ((3 - deltaZero) / deltaZero) :=
      Real.one_le_rpow hBr hExp_nn
    have hN0_nn : 0 ≤ S06.Prop01.neckParameter phys 0 := by
      have hτ0 := hClock'.2.2.2.2.2.2.2.1
      change 0 ≤ minimumHeight h Z center' (inverseMinimumClock T (minimumHeight h Z center') 0) ^ 3 /
        curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center'
          (minimumHeight h Z center') (inverseMinimumClock T (minimumHeight h Z center') 0)
      rw [hτ0]
      exact div_nonneg (pow_nonneg (hCol.2.2.2.1 0 h0_Icc).1.le 3) (hCol.2.2.2.1 0 h0_Icc).2.le
    exact (le_mul_of_one_le_right hN0_nn hPow_ge).trans hTail_init
  have hEpsM_le_sq : phys.εM ≤ CF * (C_lam * ε) ^ 2 := by
    have hτ0 := hClock'.2.2.2.2.2.2.2.1
    have hN0_eq : S06.Prop01.neckParameter phys 0 = phys.m 0 ^ 3 / phys.l 0 := rfl
    have hN0_nn : 0 ≤ S06.Prop01.neckParameter phys 0 := by
      change 0 ≤ minimumHeight h Z center' (inverseMinimumClock T (minimumHeight h Z center') 0) ^ 3 /
        curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center'
          (minimumHeight h Z center') (inverseMinimumClock T (minimumHeight h Z center') 0)
      rw [hτ0]
      exact div_nonneg (pow_nonneg (hCol.2.2.2.1 0 h0_Icc).1.le 3) (hCol.2.2.2.1 0 h0_Icc).2.le
    have hEpsM_eq : phys.εM = CF * S06.Prop01.neckParameter phys 0 ^ 2 := by
      change CF * (minimumHeight h Z center' 0 ^ 3 /
        curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center'
          (minimumHeight h Z center') 0) ^ 2 =
        CF * (minimumHeight h Z center' (inverseMinimumClock T (minimumHeight h Z center') 0) ^ 3 /
        curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center'
          (minimumHeight h Z center') (inverseMinimumClock T (minimumHeight h Z center') 0)) ^ 2
      rw [hτ0]
    rw [hEpsM_eq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN0_nn hNeck0_le 2) hCF_pos.le
  have hCF_C_lam_le : CF * (C_lam * ε) ^ 2 ≤ (1 / 40) * (2 * gammaC) := by
    calc CF * (C_lam * ε) ^ 2 = (CF * C_lam ^ 2) * ε ^ (2 : ℕ) := by ring
      _ ≤ (1 / 40) * (2 * gammaC) :=
        rpow_le_of_sq_le (by positivity) (mul_pos (by norm_num) (mul_pos (by norm_num) gammaC_pos))
          hε.le hε_s2a_le
  have hSmallκ : phys.εM ≤ 2 * gammaC / 2 := by
    have : phys.εM ≤ (1 / 40) * (2 * gammaC) := hEpsM_le_sq.trans hCF_C_lam_le
    linarith only [this, gammaC_pos]
  -- Neck scale bounds + F.2 / F.4 closure estimates
  have hScalePkg := neck_scale_bounds_on_prefix hL₁ hε htb hc hs hCF_pos.le hS_pos hb_gap hr hrS
    hηp_mem.2 f e hInit hRed hEv.initial htb_life rfl center' hSmallκ hInitNeck_shifted
    hm'_cont_life hm'_pos_life (fun _ _ => rfl) hH_jets_tb hE_jets_tb hTc_cont_tb hPos hMin
    hReg' hReg_col' cF5.height_time_jets hBounds'_phys
  have hPref := hScalePkg.2.2.2.2.2.1
  have hScaleLow := hScalePkg.2.2.2.2.2.2.1
  have hScaleUp := hScalePkg.2.2.2.2.2.2.2.1
  have hNeckDecay := hScalePkg.2.2.2.2.2.2.2.2
  have hF2F4 := f2_and_f4_closure_on_prefix hL₁ hε hε_F2_le htb hc hc₁ hBd.le hCLambda hStage_le
    hζc.1 hK_pos.le hCσ hC₄ hs hCF_pos.le hS_pos hb_gap hr hrS hηp_mem.2 hShapeChart hNeckEst hF2
    (fun {L'} hL' S' hS' => hF4_concl hL' S' (hS'.trans hε_F4_le))
    f e hInit hEv hRed htb_life rfl center' hSmallκ hInitNeck_shifted hm'_cont_life hm'_pos_life
    (fun _ _ => rfl) hH_jets_tb hE_jets_tb cF5.fixedCylinder.heightJets hTc_cont_tb hPos hMin
    hReg' hReg_col' cF5.height_time_jets hBounds'_phys hm'_deriv
  have hEnv := hF2F4.1
  have hTensWrap := hF2F4.2.1
  have hAnti := hF2F4.2.2.1
  have hF4_all := hF2F4.2.2.2
  have hSlope_bd : ∀ t ∈ Icc 0 tb, ∀ y ∈ Icc
      (AppF.Lemma05BootstrapNeck.signedLeft deltaZero (labelHeight h Z) center'
        (minimumHeight h Z center') a t)
      (AppF.Lemma05BootstrapNeck.signedRight deltaZero (labelHeight h Z) center'
        (minimumHeight h Z center') b' t),
      1 / 4 ≤ deriv (AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero (labelHeight h Z)
        center' (minimumHeight h Z center')
        (curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center'
          (minimumHeight h Z center')) (a - r) (b' + r) t) y ∧
      deriv (AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero (labelHeight h Z) center'
        (minimumHeight h Z center')
        (curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center'
          (minimumHeight h Z center')) (a - r) (b' + r) t) y ≤ 4 := by
    intro t ht y hy
    have hOrd := hCol.2.2.2.2.2.2.2.2.1 t ht
    have hJets_col := hCol.2.2.2.2.2.2.2.1
    have hInt : y ∈ Ioo
        (AppF.Lemma05BootstrapNeck.signedLeft deltaZero (labelHeight h Z) center'
          (minimumHeight h Z center') (a - r) t)
        (AppF.Lemma05BootstrapNeck.signedRight deltaZero (labelHeight h Z) center'
          (minimumHeight h Z center') (b' + r) t) :=
      ⟨lt_of_lt_of_le hOrd.1 hy.1, lt_of_le_of_lt hy.2 hOrd.2.2.2⟩
    have hRaw_eq : EqOn
        (AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero (labelHeight h Z) center'
          (minimumHeight h Z center') a b' t)
        (AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero (labelHeight h Z) center'
          (minimumHeight h Z center') (a - r) (b' + r) t)
        (Icc (AppF.Lemma05BootstrapNeck.signedLeft deltaZero (labelHeight h Z) center'
          (minimumHeight h Z center') a t)
          (AppF.Lemma05BootstrapNeck.signedRight deltaZero (labelHeight h Z) center'
            (minimumHeight h Z center') b' t)) :=
      fun z hz => (hCol.2.2.2.2.2.2.2.2.2.1 t ht z hz).2.2.2.1.symm
    have hNorm_eq : EqOn
        (AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero (labelHeight h Z) center'
          (minimumHeight h Z center') (curvatureLength deltaZero two_lt_deltaZero
            (labelHeight h Z) center' (minimumHeight h Z center')) a b' t)
        (AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero (labelHeight h Z) center'
          (minimumHeight h Z center') (curvatureLength deltaZero two_lt_deltaZero
            (labelHeight h Z) center' (minimumHeight h Z center')) (a - r) (b' + r) t)
        (Icc (AppF.Lemma05BootstrapNeck.signedLeft deltaZero (labelHeight h Z) center'
          (minimumHeight h Z center') a t)
          (AppF.Lemma05BootstrapNeck.signedRight deltaZero (labelHeight h Z) center'
            (minimumHeight h Z center') b' t)) := by
      intro z hz
      dsimp only [AppF.Lemma05BootstrapNeck.normalizedNeckInverse]
      rw [hRaw_eq hz]
    have hS_cd : ContDiffAt ℝ 4
        (AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero (labelHeight h Z) center'
          (minimumHeight h Z center') (curvatureLength deltaZero two_lt_deltaZero
            (labelHeight h Z) center' (minimumHeight h Z center')) (a - r) (b' + r) t) y :=
      (hJets_col.rawContDiff t ht |>.sub contDiffOn_const |>.div_const _).contDiffAt
        (Icc_mem_nhds hInt.1 hInt.2)
    have hUd : UniqueDiffOn ℝ
        (Icc (AppF.Lemma05BootstrapNeck.signedLeft deltaZero (labelHeight h Z) center'
          (minimumHeight h Z center') a t)
          (AppF.Lemma05BootstrapNeck.signedRight deltaZero (labelHeight h Z) center'
            (minimumHeight h Z center') b' t)) :=
      uniqueDiffOn_Icc (hOrd.2.1.trans hOrd.2.2.1)
    have hS1_congr :
        iteratedDerivWithin 1
          (AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero (labelHeight h Z) center'
            (minimumHeight h Z center') (curvatureLength deltaZero two_lt_deltaZero
              (labelHeight h Z) center' (minimumHeight h Z center')) a b' t)
          (Icc (AppF.Lemma05BootstrapNeck.signedLeft deltaZero (labelHeight h Z) center'
            (minimumHeight h Z center') a t)
            (AppF.Lemma05BootstrapNeck.signedRight deltaZero (labelHeight h Z) center'
              (minimumHeight h Z center') b' t)) y =
        iteratedDerivWithin 1
          (AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero (labelHeight h Z) center'
            (minimumHeight h Z center') (curvatureLength deltaZero two_lt_deltaZero
              (labelHeight h Z) center' (minimumHeight h Z center')) (a - r) (b' + r) t)
          (Icc (AppF.Lemma05BootstrapNeck.signedLeft deltaZero (labelHeight h Z) center'
            (minimumHeight h Z center') a t)
            (AppF.Lemma05BootstrapNeck.signedRight deltaZero (labelHeight h Z) center'
              (minimumHeight h Z center') b' t)) y :=
      iteratedDerivWithin_congr hNorm_eq hy
    have hS1_deriv :
        iteratedDerivWithin 1
          (AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero (labelHeight h Z) center'
            (minimumHeight h Z center') (curvatureLength deltaZero two_lt_deltaZero
              (labelHeight h Z) center' (minimumHeight h Z center')) (a - r) (b' + r) t)
          (Icc (AppF.Lemma05BootstrapNeck.signedLeft deltaZero (labelHeight h Z) center'
            (minimumHeight h Z center') a t)
            (AppF.Lemma05BootstrapNeck.signedRight deltaZero (labelHeight h Z) center'
              (minimumHeight h Z center') b' t)) y =
        iteratedDeriv 1
          (AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero (labelHeight h Z) center'
            (minimumHeight h Z center') (curvatureLength deltaZero two_lt_deltaZero
              (labelHeight h Z) center' (minimumHeight h Z center')) (a - r) (b' + r) t) y :=
      iteratedDerivWithin_eq_iteratedDeriv hUd (hS_cd.of_le (by norm_num)) hy
    have hS1_eq : C'.toFields.Sjet 1 (t, y) =
        deriv (AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero (labelHeight h Z) center'
          (minimumHeight h Z center') (curvatureLength deltaZero two_lt_deltaZero
            (labelHeight h Z) center' (minimumHeight h Z center')) (a - r) (b' + r) t) y := by
      change AppF.Lemma05BootstrapNeck.signedInverseJet deltaZero (labelHeight h Z) center'
        (minimumHeight h Z center') (curvatureLength deltaZero two_lt_deltaZero
          (labelHeight h Z) center' (minimumHeight h Z center')) a b' 1 (t, y) = _
      dsimp only [AppF.Lemma05BootstrapNeck.signedInverseJet]
      rw [hS1_congr, hS1_deriv, iteratedDeriv_one]
    have hSlope := (hBounds' t ht).2.1.1 y hy
    rwa [hS1_eq] at hSlope
  -- Build S06.Prop01.Hypotheses with B_s06'
  have hS06 : ∀ u ∈ Icc 0 σ, S06.Prop01.Hypotheses phys u B_s06' (1 / 2) (1 / 4) 4 := by
    have hExt_lower : ∀ t ∈ Icc 0 tb, ∀ s' ∈ Icc (a - S_per / 4) (a - S_per / 4 + S_per) \ Icc a b',
        c ≤ labelHeight h Z t s' := by
      intro t ht s' hs'
      have hs'_not : (s' : AddCircle S_per) ∉ ((fun x : ℝ => (x : AddCircle S_per)) '' Icc a b') := by
        rintro ⟨x, hx, hx_eq⟩
        obtain ⟨m_int, hm_int⟩ := QuotientAddGroup.eq.mp hx_eq.symm
        have hm' : -s' + x = m_int • S_per := hm_int.symm
        by_cases hm0 : m_int = 0
        · rw [hm0, zero_zsmul] at hm'
          have : s' = x := by linarith only [hm']
          exact hs'.2 (this ▸ hx)
        · rcases lt_or_gt_of_ne hm0 with hm_neg | hm_pos
          · have hk_le : (m_int : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm_neg
            have h1 : -s' + x = (m_int : ℝ) * S_per := by rw [hm', zsmul_eq_mul]
            have hMul : (m_int : ℝ) * S_per ≤ -1 * S_per := mul_le_mul_of_nonneg_right hk_le hS_pos.le
            linarith only [h1, hMul, hs'.1.2, hx.1, hS_pos]
          · have hk_ge : (1 : ℝ) ≤ (m_int : ℝ) := by exact_mod_cast hm_pos
            have h1 : -s' + x = (m_int : ℝ) * S_per := by rw [hm', zsmul_eq_mul]
            have hMul : 1 * S_per ≤ (m_int : ℝ) * S_per := mul_le_mul_of_nonneg_right hk_ge hS_pos.le
            linarith only [h1, hMul, hs'.1.1, hx.2, hb_gap, hS_pos]
      have hG := (hTensWrap t ht).2.2.2 s' hs'_not
      linarith only [hG, mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 48) ht.1]
    have hm0_lt_c : minimumHeight h Z center' 0 < c := by
      have hm0_eq' : minimumHeight h Z center' 0 = f.val.minHeight := by
        rw [hm'0_eq]
        obtain ⟨_, _, _, _, _, _, hm0_e, _, _, _, _⟩ := hInitAlign0
        exact hm0_e
      rw [hm0_eq']
      have hStage_lt := hInit.stage_height
      have hChi : Similarity.chiMin deltaZero ≤ 1 := by
        unfold Similarity.chiMin
        exact div_le_one_of_le₀ (by linarith only [two_lt_deltaZero])
          (by linarith only [two_lt_deltaZero])
      have : stage ≤ c / 4 := hStage_le.trans (div_le_div_of_nonneg_right
        (mul_le_of_le_one_left hc.le hChi) (by norm_num))
      linarith only [hStage_lt, this, hc]
    have hLh_ge : 1 ≤ heightCoordinate deltaZero (c / minimumHeight h Z center' 0) := by
      have hm0_eq' : minimumHeight h Z center' 0 = f.val.minHeight := by
        rw [hm'0_eq]
        obtain ⟨_, _, _, _, _, _, hm0_e, _, _, _, _⟩ := hInitAlign0
        exact hm0_e
      rw [hm0_eq']
      have hL := hInit.lower_endpoint
      have h8 : (8 : ℝ) < heightCoordinate deltaZero (c / f.val.minHeight) :=
        lt_of_le_of_lt (le_max_right _ _) hL
      linarith only [h8]
    have hCore_dom := S08.Prop01ChartBridge.physicalChart_core_in_domain
      (h := h) (u' := u) (π := π) (Z := Z) (r := r) (c := c) (CF := CF) hL₁ hε htb hS_pos
      hb_gap htb_life center' hm'_cont_life hm'_pos_life hH_jets_tb hPos hReg' hExt_lower hAnti
      hm0_lt_c hLh_ge
    have hPair_bd : ∀ t ∈ Icc 0 tb, ∀ x y : ℝ,
        |labelJet h Z t 4 x - labelJet h Z t 4 y| ≤
          2 * K * AppE.Lemma01PairQuotient.pairScale ε (9 / 2) Prop01Bootstrap.pairExponent
            (1 / 2) (labelHeight h Z t x) (labelHeight h Z t y)
            (dist (x : AddCircle S_per) (y : AddCircle S_per)) := by
      intro t ht x y
      have ht_life : t ∈ lifespan T := ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt htb_life.2⟩
      have hPosC : ∀ s' : AddCircle (volumePeriod h 0), 0 < C'.toFields.H t s' := fun s' => by
        induction s' using Quotient.inductionOn with
        | _ r' =>
          change 0 < circleField (labelHeight h Z) (fun _ hv => labelHeight_periodic hRed hv) t
            (r' : AddCircle (volumePeriod h 0))
          rw [circleField_coe _ _ ht_life]
          exact hPos t ht r'
      have hPQ := (forall_naturalPairQuotient_le_iff (X := AddCircle (volumePeriod h 0)) hε
        (by norm_num : (0 : ℝ) < 1 / 2) hPosC
        (by change 0 ≤ 2 * K; linarith only [hK_pos])).mp
        (hBounds' t ht).2.2.2 (x : AddCircle (volumePeriod h 0)) (y : AddCircle (volumePeriod h 0))
      change |circleField (fun v => labelJet h Z v 4) (fun _ hv => labelJet_periodic hRed hv 4) t
          (x : AddCircle (volumePeriod h 0)) -
        circleField (fun v => labelJet h Z v 4) (fun _ hv => labelJet_periodic hRed hv 4) t
          (y : AddCircle (volumePeriod h 0))| ≤ _ at hPQ
      rw [circleField_coe _ _ ht_life, circleField_coe _ _ ht_life] at hPQ
      change _ ≤ 2 * K * AppE.Lemma01PairQuotient.pairScale ε (9 / 2)
        (4 * (3 - P.δ) - P.δ / 2) (1 / 2)
        (circleField (labelHeight h Z) _ t (x : AddCircle (volumePeriod h 0)))
        (circleField (labelHeight h Z) _ t (y : AddCircle (volumePeriod h 0)))
        (dist (x : AddCircle (volumePeriod h 0)) (y : AddCircle (volumePeriod h 0))) at hPQ
      rw [circleField_coe _ _ ht_life, circleField_coe _ _ ht_life] at hPQ
      refine hPQ.trans_eq ?_
      have hDelta : 4 * (3 - P.δ) - P.δ / 2 = Prop01Bootstrap.pairExponent := by
        change 4 * (3 - deltaZero) - deltaZero / 2 = 4 * (3 - deltaZero) - deltaZero * (1 / 2)
        ring
      rw [hDelta]
    have hNeck_le_one : ∀ u' ∈ Icc 0 σ, S06.Prop01.neckParameter phys u' ≤ 1 := by
      intro u' hu'
      have hDec := hNeckDecay u' hu'
      have hExp_le : Real.exp (-gammaC * u') ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr gammaC_pos.le) hu'.1)
      have hBneck_le : e45 * ε ≤ 1 := by
        calc e45 * ε ≤ e45 * ε_c1 := mul_le_mul_of_nonneg_left hε_c1_le he45_pos.le
          _ = 1 := mul_one_div_cancel he45_pos.ne'
      calc S06.Prop01.neckParameter phys u'
          ≤ e45 * ε * Real.exp (-gammaC * u') := by
            simpa only [e45, C_lam, mul_assoc] using hDec
        _ ≤ 1 * 1 := mul_le_mul hBneck_le hExp_le (Real.exp_pos _).le zero_le_one
        _ = 1 := mul_one _
    have hR_jets_tb : AppF.JointSpatialJets 8
        (fun t : Icc (0 : ℝ) tb => labelRemainder h u π Z t) :=
      ⟨fun t => by
         have hs := cF5.remainder_jets.slices (embS t)
         dsimp only [embS, S_F5] at hs
         exact hs,
       fun j hj => by
         have hCont0 := (cF5.remainder_jets.joint j hj).comp
           ((hEmbS.comp continuous_fst).prodMk continuous_snd)
         dsimp only [Function.comp_def] at hCont0
         have hEq : (fun p : Icc (0 : ℝ) tb × ℝ =>
             iteratedDeriv j (labelRemainder S_F5.h S_F5.u S_F5.π S_F5.Z (embS p.1)) p.2) =
             (fun p : Icc (0 : ℝ) tb × ℝ => iteratedDeriv j (labelRemainder h u π Z p.1) p.2) := by
           funext p; dsimp only [embS, S_F5]
         rwa [hEq] at hCont0⟩
    exact S08.Prop01ChartBridge.s06Hypotheses_of_closure hL₁ hε htb hc hS_pos hb_gap hr hrS
      (zero_le_one.trans hC₅) hCR0.le hΨR.le hCσ_pos.le hcLowEff hK_pos.le
      (hBs06_forc.trans (le_max_right 1 B_s06)) (hBs06_rem.trans (le_max_right 1 B_s06))
      (hBs06_pt.trans (le_max_right 1 B_s06))
      (fun hConv hSub hCd hGe hPt hJetP hHold x hx y hy =>
        (hBs06_hold hConv hSub hCd hGe hPt hJetP hHold x hx y hy).trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 B_s06) (Real.rpow_nonneg (abs_nonneg _) _)))
      hRed cF5.fixedCylinder htb_life rfl center' hm'_cont_life hm'_pos_life (fun _ _ => rfl)
      hH_jets_tb hE_jets_tb hR_jets_tb
      hPos hMin hReg' hReg_col' hSlope_bd hExt_lower hCore_dom
      (fun t ht => ⟨(hTensWrap t ht).1, (hTensWrap t ht).2.1.1,
        le_trans (hTensWrap t ht).2.1.2.le (by norm_num)⟩)
      (fun t ht => (hF4_all t ht).1) hPair_bd hNeck_le_one hScaleLow
  -- Forcing budgets + ScalarImprovement on [0, tb]
  have hForc_decay : ∀ u' ∈ Icc 0 σ, S08.BootstrapForcingPrefix.ForcingBounds phys CF_decay ε u' := by
    have hPerLen := (S08.Prop01ChartBridge.physicalChart_period_relations
      (a := a) (b' := b') (r := r) (c := c) (CF := CF)
      hL₁ hε htb hS_pos hRed cF5.fixedCylinder htb_life rfl center' hm'_cont_life hm'_pos_life
      hH_jets_tb hE_jets_tb hPos).1
    have hLb_nn : 0 ≤ phys.Lb := by
      have := hInitPhys.1
      change 0 ≤ heightCoordinate deltaZero (c / minimumHeight h Z center' 0)
      have hm0_eq' : minimumHeight h Z center' 0 = f.val.minHeight := by
        rw [hm'0_eq]
        obtain ⟨_, _, _, _, _, _, hm0_e, _, _, _, _⟩ := hInitAlign0
        exact hm0_e
      rw [hm0_eq']
      have h8 : (8 : ℝ) < heightCoordinate deltaZero (c / f.val.minHeight) :=
        lt_of_le_of_lt (le_max_right _ _) hInit.lower_endpoint
      linarith only [h8]
    have hCap_u : ∀ u' ∈ Icc 0 σ, ∀ s' ∈ phys.periodSet, phys.H u' s' ≤ Hout := by
      intro u' hu' s' _
      exact (hTensWrap (inverseMinimumClock T (minimumHeight h Z center') u')
        (hClock'.2.2.2.2.1 hu')).2.2.1 s'
    have hBulk_u : ∀ u' ∈ Icc 0 σ, ∀ s' ∈ phys.periodSet,
        |phys.E u' s' / phys.H u' s'| ≤ (3 * CR0 * Cσ ^ 2) * ε ^ 2 := by
      intro u' hu' s' _
      have ht := hClock'.2.2.2.2.1 hu'
      exact S08.Prop01ChartBridge.exterior_forcing_budget_of_pointClosure hCR0.le hCσ_pos.le hε.le
        (hPos _ ht) (hF4_all _ ht).1.2.1 (hTensWrap _ ht).1 s'
    exact (hDecayingBudgets phys hPref weight_spec.1 hηp_mem.2 hε hSmallκ rfl hLb_nn hS06
      hTail_init hPerLen hCap_u hBulk_u).1
  have hChartImp := S08.Prop01ChartBridge.chartHypotheses_physicalChart
    (u' := u) (π := π) (c := c) (CF := CF) hL₁ hε htb hc hS_pos hb_gap hr hrS hRed
    cF5.fixedCylinder htb_life rfl center' hm'_cont_life hm'_pos_life (fun _ _ => rfl)
    hH_jets_tb hE_jets_tb hTc_cont_tb hPos hMin hReg' hReg_col' cF5.height_time_jets
    hSlope_bd
    (fun t ht s' hs' => by
      have hs'_not : (s' : AddCircle S_per) ∉ ((fun x : ℝ => (x : AddCircle S_per)) '' Icc a b') := by
        rintro ⟨x, hx, hx_eq⟩
        obtain ⟨m_int, hm_int⟩ := QuotientAddGroup.eq.mp hx_eq.symm
        have hm' : -s' + x = m_int • S_per := hm_int.symm
        by_cases hm0 : m_int = 0
        · rw [hm0, zero_zsmul] at hm'
          exact hs'.2 ((by linarith only [hm'] : s' = x) ▸ hx)
        · rcases lt_or_gt_of_ne hm0 with hm_neg | hm_pos
          · have hk_le : (m_int : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm_neg
            have h1 : -s' + x = (m_int : ℝ) * S_per := by rw [hm', zsmul_eq_mul]
            have hMul : (m_int : ℝ) * S_per ≤ -1 * S_per := mul_le_mul_of_nonneg_right hk_le hS_pos.le
            linarith only [h1, hMul, hs'.1.2, hx.1, hS_pos]
          · have hk_ge : (1 : ℝ) ≤ (m_int : ℝ) := by exact_mod_cast hm_pos
            have h1 : -s' + x = (m_int : ℝ) * S_per := by rw [hm', zsmul_eq_mul]
            have hMul : 1 * S_per ≤ (m_int : ℝ) * S_per := mul_le_mul_of_nonneg_right hk_ge hS_pos.le
            linarith only [h1, hMul, hs'.1.1, hx.2, hb_gap, hS_pos]
      have hG := (hTensWrap t ht).2.2.2 s' hs'_not
      linarith only [hG, mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 48) ht.1])
  have hEpsM_phys : phys.εM = CF * S06.Prop01.neckParameter phys 0 ^ 2 := by
    change CF * (minimumHeight h Z center' 0 ^ 3 /
      curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center'
        (minimumHeight h Z center') 0) ^ 2 =
      CF * (minimumHeight h Z center' (inverseMinimumClock T (minimumHeight h Z center') 0) ^ 3 /
      curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center'
        (minimumHeight h Z center') (inverseMinimumClock T (minimumHeight h Z center') 0)) ^ 2
    rw [hClock'.2.2.2.2.2.2.2.1]
  have hEpsI_phys : phys.εI = CF * ε * S06.Prop01.neckParameter phys 0 := by
    change CF * ε * (minimumHeight h Z center' 0 ^ 3 /
      curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center'
        (minimumHeight h Z center') 0) =
      CF * ε * (minimumHeight h Z center' (inverseMinimumClock T (minimumHeight h Z center') 0) ^ 3 /
      curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center'
        (minimumHeight h Z center') (inverseMinimumClock T (minimumHeight h Z center') 0))
    rw [hClock'.2.2.2.2.2.2.2.1]
  have hScalarPkg := S08.Prop01ChartBridge.scalar_improvement_physicalFields
    (L₁ := L₁) (ε := ε) (tb := tb) (S_per := S_per) (a := a) (b' := b') (r := r) (c := c)
    (CF_min := CF_decay) (CF := CF) (ηp := ηp) (ζc := ζc) (V := V) (xStar := xStarTarget)
    (B := B) (K := K) hRed htb_life center' hm'_cont_life hm'_pos_life (fun _ _ => rfl)
    hH_jets_tb hPos hMin hReg' htb hS_pos hb_gap hr hrS hReg_col' hε.le hCF_decay_le
    hInitPhys.2.2.2.2.2.2.1 hForc_decay hChartImp
    (fun hF_cf hCh => hScalarStep phys hInitPhys.2.2.2.2.2.1 hPref hF_cf hEpsM_phys hEpsM_phys
      hEpsI_phys hSmallκ hInitPhys.2.2.2.2.2.2.1 hInitPhys.2.2.2.2.2.2.2.2.1 hCh)
  have hChartHyp := hScalarPkg.1
  have hScalarImp' : ∀ t ∈ Icc 0 tb, ScalarImprovement P C'.toFields C'.M₀ C'.physicalM₁ t := fun t ht => by
    have hTrans : ∀ {P₁ P₂ : BootstrapContinuationAssembly.Parameters} (hEq : P₁ = P₂)
        (h₁ : 2 < P₁.δ) (h₂ : 2 < P₂.δ),
        ScalarImprovement P₁ (physicalFields hRed P₁ h₁ a b' center').toFields
          (physicalFields hRed P₁ h₁ a b' center').M₀
          (physicalFields hRed P₁ h₁ a b' center').physicalM₁ t →
        ScalarImprovement P₂ (physicalFields hRed P₂ h₂ a b' center').toFields
          (physicalFields hRed P₂ h₂ a b' center').M₀
          (physicalFields hRed P₂ h₂ a b' center').physicalM₁ t := by
      rintro P₁ P₂ rfl h₁ h₂ hS0; exact hS0
    exact hTrans hP_phys_eq two_lt_deltaZero (targets_delta _ _ _ _ _ _ _ _ _) (hScalarPkg.2.2 t ht)
  -- Core X^(3), X^(4) improvement
  have hCoreForc : ∀ u' ∈ Icc 0 σ, ∀ j : ℕ, j = 3 ∨ j = 4 → ∀ ζ ∈ Icc (-1 / 16 : ℝ) (1 / 16),
      |iteratedDeriv j (fun z => phys.E u' (phys.centre u' + phys.l u' * z) /
        phys.H u' (phys.centre u' + phys.l u' * z)) ζ| ≤
        K_core * S06.Prop01.neckParameter phys u' ^ (1 / 2 : ℝ) := by
    refine core_forcing_uniform_of_s06 hL₁ hε.le hL_pos htb hS_pos hb_gap hr hrS hcLowEff hRed
      htb_life center' hm'_cont_life hm'_pos_life (fun _ _ => rfl) hH_jets_tb hE_jets_tb
      cF5.remainder_jets cF5.fixedCylinder.heightJets hPos hMin hReg' hReg_col'
      (fun hm' hl' hN' hε' hTc' hSL' hg' hH' hE' hR' hPos' hZ' hRem' ha' hClos' hX' hXj' =>
        hCoreForcStep hm' hl' hN' hε' hTc' hSL' hg' hH' hE' hR' hPos' hZ' hRem' ha' hClos' hX' hXj')
      hS06 (fun u' hu' => by
        have hDec := hNeckDecay u' hu'
        have hExp_le : Real.exp (-gammaC * u') ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr gammaC_pos.le) hu'.1)
        have hBneck_le : e45 * ε ≤ 1 := by
          calc e45 * ε ≤ e45 * ε_c1 := mul_le_mul_of_nonneg_left hε_c1_le he45_pos.le
            _ = 1 := mul_one_div_cancel he45_pos.ne'
        calc S06.Prop01.neckParameter phys u'
            ≤ e45 * ε * Real.exp (-gammaC * u') := by
              simpa only [e45, C_lam, mul_assoc] using hDec
          _ ≤ 1 * 1 := mul_le_mul hBneck_le hExp_le (Real.exp_pos _).le zero_le_one
          _ = 1 := mul_one _)
      hScaleLow (fun t ht => (hTensWrap t ht).2.1) (fun t ht => (hF4_all t ht).1)
  have hEps1 : Real.exp (4 / 5) * C_lam * ε ≤ 1 := by
    calc e45 * ε ≤ e45 * ε_c1 := mul_le_mul_of_nonneg_left hε_c1_le he45_pos.le
      _ = 1 := mul_one_div_cancel he45_pos.ne'
  have hEps2 : B_s06' * (Real.exp (4 / 5) * C_lam * ε) ^ 2 + 4 * CF * (C_lam * ε) ^ 2 ≤ 1 / 4 := by
    calc B_s06' * (e45 * ε) ^ 2 + 4 * CF * (C_lam * ε) ^ 2
        = (B_s06' * e45 ^ 2 + 4 * CF * C_lam ^ 2) * ε ^ (2 : ℕ) := by ring
      _ ≤ 1 / 4 := rpow_le_of_sq_le (by positivity) (by norm_num) hε.le hε_c2_le
  have hEps3 : CF * (C_lam * ε) ^ 2 ≤ ζc / 4 := by
    calc CF * (C_lam * ε) ^ 2 = (CF * C_lam ^ 2) * ε ^ (2 : ℕ) := by ring
      _ ≤ ζc / 4 := rpow_le_of_sq_le (by positivity) (by linarith only [hζc.1]) hε.le hε_c3_le
  have hEps4 : K_core * (Real.exp (4 / 5) * C_lam * ε) ^ (1 / 2 : ℝ) ≤ xStarTarget / 4 :=
    half_power_le_of_le_sq hKcore_nn he45_pos (by positivity) hε.le hε_c4_le
  have hCoreX_phys : ∀ t ∈ Icc 0 tb, ∀ j ∈ Icc 3 4, ∀ z ∈ Icc (-ζc) ζc,
      |(physicalFields hRed (targets ηp phys.εM phys.Lb ζc V xStarTarget ε B K)
        two_lt_deltaZero a b' center').toFields.Xjet j (t, z)| ≤ xStarTarget :=
    hCoreImp hL₁ hε htb hc hs hS_pos hb_gap hr hrS hζc.1 hζc_core hBs06'_nn
      hKcore_nn hCF_pos.le hηp_mem.1.le hηp_mem.2 hEps1 hEps2 hEps3 hEps4 hInit hRed hEv.initial
      htb_life center' hInitNeck_shifted hm'_cont_life hm'_pos_life (fun _ _ => rfl)
      hH_jets_tb hE_jets_tb hPos hMin hReg' hReg_col' cF5.height_time_jets
      (fun t ht => ⟨(hTensWrap t ht).1, (hTensWrap t ht).2.1.1, le_trans (hTensWrap t ht).2.1.2.le (by norm_num)⟩)
      hPref hSmallκ hTail_init hChartHyp hS06 hCoreForc hScalarPkg.2.2 hBounds'_phys
  have hCoreX' : ∀ t ∈ Icc 0 tb, ∀ j ∈ Icc 3 4, ∀ z ∈ Icc (-ζc) ζc,
      |C'.toFields.Xjet j (t, z)| ≤ xStarTarget := by
    intro t ht j hj z hz
    have h1 := hCoreX_phys t ht j hj z hz
    have hTrans : ∀ {P₁ P₂ : BootstrapContinuationAssembly.Parameters} (hEq : P₁ = P₂)
        (h₁ : 2 < P₁.δ) (h₂ : 2 < P₂.δ),
        |(physicalFields hRed P₁ h₁ a b' center').toFields.Xjet j (t, z)| ≤ xStarTarget →
        |(physicalFields hRed P₂ h₂ a b' center').toFields.Xjet j (t, z)| ≤ xStarTarget := by
      rintro P₁ P₂ rfl h₁ h₂ hX0; exact hX0
    exact hTrans hP_phys_eq two_lt_deltaZero (targets_delta _ _ _ _ _ _ _ _ _) h1
  -- Signed neck improvement on [0, tb]
  have hBn_nn : 0 ≤ e45 * ε := mul_nonneg he45_pos.le hε.le
  have hBn_le : e45 * ε ≤ 1 := by
    calc e45 * ε ≤ e45 * ε_c1 := mul_le_mul_of_nonneg_left hε_c1_le he45_pos.le
      _ = 1 := mul_one_div_cancel he45_pos.ne'
  have hBudget_sum : phys.εM / (2 * gammaC) +
      C_W * (e45 * ε) ^ (1 / 2 : ℝ) / ((1 / 2) * gammaC) ≤ 1 / 20 := by
    have h1 : phys.εM / (2 * gammaC) ≤ 1 / 40 := by
      rw [div_le_iff₀ (mul_pos (by norm_num) gammaC_pos)]
      exact hEpsM_le_sq.trans hCF_C_lam_le
    have h2_num : C_W * (e45 * ε) ^ (1 / 2 : ℝ) ≤ (1 / 40) * ((1 / 2) * gammaC) :=
      half_power_le_of_le_sq hCW_nn he45_pos
        (mul_pos (by norm_num) (mul_pos (by norm_num) gammaC_pos)) hε.le hε_s2b_le
    have h2 : C_W * (e45 * ε) ^ (1 / 2 : ℝ) / ((1 / 2) * gammaC) ≤ 1 / 40 := by
      rw [div_le_iff₀ (mul_pos (by norm_num) gammaC_pos)]
      exact h2_num
    linarith only [h1, h2]
  have hScale_prod_le1 : ∀ u' ∈ Icc 0 σ, ∀ s' : ℝ,
      (phys.m u' ^ deltaZero / phys.l u') * phys.H u' s' ^ (3 - deltaZero) ≤ 1 := by
    intro u' hu' s'
    have hUp := hScaleUp u' hu'
    have ht := hClock'.2.2.2.2.1 hu'
    have hH_le : phys.H u' s' ≤ Hout := (hTensWrap _ ht).2.2.1 s'
    have hH_pow : phys.H u' s' ^ (3 - deltaZero) ≤ Hout ^ (3 - deltaZero) :=
      Real.rpow_le_rpow (hPos _ ht _).le hH_le (sub_nonneg.mpr hδ₃)
    have hCoeff_nn : 0 ≤ neckScaleCoefficient deltaZero CLambda * ε := by
      unfold neckScaleCoefficient
      exact mul_nonneg (mul_nonneg hCLambda.le (Real.exp_pos _).le) hε.le
    calc (phys.m u' ^ deltaZero / phys.l u') * phys.H u' s' ^ (3 - deltaZero)
        ≤ (neckScaleCoefficient deltaZero CLambda * ε) * Hout ^ (3 - deltaZero) :=
          mul_le_mul hUp hH_pow (Real.rpow_nonneg (hPos _ ht _).le _) hCoeff_nn
      _ = A_scale * ε := by dsimp only [A_scale]; ring
      _ ≤ A_scale * ε_s1 := mul_le_mul_of_nonneg_left hε_s1_le hA_scale_pos.le
      _ = 1 := mul_one_div_cancel hA_scale_pos.ne'
  let pc := cF5.prefixConclusion P (targets_delta ηp phys.εM phys.Lb ζc V xStarTarget ε B K)
    (a - r) (b' + r) tb center' htb_life hReg_col' (fun t ht => hMin t ht)
  have hSignedOut_phys := hSignedV_CW hL₁ hε htb hc hc₁ hs hS_pos hb_gap hr hrS
    hCF_pos.le hηp_mem.1.le hηp_mem.2 hBn_nn hBn_le hInit hRed hEv.initial htb_life center'
    hInitNeck_shifted hm'_cont_life hm'_pos_life (fun _ _ => rfl) hH_jets_tb hE_jets_tb hTc_cont_tb
    hPos hMin hReg' hReg_col' pc.2.2.1 pc.1 cF5.height_time_jets rfl hScaleLow
    (fun u' hu' => by simpa only [e45, C_lam, mul_assoc] using hNeckDecay u' hu')
    (fun u' hu' s' _ => hScale_prod_le1 u' hu' s') hBudget_sum (fun t ht => (hF4_all t ht).2.1)
    (fun t ht => hS06 ((physicalFields hRed (targets ηp phys.εM phys.Lb ζc V xStarTarget ε B K)
      two_lt_deltaZero a b' center').toFields.σ t) (hClock'.2.2.2.1 ht))
    hScalarPkg.2.2 hBounds'_phys hCoreX_phys
  have hSignedOut : ∀ t ∈ Icc 0 tb,
      (∀ y ∈ Icc (C'.toFields.left t) (C'.toFields.right t),
          1 / 2 ≤ C'.toFields.Sjet 1 (t, y) ∧ C'.toFields.Sjet 1 (t, y) ≤ 2) ∧
        ∀ j ∈ Icc (2 : ℕ) 4, ∀ y ∈ Icc (C'.toFields.left t) (C'.toFields.right t),
          P.cutoff ≤ |y| → |C'.toFields.Sjet j (t, y)| ≤ P.V * S06.Prop01Tension.labelBracket y ^ (1 - (j : ℝ)) := by
    intro t ht
    have hS0 := hSignedOut_phys t ht
    have hTrans : ∀ {P₁ P₂ : BootstrapContinuationAssembly.Parameters} (hEq : P₁ = P₂)
        (h₁ : 2 < P₁.δ) (h₂ : 2 < P₂.δ),
        ((∀ y ∈ Icc ((physicalFields hRed P₁ h₁ a b' center').toFields.left t)
            ((physicalFields hRed P₁ h₁ a b' center').toFields.right t),
            1 / 2 ≤ (physicalFields hRed P₁ h₁ a b' center').toFields.Sjet 1 (t, y) ∧
            (physicalFields hRed P₁ h₁ a b' center').toFields.Sjet 1 (t, y) ≤ 2) ∧
          ∀ j ∈ Icc (2 : ℕ) 4, ∀ y ∈ Icc ((physicalFields hRed P₁ h₁ a b' center').toFields.left t)
            ((physicalFields hRed P₁ h₁ a b' center').toFields.right t),
            P₁.cutoff ≤ |y| →
              |(physicalFields hRed P₁ h₁ a b' center').toFields.Sjet j (t, y)| ≤
                P₁.V * S06.Prop01Tension.labelBracket y ^ (1 - (j : ℝ))) →
        ((∀ y ∈ Icc ((physicalFields hRed P₂ h₂ a b' center').toFields.left t)
            ((physicalFields hRed P₂ h₂ a b' center').toFields.right t),
            1 / 2 ≤ (physicalFields hRed P₂ h₂ a b' center').toFields.Sjet 1 (t, y) ∧
            (physicalFields hRed P₂ h₂ a b' center').toFields.Sjet 1 (t, y) ≤ 2) ∧
          ∀ j ∈ Icc (2 : ℕ) 4, ∀ y ∈ Icc ((physicalFields hRed P₂ h₂ a b' center').toFields.left t)
            ((physicalFields hRed P₂ h₂ a b' center').toFields.right t),
            P₂.cutoff ≤ |y| →
              |(physicalFields hRed P₂ h₂ a b' center').toFields.Sjet j (t, y)| ≤
                P₂.V * S06.Prop01Tension.labelBracket y ^ (1 - (j : ℝ))) := by
      rintro P₁ P₂ rfl h₁ h₂ hS; exact hS
    exact hTrans hP_phys_eq two_lt_deltaZero (targets_delta _ _ _ _ _ _ _ _ _) hS0
  -- Whole-period jets and pair bound on [0, tb]
  have hInitPair_max : ∀ x y : ℝ,
      |AppF.Prop01Model.initialLabelFourthJet f.axialHeight (⇑f.labelIso.symm) y -
          AppF.Prop01Model.initialLabelFourthJet f.axialHeight (⇑f.labelIso.symm) x| ≤
        max 0 (AppF.Prop01Model.selectedInitialPairConstant Bd) * ε ^ (9 / 2 : ℝ) *
            ((f.labelHeight x + f.labelHeight y) / 2) ^ (4 * (3 - deltaZero) - deltaZero / 2) *
          (dist (x : AddCircle f.volumePeriod) (y : AddCircle f.volumePeriod)) ^ (1 / 2 : ℝ) := by
    intro x y
    obtain ⟨_, shift, hSh_eq, _⟩ := hInitAlign0
    have hfx_pos : 0 < f.labelHeight x := by
      have := hPos 0 h0_Icc (x - shift)
      rwa [hSh_eq (x - shift), sub_add_cancel] at this
    have hfy_pos : 0 < f.labelHeight y := by
      have := hPos 0 h0_Icc (y - shift)
      rwa [hSh_eq (y - shift), sub_add_cancel] at this
    have hFactor_nn : 0 ≤ ε ^ (9 / 2 : ℝ) *
        ((f.labelHeight x + f.labelHeight y) / 2) ^ (4 * (3 - deltaZero) - deltaZero / 2) *
        (dist (x : AddCircle f.volumePeriod) (y : AddCircle f.volumePeriod)) ^ (1 / 2 : ℝ) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hε.le _)
        (Real.rpow_nonneg (by linarith only [hfx_pos, hfy_pos]) _))
        (Real.rpow_nonneg dist_nonneg _)
    calc |AppF.Prop01Model.initialLabelFourthJet f.axialHeight (⇑f.labelIso.symm) y -
            AppF.Prop01Model.initialLabelFourthJet f.axialHeight (⇑f.labelIso.symm) x|
        ≤ AppF.Prop01Model.selectedInitialPairConstant Bd * (ε ^ (9 / 2 : ℝ) *
            ((f.labelHeight x + f.labelHeight y) / 2) ^ (4 * (3 - deltaZero) - deltaZero / 2) *
            (dist (x : AddCircle f.volumePeriod) (y : AddCircle f.volumePeriod)) ^ (1 / 2 : ℝ)) := by
          simpa only [mul_assoc] using hInit.pair_modulus x y
      _ ≤ max 0 (AppF.Prop01Model.selectedInitialPairConstant Bd) * (ε ^ (9 / 2 : ℝ) *
            ((f.labelHeight x + f.labelHeight y) / 2) ^ (4 * (3 - deltaZero) - deltaZero / 2) *
            (dist (x : AddCircle f.volumePeriod) (y : AddCircle f.volumePeriod)) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hFactor_nn
      _ = _ := by ring
  have hStage_bound : ∀ t ∈ Icc 0 tb, labelHeight h Z t (center' t) ≤ stage := by
    intro t ht
    have h1 : labelHeight h Z t (center' t) ≤ labelHeight h Z 0 (center' 0) :=
      hGlob0.1 h0_Icc ht ht.1
    have hm0_f : labelHeight h Z 0 (center' 0) = f.val.minHeight := by
      rw [hCenter'_eq 0 h0_Icc]
      obtain ⟨_, _, _, _, _, _, hm0_e, _, _, _, _⟩ := hInitAlign0
      exact hm0_e
    rw [hm0_f] at h1
    exact h1.trans hInit.stage_height.le
  have hm'_cont_tb : ContinuousOn (fun t => labelHeight h Z t (center' t)) (Icc 0 tb) :=
    hm'_cont_life.mono (fun _ ht => ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt htb_life.2⟩)
  have hm'_deriv_within : ∀ t ∈ Icc 0 tb,
      HasDerivWithinAt (fun r => labelHeight h Z r (center' r))
        ((1 - (tension 1 1 h u π t - labelError 1 1 h u π Z t (center' t)) /
            labelHeight h Z t (center' t)) / 6) (Icc 0 tb) t := by
    have hCenter'_cont : ContinuousOn center' (Icc 0 tb) :=
      hCenter_cont.congr (fun t ht => hCenter'_eq t ht)
    have hCenter'_dom : Continuous (fun t : Icc (0 : ℝ) tb => center' t.1) :=
      continuousOn_iff_continuous_domRestrict.mp hCenter'_cont
    have hHc : ContinuousOn (fun t => labelHeight h Z t (center' t)) (Icc 0 tb) := hm'_cont_tb
    have hEc : ContinuousOn (fun t => labelError 1 1 h u π Z t (center' t)) (Icc 0 tb) := by
      have h0 : Continuous (fun p : Icc (0 : ℝ) tb × ℝ => labelError 1 1 h u π Z p.1 p.2) := by
        simpa only [iteratedDeriv_zero] using hE_jets_tb.joint 0 (Nat.zero_le 8)
      exact continuousOn_iff_continuous_domRestrict.mpr
        (h0.comp (continuous_id.prodMk hCenter'_dom))
    have hQuot_cont : ContinuousOn
        (fun t => (1 - (tension 1 1 h u π t - labelError 1 1 h u π Z t (center' t)) /
          labelHeight h Z t (center' t)) / 6) (Icc 0 tb) :=
      (continuousOn_const.sub ((hTc_cont_tb.sub hEc).div hHc
        (fun t ht => (hPos t ht (center' t)).ne'))).div_const 6
    exact hasDerivWithinAt_Icc_of_hasDerivAt_Ioo htb hm'_cont_tb hQuot_cont hm'_deriv
  have hWholeOut := hWholeJetPair (neck := (fun x : ℝ => (x : AddCircle (volumePeriod h 0))) '' Icc a b')
    (center := center') hL_pos hε hε₁_le htb_life hEv.initial hRed hEv.positive hEv.stokes
    hSmooth cF5.fixedCylinder.heightJets cF5.height_jets cF5.error_jets cF5.tension_cont
    cF5.height_time_jets (fun z j hj => by
      rw [hEv.initial]
      exact le_of_lt (hInit.jets.2 j hj.1 hj.2 z))
    hInitPair_max hStage_bound hMin hm'_cont_tb hm'_deriv_within
    (fun t ht => (hBounds' t ht).1.1)
    (fun t ht x => (hTensWrap t ht).2.2.1 x)
    (fun t ht x => (hTensWrap t ht).1 x)
    (fun t ht => (hTensWrap t ht).2.1)
    (fun t ht x => ((hF4_all t ht).1.2.1 x).1.trans (le_trans ((hF4_all t ht).1.2.1 x).2 (by norm_num)))
    (fun t ht x i hi =>
      (le_add_of_nonneg_left (abs_nonneg _)).trans ((hF4_all t ht).2.1 x i ⟨Nat.zero_le i, hi⟩))
    (fun t ht z j hj => by
      have ht_life : t ∈ lifespan T := ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt htb_life.2⟩
      have hGr := (hF4_all t ht).1.1 (A z t) j ⟨hj.1, hj.2.trans (by decide)⟩
      have hHz : labelHeight h Z t (A z t) = liftCircle (L₁ / ε) (h t) z := by
        dsimp only [labelHeight]
        rw [hRed.inverseLeft z t ht_life]
      have hJz : labelJet h Z t j (A z t) = jet (liftCircle (L₁ / ε) (h t)) j z := by
        change AppF.Prop01Model.scaledEulerianJet (liftCircle (L₁ / ε) (h t)) j (Z (A z t) t) = _
        rw [hRed.inverseLeft z t ht_life]
        rfl
      dsimp only at hGr
      rw [hHz, hJz] at hGr
      have hm_pos : 0 < min (j : ℝ) kappa :=
        lt_min (by exact_mod_cast hj.1) (by norm_num [kappa])
      calc |jet (liftCircle (L₁ / ε) (h t)) j z|
          = (|jet (liftCircle (L₁ / ε) (h t)) j z| ^ (1 / min (j : ℝ) kappa)) ^
              min (j : ℝ) kappa := by
            rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hm_pos.ne', Real.rpow_one]
        _ ≤ (C₅ * localScale Cσ ε (liftCircle (L₁ / ε) (h t) z)) ^ min (j : ℝ) kappa :=
            Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hGr hm_pos.le)
    (fun t ht z j hj => (hEnv t ht).1 z j hj)
    (fun t ht x y hDist => (hEnv t ht).2 x y hDist)
    (fun t ht x hx j hj => by
      rcases hx with ⟨s_real, hs_mem, rfl⟩
      have ht_life : t ∈ lifespan T := ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt htb_life.2⟩
      have hPNC := provisionalNeckChart_at_slice hL₁ hε htb hS_pos hb_gap hr hrS hζc.1
        hRed htb_life center' (fun _ _ => rfl) hH_jets_tb hPos hMin hReg' hReg_col' ht
        (hBounds'_phys t ht)
      let u' := logarithmicTime (minimumHeight h Z center') t
      have hu' : u' ∈ Icc 0 σ := hClock'.2.2.2.1 ht
      have hτu' : inverseMinimumClock T (minimumHeight h Z center') u' = t :=
        hClock'.2.2.2.2.2.1 t ht
      have hScale_t : minimumHeight h Z center' t ^ deltaZero /
          curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center'
            (minimumHeight h Z center') t ≤ neckScaleCoefficient deltaZero CLambda * ε := by
        simpa only [phys, Prop01ChartBridge.physicalChart, hτu'] using hScaleUp u' hu'
      have hNJ := hNeckJetEst (liftCircle (L₁ / ε) (h t))
        (fun z' => liftCircle (L₁ / ε) (h t) z' / minimumHeight h Z center' t)
        (fun z' => (A z' t - center' t) / curvatureLength deltaZero two_lt_deltaZero
          (labelHeight h Z) center' (minimumHeight h Z center') t)
        ((fun s => Z s t) '' Icc a b') (minimumHeight h Z center' t)
        (curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center'
          (minimumHeight h Z center') t)
        ε ((cF5.fixedCylinder.heightJets.slices ⟨t, ht_life⟩).of_le (by norm_num))
        (hCol.2.2.2.1 t ht).1 (hCol.2.2.2.1 t ht).2 hε hScale_t hPNC
        (Z s_real t) ⟨s_real, hs_mem, rfl⟩ j hj.1 hj.2
      rw [circleField_coe _ _ ht_life, circleField_coe _ _ ht_life]
      exact ⟨hNJ.1, hNJ.2 Hout ((hTensWrap t ht).2.2.1 s_real)⟩)
    (fun t ht x hx => by
      have h1 := (hTensWrap t ht).2.2.2
      induction x using Quotient.inductionOn with
      | _ s_real =>
        have ht_life : t ∈ lifespan T := ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt htb_life.2⟩
        rw [circleField_coe _ _ ht_life]
        exact le_trans (by linarith only [ht.1]) (h1 s_real hx))
    (fun t ht x j hj => (hBounds' t ht).2.2.1 j hj x)
  -- Final assembly at each t ∈ [0, tb] via C' → C transport
  intro t ht
  obtain ⟨hσ_eq, hp_eq, _he_eq, hH_eq, ha_eq, hL_eq, hR_eq, hSjet_eq, hXjet_eq, hΛ_eq,
    hM₀_eq, hM₁_eq, hModInt_eq⟩ := hC'_eq t ht
  refine ⟨(hF4_all t ht).1, ?_, ?_⟩
  · have hSI := hScalarImp' t ht
    refine ⟨?_, ?_, hSI.2.2.1, ?_, ?_⟩
    · rw [← hp_eq, ← hσ_eq]; exact hSI.1
    · rw [← hModInt_eq, ← hσ_eq]; exact hSI.2.1
    · rw [← hΛ_eq, ← hσ_eq]; exact hSI.2.2.2.1
    · rw [← hM₀_eq, ← hM₁_eq, ← hσ_eq]; exact hSI.2.2.2.2
  · have hSgn := hSignedOut t ht
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro y hy; rw [← hL_eq, ← hR_eq] at hy
      have h1 := hSgn.1 y hy; rw [← hSjet_eq 1 y]; exact h1
    · intro j hj y hy hCut; rw [← hL_eq, ← hR_eq] at hy
      have h1 := hSgn.2 j hj y hy hCut; rw [← hSjet_eq j y]; exact h1
    · intro j hj z hz
      rw [← hXjet_eq j z]
      exact hCoreX' t ht j hj z hz
    · intro j hj s'; rw [← ha_eq]; exact hWholeOut.1 t ht s' j hj
    · intro x y; rw [← hH_eq, ← ha_eq]; exact hWholeOut.2 t ht x y

/-- Proposition 8.1 on strict improvement of the bootstrap bounds. -/
theorem result : Prop01Statement.statement :=
  of_inputs S05.Prop01.result S05.Theorem02.result S07.Prop01.result AppE.Lemma01.result
    AppF.Lemma04.result AppF.Lemma05.result

end DropFormation.Manuscript.S08.Prop01

