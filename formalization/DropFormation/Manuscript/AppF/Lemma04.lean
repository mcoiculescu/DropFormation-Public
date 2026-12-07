import DropFormation.Manuscript.S05.Prop01
import DropFormation.Manuscript.S05.Theorem02
import DropFormation.Manuscript.S07.Prop01
import DropFormation.Manuscript.AppF.FrameWeight
import DropFormation.Manuscript.AppF.Lemma04ClosureLabelBounds
import DropFormation.Manuscript.AppF.Lemma04FrozenModulus
import DropFormation.Manuscript.AppF.Lemma04Statement
import DropFormation.Manuscript.AppF.Lemma04TensionContinuity
import DropFormation.Manuscript.AppF.Lemma04WindowData
import DropFormation.Manuscript.AppF.Lemma04WindowOutput
import DropFormation.Manuscript.S05.Prop01Statement
import DropFormation.Manuscript.S05.Theorem02Statement
import DropFormation.Manuscript.S07.Prop01Statement

/-!
# Proof of Lemma F.4 (Recovery of the closure bounds)

Reference manuscript: `reference/manuscript/proof-bootstrap-support.tex`, lines 179–226
(`\label{boot:closure-recovery}`).

Combines Proposition 7.1 (`S07.Prop01Statement`), Proposition 5.1 (`S05.Prop01Statement`),
Theorem 5.2 (`S05.Theorem02Statement`), Lemma F.3's normalized Appendix B window energy estimate
(`AppF.Lemma03LocalEstimates`), tension continuity (`AppF.Lemma04TensionContinuity`), window
scale/data (`AppF.Lemma04WindowData`), graded jet rescaling (`AppF.Lemma04WindowOutput`), label
conversion (`AppF.Lemma04ClosureLabelBounds`), and fourth-order frozen modulus
(`AppF.Lemma04FrozenModulus`) to prove `AppF.Lemma04Statement.statement`.
-/

namespace DropFormation.Manuscript.AppF.Lemma04

open Filter MeasureTheory Set
open scoped Interval Topology

open DropFormation.Manuscript.AppF.Lemma03
  (envelope frame_height frame_jet jet naturalDistance radiusFrame)
open DropFormation.Manuscript.AppF.Lemma03LocalEstimates
  (energyConstant energyConstant_nonneg windowEnergyEstimate_of_classicalStokes)
open DropFormation.Manuscript.AppF.Lemma04ClosureBounds
  (ClosureJetEnvelope RemainderPointwise abs_iterateD_remainder_le closureConstant
    localJetSup localJetSup_le normalizedClosure normalizedRemainder normalizedRemainder_eq_physical
    quadraticConstant quadraticConstant_pos remainderConstant remainderConstant_nonneg
    screenedJetSup screenedJetSup_le)
open DropFormation.Manuscript.AppF.Lemma04ClosureLabelBounds
  (label_closure_and_remainder_bounds summedConstant)
open DropFormation.Manuscript.AppF.Lemma04FrozenModulus
  (arc_distance_comparison frozenLabelFourth_increment_le)
open DropFormation.Manuscript.AppF.Lemma04LabelConversion (natural ordinary)
open DropFormation.Manuscript.AppF.Lemma04LabelExpansion
  (PureHomogeneous coefficient coefficient_weight naturalPower ordinary_eq_sum_coefficients)
open DropFormation.Manuscript.AppF.Lemma04LabelWeightTransfer (transferConstant transferConstant_pos)
open DropFormation.Manuscript.AppF.Lemma04NaturalPullback
  (contDiffOn_iterateD naturalPower_comp_eqOn)
open DropFormation.Manuscript.AppF.Lemma04Statement
  (ClosureEstimates ForcingEnvelope GradedJets PointClosure RemainderClosure RemainderHolder
    Setting alphaStar conclusion kappa localScale naturalDerivative omega statement)
open DropFormation.Manuscript.AppF.Lemma04TensionContinuity (continuousOn_tension)
open DropFormation.Manuscript.AppF.Lemma04WindowData
  (normalizedTime_mem_pastWindowTimes pastWindowTimes window_data_of_slice_estimates)
open DropFormation.Manuscript.AppF.Lemma04WindowOutput (jetScale_le_of_jet_bounds)
open DropFormation.Manuscript.AppF.Lemma05BootstrapPeriod
  (labelError labelHeight labelJet labelRemainder)
open DropFormation.Manuscript.AppF.Prop01Model (scaledEulerianJet)
open DropFormation.Manuscript.S02.Prop01 (VolumeLabelReduction flux meanVelocity sectionError tension)
open DropFormation.Manuscript.S02.Prop01Balance (axialForce sectionFlux)
open DropFormation.Manuscript.S03.Prop01 (deltaZero deltaZero_bounds)
open DropFormation.Manuscript.S05.Prop01ClosureComparison (comparisonScale halfSlab)
open DropFormation.Manuscript.S05.Prop01JetIdentities (abs_inverseSlope_le_one forceRatio)
open DropFormation.Manuscript.S05.Prop01JetScale
  (abs_jet_le jetScale jetScale_mono jetScale_nonneg jet_root_le_jetScale)
open DropFormation.Manuscript.S05.Prop01Rate (μC μC_pos)
open DropFormation.Manuscript.S05.Prop01WeightedEvaluation
  (abs_evaluate_le coefficientMass hasDerivAt_physicalEval iterateD physicalEval)
open DropFormation.Manuscript.S05.Prop01WeightedMonomials
  (Expansion Monomial differentiate differentiate_valid evaluate)
open DropFormation.Manuscript.S05.Theorem02FirstContact
  (WindowFamily graphMeanVelocity graphTension graphWindowVelocity)
open DropFormation.Manuscript.S05.Theorem02InductionQuantity (graphLift)
open DropFormation.Manuscript.S05.Theorem02WindowHypotheses
  (centerChart normalizedTension normalizedTimes physicalTime windowChart)
open DropFormation.Manuscript.S07.Prop01AxialDerivative (lowerAxialOrder lowerAxialOrder_apply)
open DropFormation.Manuscript.S07.Prop01Statement (HasHigherGraphTimeRegularity)
open DropFormation.Manuscript.S08.BootstrapContinuation (lifespan)

noncomputable section

private theorem omega_bounds : 0 < omega ∧ omega < 1 := by
  have hb := deltaZero_bounds
  unfold omega
  exact ⟨by linarith, by linarith⟩

private theorem kappa_bounds : 4 < kappa ∧ kappa < 5 := by
  unfold kappa alphaStar
  exact ⟨by norm_num, by norm_num⟩

/-- Exponential screening of `(C_σ ε min(1, h)^ω)^ν` in natural arc length `d`. -/
private theorem screened_envelope_rpow {h : ℝ → ℝ} {A om μ ν : ℝ}
    (hh : ContDiff ℝ 1 h) (hp : ∀ z, 0 < h z)
    (hderiv : ∀ z, |deriv h z| ≤ A) (hω : 0 ≤ om) (hA : 0 ≤ A)
    (hν : 0 ≤ ν) (hμ : 4 * ν * om * A ≤ μ) (z₀ x : ℝ) :
    Real.exp (-μ * naturalDistance h z₀ x / 4) * envelope A om (h x) ^ ν ≤
      envelope A om (h z₀) ^ ν := by
  let d : ℝ := naturalDistance h z₀ x
  let m := fun t ↦ min 1 (h t)
  change Real.exp (-μ * d / 4) * (A * m x ^ om) ^ ν ≤ (A * m z₀ ^ om) ^ ν
  have hd : 0 ≤ d := abs_nonneg _
  have hAd : 0 ≤ A * d := mul_nonneg hA hd
  have hm : ∀ t, 0 < m t := fun t ↦ lt_min zero_lt_one (hp t)
  have hd_eq : d = |∫ t in x..z₀, (h t)⁻¹| := by
    unfold d naturalDistance
    rw [intervalIntegral.integral_symm x z₀, abs_neg]
  have hlog : Real.log (h x) - Real.log (h z₀) ≤ A * d := by
    rw [hd_eq]
    exact (le_abs_self _).trans (FrameWeight.log_difference_le hh hp hderiv x z₀)
  have hB : h x ≤ Real.exp (A * d) * h z₀ := by
    calc h x = Real.exp (Real.log (h x)) := (Real.exp_log (hp x)).symm
      _ ≤ Real.exp (A * d + Real.log (h z₀)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (A * d) * h z₀ := by rw [Real.exp_add, Real.exp_log (hp z₀)]
  have hmn : m x ≤ Real.exp (A * d) * m z₀ := by
    by_cases hle : h z₀ ≤ 1
    · rw [show m z₀ = h z₀ from min_eq_right hle]
      exact (min_le_right _ _).trans hB
    · rw [show m z₀ = 1 from min_eq_left (le_of_not_ge hle), mul_one]
      exact (min_le_left _ _).trans (Real.one_le_exp hAd)
  have hw : A * m x ^ om ≤ Real.exp (A * d * om) * (A * m z₀ ^ om) := by
    have hR := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hm x).le hmn hω) hA
    rw [Real.mul_rpow (Real.exp_pos _).le (hm z₀).le, ← Real.exp_mul] at hR
    simpa only [mul_left_comm A] using hR
  have hrp : (A * m x ^ om) ^ ν ≤ (Real.exp (A * d * om) * (A * m z₀ ^ om)) ^ ν :=
    Real.rpow_le_rpow (mul_nonneg hA (Real.rpow_nonneg (hm x).le _)) hw hν
  rw [Real.mul_rpow (Real.exp_pos _).le (mul_nonneg hA (Real.rpow_nonneg (hm z₀).le _)),
    ← Real.exp_mul] at hrp
  calc
    Real.exp (-μ * d / 4) * (A * m x ^ om) ^ ν
      ≤ Real.exp (-μ * d / 4) * (Real.exp (A * d * om * ν) * (A * m z₀ ^ om) ^ ν) :=
        mul_le_mul_of_nonneg_left hrp (Real.exp_pos _).le
    _ = Real.exp (-μ * d / 4 + A * d * om * ν) * (A * m z₀ ^ om) ^ ν := by
        rw [← mul_assoc, ← Real.exp_add]
    _ ≤ 1 * (A * m z₀ ^ om) ^ ν := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr ?_)
          (Real.rpow_nonneg (mul_nonneg hA (Real.rpow_nonneg (hm z₀).le _)) _)
        nlinarith [mul_nonneg (sub_nonneg.mpr hμ) hd]
    _ = (A * m z₀ ^ om) ^ ν := one_mul _

/-- Regularity transfer from positive `h` to `Z` solving `Z' = (h ∘ Z)⁻²`. -/
private theorem contDiff_inverseLabel {h Z : ℝ → ℝ}
    (hp : ∀ z, 0 < h z) (hZ : ∀ s, HasDerivAt Z ((h (Z s) ^ 2)⁻¹) s) :
    ∀ n : ℕ, ContDiff ℝ n h → ContDiff ℝ n Z := by
  intro n hh
  induction n with
  | zero =>
      exact contDiff_zero.mpr
        (continuous_iff_continuousAt.mpr fun s ↦ (hZ s).differentiableAt.continuousAt)
  | succ n ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun s ↦ (hZ s).differentiableAt, fun htop ↦ by simp at htop, ?_⟩
      have hEq : deriv Z = fun s ↦ (h (Z s) ^ 2)⁻¹ := funext fun s ↦ (hZ s).deriv
      rw [hEq]
      have hh_n : ContDiff ℝ n h := hh.of_le (by exact_mod_cast Nat.le_succ n)
      exact ((hh_n.comp (ih hh_n)).pow 2).inv (fun s ↦ pow_ne_zero 2 (hp _).ne')

private def lowerHolder10to3 {L : ℝ} (hL : 0 < L)
    (f : LittleHolder L 10 alphaStar) : LittleHolder L 3 alphaStar :=
  let f9 := lowerAxialOrder hL (by norm_num) (by norm_num) f
  let f8 := lowerAxialOrder hL (by norm_num) (by norm_num) f9
  let f7 := lowerAxialOrder hL (by norm_num) (by norm_num) f8
  let f6 := lowerAxialOrder hL (by norm_num) (by norm_num) f7
  let f5 := lowerAxialOrder hL (by norm_num) (by norm_num) f6
  let f4 := lowerAxialOrder hL (by norm_num) (by norm_num) f5
  lowerAxialOrder hL (by norm_num) (by norm_num) f4

private theorem lowerHolder10to3_apply {L : ℝ} (hL : 0 < L)
    (f : LittleHolder L 10 alphaStar) (z : AddCircle L) :
    lowerHolder10to3 hL f z = f z := rfl

/-- Use Proposition 7.1 uniqueness past `S.tb` to obtain `C([0, S.tb]; c^{10, α_*})`
and positive-time smoothness for `S.h`. -/
private theorem extension_regularity_and_smoothness
    {L Bd C₄ Cσ : ℝ} (hL : 0 < L) [Fact (0 < L)]
    (h71 : S07.Prop01Statement.statement)
    (S : Setting L Bd C₄ Cσ) :
    ∃ valuesHi : ℝ → LittleHolder L 10 alphaStar,
      ContinuousOn valuesHi (Icc 0 S.tb) ∧
      (∀ t ∈ Icc 0 S.tb, (fun z ↦ valuesHi t z) = S.h t) ∧
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun tz : ℝ × ℝ ↦ liftCircle L (S.h tz.1) tz.2)
        (Ioo 0 S.tb ×ˢ univ) := by
  have hS_time : ∃ S_time : ℝ, S.tb < S_time ∧ ∀ t ∈ Ico 0 S_time, t ∈ lifespan S.T := by
    cases hST : S.T with
    | top => exact ⟨S.tb + 1, by linarith, fun t ht ↦ ⟨ht.1, WithTop.coe_lt_top t⟩⟩
    | coe b =>
        have hlt : S.tb < b := WithTop.coe_lt_coe.mp (hST ▸ S.tb_mem.2)
        exact ⟨(S.tb + b) / 2, by linarith,
          fun t ht ↦ ⟨ht.1, WithTop.coe_lt_coe.mpr (by linarith [ht.2])⟩⟩
  obtain ⟨S_time, hTbLt, hSubLife⟩ := hS_time
  have hS_pos : 0 < S_time := lt_of_le_of_lt S.tb_mem.1 hTbLt
  have hZeroMem : (0 : ℝ) ∈ lifespan S.T :=
    ⟨le_rfl, (WithTop.coe_le_coe.mpr S.tb_mem.1).trans_lt S.tb_mem.2⟩
  have h0Pos : ∀ z, 0 < S.h₀ z := fun z ↦ by
    have h0 := S.positive 0 hZeroMem z
    rwa [S.initial] at h0
  have hPosEv : IsPositiveStokesEvolution 1 1 alphaStar S_time (fun z ↦ S.h₀ z) S.h := by
    have hSub : Ico 0 S_time ⊆ lifespan S.T := fun t ht ↦ hSubLife t ht
    refine ⟨S.initial, fun t ht z ↦ S.positive t (hSubLife t ht) z, ?_, S.u, S.π,
      fun t ht ↦ S.stokes t (hSubLife t ht),
      fun t ht z ↦ (S.kinematic t (hSubLife t ht) z).mono hSub⟩
    obtain ⟨v3, v2, d2, hc3, hc2, hcd2, heq, hder⟩ := S.regularity
    exact ⟨v3, v2, d2, hc3.mono hSub, hc2.mono hSub, hcd2.mono hSub,
      fun t ht ↦ heq t (hSubLife t ht), fun t ht ↦ (hder t (hSubLife t ht)).mono hSub⟩
  obtain ⟨hMax1, _, _, hMax4⟩ :=
    h71 L 1 1 one_pos one_pos alphaStar (by norm_num) (by norm_num)
  have h03Pos : ∀ z, 0 < lowerHolder10to3 hL S.h₀ z := fun z ↦ by
    simpa only [lowerHolder10to3_apply] using h0Pos z
  obtain ⟨T₁, h₁, ⟨_, _, hUniq1⟩, hSmooth1⟩ := hMax1 (lowerHolder10to3 hL S.h₀) h03Pos
  have hPosEv1 : IsPositiveStokesEvolution 1 1 alphaStar S_time
      (fun z ↦ lowerHolder10to3 hL S.h₀ z) S.h := by
    simpa only [lowerHolder10to3_apply] using hPosEv
  obtain ⟨hS_le1, hEq1⟩ := hUniq1 S_time hS_pos S.h hPosEv1
  obtain ⟨T₂, h₂, ⟨_, _, hUniq2⟩, valuesHi, _, _, hContHi, _, _, hEqHi, _⟩ :=
    hMax4 7 S.h₀ h0Pos
  obtain ⟨hS_le2, hEq2⟩ := hUniq2 S_time hS_pos S.h hPosEv
  have hSub2 : Icc 0 S.tb ⊆ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T₂} := fun t ht ↦
    ⟨ht.1, (WithTop.coe_lt_coe.mpr (ht.2.trans_lt hTbLt)).trans_le hS_le2⟩
  refine ⟨valuesHi, hContHi.mono hSub2, fun t ht ↦ ?_, ?_⟩
  · have htIco : t ∈ Ico 0 S_time := ⟨ht.1, ht.2.trans_lt hTbLt⟩
    have h1 := (hEqHi t (hSub2 ht)).1
    have h2 : S.h t = h₂ t := hEq2 htIco
    exact h1.trans h2.symm
  · have hSub1 : Ioo 0 S.tb ×ˢ univ ⊆ {tz : ℝ × ℝ | 0 < tz.1 ∧ (tz.1 : WithTop ℝ) < T₁} := by
      rintro ⟨t, z⟩ ⟨⟨ht0, httb⟩, _⟩
      exact ⟨ht0, (WithTop.coe_lt_coe.mpr (httb.trans hTbLt)).trans_le hS_le1⟩
    refine (hSmooth1.mono hSub1).congr ?_
    rintro ⟨t, z⟩ ⟨⟨ht0, httb⟩, _⟩
    change liftCircle L (S.h t) z = liftCircle L (h₁ t) z
    rw [hEq1 ⟨ht0.le, httb.trans hTbLt⟩]

private theorem continuousOn_lift_littleHolder {L : ℝ} {D : Set ℝ}
    {v : ℝ → LittleHolder L 10 alphaStar} (hv : ContinuousOn v D) :
    ContinuousOn (fun p : ℝ × ℝ ↦ liftCircle L (v p.1) p.2) (D ×ˢ univ) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨t₀, z₀⟩ ⟨ht₀, _⟩ ε hε
  obtain ⟨δ₁, hδ₁, hClose₁⟩ := Metric.continuousOn_iff.mp hv t₀ ht₀ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hClose₂⟩ :=
    Metric.continuous_iff.mp (v t₀).val.property.1.continuous z₀ (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro ⟨t, z⟩ ⟨ht, _⟩ hDist
  have htDist : dist t t₀ < δ₁ :=
    (le_max_left (dist t t₀) (dist z z₀)).trans_lt (hDist.trans_le (min_le_left _ _))
  have hzDist : dist z z₀ < δ₂ :=
    (le_max_right (dist t t₀) (dist z z₀)).trans_lt (hDist.trans_le (min_le_right _ _))
  have hJet0 : dist (liftCircle L (v t) z) (liftCircle L (v t₀) z) < ε / 2 := by
    have hLe := dist_circleJet_le_dist_holderProfile (j := 0) (by norm_num) (v t).val (v t₀).val z
    exact hLe.trans_lt (hClose₁ t ht htDist)
  exact (dist_triangle _ (liftCircle L (v t₀) z) _).trans_lt
    ((add_lt_add hJet0 (hClose₂ z hzDist)).trans_eq (add_halves ε))

private theorem naturalPower_eq_iterate (H f : ℝ → ℝ) (j : ℕ) :
    naturalPower H f j = (naturalDerivative H)^[j] f := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply', ← ih]
      rfl

private theorem half_interval_band_and_env {h : ℝ → ℝ} {A om : ℝ}
    (hh : ContDiff ℝ 1 h) (hp : ∀ z, 0 < h z)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 2) (hA : 0 ≤ A) (hω : 0 ≤ om) (c : ℝ) :
    ∀ z ∈ Icc (c - h c) (c + h c),
      h c / 2 ≤ h z ∧ h z ≤ 2 * h c ∧ envelope A om (h z) ≤ (2 : ℝ) ^ om * envelope A om (h c) := by
  intro z hz
  have hDiff : ∀ y, DifferentiableAt ℝ h y := fun y ↦ hh.differentiable one_ne_zero y
  have hLip := (convex_univ : Convex ℝ univ).norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ hDiff y) (fun y _ ↦ by simpa only [Real.norm_eq_abs] using hSlope y)
    (mem_univ c) (mem_univ z)
  have hDist : |z - c| ≤ h c := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hSub : |h z - h c| ≤ h c / 2 := by
    calc |h z - h c| ≤ (1 / 2 : ℝ) * |z - c| := by simpa only [Real.norm_eq_abs] using hLip
      _ ≤ (1 / 2 : ℝ) * h c := mul_le_mul_of_nonneg_left hDist (by positivity)
      _ = h c / 2 := by ring
  obtain ⟨hLo, hHi⟩ := abs_le.mp hSub
  have hBandLo : h c / 2 ≤ h z := by linarith
  have hBandHi : h z ≤ 2 * h c := by linarith [hp c]
  have hEnv : envelope A om (h z) ≤ (2 : ℝ) ^ om * envelope A om (h c) := by
    have hRat : h z / h c ∈ Icc (1 / 2 : ℝ) 2 :=
      ⟨(le_div_iff₀ (hp c)).mpr (by linarith), (div_le_iff₀ (hp c)).mpr (by linarith)⟩
    exact (Lemma04ScaleRatio.envelope_ratio_bounds hA hω (hp c) hRat).2
  exact ⟨hBandLo, hBandHi, hEnv⟩

private theorem evaluate_eq_of_map {θ q : ℝ} {a : ℕ → ℝ} {p : Expansion}
    (h : p.map (fun m ↦ (m.coeff, m.forcePower, m.normalPower, m.jets)) = [(1, 0, 0, [])]) :
    evaluate θ q a p = 1 := by
  cases p with
  | nil => simp at h
  | cons m tl =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨hc, hf, hn, hj⟩, htl⟩ := h
      have htl' : tl = [] := List.eq_nil_of_map_eq_nil htl
      subst htl'
      simp [evaluate, Monomial.eval, hc, hf, hn, hj]

private theorem evaluate_coefficient_4_4 (θ q : ℝ) (a : ℕ → ℝ) :
    evaluate θ q a (coefficient 4 4) = 1 :=
  evaluate_eq_of_map (by decide)

private theorem physicalEval_eq_evaluate_zero {n m : ℕ} {h : ℝ → ℝ} {T : ℝ} {p : Expansion}
    (hp : PureHomogeneous n m p) (z : ℝ) :
    physicalEval h T p z = evaluate 0 0 (fun j ↦ jet h j z) p := by
  unfold physicalEval evaluate
  congr 1
  refine List.map_congr_left fun t ht ↦ ?_
  obtain ⟨hf, hn, _, _⟩ := hp t ht
  simp [Monomial.eval, hf, hn, show ∀ j, S05.Prop01JetIdentities.jet h j z = jet h j z from fun _ ↦ rfl]

private noncomputable def lowerTermMass (K_env : ℝ) (i : ℕ) : ℝ :=
  coefficientMass (differentiate (coefficient 4 i)) * (5 / 2) * K_env ^ kappa +
    coefficientMass (coefficient 4 i) * (5 / 2)

private noncomputable def ordinaryHolderConstant (C₅₁ K_env CR_ord : ℝ) : ℝ :=
  let F_bd : ℝ := 5 / 2
  let C_rem_pt := remainderConstant C₅₁ F_bd K_env μC kappa
  let C_comp := remainderConstant 1 F_bd K_env μC kappa
  let M_lower := ∑ i ∈ Finset.range 4, C_rem_pt * (2 ^ omega) ^ kappa * lowerTermMass K_env i
  let C_ord := 4 * M_lower + 2 * C₅₁ * C_comp
  let B_factor := CR_ord * (2 ^ omega) ^ kappa
  (2 : ℝ) ^ (12 : ℕ) * (C_ord + 96 * B_factor)

private theorem coefficientMass_nonneg (p : Expansion) : 0 ≤ coefficientMass p := by
  induction p with
  | nil => simp [coefficientMass]
  | cons t p ih => exact add_nonneg (abs_nonneg _) ih

private theorem lowerTermMass_nonneg {K_env : ℝ} (hK : 0 ≤ K_env) (i : ℕ) :
    0 ≤ lowerTermMass K_env i := by
  unfold lowerTermMass
  exact add_nonneg
    (mul_nonneg (mul_nonneg (coefficientMass_nonneg _) (by norm_num)) (Real.rpow_nonneg hK _))
    (mul_nonneg (coefficientMass_nonneg _) (by norm_num))

/-- Transfer Proposition 5.1's Eulerian remainder Hölder increment into `RemainderHolder` in
volume labels (`AppF.Lemma04Statement.RemainderHolder`). -/
private theorem remainderHolder_of_prop51
    {h E_phys Z_phys S_inv : ℝ → ℝ} {T_phys C₅₁ K_env CR_ord ΨR A : ℝ}
    (hω0 : 0 ≤ omega) (hC₅₁ : 0 ≤ C₅₁) (hK1 : 1 ≤ K_env) (hA0 : 0 ≤ A) (hCR0 : 0 ≤ CR_ord)
    (hA_half : A ≤ 1 / 2)
    (hC_ord_le : ordinaryHolderConstant C₅₁ K_env CR_ord ≤ ΨR)
    (hh10 : ContDiff ℝ 10 h) (hp : ∀ z, 0 < h z)
    (hDerivLe : ∀ z, |deriv h z| ≤ A)
    (hT_bd : ∀ z, 1 + |forceRatio h T_phys z| ≤ 5 / 2)
    (hZ_ax : ∀ s, HasDerivAt Z_phys ((h (Z_phys s) ^ 2)⁻¹) s)
    (hInvL : ∀ z, Z_phys (S_inv z) = z)
    (hInvR : ∀ s, S_inv (Z_phys s) = s)
    (hEnvPt : ∀ z₀, ClosureJetEnvelope h (fun z ↦ envelope A omega (h z))
      T_phys μC kappa K_env (5 / 2) z₀)
    (hRem51Pt : ∀ z, RemainderPointwise h E_phys T_phys μC kappa C₅₁ z)
    (hRem51Loc : ∀ z₀,
      ContDiffOn ℝ 4 (normalizedRemainder h E_phys T_phys) (halfSlab h z₀) ∧
      S05.Prop01ClosureComparison.RemainderHolder h E_phys T_phys μC kappa alphaStar C₅₁ z₀)
    (hOrd4 : ∀ s, |ordinary (h ∘ Z_phys) 4 (normalizedRemainder h E_phys T_phys ∘ Z_phys) s| ≤
      CR_ord * envelope A omega (h (Z_phys s)) ^ kappa) :
    RemainderHolder ΨR 1 A h (h ∘ Z_phys)
      (fun s ↦ (normalizedRemainder h E_phys T_phys ∘ Z_phys) s * (h ∘ Z_phys) s) Z_phys := by
  let W := fun z ↦ envelope A omega (h z)
  let r_phys := normalizedRemainder h E_phys T_phys
  let r := r_phys ∘ Z_phys
  have hRemFun : (fun s ↦ ((r_phys ∘ Z_phys) s * (h ∘ Z_phys) s) / (h ∘ Z_phys) s) = r := by
    funext s
    exact mul_div_cancel_right₀ _ (hp (Z_phys s)).ne'
  change ∀ s₀ s₁ s₂ : ℝ,
    |Z_phys s₁ - Z_phys s₀| < h (Z_phys s₀) / 2 →
    |Z_phys s₂ - Z_phys s₀| < h (Z_phys s₀) / 2 →
    |(h (Z_phys s₀)) ^ (12 : ℕ) *
      (iteratedDeriv 4 (fun s ↦ (r s * (h ∘ Z_phys) s) / (h ∘ Z_phys) s) s₂ -
        iteratedDeriv 4 (fun s ↦ (r s * (h ∘ Z_phys) s) / (h ∘ Z_phys) s) s₁)| ≤
      ΨR * envelope (1 * A) omega (h (Z_phys s₀)) ^ kappa *
        naturalDistance h (Z_phys s₁) (Z_phys s₂) ^ alphaStar
  intro s₀ s₁ s₂ hs₁ hs₂
  rw [hRemFun, one_mul]
  let c := Z_phys s₀
  let x := Z_phys s₁
  let y := Z_phys s₂
  have hc0 : 0 < h c := hp c
  have hContZ : Continuous Z_phys :=
    continuous_iff_continuousAt.mpr fun s ↦ (hZ_ax s).differentiableAt.continuousAt
  have hZ10 : ContDiff ℝ 10 Z_phys := contDiff_inverseLabel hp hZ_ax 10 hh10
  have hh1 : ContDiff ℝ 1 h := hh10.of_le (by norm_num)
  have hBandEnv : ∀ z ∈ Icc (c - h c) (c + h c),
      h c / 2 ≤ h z ∧ h z ≤ 2 * h c ∧ W z ≤ (2 : ℝ) ^ omega * W c :=
    half_interval_band_and_env hh1 hp (fun z ↦ (hDerivLe z).trans hA_half) hA0 hω0 c
  have hx_hs : x ∈ halfSlab h c := by
    have := abs_lt.mp hs₁
    exact ⟨by linarith, by linarith⟩
  have hy_hs : y ∈ halfSlab h c := by
    have := abs_lt.mp hs₂
    exact ⟨by linarith, by linarith⟩
  have hSubHS : halfSlab h c ⊆ Icc (c - h c) (c + h c) := fun z hz ↦
    ⟨by linarith [hz.1, hc0], by linarith [hz.2, hc0]⟩
  have hSubUccHS : [[x, y]] ⊆ halfSlab h c := by
    intro z hz
    rw [Set.mem_uIcc] at hz
    rcases hz with ⟨hxz, hzy⟩ | ⟨hyz, hzx⟩
    · exact ⟨hx_hs.1.trans_le hxz, hzy.trans_lt hy_hs.2⟩
    · exact ⟨hy_hs.1.trans_le hyz, hzx.trans_lt hx_hs.2⟩
  have hSubUcc : [[x, y]] ⊆ Icc (c - h c) (c + h c) := hSubUccHS.trans hSubHS
  obtain ⟨hr4, hHold51⟩ := hRem51Loc c
  let I_pre := Z_phys ⁻¹' halfSlab h c
  have hOpenPre : IsOpen I_pre := isOpen_Ioo.preimage hContZ
  have hs₁_pre : s₁ ∈ I_pre := hx_hs
  have hs₂_pre : s₂ ∈ I_pre := hy_hs
  have hMapPre : MapsTo Z_phys I_pre (halfSlab h c) := mapsTo_preimage Z_phys (halfSlab h c)
  have hH7 : ContDiffOn ℝ 7 (h ∘ Z_phys) I_pre :=
    ((hh10.of_le (by norm_num)).comp (hZ10.of_le (by norm_num))).contDiffOn
  have hr4Pre : ContDiffOn ℝ 4 r I_pre := hr4.comp (hZ10.of_le (by norm_num)).contDiffOn hMapPre
  have hOrdSum : ∀ s ∈ I_pre,
      ordinary (h ∘ Z_phys) 4 r s =
        (∑ i ∈ Finset.range 4,
          physicalEval h T_phys (coefficient 4 i) (Z_phys s) * iterateD h i r_phys (Z_phys s)) +
          iterateD h 4 r_phys (Z_phys s) := by
    intro s hs
    have hEqSum := ordinary_eq_sum_coefficients (h := h) (Z := Z_phys) (f := r) hOpenPre
      (hH7.of_le (by norm_num)) hr4Pre (fun u _ ↦ (hp _).ne')
      (fun u _ ↦ hh10.differentiable (by norm_num) _)
      (fun u _ k _ hk4 ↦ hh10.differentiable_iteratedDeriv k
        (by exact_mod_cast (hk4.trans_lt (by norm_num) : k < 10)) _)
      (fun u _ ↦ hZ_ax u) hs
    rw [hEqSum]
    dsimp only
    conv_lhs => rw [Finset.sum_range_succ]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi4 : i ≤ 4 := by have := Finset.mem_range.mp hi; omega
      have hNP := naturalPower_comp_eqOn isOpen_Ioo hOpenPre hi4 (hh10.of_le (by norm_num)).contDiffOn
        hr4 hMapPre (fun z _ ↦ (hp z).ne') (fun u _ ↦ hZ_ax u) hs
      rw [hNP, physicalEval_eq_evaluate_zero (coefficient_weight 4 i)]
      rfl
    · have hNP := naturalPower_comp_eqOn isOpen_Ioo hOpenPre (j := 4) le_rfl
        (hh10.of_le (by norm_num)).contDiffOn hr4 hMapPre (fun z _ ↦ (hp z).ne')
        (fun u _ ↦ hZ_ax u) hs
      rw [hNP, evaluate_coefficient_4_4, one_mul]
      rfl
  let C_rem_pt := remainderConstant C₅₁ (5 / 2) K_env μC kappa
  let C_comp := remainderConstant 1 (5 / 2) K_env μC kappa
  have hF0 : (0 : ℝ) ≤ 5 / 2 := by norm_num
  have hCpt0 : 0 ≤ C_rem_pt := remainderConstant_nonneg hC₅₁ hF0 (zero_le_one.trans hK1) μC_pos.le
  have hCc0 : 0 ≤ C_comp := remainderConstant_nonneg zero_le_one hF0 (zero_le_one.trans hK1) μC_pos.le
  have hKappaPos : 0 < kappa := by linarith [kappa_bounds.1]
  have hContOnUcc : ContinuousOn h [[x, y]] := hh10.continuous.continuousOn
  have hArc := arc_distance_comparison hc0 hContOnUcc
    (fun z hz ↦ ⟨(hBandEnv z (hSubUcc hz)).1, (hBandEnv z (hSubUcc hz)).2.1⟩)
  have hGapRpow : (|x - y| / h c) ^ alphaStar ≤ 2 * naturalDistance h x y ^ alphaStar := by
    have hd0 : 0 ≤ naturalDistance h x y := abs_nonneg _
    rw [abs_sub_comm x y]
    have hR : (|y - x| / h c) ^ alphaStar ≤ (2 * naturalDistance h x y) ^ alphaStar :=
      Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hc0.le) hArc.1 (by unfold alphaStar; norm_num)
    rw [Real.mul_rpow zero_le_two hd0] at hR
    have h2 : (2 : ℝ) ^ alphaStar ≤ 2 := by
      unfold alphaStar
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    exact hR.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hd0 _))
  have h4Term : |iterateD h 4 r_phys y - iterateD h 4 r_phys x| ≤
      2 * C₅₁ * C_comp * W c ^ kappa * naturalDistance h x y ^ alphaStar := by
    have hCompLe : comparisonScale h T_phys μC kappa c ≤ C_comp * W c ^ kappa := by
      have hScr := screenedJetSup_le (ν := kappa) hKappaPos.le (hEnvPt c)
      have hLoc := localJetSup_le hc0.le hKappaPos.le le_rfl (hEnvPt c)
      have hMuPow : 0 ≤ μC ^ (-1 / 2 : ℝ) := Real.rpow_nonneg μC_pos.le _
      unfold comparisonScale
      calc μC ^ (-1 / 2 : ℝ) * screenedJetSup h T_phys μC kappa c + localJetSup h T_phys kappa kappa c
          ≤ μC ^ (-1 / 2 : ℝ) * ((5 / 2) * K_env ^ kappa * W c ^ kappa) +
              (5 / 2) * K_env ^ kappa * W c ^ kappa := by
            gcongr
        _ = C_comp * W c ^ kappa := by
            dsimp [C_comp]; unfold remainderConstant; ring
    have hH := hHold51 y hy_hs x hx_hs
    rw [abs_sub_comm y x] at hH
    calc |iterateD h 4 r_phys y - iterateD h 4 r_phys x|
        ≤ C₅₁ * comparisonScale h T_phys μC kappa c * (|x - y| / h c) ^ alphaStar := hH
      _ ≤ C₅₁ * (C_comp * W c ^ kappa) * (2 * naturalDistance h x y ^ alphaStar) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hCompLe hC₅₁) hGapRpow
            (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hc0.le) _)
            (mul_nonneg hC₅₁ (mul_nonneg hCc0 (Real.rpow_nonneg ((hEnvPt c).nonneg c) _)))
      _ = 2 * C₅₁ * C_comp * W c ^ kappa * naturalDistance h x y ^ alphaStar := by ring
  have hLowerTerm (i : ℕ) (hi : i ∈ Finset.range 4) :
      |physicalEval h T_phys (coefficient 4 i) y * iterateD h i r_phys y -
          physicalEval h T_phys (coefficient 4 i) x * iterateD h i r_phys x| ≤
        4 * (C_rem_pt * (2 ^ omega) ^ kappa * lowerTermMass K_env i) *
          W c ^ kappa * naturalDistance h x y ^ alphaStar := by
    have hi4 : i ≤ 3 := by have := Finset.mem_range.mp hi; omega
    let g := fun z ↦ physicalEval h T_phys (coefficient 4 i) z * iterateD h i r_phys z
    let num := fun z ↦
      physicalEval h T_phys (differentiate (coefficient 4 i)) z * iterateD h i r_phys z +
        physicalEval h T_phys (coefficient 4 i) z * iterateD h (i + 1) r_phys z
    have hDiffI : ∀ z ∈ halfSlab h c, DifferentiableAt ℝ (iterateD h i r_phys) z := by
      intro z hz
      have hSm := contDiffOn_iterateD isOpen_Ioo (by omega : i ≤ 4)
        (hh10.of_le (by norm_num)).contDiffOn hr4
      have hne : ((4 - i : ℕ) : WithTop ℕ∞) ≠ 0 := by
        exact_mod_cast (show 4 - i ≠ 0 by omega)
      exact (hSm.differentiableOn hne z hz).differentiableAt (isOpen_Ioo.mem_nhds hz)
    have hDerivG : ∀ z ∈ halfSlab h c, HasDerivAt g (num z / h z) z := by
      intro z hz
      have hne : h z ≠ 0 := (hp z).ne'
      have hC_der : HasDerivAt (physicalEval h T_phys (coefficient 4 i))
          (physicalEval h T_phys (differentiate (coefficient 4 i)) z / h z) z :=
        hasDerivAt_physicalEval T_phys (by norm_num) (coefficient_weight 4 i).valid hne
          (fun j hj5 ↦ hh10.differentiable_iteratedDeriv j (by exact_mod_cast (by omega : j < 10)) z)
      have hR_der : HasDerivAt (iterateD h i r_phys) (iterateD h (i + 1) r_phys z / h z) z := by
        refine (hDiffI z hz).hasDerivAt.congr_deriv ?_
        change deriv (iterateD h i r_phys) z = (h z * deriv (iterateD h i r_phys) z) / h z
        field_simp [hne]
      refine (hC_der.mul hR_der).congr_deriv ?_
      dsimp only [num]
      ring
    have hNumBd : ∀ z ∈ halfSlab h c,
        |num z| ≤ C_rem_pt * (2 ^ omega) ^ kappa * lowerTermMass K_env i * W c ^ kappa := by
      intro z hz
      have hzEnv := hEnvPt z
      have hW_ratio : W z ≤ (2 : ℝ) ^ omega * W c := (hBandEnv z (hSubHS hz)).2.2
      have hW_nn : 0 ≤ W z := hzEnv.nonneg z
      have hWc_nn : 0 ≤ W c := (hEnvPt c).nonneg c
      have hW_le1 : W z ≤ 1 := (le_mul_of_one_le_left hW_nn hK1).trans hzEnv.small
      have hW_pow_ratio : W z ^ kappa ≤ (2 ^ omega) ^ kappa * W c ^ kappa := by
        rw [← Real.mul_rpow (by positivity) hWc_nn]
        exact Real.rpow_le_rpow hW_nn hW_ratio hKappaPos.le
      let s_loc := K_env * W z
      have hs_nn : 0 ≤ s_loc := mul_nonneg (zero_le_one.trans hK1) hW_nn
      have hJetsZ : ∀ k, 1 ≤ k → k ≤ 10 → |jet h k z| ≤ s_loc ^ min (k : ℝ) kappa := by
        intro k hk hk10
        have hSc := hzEnv.local_jets z ⟨sub_le_self _ (hp z).le, le_add_of_nonneg_right (hp z).le⟩
        exact (abs_jet_le hKappaPos (a := fun m ↦ jet h m z) hk hk10).trans
          (Real.rpow_le_rpow (jetScale_nonneg kappa 10 _) hSc (le_min (Nat.cast_nonneg _) hKappaPos.le))
      have hEvalC_diff :
          |physicalEval h T_phys (differentiate (coefficient 4 i)) z| ≤
            coefficientMass (differentiate (coefficient 4 i)) * (5 / 2) *
              s_loc ^ min ((4 - i + 1 : ℕ) : ℝ) kappa := by
        have hV := differentiate_valid (by norm_num : 1 ≤ 5) (coefficient_weight 4 i).valid
        have hAb := abs_evaluate_le (θ := forceRatio h T_phys z) hV hKappaPos.le hs_nn hzEnv.small
          (abs_inverseSlope_le_one h z) (fun k hk hk6 ↦ hJetsZ k hk (by omega))
        refine hAb.trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hT_bd z) (Real.rpow_nonneg hs_nn _))
          (coefficientMass_nonneg _)
      have hRem_i : |iterateD h i r_phys z| ≤ C_rem_pt * W z ^ min ((4 + i : ℕ) : ℝ) kappa :=
        abs_iterateD_remainder_le (hp z).le μC_pos.le hKappaPos.le hC₅₁ hzEnv (hRem51Pt z) (by omega)
      have hRem_succ : |iterateD h (i + 1) r_phys z| ≤ C_rem_pt * W z ^ kappa := by
        have hR := abs_iterateD_remainder_le (hp z).le μC_pos.le hKappaPos.le hC₅₁
          hzEnv (hRem51Pt z) (by omega : i + 1 ≤ 4)
        have hMin : min ((4 + (i + 1) : ℕ) : ℝ) kappa = kappa := by
          apply min_eq_right
          have hk5 := kappa_bounds.2
          have hi4' : (5 : ℝ) ≤ ((4 + (i + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ 4 + (i + 1))
          linarith
        rwa [hMin] at hR
      have hTerm1 :
          |physicalEval h T_phys (differentiate (coefficient 4 i)) z * iterateD h i r_phys z| ≤
            C_rem_pt * (2 ^ omega) ^ kappa *
              (coefficientMass (differentiate (coefficient 4 i)) * (5 / 2) * K_env ^ kappa) *
              W c ^ kappa := by
        have hProdPow : s_loc ^ min ((4 - i + 1 : ℕ) : ℝ) kappa * W z ^ min ((4 + i : ℕ) : ℝ) kappa ≤
            K_env ^ kappa * W z ^ kappa := by
          by_cases hi0 : i = 0
          · subst hi0
            have hMin1 : min ((4 - 0 + 1 : ℕ) : ℝ) kappa = kappa := by
              have hFive : ((4 - 0 + 1 : ℕ) : ℝ) = 5 := by norm_num
              rw [hFive]
              exact min_eq_right (by linarith [kappa_bounds.2])
            have hW1 : W z ^ min ((4 + 0 : ℕ) : ℝ) kappa ≤ 1 :=
              Real.rpow_le_one hW_nn hW_le1 (le_min (Nat.cast_nonneg _) hKappaPos.le)
            rw [hMin1, Real.mul_rpow (zero_le_one.trans hK1) hW_nn]
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hW1
              (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hK1) _) (Real.rpow_nonneg hW_nn _))
          · have hMin2 : min ((4 + i : ℕ) : ℝ) kappa = kappa := by
              apply min_eq_right
              have : (5 : ℝ) ≤ ((4 + i : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ 4 + i)
              linarith [this, kappa_bounds.2]
            have hS1 : s_loc ^ min ((4 - i + 1 : ℕ) : ℝ) kappa ≤ 1 :=
              Real.rpow_le_one hs_nn hzEnv.small (le_min (Nat.cast_nonneg _) hKappaPos.le)
            have hK1_pow : 1 ≤ K_env ^ kappa := Real.one_le_rpow hK1 hKappaPos.le
            rw [hMin2]
            calc s_loc ^ min ((4 - i + 1 : ℕ) : ℝ) kappa * W z ^ kappa
                ≤ 1 * W z ^ kappa := mul_le_mul_of_nonneg_right hS1 (Real.rpow_nonneg hW_nn _)
              _ ≤ K_env ^ kappa * W z ^ kappa :=
                  mul_le_mul_of_nonneg_right hK1_pow (Real.rpow_nonneg hW_nn _)
        have hEval_nn : 0 ≤ coefficientMass (differentiate (coefficient 4 i)) * (5 / 2) :=
          mul_nonneg (coefficientMass_nonneg _) (by norm_num)
        rw [abs_mul]
        calc |physicalEval h T_phys (differentiate (coefficient 4 i)) z| * |iterateD h i r_phys z|
            ≤ (coefficientMass (differentiate (coefficient 4 i)) * (5 / 2) *
                s_loc ^ min ((4 - i + 1 : ℕ) : ℝ) kappa) *
                (C_rem_pt * W z ^ min ((4 + i : ℕ) : ℝ) kappa) :=
              mul_le_mul hEvalC_diff hRem_i (abs_nonneg _) (mul_nonneg hEval_nn (Real.rpow_nonneg hs_nn _))
          _ = coefficientMass (differentiate (coefficient 4 i)) * (5 / 2) * C_rem_pt *
                (s_loc ^ min ((4 - i + 1 : ℕ) : ℝ) kappa * W z ^ min ((4 + i : ℕ) : ℝ) kappa) := by ring
          _ ≤ coefficientMass (differentiate (coefficient 4 i)) * (5 / 2) * C_rem_pt *
                (K_env ^ kappa * W z ^ kappa) :=
              mul_le_mul_of_nonneg_left hProdPow (mul_nonneg hEval_nn hCpt0)
          _ ≤ coefficientMass (differentiate (coefficient 4 i)) * (5 / 2) * C_rem_pt *
                (K_env ^ kappa * ((2 ^ omega) ^ kappa * W c ^ kappa)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hW_pow_ratio (Real.rpow_nonneg (zero_le_one.trans hK1) _))
                (mul_nonneg hEval_nn hCpt0)
          _ = C_rem_pt * (2 ^ omega) ^ kappa *
                (coefficientMass (differentiate (coefficient 4 i)) * (5 / 2) * K_env ^ kappa) *
                W c ^ kappa := by ring
      have hTerm2 :
          |physicalEval h T_phys (coefficient 4 i) z * iterateD h (i + 1) r_phys z| ≤
            C_rem_pt * (2 ^ omega) ^ kappa * (coefficientMass (coefficient 4 i) * (5 / 2)) *
              W c ^ kappa := by
        have hEval0 : |physicalEval h T_phys (coefficient 4 i) z| ≤
            coefficientMass (coefficient 4 i) * (5 / 2) := by
          have hAb := abs_evaluate_le (θ := forceRatio h T_phys z)
            (coefficient_weight 4 i).valid hKappaPos.le hs_nn hzEnv.small
            (abs_inverseSlope_le_one h z) (fun k hk hk5 ↦ hJetsZ k hk (by omega))
          have hS1 : s_loc ^ min ((4 - i : ℕ) : ℝ) kappa ≤ 1 :=
            Real.rpow_le_one hs_nn hzEnv.small (le_min (Nat.cast_nonneg _) hKappaPos.le)
          calc |physicalEval h T_phys (coefficient 4 i) z|
              ≤ coefficientMass (coefficient 4 i) * ((1 + |forceRatio h T_phys z|) *
                  s_loc ^ min ((4 - i : ℕ) : ℝ) kappa) := hAb
            _ ≤ coefficientMass (coefficient 4 i) * ((5 / 2) * 1) :=
                mul_le_mul_of_nonneg_left (mul_le_mul (hT_bd z) hS1 (Real.rpow_nonneg hs_nn _)
                  (by norm_num)) (coefficientMass_nonneg _)
            _ = coefficientMass (coefficient 4 i) * (5 / 2) := by ring
        rw [abs_mul]
        calc |physicalEval h T_phys (coefficient 4 i) z| * |iterateD h (i + 1) r_phys z|
            ≤ (coefficientMass (coefficient 4 i) * (5 / 2)) * (C_rem_pt * W z ^ kappa) :=
              mul_le_mul hEval0 hRem_succ (abs_nonneg _)
                (mul_nonneg (coefficientMass_nonneg _) (by norm_num))
          _ ≤ (coefficientMass (coefficient 4 i) * (5 / 2)) *
                (C_rem_pt * ((2 ^ omega) ^ kappa * W c ^ kappa)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW_pow_ratio hCpt0)
                (mul_nonneg (coefficientMass_nonneg _) (by norm_num))
          _ = C_rem_pt * (2 ^ omega) ^ kappa * (coefficientMass (coefficient 4 i) * (5 / 2)) *
                W c ^ kappa := by ring
      calc |num z|
          ≤ |physicalEval h T_phys (differentiate (coefficient 4 i)) z * iterateD h i r_phys z| +
              |physicalEval h T_phys (coefficient 4 i) z * iterateD h (i + 1) r_phys z| :=
            abs_add_le _ _
        _ ≤ C_rem_pt * (2 ^ omega) ^ kappa *
              (coefficientMass (differentiate (coefficient 4 i)) * (5 / 2) * K_env ^ kappa) *
              W c ^ kappa +
              C_rem_pt * (2 ^ omega) ^ kappa * (coefficientMass (coefficient 4 i) * (5 / 2)) *
              W c ^ kappa := add_le_add hTerm1 hTerm2
        _ = C_rem_pt * (2 ^ omega) ^ kappa * lowerTermMass K_env i * W c ^ kappa := by
            unfold lowerTermMass; ring
    let M_i := C_rem_pt * (2 ^ omega) ^ kappa * lowerTermMass K_env i * W c ^ kappa
    have hM_i0 : 0 ≤ M_i :=
      mul_nonneg (mul_nonneg (mul_nonneg hCpt0 (Real.rpow_nonneg (by positivity) _))
        (lowerTermMass_nonneg (zero_le_one.trans hK1) i))
        (Real.rpow_nonneg ((hEnvPt c).nonneg c) _)
    have hSlopeG : ∀ z ∈ halfSlab h c, ‖num z / h z‖ ≤ 2 * M_i / h c := by
      intro z hz
      have hhz : h c / 2 ≤ h z := (hBandEnv z (hSubHS hz)).1
      have hhzPos : 0 < h z := (half_pos hc0).trans_le hhz
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hhzPos]
      calc |num z| / h z ≤ M_i / h z := div_le_div_of_nonneg_right (hNumBd z hz) hhzPos.le
        _ ≤ M_i / (h c / 2) := div_le_div_of_nonneg_left hM_i0 (half_pos hc0) hhz
        _ = 2 * M_i / h c := by ring
    have hLip := (convex_Ioo (c - h c / 2) (c + h c / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz ↦ (hDerivG z hz).hasDerivWithinAt) hSlopeG hx_hs hy_hs
    rw [Real.norm_eq_abs] at hLip
    have hGap1 : |y - x| / h c ≤ 1 := by
      have h1 : |y - x| ≤ h c := by
        have := abs_lt.mp hs₁; have := abs_lt.mp hs₂
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact (div_le_iff₀ hc0).2 (by simpa only [one_mul] using h1)
    have hPow1 : |y - x| / h c ≤ (|y - x| / h c) ^ alphaStar := by
      unfold alphaStar
      have hPow1' : (|y - x| / h c) ^ (1 : ℝ) ≤ (|y - x| / h c) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (abs_nonneg _) hc0.le) hGap1
          (by norm_num) (by norm_num)
      simpa only [Real.rpow_one] using hPow1'
    have hGapRpowYX : (|y - x| / h c) ^ alphaStar ≤ 2 * naturalDistance h x y ^ alphaStar := by
      simpa only [abs_sub_comm y x] using hGapRpow
    calc |g y - g x|
        ≤ (2 * M_i / h c) * |y - x| := hLip
      _ = 2 * M_i * (|y - x| / h c) := by ring
      _ ≤ 2 * M_i * (|y - x| / h c) ^ alphaStar := mul_le_mul_of_nonneg_left hPow1 (by positivity)
      _ ≤ 2 * M_i * (2 * naturalDistance h x y ^ alphaStar) :=
          mul_le_mul_of_nonneg_left hGapRpowYX (by positivity)
      _ = 4 * (C_rem_pt * (2 ^ omega) ^ kappa * lowerTermMass K_env i) *
            W c ^ kappa * naturalDistance h x y ^ alphaStar := by
          dsimp only [M_i]; ring
  let M_lower := ∑ i ∈ Finset.range 4,
    C_rem_pt * (2 ^ omega) ^ kappa * lowerTermMass K_env i
  let C_ord := 4 * M_lower + 2 * C₅₁ * C_comp
  have hOrdHolder :
      |ordinary (h ∘ Z_phys) 4 r (S_inv y) - ordinary (h ∘ Z_phys) 4 r (S_inv x)| ≤
        (C_ord * W c ^ kappa) * naturalDistance h x y ^ alphaStar := by
    rw [show S_inv y = s₂ from hInvR s₂, show S_inv x = s₁ from hInvR s₁,
      hOrdSum s₂ hs₂_pre, hOrdSum s₁ hs₁_pre]
    have hDiffEq :
        ((∑ i ∈ Finset.range 4,
            physicalEval h T_phys (coefficient 4 i) y * iterateD h i r_phys y) +
            iterateD h 4 r_phys y) -
          ((∑ i ∈ Finset.range 4,
            physicalEval h T_phys (coefficient 4 i) x * iterateD h i r_phys x) +
            iterateD h 4 r_phys x) =
          (∑ i ∈ Finset.range 4,
            (physicalEval h T_phys (coefficient 4 i) y * iterateD h i r_phys y -
              physicalEval h T_phys (coefficient 4 i) x * iterateD h i r_phys x)) +
            (iterateD h 4 r_phys y - iterateD h 4 r_phys x) := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [hDiffEq]
    calc |(_ + _)|
        ≤ |∑ i ∈ Finset.range 4,
            (physicalEval h T_phys (coefficient 4 i) y * iterateD h i r_phys y -
              physicalEval h T_phys (coefficient 4 i) x * iterateD h i r_phys x)| +
            |iterateD h 4 r_phys y - iterateD h 4 r_phys x| := abs_add_le _ _
      _ ≤ (∑ i ∈ Finset.range 4,
            |physicalEval h T_phys (coefficient 4 i) y * iterateD h i r_phys y -
              physicalEval h T_phys (coefficient 4 i) x * iterateD h i r_phys x|) +
            |iterateD h 4 r_phys y - iterateD h 4 r_phys x| :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
      _ ≤ (∑ i ∈ Finset.range 4,
            4 * (C_rem_pt * (2 ^ omega) ^ kappa * lowerTermMass K_env i) *
              W c ^ kappa * naturalDistance h x y ^ alphaStar) +
            2 * C₅₁ * C_comp * W c ^ kappa * naturalDistance h x y ^ alphaStar :=
          add_le_add (Finset.sum_le_sum fun i hi ↦ hLowerTerm i hi) h4Term
      _ = (C_ord * W c ^ kappa) * naturalDistance h x y ^ alphaStar := by
          dsimp only [C_ord, M_lower]
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
  let B_factor := CR_ord * (2 ^ omega) ^ kappa
  have hB0 : 0 ≤ B_factor * W c ^ kappa :=
    mul_nonneg (mul_nonneg hCR0 (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg ((hEnvPt c).nonneg c) _)
  have hPointX : |ordinary (h ∘ Z_phys) 4 r (S_inv x)| ≤ B_factor * W c ^ kappa := by
    rw [show S_inv x = s₁ from hInvR s₁]
    have hWx := (hBandEnv x (hSubHS hx_hs)).2.2
    have hWxPow : W x ^ kappa ≤ (2 ^ omega) ^ kappa * W c ^ kappa := by
      rw [← Real.mul_rpow (by positivity) ((hEnvPt c).nonneg c)]
      exact Real.rpow_le_rpow ((hEnvPt x).nonneg x) hWx hKappaPos.le
    exact (hOrd4 s₁).trans ((mul_le_mul_of_nonneg_left hWxPow hCR0).trans_eq (by
      dsimp only [B_factor]; ring))
  have hShort : |y - x| ≤ h c := by
    have := abs_lt.mp hs₁; have := abs_lt.mp hs₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hFrozen := frozenLabelFourth_increment_le (h := h) (Z := Z_phys) (S := S_inv) (r := r)
    (c := c) (δ := A) (α := alphaStar) (B := B_factor * W c ^ kappa) (C := C_ord * W c ^ kappa)
    hc0 hA0 (by unfold alphaStar; norm_num) (by unfold alphaStar; norm_num) hB0
    (fun z _ ↦ hh1.differentiable one_ne_zero z)
    (fun z hz ↦ ⟨(hBandEnv z (hSubUcc hz)).1, (hBandEnv z (hSubUcc hz)).2.1⟩)
    (fun z _ ↦ hDerivLe z) hShort (hInvL x) (hInvL y) hPointX hOrdHolder
  rw [show S_inv y = s₂ from hInvR s₂, show S_inv x = s₁ from hInvR s₁] at hFrozen
  refine hFrozen.trans ?_
  have hDelta : A ≤ 1 := hA_half.trans (by norm_num)
  have hCoefLe : (2 : ℝ) ^ (12 : ℕ) * (C_ord * W c ^ kappa + 96 * A * (B_factor * W c ^ kappa)) ≤
      ΨR * W c ^ kappa := by
    have h1 : C_ord * W c ^ kappa + 96 * A * (B_factor * W c ^ kappa) ≤
        (C_ord + 96 * B_factor) * W c ^ kappa := by
      have hMul : 96 * A * (B_factor * W c ^ kappa) ≤ 96 * 1 * (B_factor * W c ^ kappa) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDelta (by norm_num)) hB0
      linarith
    calc (2 : ℝ) ^ (12 : ℕ) * (C_ord * W c ^ kappa + 96 * A * (B_factor * W c ^ kappa))
        ≤ (2 : ℝ) ^ (12 : ℕ) * ((C_ord + 96 * B_factor) * W c ^ kappa) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ordinaryHolderConstant C₅₁ K_env CR_ord * W c ^ kappa := by
          unfold ordinaryHolderConstant; ring
      _ ≤ ΨR * W c ^ kappa :=
          mul_le_mul_of_nonneg_right hC_ord_le (Real.rpow_nonneg ((hEnvPt c).nonneg c) _)
  exact mul_le_mul_of_nonneg_right hCoefLe (Real.rpow_nonneg (abs_nonneg _) _)

/-- Lemma F.4 (`boot:closure-recovery`, `reference/manuscript/proof-bootstrap-support.tex`,
lines 179–192) from Proposition 7.1, Proposition 5.1, and Theorem 5.2. -/
theorem of_inputs
    (h51 : S05.Prop01Statement.statement)
    (h52 : S05.Theorem02Statement.statement)
    (h71 : S07.Prop01Statement.statement) :
    Lemma04Statement.statement := by
  intro Bd C₄ hBd hC4
  have hωPos : 0 < omega := omega_bounds.1
  have hωLt1 : omega < 1 := omega_bounds.2
  have hαPos : 0 < alphaStar := by unfold alphaStar; norm_num
  have hαLt1 : alphaStar < 1 := by unfold alphaStar; norm_num
  have hκGt4 : 4 < kappa := kappa_bounds.1
  have hκLt5 : kappa < 5 := kappa_bounds.2
  have hκ1 : 1 ≤ kappa := by linarith
  obtain ⟨CD, hCD, KE, hKE, BD, hBD, hWinData⟩ :=
    @window_data_of_slice_estimates alphaStar omega μC 1 C₄ energyConstant Bd
      hαPos hαLt1 hωPos hωLt1 μC_pos le_rfl hC4 energyConstant_nonneg hBd
  have hTwoOmega : 1 ≤ (2 : ℝ) ^ omega :=
    Real.one_le_rpow (by norm_num) hωPos.le
  obtain ⟨M₂, hM₂, C_t2, hC_t2, h52_ke⟩ :=
    h52 alphaStar hαPos hαLt1 ((2 : ℝ) ^ omega) 2 BD hTwoOmega (by norm_num) hBD
  obtain ⟨ε_t2, hε_t2, hWin52⟩ := h52_ke KE hKE
  obtain ⟨C₅₁, hC₅₁, δ₅₁, hδ₅₁, hProp51⟩ :=
    h51 (ν := kappa) (α₅ := alphaStar) (μ := μC) hκGt4 hκLt5 hαPos hαLt1 μC_pos le_rfl
  let C₅ : ℝ := max 1 (C_t2 * CD ^ kappa)
  let K_env : ℝ := (2 : ℝ) ^ omega * C₅
  let F_bd : ℝ := 5 / 2
  let C_rem_pt := remainderConstant C₅₁ F_bd K_env μC kappa
  let C_clos_pt := closureConstant C₅₁ F_bd K_env μC kappa
  let CR_ord := summedConstant K_env kappa C_rem_pt
  let Ce : ℝ := summedConstant K_env kappa C_clos_pt
  let CR0 : ℝ := Ce
  let ΨR : ℝ := max CR_ord (ordinaryHolderConstant C₅₁ K_env CR_ord)
  have hC₅_ge1 : 1 ≤ C₅ := le_max_left _ _
  have hK_env_ge1 : 1 ≤ K_env := by
    simpa only [one_mul] using mul_le_mul hTwoOmega hC₅_ge1 zero_le_one (by positivity)
  have hK_env0 : 0 ≤ K_env := zero_le_one.trans hK_env_ge1
  have hC_rem_pos : 0 < C_rem_pt := by
    dsimp only [C_rem_pt]; unfold remainderConstant
    have : 0 < μC ^ (-1 / 2 : ℝ) + 1 := add_pos_of_nonneg_of_pos (Real.rpow_nonneg μC_pos.le _) one_pos
    positivity
  have hC_clos_pos : 0 < C_clos_pt := by
    dsimp only [C_clos_pt]; unfold closureConstant
    have hq := quadraticConstant_pos
    have hKpow : 0 < K_env ^ kappa := Real.rpow_pos_of_pos (zero_lt_one.trans_le hK_env_ge1) _
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hq (by norm_num)) hKpow) hC_rem_pos.le
  have hCR_ord_pos : 0 < CR_ord := by
    dsimp only [CR_ord]; unfold Lemma04ClosureLabelBounds.summedConstant
    have := transferConstant_pos
    positivity
  have hCe_pos : 0 < Ce := by
    dsimp only [Ce]; unfold Lemma04ClosureLabelBounds.summedConstant
    have := transferConstant_pos
    positivity
  have hΨR_pos : 0 < ΨR := hCR_ord_pos.trans_le (le_max_left _ _)
  refine ⟨C₅, CR0, ΨR, Ce, hC₅_ge1, hCe_pos, hΨR_pos, hCe_pos, ?_⟩
  intro Cσ hCσ
  have hCσ_pos : 0 < Cσ := zero_lt_one.trans_le hCσ
  obtain ⟨ε₁, hε₁, hSliceWin⟩ := hWinData hCσ M₂ ε_t2 hM₂ hε_t2
  let A_max : ℝ := min (1 / (4 * K_env))
    (min (δ₅₁ / K_env)
      (min (μC / (4 * kappa * omega))
        (min (Real.sqrt (0.0025 / (CR0 * (5 / 2)))) (Real.exp (-(1 / M₂)) / CD))))
  have hA_max : 0 < A_max := by
    have hκ0 : 0 < kappa := by linarith
    have hCR0_pos : 0 < CR0 := hCe_pos
    have hCD_pos : 0 < CD := by linarith
    refine lt_min (div_pos one_pos (by positivity))
      (lt_min (div_pos hδ₅₁ (by positivity))
        (lt_min (div_pos μC_pos (by positivity))
          (lt_min (Real.sqrt_pos.mpr (div_pos (by norm_num) (mul_pos hCR0_pos (by norm_num))))
            (div_pos (Real.exp_pos _) hCD_pos))))
  refine ⟨min ε₁ (A_max / Cσ), lt_min hε₁ (div_pos hA_max hCσ_pos), ?_⟩
  intro L hL S hSε
  let _ : Fact (0 < L) := ⟨hL⟩
  have hε₁_le : S.ε ≤ ε₁ := hSε.trans (min_le_left _ _)
  let A : ℝ := Cσ * S.ε
  have hA_pos : 0 < A := mul_pos hCσ_pos S.hε
  have hA_le : A ≤ A_max := by
    simpa only [A, mul_comm Cσ S.ε] using (le_div_iff₀ hCσ_pos).mp (hSε.trans (min_le_right _ _))
  have hKA4 : 4 * K_env * A ≤ 1 := by
    have h := hA_le.trans (min_le_left _ _)
    have hh := (le_div_iff₀ (show (0 : ℝ) < 4 * K_env by positivity)).mp h
    linarith
  have hA_half : A ≤ 1 / 2 := by nlinarith [hKA4, hK_env_ge1]
  have hA_delta51 : K_env * A ≤ δ₅₁ := by
    have h := hA_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    simpa only [mul_comm K_env A] using (le_div_iff₀ (zero_lt_one.trans_le hK_env_ge1)).mp h
  have hA_mu : 4 * kappa * omega * A ≤ μC := by
    have h := hA_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hh := (le_div_iff₀ (show (0 : ℝ) < 4 * kappa * omega by positivity)).mp h
    linarith
  have hA_sq : CR0 * (5 / 2) * A ^ 2 ≤ 0.0025 := by
    have h := hA_le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hSq : A ^ 2 ≤ (Real.sqrt (0.0025 / (CR0 * (5 / 2)))) ^ 2 :=
      (sq_le_sq₀ hA_pos.le (Real.sqrt_nonneg _)).mpr h
    rw [Real.sq_sqrt (div_nonneg (by norm_num) (by have : 0 < CR0 := hCe_pos; positivity))] at hSq
    exact (le_div_iff₀' (show (0 : ℝ) < CR0 * (5 / 2) by have : 0 < CR0 := hCe_pos; positivity)).mp hSq
  have hCD_A : CD * A ≤ Real.exp (-(1 / M₂)) := by
    have h := hA_le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    simpa only [mul_comm CD A] using (le_div_iff₀ (show (0 : ℝ) < CD by linarith)).mp h
  obtain ⟨valuesHi, hContHi, hEqHi, hSmoothPos⟩ := extension_regularity_and_smoothness hL h71 S
  have hSubTb : Icc 0 S.tb ⊆ lifespan S.T := fun t ht ↦
    ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt S.tb_mem.2⟩
  have hPosTb : ∀ t ∈ Icc 0 S.tb, ∀ z : AddCircle L, 0 < S.h t z := fun t ht z ↦
    S.positive t (hSubTb ht) z
  have hContLift : ContinuousOn (fun p : ℝ × ℝ ↦ liftCircle L (S.h p.1) p.2) (Icc 0 S.tb ×ˢ univ) := by
    refine (continuousOn_lift_littleHolder hContHi).congr ?_
    rintro ⟨t, z⟩ ⟨ht, _⟩
    exact congrArg (fun f ↦ liftCircle L f z) (funext fun x ↦ (congrFun (hEqHi t ht) x).symm)
  have hTenCont : ContinuousOn (tension 1 1 S.h S.u S.π) (Icc 0 S.tb) :=
    (continuousOn_tension S.regularity S.positive S.stokes).mono hSubTb
  let T_cut : ℝ → ℝ := (Icc 0 S.tb).piecewise (tension 1 1 S.h S.u S.π) (fun _ ↦ 0)
  have hT_meas : Measurable T_cut :=
    ContinuousOn.measurable_piecewise hTenCont (continuousOn_const (c := (0 : ℝ))) measurableSet_Icc
  let F_h : ℝ → HolderProfile L 10 alphaStar := fun t ↦ (valuesHi t).val
  have hF_h_eq : ∀ t ∈ Icc 0 S.tb, (F_h t).val = S.h t := fun t ht ↦ funext fun z ↦
    congrFun (hEqHi t ht) z
  have hF_graph_cont : ContinuousOn F_h (Icc 0 S.tb) :=
    continuous_subtype_val.comp_continuousOn hContHi
  let F_u : ℝ → ℝ → ℝ := fun t z ↦ CD * localScale Cσ S.ε (liftCircle L (S.h t) z)
  have hScale_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F_u p.1 p.2) (Icc 0 S.tb ×ˢ univ) := by
    have hMap : Continuous (fun r : ℝ ↦ CD * envelope (Cσ * S.ε) omega r) :=
      continuous_const.mul (continuous_const.mul
        ((Real.continuous_rpow_const hωPos.le).comp (continuous_const.min continuous_id)))
    exact hMap.comp_continuousOn hContLift
  have hF_u_pos : ∀ t ∈ Icc 0 S.tb, ∀ z, 0 < F_u t z := fun t ht z ↦ by
    have hp : 0 < liftCircle L (S.h t) z := hPosTb t ht _
    change 0 < CD * (A * min 1 (liftCircle L (S.h t) z) ^ omega)
    exact mul_pos (by linarith) (mul_pos hA_pos (Real.rpow_pos_of_pos (lt_min zero_lt_one hp) _))
  let F : WindowFamily L alphaStar ((2 : ℝ) ^ omega) 2 KE BD M₂ := {
    tb := S.tb
    h := F_h
    u := F_u
    velocity := S.u
    pressure := S.π
    period_pos := hL
    end_nonneg := S.tb_mem.1
    graph_continuous := hF_graph_cont
    graph_positive := fun t ht z ↦ by
      change 0 < liftCircle L (F_h t).val z
      rw [hF_h_eq t ht]
      exact hPosTb t ht _
    smooth_positive_time := by
      refine hSmoothPos.congr ?_
      rintro ⟨t, z⟩ ⟨⟨ht0, httb⟩, _⟩
      exact congrArg (fun f ↦ liftCircle L f z) (hF_h_eq t ⟨ht0.le, httb.le⟩)
    stokes := fun t ht ↦ by rw [hF_h_eq t ht]; exact S.stokes t (hSubTb ht)
    kinematic := by
      intro t ht z
      have hk := (S.kinematic t (hSubTb ht) z).mono hSubTb
      have hFun : (fun τ ↦ liftCircle L (F_h τ).val z) =ᶠ[𝓝[Icc 0 S.tb] t]
          (fun τ ↦ liftCircle L (S.h τ) z) := by
        filter_upwards [self_mem_nhdsWithin] with τ hτ
        exact congrArg (fun f ↦ liftCircle L f z) (hF_h_eq τ hτ)
      have hk' := hk.congr_of_eventuallyEq hFun (congrArg (fun f ↦ liftCircle L f z) (hF_h_eq t ht))
      dsimp only
      rw [hF_h_eq t ht]
      exact hk'
    scale_continuous := hScale_cont
    scale_positive := hF_u_pos
    scale_periodic := fun t _ z ↦ by
      dsimp only [F_u]
      rw [liftCircle_periodic (S.h t) z]
    windows := by
      intro t₀ ht₀ z₀
      let ρ := graphLift F_h t₀ z₀
      have hρ_eq : ρ = liftCircle L (S.h t₀) z₀ := by
        change liftCircle L (F_h t₀).val z₀ = _
        rw [hF_h_eq t₀ ht₀]
      have hρ : 0 < ρ := by rw [hρ_eq]; exact hPosTb t₀ ht₀ _
      let s₀ := S.A z₀ t₀
      let Z_char := fun t ↦ S.Z s₀ t
      let H_char := fun t ↦ liftCircle L (S.h t) (Z_char t)
      let e_char := fun t ↦ sectionError 1 1 S.h S.u S.π (Z_char t) t / H_char t
      let Ht_char := fun t ↦ (1 / 6 : ℝ) * (1 - T_cut t / H_char t + e_char t)
      let v_phys := fun t x ↦
        Lemma03Statement.windowVelocity (S.u t) (Z_char t) ρ
          (graphMeanVelocity F_h S.u t (Z_char t)) x
      have hpastSub : ∀ t ∈ pastWindowTimes t₀ ρ, t ∈ Icc 0 S.tb := fun t ht ↦
        ⟨by linarith [ht.1, min_le_left t₀ ρ], ht.2.trans ht₀.2⟩
      have hSubt₀ : Icc 0 t₀ ⊆ Icc 0 S.tb := fun t ht ↦ ⟨ht.1, ht.2.trans ht₀.2⟩
      have hCenter_char : H_char t₀ = ρ := by
        change liftCircle L (S.h t₀) (S.Z (S.A z₀ t₀) t₀) = ρ
        rw [S.hRed.inverseLeft z₀ t₀ (hSubTb ht₀), hρ_eq]
      have hDeriv_char : ∀ t ∈ Icc 0 t₀,
          HasDerivWithinAt H_char (Ht_char t) (Icc 0 t₀) t := by
        intro t ht
        have htLife : t ∈ lifespan S.T := hSubTb (hSubt₀ ht)
        have hLaw := (S.hRed.radiusLaw s₀ t htLife).mono (fun r hr ↦ hSubTb (hSubt₀ hr))
        refine hLaw.congr_deriv ?_
        have hTcut : T_cut t = tension 1 1 S.h S.u S.π t :=
          Set.piecewise_eq_of_mem _ _ _ (hSubt₀ ht)
        dsimp only [Ht_char, e_char, H_char]
        rw [hTcut]
        ring
      have hCont_char : ContinuousOn H_char (Icc 0 t₀) := fun t ht ↦
        (hDeriv_char t ht).continuousWithinAt
      have hT_char : ∀ t ∈ Icc 0 t₀, ∀ z, 0 < T_cut t / liftCircle L (S.h t) z ∧
          T_cut t / liftCircle L (S.h t) z < 3 / 2 := fun t ht z ↦ by
        dsimp only [T_cut]
        rw [Set.piecewise_eq_of_mem _ _ _ (hSubt₀ ht)]
        exact S.tension_ratio t (hSubt₀ ht) z
      have hSmoothPast : ∀ t ∈ pastWindowTimes t₀ ρ,
          ContDiff ℝ 4 (liftCircle L (S.h t)) ∧ ∀ z, 0 < liftCircle L (S.h t) z := by
        intro t ht
        have ht' := hpastSub t ht
        have h10 : ContDiff ℝ 10 (liftCircle L (S.h t)) := by
          rw [← hF_h_eq t ht']
          exact (F_h t).property.1
        exact ⟨h10.of_le (by norm_num), fun z ↦ hPosTb t ht' _⟩
      let u_win := CD * envelope A omega ρ
      let M_win := 2 * M₂ * Real.log (1 / u_win)
      have hu_win_pos : 0 < u_win := mul_pos (by linarith)
        (mul_pos hA_pos (Real.rpow_pos_of_pos (lt_min zero_lt_one hρ) _))
      have hu_win_le : u_win ≤ Real.exp (-(1 / M₂)) := by
        have hCap : min 1 ρ ^ omega ≤ 1 := Real.rpow_le_one (le_min zero_le_one hρ.le) (min_le_left _ _) hωPos.le
        have h1 : u_win ≤ CD * A := by
          dsimp only [u_win, envelope]
          calc CD * (A * min 1 ρ ^ omega) ≤ CD * (A * 1) := by gcongr
            _ = CD * A := by ring
        exact h1.trans hCD_A
      have hM_ge1 : 1 ≤ M_win := by
        have hLog := Real.log_le_log hu_win_pos hu_win_le
        rw [Real.log_exp] at hLog
        have hLog1 : 1 / M₂ ≤ Real.log (1 / u_win) := by
          rw [show 1 / u_win = u_win⁻¹ from one_div u_win, Real.log_inv]
          linarith only [hLog]
        have hUnit : 1 ≤ M₂ * Real.log (1 / u_win) := by
          simpa only [mul_one_div_cancel hM₂.ne'] using mul_le_mul_of_nonneg_left hLog1 hM₂.le
        dsimp only [M_win]
        linarith
      have hWinHyp := hSliceWin (fun t ↦ liftCircle L (S.h t)) Z_char T_cut Ht_char e_char v_phys
        t₀ ρ S.ε ht₀.1 hρ S.hε hε₁_le hCenter_char hCont_char hDeriv_char
        (fun t ht ↦ S.error_small t (hSubt₀ ht) (Z_char t))
        (fun t _ ↦ by dsimp only [Ht_char]; ring)
        hT_meas hT_char hSmoothPast
        (fun t ht z ↦ by
          simpa only [pow_one, localScale] using
            S.envelope_jets t (hpastSub t ht) z 1 ⟨le_rfl, by norm_num⟩)
        (fun t ht z j hj1 hj4 ↦ by
          have h1 := S.envelope_jets t (hpastSub t ht) z j ⟨hj1, hj4⟩
          rwa [one_mul])
        (fun t ht x y hxy ↦ S.envelope_holder t (hpastSub t ht) x y hxy)
        (fun _ ↦ ⟨S.initial_smooth, fun z j hj5 hj11 ↦ by
          simpa only [kappa] using S.initial_jets z j ⟨hj5, hj11⟩⟩)
        (fun t ht ↦ by
          have ht' := hpastSub t ht
          have hSm := hSmoothPast t ht
          have hEst := windowEnergyEstimate_of_classicalStokes
            (Z := Z_char t) (c := graphMeanVelocity F_h S.u t (Z_char t))
            hSm.1 (S.positive t (hSubTb ht')) (S.stokes t (hSubTb ht')) hρ hM_ge1 μC_pos le_rfl
          dsimp only [T_cut, v_phys, M_win, u_win, A] at hEst ⊢
          rw [Set.piecewise_eq_of_mem _ _ _ ht']
          have hTensEq : tension 1 1 (fun _ ↦ S.h t) (fun _ ↦ S.u t) (fun _ ↦ S.π t) 0 =
              tension 1 1 S.h S.u S.π t := by
            unfold S02.Prop01.tension S02.Prop01.force
            rfl
          rwa [hTensEq] at hEst)
      obtain ⟨_, hWD⟩ := hWinHyp
      let Z_tau : ℝ → ℝ := fun τ ↦ Z_char (t₀ + ρ * τ)
      have hF_u_win : F_u t₀ z₀ = u_win := by
        dsimp only [F_u, localScale, u_win]
        rw [hρ_eq]
      have hPast_of_norm : ∀ τ ∈ normalizedTimes t₀ ρ, physicalTime t₀ ρ τ ∈ pastWindowTimes t₀ ρ :=
        fun τ hτ ↦ normalizedTime_mem_pastWindowTimes hρ hτ
      have hMeanVel_eq : ∀ t ∈ Icc 0 S.tb, ∀ z,
          graphMeanVelocity F_h S.u t z =
            meanVelocity (fun y τ ↦ liftCircle L (S.h τ) y) (flux S.h S.u) z t := by
        intro t ht z
        unfold graphMeanVelocity meanVelocity flux
        dsimp only
        have hFlux : sectionFlux (F_h t).val (S.u t) z = sectionFlux (S.h t) (S.u t) z := by
          rw [hF_h_eq t ht]
        have hLift : graphLift F_h t z = liftCircle L (S.h t) z := by
          change liftCircle L (F_h t).val z = _; rw [hF_h_eq t ht]
        rw [hFlux, hLift]
      refine ⟨Z_tau, M_win, {
        time_nonneg := ht₀.1
        radius_pos := hρ
        scale_pos := hF_u_pos t₀ ht₀ z₀
        center := by dsimp [Z_tau, Z_char]; rw [mul_zero, add_zero]; exact S.hRed.inverseLeft z₀ t₀ (hSubTb ht₀)
        trajectory := by
          intro τ hτ
          have htPast := hPast_of_norm τ hτ
          have htTb := hpastSub (physicalTime t₀ ρ τ) htPast
          have htLife := hSubTb htTb
          have hMaps : MapsTo (fun s ↦ t₀ + ρ * s) (normalizedTimes t₀ ρ) (lifespan S.T) :=
            fun s hs ↦ hSubTb (hpastSub (t₀ + ρ * s) (hPast_of_norm s hs))
          have hLine : HasDerivWithinAt (fun s ↦ t₀ + ρ * s) ρ (normalizedTimes t₀ ρ) τ := by
            have hd := ((hasDerivAt_id τ).const_mul ρ).const_add t₀
            simpa only [mul_one, id_eq] using hd.hasDerivWithinAt
          have hComp := (S.hRed.inverseTime s₀ (t₀ + ρ * τ) htLife).comp τ hLine hMaps
          refine hComp.congr_deriv ?_
          dsimp only [physicalTime]
          change meanVelocity (fun y τ ↦ liftCircle L (S.h τ) y) (flux S.h S.u)
              (Z_tau τ) (t₀ + ρ * τ) * ρ =
            ρ * graphMeanVelocity F_h S.u (t₀ + ρ * τ) (Z_tau τ)
          rw [hMeanVel_eq (t₀ + ρ * τ) htTb (Z_tau τ)]
          ring
        width_lower := hF_u_win ▸ hWD.width_lower
        width_upper := hF_u_win ▸ hWD.width_upper
        scale_ratio := by
          intro τ hτ x hx
          have htPast := hPast_of_norm τ hτ
          have htTb := hpastSub (physicalTime t₀ ρ τ) htPast
          have hSc := hWD.scale_ratio (physicalTime t₀ ρ τ) htPast x hx
          dsimp only at hSc ⊢
          rw [hF_u_win]
          change ((2 : ℝ) ^ omega)⁻¹ * u_win ≤ F_u (physicalTime t₀ ρ τ) (Z_tau τ + ρ * x) ∧
            F_u (physicalTime t₀ ρ τ) (Z_tau τ + ρ * x) ≤ (2 : ℝ) ^ omega * u_win
          simpa only [F_u, localScale, A, Z_tau, physicalTime] using hSc
        radius_band := by
          intro τ hτ x hx
          have htPast := hPast_of_norm τ hτ
          have htTb := hpastSub (physicalTime t₀ ρ τ) htPast
          have hB := hWD.radius_band (physicalTime t₀ ρ τ) htPast x hx
          change radiusFrame (graphLift F_h (physicalTime t₀ ρ τ)) (Z_tau τ) ρ x ∈ Icc (1 / 2) 2
          rw [show graphLift F_h (physicalTime t₀ ρ τ) = liftCircle L (S.h (physicalTime t₀ ρ τ)) by
            funext y; change liftCircle L (F_h _).val y = _; rw [hF_h_eq _ htTb] ]
          exact hB
        derivatives := by
          intro τ hτ x hx j hj1 hj4
          have htPast := hPast_of_norm τ hτ
          have htTb := hpastSub (physicalTime t₀ ρ τ) htPast
          have hD := hWD.derivatives (physicalTime t₀ ρ τ) htPast x hx j hj1 hj4
          rw [hF_u_win]
          change |iteratedDeriv j (radiusFrame (graphLift F_h (physicalTime t₀ ρ τ)) (Z_tau τ) ρ) x| ≤
            u_win ^ j
          rw [show graphLift F_h (physicalTime t₀ ρ τ) = liftCircle L (S.h (physicalTime t₀ ρ τ)) by
            funext y; change liftCircle L (F_h _).val y = _; rw [hF_h_eq _ htTb] ]
          exact hD
        fourth_modulus := by
          intro τ hτ x y hx hy hxy
          have htPast := hPast_of_norm τ hτ
          have htTb := hpastSub (physicalTime t₀ ρ τ) htPast
          have hM := hWD.fourth_modulus (physicalTime t₀ ρ τ) htPast x y hx hy hxy
          rw [hF_u_win]
          change |iteratedDeriv 4 (radiusFrame (graphLift F_h (physicalTime t₀ ρ τ)) (Z_tau τ) ρ) x -
              iteratedDeriv 4 (radiusFrame (graphLift F_h (physicalTime t₀ ρ τ)) (Z_tau τ) ρ) y| ≤
            u_win ^ (4 + alphaStar) * |x - y| ^ alphaStar
          rw [show graphLift F_h (physicalTime t₀ ρ τ) = liftCircle L (S.h (physicalTime t₀ ρ τ)) by
            funext y; change liftCircle L (F_h _).val y = _; rw [hF_h_eq _ htTb] ]
          exact hM
        tension_measurable := by
          let φ : normalizedTimes t₀ ρ → ℝ := fun τ ↦ physicalTime t₀ ρ τ.1
          have hφCont : Continuous φ :=
            continuous_const.add (continuous_const.mul continuous_subtype_val)
          have hφMem : ∀ τ : normalizedTimes t₀ ρ, φ τ ∈ Icc 0 S.tb := fun τ ↦
            hpastSub (φ τ) (hPast_of_norm τ.1 τ.2)
          have hTContSub : Continuous (fun τ : normalizedTimes t₀ ρ ↦
              tension 1 1 S.h S.u S.π (φ τ) / ρ) :=
            (hTenCont.comp_continuous hφCont hφMem).div_const ρ
          have hEqTen : (fun τ : normalizedTimes t₀ ρ ↦
              normalizedTension (graphTension F_h S.u S.π) t₀ ρ τ.1) =
              (fun τ : normalizedTimes t₀ ρ ↦ tension 1 1 S.h S.u S.π (φ τ) / ρ) := by
            funext τ
            change graphTension F_h S.u S.π (φ τ) / ρ = tension 1 1 S.h S.u S.π (φ τ) / ρ
            congr 1
            unfold graphTension S02.Prop01.tension S02.Prop01.force
            dsimp only
            rw [hF_h_eq (φ τ) (hφMem τ)]
          rw [hEqTen]
          exact hTContSub.measurable
        tension_bound := by
          intro τ hτ
          have htPast := hPast_of_norm τ hτ
          have htTb := hpastSub (physicalTime t₀ ρ τ) htPast
          have hTb := hWD.tension_bound (physicalTime t₀ ρ τ) htPast
          dsimp only [T_cut] at hTb
          rw [Set.piecewise_eq_of_mem _ _ _ htTb] at hTb
          refine (le_of_eq ?_).trans hTb
          change |graphTension F_h S.u S.π (physicalTime t₀ ρ τ) / ρ| =
            |tension 1 1 S.h S.u S.π (physicalTime t₀ ρ τ) / ρ|
          congr 2
          unfold graphTension S02.Prop01.tension S02.Prop01.force
          dsimp only
          rw [hF_h_eq (physicalTime t₀ ρ τ) htTb]
        strain := by
          intro τ hτ
          have htPast := hPast_of_norm τ hτ
          have htTb := hpastSub (physicalTime t₀ ρ τ) htPast
          have hStr := hWD.strain (physicalTime t₀ ρ τ) htPast
          rw [hF_u_win]
          have hEqT : normalizedTension (graphTension F_h S.u S.π) t₀ ρ τ =
              T_cut (physicalTime t₀ ρ τ) / ρ := by
            dsimp only [T_cut]
            rw [Set.piecewise_eq_of_mem _ _ _ htTb]
            change graphTension F_h S.u S.π (physicalTime t₀ ρ τ) / ρ =
              tension 1 1 S.h S.u S.π (physicalTime t₀ ρ τ) / ρ
            congr 1
            unfold graphTension S02.Prop01.tension S02.Prop01.force
            dsimp only
            rw [hF_h_eq (physicalTime t₀ ρ τ) htTb]
          have hEqB : windowChart (graphLift F_h) Z_tau t₀ ρ τ =
              radiusFrame (liftCircle L (S.h (physicalTime t₀ ρ τ))) (Z_char (physicalTime t₀ ρ τ)) ρ := by
            funext y
            dsimp only [windowChart, Z_tau, physicalTime, radiusFrame]
            change liftCircle L (F_h (t₀ + ρ * τ)).val (Z_char (t₀ + ρ * τ) + ρ * y) / ρ =
              liftCircle L (S.h (t₀ + ρ * τ)) (Z_char (t₀ + ρ * τ) + ρ * y) / ρ
            rw [hF_h_eq (t₀ + ρ * τ) htTb]
          have hEqV : graphWindowVelocity F_h S.u Z_tau t₀ z₀ τ = v_phys (physicalTime t₀ ρ τ) := by
            funext y
            dsimp only [graphWindowVelocity, v_phys, Lemma03Statement.windowVelocity, Z_tau, physicalTime]
          rw [hEqT, hEqB, hEqV]
          dsimp only [M_win, u_win, A] at hStr ⊢
          exact hStr
        initial_face := by
          intro hLt x hx j hj5 hj11
          have h0Tb : (0 : ℝ) ∈ Icc 0 S.tb := ⟨le_rfl, S.tb_mem.1⟩
          have hIF := hWD.initial_face hLt x hx j hj5 hj11
          rw [hF_u_win]
          change |iteratedDeriv j (windowChart (graphLift F_h) Z_tau t₀ ρ (-(t₀ / ρ))) x| ≤
            BD * u_win ^ (4 + alphaStar)
          have hZero : t₀ + ρ * -(t₀ / ρ) = 0 := by field_simp [hρ.ne']; ring
          have hEqW : windowChart (graphLift F_h) Z_tau t₀ ρ (-(t₀ / ρ)) =
              radiusFrame (liftCircle L (S.h 0)) (Z_char 0) ρ := by
            funext y
            dsimp only [windowChart, Z_tau, physicalTime, radiusFrame]
            rw [hZero]
            change liftCircle L (F_h 0).val (Z_char 0 + ρ * y) / ρ =
              liftCircle L (S.h 0) (Z_char 0 + ρ * y) / ρ
            rw [hF_h_eq 0 h0Tb]
          rw [hEqW]
          dsimp only [u_win, A] at hIF ⊢
          exact hIF
        initial_tenth_differentiable := by
          intro _ x _
          have h0Tb : (0 : ℝ) ∈ Icc 0 S.tb := ⟨le_rfl, S.tb_mem.1⟩
          have hZero : t₀ + ρ * -(t₀ / ρ) = 0 := by field_simp [hρ.ne']; ring
          have hLift11 : ContDiff ℝ 11
              (windowChart (graphLift F_h) Z_tau t₀ ρ (-(t₀ / ρ))) := by
            have hEqW : windowChart (graphLift F_h) Z_tau t₀ ρ (-(t₀ / ρ)) =
                radiusFrame (liftCircle L (S.h 0)) (Z_char 0) ρ := by
              funext y
              dsimp only [windowChart, Z_tau, physicalTime, radiusFrame]
              rw [hZero]
              change liftCircle L (F_h 0).val (Z_char 0 + ρ * y) / ρ =
                liftCircle L (S.h 0) (Z_char 0 + ρ * y) / ρ
              rw [hF_h_eq 0 h0Tb]
            rw [hEqW]
            exact (S.initial_smooth.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const ρ
          exact hLift11.differentiable_iteratedDeriv 10 (by norm_num) x
      }⟩
  }
  have hF_small : F.scalesAtMost ε_t2 := fun t ht z ↦ by
    let ρ := graphLift F_h t z
    have hρ_eq : ρ = liftCircle L (S.h t) z := by
      change liftCircle L (F_h t).val z = _; rw [hF_h_eq t ht]
    have hρ : 0 < ρ := by rw [hρ_eq]; exact hPosTb t ht _
    let s₀ := S.A z t
    let Z_char := fun τ ↦ S.Z s₀ τ
    let H_char := fun τ ↦ liftCircle L (S.h τ) (Z_char τ)
    let e_char := fun τ ↦ sectionError 1 1 S.h S.u S.π (Z_char τ) τ / H_char τ
    let Ht_char := fun τ ↦ (1 / 6 : ℝ) * (1 - T_cut τ / H_char τ + e_char τ)
    let v_phys := fun τ x ↦
      Lemma03Statement.windowVelocity (S.u τ) (Z_char τ) ρ
        (graphMeanVelocity F_h S.u τ (Z_char τ)) x
    have hpastSub : ∀ τ ∈ pastWindowTimes t ρ, τ ∈ Icc 0 S.tb := fun τ hτ ↦
      ⟨by linarith [hτ.1, min_le_left t ρ], hτ.2.trans ht.2⟩
    have hSubt₀ : Icc 0 t ⊆ Icc 0 S.tb := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans ht.2⟩
    have hCenter_char : H_char t = ρ := by
      change liftCircle L (S.h t) (S.Z (S.A z t) t) = ρ
      rw [S.hRed.inverseLeft z t (hSubTb ht), hρ_eq]
    have hDeriv_char : ∀ τ ∈ Icc 0 t,
        HasDerivWithinAt H_char (Ht_char τ) (Icc 0 t) τ := by
      intro τ hτ
      have hLaw := (S.hRed.radiusLaw s₀ τ (hSubTb (hSubt₀ hτ))).mono (fun r hr ↦ hSubTb (hSubt₀ hr))
      refine hLaw.congr_deriv ?_
      have hTcut : T_cut τ = tension 1 1 S.h S.u S.π τ :=
        Set.piecewise_eq_of_mem _ _ _ (hSubt₀ hτ)
      dsimp only [Ht_char, e_char, H_char]
      rw [hTcut]
      ring
    have hCont_char : ContinuousOn H_char (Icc 0 t) := fun τ hτ ↦
      (hDeriv_char τ hτ).continuousWithinAt
    have hT_char : ∀ τ ∈ Icc 0 t, ∀ w, 0 < T_cut τ / liftCircle L (S.h τ) w ∧
        T_cut τ / liftCircle L (S.h τ) w < 3 / 2 := fun τ hτ w ↦ by
      dsimp only [T_cut]
      rw [Set.piecewise_eq_of_mem _ _ _ (hSubt₀ hτ)]
      exact S.tension_ratio τ (hSubt₀ hτ) w
    have hSmoothPast : ∀ τ ∈ pastWindowTimes t ρ,
        ContDiff ℝ 4 (liftCircle L (S.h τ)) ∧ ∀ w, 0 < liftCircle L (S.h τ) w := by
      intro τ hτ
      have hτ' := hpastSub τ hτ
      have h10 : ContDiff ℝ 10 (liftCircle L (S.h τ)) := by
        rw [← hF_h_eq τ hτ']
        exact (F_h τ).property.1
      exact ⟨h10.of_le (by norm_num), fun w ↦ hPosTb τ hτ' _⟩
    let u_win := CD * envelope A omega ρ
    let M_win := 2 * M₂ * Real.log (1 / u_win)
    have hu_win_pos : 0 < u_win := mul_pos (by linarith)
      (mul_pos hA_pos (Real.rpow_pos_of_pos (lt_min zero_lt_one hρ) _))
    have hu_win_le : u_win ≤ Real.exp (-(1 / M₂)) := by
      have hCap : min 1 ρ ^ omega ≤ 1 := Real.rpow_le_one (le_min zero_le_one hρ.le) (min_le_left _ _) hωPos.le
      have h1 : u_win ≤ CD * A := by
        dsimp only [u_win, envelope]
        calc CD * (A * min 1 ρ ^ omega) ≤ CD * (A * 1) := by gcongr
          _ = CD * A := by ring
      exact h1.trans hCD_A
    have hM_ge1 : 1 ≤ M_win := by
      have hLog := Real.log_le_log hu_win_pos hu_win_le
      rw [Real.log_exp] at hLog
      have hLog1 : 1 / M₂ ≤ Real.log (1 / u_win) := by
        rw [show 1 / u_win = u_win⁻¹ from one_div u_win, Real.log_inv]
        linarith only [hLog]
      have hUnit : 1 ≤ M₂ * Real.log (1 / u_win) := by
        simpa only [mul_one_div_cancel hM₂.ne'] using mul_le_mul_of_nonneg_left hLog1 hM₂.le
      dsimp only [M_win]
      linarith
    have hWin := hSliceWin (fun τ ↦ liftCircle L (S.h τ)) Z_char T_cut Ht_char e_char v_phys
      t ρ S.ε ht.1 hρ S.hε hε₁_le hCenter_char hCont_char hDeriv_char
      (fun τ hτ ↦ S.error_small τ (hSubt₀ hτ) (Z_char τ))
      (fun τ _ ↦ by dsimp only [Ht_char]; ring)
      hT_meas hT_char hSmoothPast
      (fun τ hτ w ↦ by
        simpa only [pow_one, localScale] using
          S.envelope_jets τ (hpastSub τ hτ) w 1 ⟨le_rfl, by norm_num⟩)
      (fun τ hτ w j hj1 hj4 ↦ by
        have h1 := S.envelope_jets τ (hpastSub τ hτ) w j ⟨hj1, hj4⟩
        rwa [one_mul])
      (fun τ hτ x y hxy ↦ S.envelope_holder τ (hpastSub τ hτ) x y hxy)
      (fun _ ↦ ⟨S.initial_smooth, fun w j hj5 hj11 ↦ by
        simpa only [kappa] using S.initial_jets w j ⟨hj5, hj11⟩⟩)
      (fun τ hτ ↦ by
        have hτ' := hpastSub τ hτ
        have hSm := hSmoothPast τ hτ
        have hEst := windowEnergyEstimate_of_classicalStokes
          (Z := Z_char τ) (c := graphMeanVelocity F_h S.u τ (Z_char τ))
          hSm.1 (S.positive τ (hSubTb hτ')) (S.stokes τ (hSubTb hτ')) hρ hM_ge1 μC_pos le_rfl
        dsimp only [T_cut, v_phys, M_win, u_win, A] at hEst ⊢
        rw [Set.piecewise_eq_of_mem _ _ _ hτ']
        have hTensEq : tension 1 1 (fun _ ↦ S.h τ) (fun _ ↦ S.u τ) (fun _ ↦ S.π τ) 0 =
            tension 1 1 S.h S.u S.π τ := by
          unfold S02.Prop01.tension S02.Prop01.force
          rfl
        rwa [hTensEq] at hEst)
    change CD * localScale Cσ S.ε (liftCircle L (S.h t) z) ≤ ε_t2
    rw [← hρ_eq]
    exact hWin.1
  have hWinOut := hWin52 L F hF_small
  have hScaleJets : ∀ t ∈ Icc 0 S.tb, ∀ z : ℝ,
      jetScale kappa 10 (fun j ↦ jet (liftCircle L (S.h t)) j z) ≤
        C₅ * localScale Cσ S.ε (liftCircle L (S.h t) z) := by
    intro t ht z
    let w := localScale Cσ S.ε (liftCircle L (S.h t) z)
    have hw_nn : 0 ≤ w := by
      dsimp only [w, localScale, envelope]
      exact mul_nonneg hA_pos.le (Real.rpow_nonneg (le_min zero_le_one (hPosTb t ht _).le) _)
    have hw_le1 : w ≤ 1 := by
      dsimp only [w, localScale, envelope]
      have hCap : min 1 (liftCircle L (S.h t) z) ^ omega ≤ 1 :=
        Real.rpow_le_one (le_min zero_le_one (hPosTb t ht _).le) (min_le_left _ _) hωPos.le
      calc A * min 1 (liftCircle L (S.h t) z) ^ omega ≤ A * 1 := by gcongr
        _ = A := mul_one _
        _ ≤ 1 := hA_half.trans (by norm_num)
    refine jetScale_le_of_jet_bounds hκ1 hC₅_ge1 hw_nn (by norm_num) fun j hj1 hj10 ↦ ?_
    by_cases hj4 : j ≤ 4
    · have hEnv := S.envelope_jets t ht z j ⟨hj1, hj4⟩
      have hj_ge : min (j : ℝ) kappa ≤ (j : ℝ) := min_le_left _ _
      have hPow : w ^ (j : ℝ) ≤ w ^ min (j : ℝ) kappa :=
        Real.rpow_le_rpow_of_exponent_ge' hw_nn hw_le1 (le_min (Nat.cast_nonneg _) (zero_le_one.trans hκ1)) hj_ge
      calc |jet (liftCircle L (S.h t)) j z| ≤ w ^ j := hEnv
        _ = w ^ (j : ℝ) := (Real.rpow_natCast w j).symm
        _ ≤ w ^ min (j : ℝ) kappa := hPow
        _ ≤ C₅ * w ^ min (j : ℝ) kappa :=
            le_mul_of_one_le_left (Real.rpow_nonneg hw_nn _) hC₅_ge1
    · have hOut := hWinOut t ht z j hj1 hj10
      have hEq1 := hOut.1
      have hOut2 := hOut.2
      rw [hEq1, show graphLift F_h t = liftCircle L (S.h t) by
        funext y; change liftCircle L (F_h t).val y = _; rw [hF_h_eq t ht] ] at hOut2
      have hFu_eq : F.u t z = CD * w := rfl
      rw [hFu_eq] at hOut2
      have hMinEq : min (j : ℝ) (4 + alphaStar) = min (j : ℝ) kappa := rfl
      rw [hMinEq, Real.mul_rpow (by linarith) hw_nn] at hOut2
      have hCD_pow : CD ^ min (j : ℝ) kappa ≤ CD ^ kappa :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (min_le_right _ _)
      have hC_le : C_t2 * CD ^ min (j : ℝ) kappa ≤ C₅ := by
        calc C_t2 * CD ^ min (j : ℝ) kappa ≤ C_t2 * CD ^ kappa :=
              mul_le_mul_of_nonneg_left hCD_pow hC_t2.le
          _ ≤ C₅ := le_max_right _ _
      calc |jet (liftCircle L (S.h t)) j z|
          ≤ C_t2 * (CD ^ min (j : ℝ) kappa * w ^ min (j : ℝ) kappa) := hOut2
        _ = (C_t2 * CD ^ min (j : ℝ) kappa) * w ^ min (j : ℝ) kappa := by ring
        _ ≤ C₅ * w ^ min (j : ℝ) kappa := mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hw_nn _)
  intro t ht
  let hl := liftCircle L (S.h t)
  let T_phys := tension 1 1 S.h S.u S.π t
  let E_phys := fun z ↦ sectionError 1 1 S.h S.u S.π z t
  let Z_phys := fun s ↦ S.Z s t
  let S_inv := fun z ↦ S.A z t
  let W := fun z ↦ envelope A omega (hl z)
  have hp : ∀ z, 0 < hl z := fun z ↦ hPosTb t ht _
  have hh10 : ContDiff ℝ 10 hl := by
    change ContDiff ℝ 10 (liftCircle L (S.h t))
    rw [← hF_h_eq t ht]
    exact (F_h t).property.1
  have hh1 : ContDiff ℝ 1 hl := hh10.of_le (by norm_num)
  have hDerivLe : ∀ z, |deriv hl z| ≤ A := fun z ↦ by
    have h1 := S.envelope_jets t ht z 1 (by norm_num)
    simp only [jet, Nat.sub_self, pow_zero, one_mul, iteratedDeriv_one, pow_one] at h1
    refine h1.trans ?_
    dsimp only [localScale, envelope]
    have hCap : min 1 (hl z) ^ omega ≤ 1 :=
      Real.rpow_le_one (le_min zero_le_one (hp z).le) (min_le_left _ _) hωPos.le
    calc A * min 1 (hl z) ^ omega ≤ A * 1 := by gcongr
      _ = A := mul_one _
  have hT_bd : ∀ z, 1 + |forceRatio hl T_phys z| ≤ 5 / 2 := fun z ↦ by
    have htr := S.tension_ratio t ht z
    have hPos_ratio : 0 < forceRatio hl T_phys z := htr.1
    rw [abs_of_pos hPos_ratio]
    dsimp only [forceRatio, T_phys, hl]
    linarith only [htr.2]
  have hW_nn : ∀ z, 0 ≤ W z := fun z ↦ mul_nonneg hA_pos.le (Real.rpow_nonneg (le_min zero_le_one (hp z).le) _)
  have hW_leA : ∀ z, W z ≤ A := fun z ↦ by
    dsimp only [W, envelope]
    have hCap : min 1 (hl z) ^ omega ≤ 1 :=
      Real.rpow_le_one (le_min zero_le_one (hp z).le) (min_le_left _ _) hωPos.le
    calc A * min 1 (hl z) ^ omega ≤ A * 1 := by gcongr
      _ = A := mul_one _
  have hEnvPt : ∀ z₀, ClosureJetEnvelope hl W T_phys μC kappa K_env (5 / 2) z₀ := fun z₀ ↦ {
    nonneg := hW_nn
    scale := hK_env_ge1
    small := by
      calc K_env * W z₀ ≤ K_env * A := mul_le_mul_of_nonneg_left (hW_leA z₀) hK_env0
        _ ≤ 4 * K_env * A := by nlinarith [hK_env_ge1, hA_pos]
        _ ≤ 1 := hKA4
    force_nonneg := by norm_num
    force := hT_bd
    global_jets := fun x ↦ by
      have hSc := hScaleJets t ht x
      have hMono := jetScale_mono (by norm_num : 6 ≤ 10) kappa (fun k ↦ jet hl k x)
      calc jetScale kappa 6 (fun k ↦ jet hl k x) ≤ jetScale kappa 10 (fun k ↦ jet hl k x) := hMono
        _ ≤ C₅ * W x := hSc
        _ ≤ K_env * W x := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hTwoOmega) (hW_nn x)
    local_jets := fun x hx ↦ by
      have hBand := half_interval_band_and_env hh1 hp
        (fun y ↦ (hDerivLe y).trans hA_half) hA_pos.le hωPos.le z₀ x hx
      have hSc := hScaleJets t ht x
      calc jetScale kappa 10 (fun k ↦ jet hl k x) ≤ C₅ * W x := hSc
        _ ≤ C₅ * ((2 : ℝ) ^ omega * W z₀) := mul_le_mul_of_nonneg_left hBand.2.2 (by positivity)
        _ = K_env * W z₀ := by dsimp [K_env]; ring
    screened := fun x ↦ screened_envelope_rpow hh1 hp hDerivLe hωPos.le hA_pos.le
      (by linarith) hA_mu z₀ x
  }
  have h51At : ∀ z₀,
      ContDiffOn ℝ 4 (normalizedRemainder hl E_phys T_phys) (halfSlab hl z₀) ∧
      RemainderPointwise hl E_phys T_phys μC kappa C₅₁ z₀ ∧
      S05.Prop01ClosureComparison.RemainderHolder hl E_phys T_phys μC kappa alphaStar C₅₁ z₀ := by
    intro z₀
    have hGlobal6 : ∀ z : ℝ, jetScale kappa 6 (fun k ↦ jet hl k z) ≤ δ₅₁ := fun z ↦ by
      calc jetScale kappa 6 (fun k ↦ jet hl k z) ≤ K_env * W z := (hEnvPt z₀).global_jets z
        _ ≤ K_env * A := mul_le_mul_of_nonneg_left (hW_leA z) hK_env0
        _ ≤ δ₅₁ := hA_delta51
    have hLocal10 : ∀ z ∈ Icc (z₀ - hl z₀) (z₀ + hl z₀),
        jetScale kappa 10 (fun k ↦ jet hl k z) ≤ δ₅₁ := fun z hz ↦ by
      calc jetScale kappa 10 (fun k ↦ jet hl k z) ≤ K_env * W z₀ := (hEnvPt z₀).local_jets z hz
        _ ≤ K_env * A := mul_le_mul_of_nonneg_left (hW_leA z₀) hK_env0
        _ ≤ δ₅₁ := hA_delta51
    exact hProp51 hL (hPosTb t ht) (hh10.of_le (by norm_num)) hh10.contDiffOn
      (S.stokes t (hSubTb ht)) hGlobal6 hLocal10
  have hZ_ax : ∀ s, HasDerivAt Z_phys ((hl (Z_phys s) ^ 2)⁻¹) s := fun s ↦
    S.hRed.inverseAxial s t (hSubTb ht)
  have hZ4 : ContDiff ℝ 4 Z_phys := contDiff_inverseLabel hp hZ_ax 4 (hh10.of_le (by norm_num))
  have hContZ : Continuous Z_phys :=
    continuous_iff_continuousAt.mpr fun s ↦ (hZ_ax s).differentiableAt.continuousAt
  have hInvL : ∀ z, Z_phys (S_inv z) = z := fun z ↦ S.hRed.inverseLeft z t (hSubTb ht)
  have hInvR : ∀ s, S_inv (Z_phys s) = s := fun s ↦ S.hRed.inverseRight s t (hSubTb ht)
  have hLabelRem_eq :
      (fun x ↦ labelRemainder S.h S.u S.π S.Z t x / labelHeight S.h S.Z t x) =
        normalizedRemainder hl E_phys T_phys ∘ Z_phys := by
    funext s
    rw [Function.comp_apply, normalizedRemainder_eq_physical T_phys (hp (Z_phys s)).ne']
    change (labelError 1 1 S.h S.u S.π S.Z t s -
        ((3 * hl (Z_phys s) + T_phys) * hl (Z_phys s) * deriv (deriv hl) (Z_phys s) +
          (hl (Z_phys s) - 3 * T_phys) * deriv hl (Z_phys s) ^ 2) / 4) / hl (Z_phys s) =
      (E_phys (Z_phys s) -
        ((3 * hl (Z_phys s) + T_phys) * hl (Z_phys s) * iteratedDeriv 2 hl (Z_phys s) +
          (hl (Z_phys s) - 3 * T_phys) * deriv hl (Z_phys s) ^ 2) / 4) / hl (Z_phys s)
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    rfl
  have hLabelErr_eq :
      (fun x ↦ labelError 1 1 S.h S.u S.π S.Z t x / labelHeight S.h S.Z t x) =
        normalizedClosure hl E_phys ∘ Z_phys := rfl
  have hPointLabels : ∀ s : ℝ, ∀ j ∈ Icc (0 : ℕ) 4,
      (|ordinary (hl ∘ Z_phys) j (normalizedRemainder hl E_phys T_phys ∘ Z_phys) s| +
        |naturalPower (hl ∘ Z_phys) (normalizedRemainder hl E_phys T_phys ∘ Z_phys) j s| ≤
          CR_ord * W (Z_phys s) ^ min ((4 + j : ℕ) : ℝ) kappa) ∧
      (|ordinary (hl ∘ Z_phys) j (normalizedClosure hl E_phys ∘ Z_phys) s| +
        |naturalPower (hl ∘ Z_phys) (normalizedClosure hl E_phys ∘ Z_phys) j s| ≤
          Ce * W (Z_phys s) ^ min ((2 + j : ℕ) : ℝ) kappa) := by
    intro s j hj
    let U := halfSlab hl (Z_phys s)
    let I := Z_phys ⁻¹' U
    have hsI : s ∈ I := ⟨by linarith [hp (Z_phys s)], by linarith [hp (Z_phys s)]⟩
    exact label_closure_and_remainder_bounds isOpen_Ioo (isOpen_Ioo.preimage hContZ)
      (mapsTo_preimage Z_phys U) (hh10.of_le (by norm_num)).contDiffOn hZ4.contDiffOn
      (fun z _ ↦ hp z) (fun u _ ↦ hZ_ax u) hsI μC_pos (by linarith) hC₅₁.le
      (h51At (Z_phys s)).1 (hEnvPt (Z_phys s)) (h51At (Z_phys s)).2.1 hj.2
  have hGraded : GradedJets C₅ Cσ S.ε (labelHeight S.h S.Z t) (fun j ↦ labelJet S.h S.Z t j) := by
    intro s j hj
    have hSc := hScaleJets t ht (Z_phys s)
    have hJetEq : labelJet S.h S.Z t j s = jet hl j (Z_phys s) := rfl
    dsimp only
    rw [hJetEq]
    exact (jet_root_le_jetScale hj.1 hj.2).trans hSc
  have hForcing : ForcingEnvelope Ce Cσ S.ε (labelHeight S.h S.Z t)
      (labelError 1 1 S.h S.u S.π S.Z t) := by
    intro s j hj
    have hPt := (hPointLabels s j hj).2
    rw [← hLabelErr_eq] at hPt
    rw [← naturalPower_eq_iterate]
    rw [show hl ∘ Z_phys = labelHeight S.h S.Z t from rfl] at hPt
    push_cast at hPt
    dsimp only [Lemma04Statement.labelOperator, ordinary, localScale, W, A] at hPt ⊢
    exact hPt
  have hRemClos : RemainderClosure ΨR Cσ S.ε (labelHeight S.h S.Z t)
      (labelRemainder S.h S.u S.π S.Z t) := by
    intro s j hj
    have hPt := (hPointLabels s j hj).1
    rw [← hLabelRem_eq] at hPt
    rw [← naturalPower_eq_iterate]
    rw [show hl ∘ Z_phys = labelHeight S.h S.Z t from rfl] at hPt
    push_cast at hPt
    dsimp only [Lemma04Statement.labelOperator, ordinary, localScale, W, A] at hPt ⊢
    refine hPt.trans (mul_le_mul_of_nonneg_right (show CR_ord ≤ ΨR from le_max_left _ _) ?_)
    exact Real.rpow_nonneg (hW_nn (Z_phys s)) _
  have hPoint : PointClosure CR0 Cσ S.ε T_phys (labelHeight S.h S.Z t)
      (labelError 1 1 S.h S.u S.π S.Z t) := by
    intro s
    have hE0 := hForcing s 0 ⟨le_rfl, by norm_num⟩
    simp only [Lemma04Statement.labelOperator, mul_zero, pow_zero, one_mul, iteratedDeriv_zero,
      Function.iterate_zero, id_eq, Nat.cast_zero, add_zero] at hE0
    have hMin2 : min (2 : ℝ) kappa = 2 := min_eq_left (by linarith [kappa_bounds.1])
    rw [hMin2, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hE0
    have hRangeBdd : BddAbove (range fun s' ↦ |T_phys / labelHeight S.h S.Z t s'|) := by
      refine ⟨3 / 2, ?_⟩
      rintro y ⟨s', rfl⟩
      have htr := S.tension_ratio t ht (Z_phys s')
      dsimp only [T_phys, labelHeight, Z_phys]
      rw [abs_of_pos htr.1]
      exact htr.2.le
    have hSup_nonneg : 0 ≤ sSup (range fun s' ↦ |T_phys / labelHeight S.h S.Z t s'|) :=
      (abs_nonneg _).trans (le_csSup hRangeBdd ⟨0, rfl⟩)
    have hSup_le : sSup (range fun s' ↦ |T_phys / labelHeight S.h S.Z t s'|) ≤ 3 / 2 := by
      apply csSup_le (range_nonempty _)
      rintro y ⟨s', rfl⟩
      have htr := S.tension_ratio t ht (Z_phys s')
      dsimp only [T_phys, labelHeight, Z_phys]
      rw [abs_of_pos htr.1]
      exact htr.2.le
    have hScale_nn : 0 ≤ localScale Cσ S.ε (labelHeight S.h S.Z t s) := hW_nn (Z_phys s)
    have hScale_leA : localScale Cσ S.ε (labelHeight S.h S.Z t s) ≤ A := hW_leA (Z_phys s)
    have hE0' : |labelError 1 1 S.h S.u S.π S.Z t s / labelHeight S.h S.Z t s| +
        |labelError 1 1 S.h S.u S.π S.Z t s / labelHeight S.h S.Z t s| ≤
        CR0 * localScale Cσ S.ε (labelHeight S.h S.Z t s) ^ 2 := hE0
    constructor
    · calc |labelError 1 1 S.h S.u S.π S.Z t s / labelHeight S.h S.Z t s|
          ≤ |labelError 1 1 S.h S.u S.π S.Z t s / labelHeight S.h S.Z t s| +
              |labelError 1 1 S.h S.u S.π S.Z t s / labelHeight S.h S.Z t s| :=
            le_add_of_nonneg_right (abs_nonneg _)
        _ ≤ CR0 * localScale Cσ S.ε (labelHeight S.h S.Z t s) ^ 2 := hE0'
        _ ≤ CR0 * (1 + sSup (range fun s' ↦ |T_phys / labelHeight S.h S.Z t s'|)) *
              localScale Cσ S.ε (labelHeight S.h S.Z t s) ^ 2 := by
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ hCe_pos.le
            exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)
    · calc CR0 * (1 + sSup (range fun s' ↦ |T_phys / labelHeight S.h S.Z t s'|)) *
              localScale Cσ S.ε (labelHeight S.h S.Z t s) ^ 2
          ≤ CR0 * (5 / 2) * A ^ 2 := by
            have hSup1 : 1 + sSup (range fun s' ↦ |T_phys / labelHeight S.h S.Z t s'|) ≤ 5 / 2 := by
              linarith
            have hSq : localScale Cσ S.ε (labelHeight S.h S.Z t s) ^ 2 ≤ A ^ 2 :=
              (sq_le_sq₀ hScale_nn hA_pos.le).mpr hScale_leA
            exact mul_le_mul (mul_le_mul_of_nonneg_left hSup1 hCe_pos.le) hSq
              (sq_nonneg _) (mul_nonneg hCe_pos.le (by norm_num))
        _ ≤ 0.0025 := hA_sq
  have hRemHold : RemainderHolder ΨR Cσ S.ε hl (labelHeight S.h S.Z t)
      (labelRemainder S.h S.u S.π S.Z t) Z_phys := by
    have hHoldRaw := remainderHolder_of_prop51 (h := hl) (E_phys := E_phys) (Z_phys := Z_phys)
      (S_inv := S_inv) (T_phys := T_phys) (C₅₁ := C₅₁) (K_env := K_env) (CR_ord := CR_ord)
      (ΨR := ΨR) (A := A) hωPos.le hC₅₁.le hK_env_ge1 hA_pos.le hCR_ord_pos.le hA_half
      (le_max_right _ _) hh10 hp hDerivLe hT_bd hZ_ax hInvL hInvR hEnvPt
      (fun z ↦ (h51At z).2.1) (fun z₀ ↦ ⟨(h51At z₀).1, (h51At z₀).2.2⟩) (fun s ↦ by
        have hPt := (hPointLabels s 4 ⟨by norm_num, le_rfl⟩).1
        have hEight : ((4 + 4 : ℕ) : ℝ) = 8 := by norm_num
        have hMin4 : min ((4 + 4 : ℕ) : ℝ) kappa = kappa := by
          rw [hEight]; exact min_eq_right (by linarith [kappa_bounds.2])
        rw [hMin4] at hPt
        exact (le_add_of_nonneg_right (abs_nonneg _)).trans hPt)
    intro s₀ s₁ s₂ hs₁ hs₂
    have hR := hHoldRaw s₀ s₁ s₂ hs₁ hs₂
    have hFunEq :
        (fun s ↦ (normalizedRemainder hl E_phys T_phys ∘ Z_phys) s * (hl ∘ Z_phys) s) =
          labelRemainder S.h S.u S.π S.Z t := by
      funext s
      rw [← hLabelRem_eq]
      exact div_mul_cancel₀ _ (hp (Z_phys s)).ne'
    rw [hFunEq] at hR
    dsimp only [localScale, labelHeight, hl, Z_phys, A, Function.comp] at hR ⊢
    rw [one_mul] at hR
    exact hR
  exact ⟨⟨hGraded, hPoint, hRemClos⟩, hForcing, hRemHold⟩

/-- Lemma F.4 on recovering the closure bounds. -/
theorem result : Lemma04Statement.statement :=
  of_inputs S05.Prop01.result S05.Theorem02.result S07.Prop01.result

end

end DropFormation.Manuscript.AppF.Lemma04
