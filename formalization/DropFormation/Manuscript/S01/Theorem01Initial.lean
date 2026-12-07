import DropFormation.Manuscript.AppF.Lemma04ClosureBounds
import DropFormation.Manuscript.S01.Theorem01SobolevInputs
import DropFormation.Manuscript.S08.BootstrapInitialScalarStart
import DropFormation.Manuscript.S08.BootstrapJetStages
import DropFormation.Manuscript.S08.Prop01JetBridge

/-!
# Initial `t = 0` regular neck and strict bootstrap bounds for Theorem 1.1

Implements `proof-bootstrap.tex`, lines 134–148 (`\ref{boot:closure}`):
1. Constructs the global-minimizing center function `center : ℝ → ℝ` anchored at
   `p.labelCentre` at `t = 0`, and verifies `RegularNeck (Icc 0 0) H center a b'`
   and strict cutoff containment `C.toFields.left 0 < -P.cutoff`, `P.cutoff < C.toFields.right 0`.
2. Invokes Proposition 5.1 (`S05.Prop01Statement`) at `j = 0` together with
   `AppF.Lemma04ClosureBounds.abs_iterateD_closure_le` and
   `S08.BootstrapInitialScalarStart.strict_initial_scalar_bounds` to establish strict
   initial scalar bounds.
3. Transfers `InitialBounds.signed_geometry`, `InitialBounds.core_jets`,
   `InitialBounds.jets`, and `InitialBounds.pair_modulus` to strict initial
   `NeckBounds`, whole-period jet bounds, and pair-quotient bounds (`Bounds (· < ·) P C.toFields 0`).
-/

noncomputable section

namespace DropFormation.Manuscript.S01.Theorem01Initial

open Filter MeasureTheory Set Similarity
open scoped ContDiff Topology
open Theorem01SobolevInputs
open S02.Prop01 (VolumeLabelReduction tension)
open S03.Prop01 (deltaZero two_lt_deltaZero deltaZero_bounds selectedTension)
open S04.Prop02Selected (weight)
open S05.Prop01JetIdentities (forceRatio jet)
open S05.Prop01JetScale (jetScale)
open S05.Prop01Rate (μC μC_pos)
open S05.Prop01Statement (stokesTension stokesSectionError)
open S06.Prop01Tension (labelBracket)
open S08.BootstrapContinuation (lifespan)
open S08.BootstrapContinuationAssembly (Bounds Parameters)
open S08.BootstrapContinuationNeck (NeckBounds)
open S08.BootstrapContinuationPair (naturalPairQuotient)
open S08.BootstrapContinuationScalar (ScalarBounds modulationIntegral)
open S08.BootstrapCoreSources (selectedCurvature selectedReferenceJetNorm referenceJetNorm
  selectedReferenceJetNorm_nonneg)
open S08.BootstrapInitialMargins (initialPhysicalPeriod_of_label_period)
open S08.BootstrapInitialScalarStart (initial_uncorrectedTension_lt_three_halves
  strict_initial_scalar_bounds)
open S08.Prop01Bootstrap (targets targets_delta xStarTarget)
open S08.Prop01JetBridge (initial_pair_modulus_of_volumeLabelReduction)
open S08.Prop01Statement (weight_le)
open AppF (PositiveInitialNeckClass JointSpatialJets initialCoreJetSup
  labelCurvature_at_critical_of_inverseArea modelScalarParameters)
open AppF.Lemma04ClosureBounds (ClosureJetEnvelope abs_iterateD_closure_le closureConstant
  normalizedClosure normalizedRemainder remainderConstant)
open AppF.Lemma05BootstrapFields (exists_minimizingLabel_on_lift minimumHeight
  physicalFields)
open AppF.Lemma05BootstrapNeck (normalizedHeightJet normalizedNeckInverse signedForward
  signedInverseJet signedLeft signedRight)
open AppF.Lemma05BootstrapPeriod (circleField circleField_coe labelError labelError_periodic
  labelHeight labelHeight_periodic labelJet labelJet_periodic volumePeriod)
open AppF.Lemma05Minimizer (labelCurvature)
open AppF.Lemma05Statement (RegularNeck Setting)
open AppF.Prop01 (InitialBounds)
open AppF.Prop01Model (initialJetExponent initialLabelFourthJet
  scaledEulerianJet selectedInitialPairConstant strictInitialJetProfiles)
open AppF.Prop01PhysicalTension (InitialPhysicalPeriod uncorrectedTension)

/-! ### Initial `t = 0` regular neck -/

private theorem regularNeck_at_zero {L s c κ b d : ℝ} [Fact (0 < L)]
    {T : WithTop ℝ} (hT : (0 : WithTop ℝ) < T)
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {π : ℝ → Pressure L} {A Z : ℝ → ℝ → ℝ}
    (p : PositiveInitialNeckClass L s c κ (-(L / 2)) (-b) (-d) d b (L / 2))
    (hs : 23 / 2 < s)
    (hInit : h 0 = p.val.val.continuousProfile)
    (hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u π A Z)
    (hZ0 : ∀ v, Z v 0 = p.labelIso.symm v)
    (hH0 : ∀ x, labelHeight h Z 0 x = p.labelHeight x)
    {center : ℝ → ℝ} (hc0 : center 0 = p.labelCentre) :
    RegularNeck (Icc 0 0) (labelHeight h Z) center p.labelLeft p.labelRight := by
  have h0 : (0 : ℝ) ∈ lifespan T := ⟨le_rfl, hT⟩
  have hZderiv (v : ℝ) : HasDerivAt (fun w => Z w 0) ((liftCircle L (h 0) (Z v 0) ^ 2)⁻¹) v :=
    hRed.inverseAxial v 0 h0
  have hAx : ContDiff ℝ 2 p.axialHeight :=
    p.val.val.contDiff_continuousProfile_lift 2 (by norm_num; linarith)
  have hIooSub : Ioo p.val.leftCrossing p.val.rightCrossing ⊆ Icc (-(L / 2)) (L / 2) := fun x hx =>
    ((Set.ext_iff.mp p.val.singleNeck.sublevel x).mpr hx).1
  have hIccSub : Icc p.val.leftCrossing p.val.rightCrossing ⊆ Icc (-(L / 2)) (L / 2) := by
    have hLR : p.val.leftCrossing < p.val.rightCrossing :=
      p.val.singleNeck.left_window.2.trans (p.val.singleNeck.min_window.1.trans
        (p.val.singleNeck.min_window.2.trans p.val.singleNeck.right_window.1))
    rw [← closure_Ioo hLR.ne]
    exact (closure_mono hIooSub).trans_eq isClosed_Icc.closure_eq
  have hSymm_mem {v : ℝ} (hv : v ∈ Icc p.labelLeft p.labelRight) :
      p.labelIso.symm v ∈ Icc (-(L / 2)) (L / 2) := by
    have hx1 : p.val.leftCrossing ≤ p.labelIso.symm v := by
      have h1 := hv.1; rw [PositiveInitialNeckClass.labelLeft] at h1
      simpa only [OrderIso.symm_apply_apply] using p.labelIso.symm.monotone h1
    have hx2 : p.labelIso.symm v ≤ p.val.rightCrossing := by
      have h2 := hv.2; rw [PositiveInitialNeckClass.labelRight] at h2
      simpa only [OrderIso.symm_apply_apply] using p.labelIso.symm.monotone h2
    exact hIccSub ⟨hx1, hx2⟩
  have hZiso (v : ℝ) : HasDerivAt p.labelIso.symm ((p.axialHeight (p.labelIso.symm v) ^ 2)⁻¹) v := by
    refine (hZderiv v).congr_of_eventuallyEq (Eventually.of_forall fun w => (hZ0 w).symm) |>.congr_deriv ?_
    simp only [liftCircle, hInit, hZ0]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [le_antisymm ht.2 ht.1, hc0]
    exact ⟨p.labelLeft_lt_centre, p.labelCentre_lt_right⟩
  · intro t ht v hv hne
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    rw [hc0, hH0, hH0]
    have hneX : p.labelIso.symm v ≠ p.val.minPoint := by
      intro heq
      apply hne
      rw [← OrderIso.apply_symm_apply p.labelIso v, heq, hc0]
      rfl
    have hStrict : p.axialHeight p.val.minPoint < p.axialHeight (p.labelIso.symm v) :=
      p.val.singleNeck.min_strict (p.labelIso.symm v) (hSymm_mem hv) hneX
    simpa only [PositiveInitialNeckClass.labelHeight, Function.comp_apply,
      PositiveInitialNeckClass.labelCentre, OrderIso.symm_apply_apply] using hStrict
  · intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    rw [hc0]
    have hEqH : labelHeight h Z 0 = p.labelHeight := funext hH0
    rw [hEqH]
    have hAt : p.labelIso.symm p.labelCentre = p.val.minPoint := OrderIso.symm_apply_apply _ _
    have hp : 0 < p.axialHeight (p.labelIso.symm p.labelCentre) :=
      p.property ((p.labelIso.symm p.labelCentre : ℝ) : AddCircle L)
    have hCurv := labelCurvature_at_critical_of_inverseArea hAx hZiso hp
      (by rw [hAt]; exact p.val.singleNeck.min_critical)
    change deriv (deriv (p.axialHeight ∘ p.labelIso.symm)) p.labelCentre = _ at hCurv
    change 0 < deriv (deriv (p.axialHeight ∘ p.labelIso.symm)) p.labelCentre
    rw [hCurv, hAt]
    exact div_pos p.val.singleNeck.min_nondegenerate (pow_pos p.val.minHeight_pos 4)
  · intro t ht v hv
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    rw [hc0] at hv
    have hEqH : labelHeight h Z 0 = p.labelHeight := funext hH0
    rw [hEqH]
    have hAxAt := ((hAx.differentiable (by norm_num)) (p.labelIso.symm v)).hasDerivAt
    have hComp : HasDerivAt p.labelHeight
        (deriv p.axialHeight (p.labelIso.symm v) * (p.axialHeight (p.labelIso.symm v) ^ 2)⁻¹) v :=
      hAxAt.comp v (hZiso v)
    rw [hComp.deriv]
    have hxIco : p.labelIso.symm v ∈ Ico p.val.leftCrossing p.val.minPoint := by
      refine ⟨?_, ?_⟩
      · have h1 := hv.1; rw [PositiveInitialNeckClass.labelLeft] at h1
        simpa only [OrderIso.symm_apply_apply] using p.labelIso.symm.monotone h1
      · have h2 := hv.2; rw [PositiveInitialNeckClass.labelCentre] at h2
        simpa only [OrderIso.symm_apply_apply] using p.labelIso.symm.strictMono h2
    have hNeg := p.val.singleNeck.descending _ hxIco
    have hPos : 0 < (p.axialHeight (p.labelIso.symm v) ^ 2)⁻¹ :=
      inv_pos.mpr (pow_pos (p.property _) 2)
    exact mul_neg_of_neg_of_pos hNeg hPos
  · intro t ht v hv
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    rw [hc0] at hv
    have hEqH : labelHeight h Z 0 = p.labelHeight := funext hH0
    rw [hEqH]
    have hAxAt := ((hAx.differentiable (by norm_num)) (p.labelIso.symm v)).hasDerivAt
    have hComp : HasDerivAt p.labelHeight
        (deriv p.axialHeight (p.labelIso.symm v) * (p.axialHeight (p.labelIso.symm v) ^ 2)⁻¹) v :=
      hAxAt.comp v (hZiso v)
    rw [hComp.deriv]
    have hxIoc : p.labelIso.symm v ∈ Ioc p.val.minPoint p.val.rightCrossing := by
      refine ⟨?_, ?_⟩
      · have h1 := hv.1; rw [PositiveInitialNeckClass.labelCentre] at h1
        simpa only [OrderIso.symm_apply_apply] using p.labelIso.symm.strictMono h1
      · have h2 := hv.2; rw [PositiveInitialNeckClass.labelRight] at h2
        simpa only [OrderIso.symm_apply_apply] using p.labelIso.symm.monotone h2
    have hPosDeriv := p.val.singleNeck.ascending _ hxIoc
    have hPos : 0 < (p.axialHeight (p.labelIso.symm v) ^ 2)⁻¹ :=
      inv_pos.mpr (pow_pos (p.property _) 2)
    exact mul_pos hPosDeriv hPos

/-! ### Initial Proposition 5.1 closure bound at `t = 0` -/

/-- Converts `InitialBounds.jets` into `jetScale (9/2) 10 ≤ max 1 Bd * ε` everywhere. -/
private theorem initial_jetScale_le {L s c κ A0 a0 l0 r0 b0 B0 Bd ε : ℝ} [Fact (0 < L)]
    (hBd : 0 < Bd) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (p : PositiveInitialNeckClass L s c κ A0 a0 l0 r0 b0 B0)
    (hJets : p.val.val ∈ strictInitialJetProfiles L s Bd ε (3 - deltaZero) (9 / 2))
    (z : ℝ) :
    jetScale (9 / 2) 10 (fun k => jet p.axialHeight k z) ≤ max 1 Bd * ε := by
  have hω : 0 < 3 - deltaZero := by linarith only [deltaZero_bounds.2]
  have hMem : ∀ j ∈ Finset.Icc 1 10,
      Real.toNNReal (|jet p.axialHeight j z| ^ (1 / min (j : ℝ) (9 / 2))) ≤
        ⟨max 1 Bd * ε, mul_nonneg (by positivity) hε.le⟩ := by
    intro j hj
    obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
    have hJ := hJets.2 j hj1 (by omega : j ≤ 11) z
    change |jet p.axialHeight j z| <
      Bd * (ε * min 1 (p.axialHeight z) ^ (3 - deltaZero)) ^ initialJetExponent (9 / 2) j at hJ
    have hMinNonneg : 0 ≤ min 1 (p.axialHeight z) := le_min zero_le_one (p.property _).le
    have hMinPow : min 1 (p.axialHeight z) ^ (3 - deltaZero) ≤ 1 :=
      Real.rpow_le_one hMinNonneg (min_le_left _ _) hω.le
    have hBase : ε * min 1 (p.axialHeight z) ^ (3 - deltaZero) ≤ ε := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hMinPow hε.le
    have hExpLe : min (j : ℝ) (9 / 2) ≤ initialJetExponent (9 / 2) j := by
      unfold initialJetExponent
      split_ifs with hj5
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hExpGe1 : (1 : ℝ) ≤ min (j : ℝ) (9 / 2) := by
      have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      exact le_min hjR (by norm_num)
    have hPowEps : (ε * min 1 (p.axialHeight z) ^ (3 - deltaZero)) ^ initialJetExponent (9 / 2) j ≤
        ε ^ min (j : ℝ) (9 / 2) := by
      have h1 : (ε * min 1 (p.axialHeight z) ^ (3 - deltaZero)) ^ initialJetExponent (9 / 2) j ≤
          ε ^ initialJetExponent (9 / 2) j :=
        Real.rpow_le_rpow (mul_nonneg hε.le (Real.rpow_nonneg hMinNonneg _)) hBase
          (le_trans (by positivity) hExpLe)
      exact h1.trans (Real.rpow_le_rpow_of_exponent_ge hε hε₁ hExpLe)
    have hAbs : |jet p.axialHeight j z| ≤ Bd * ε ^ min (j : ℝ) (9 / 2) :=
      hJ.le.trans (mul_le_mul_of_nonneg_left hPowEps hBd.le)
    have hmPos : 0 < min (j : ℝ) (9 / 2) := zero_lt_one.trans_le hExpGe1
    have hRpow : |jet p.axialHeight j z| ^ (1 / min (j : ℝ) (9 / 2)) ≤
        (Bd * ε ^ min (j : ℝ) (9 / 2)) ^ (1 / min (j : ℝ) (9 / 2)) :=
      Real.rpow_le_rpow (abs_nonneg _) hAbs (by positivity)
    have hMul : (Bd * ε ^ min (j : ℝ) (9 / 2)) ^ (1 / min (j : ℝ) (9 / 2)) =
        Bd ^ (1 / min (j : ℝ) (9 / 2)) * ε := by
      rw [Real.mul_rpow hBd.le (Real.rpow_nonneg hε.le _), ← Real.rpow_mul hε.le,
        mul_one_div_cancel hmPos.ne', Real.rpow_one]
    have hBdPow : Bd ^ (1 / min (j : ℝ) (9 / 2)) ≤ max 1 Bd := by
      have hLe : 1 / min (j : ℝ) (9 / 2) ≤ 1 := div_le_one_of_le₀ hExpGe1 (by positivity)
      exact (Real.rpow_le_rpow hBd.le (le_max_right 1 Bd) (by positivity)).trans
        ((Real.rpow_le_rpow_of_exponent_le (le_max_left 1 Bd) hLe).trans_eq (Real.rpow_one _))
    have hFin : |jet p.axialHeight j z| ^ (1 / min (j : ℝ) (9 / 2)) ≤ max 1 Bd * ε := by
      rw [hMul] at hRpow
      exact hRpow.trans (mul_le_mul_of_nonneg_right hBdPow hε.le)
    exact (Real.toNNReal_le_iff_le_coe).mpr hFin
  exact Finset.sup_le hMem

/-- Applies `setup.hS05_closure` at `t = 0` (`j = 0`) to obtain the initial pointwise
relative closure bound `|E₀ v / H₀ v| ≤ b_e * (1 + |T₀ / m₀|)`. -/
private theorem initial_closure_bound_via_S05 {s : ℝ} (setup : BootstrapSetup s)
    (hFact : Fact (0 < 1 / setup.ε) := setup.factPeriod)
    {p : @PositiveInitialNeckClass (1 / setup.ε) s setup.c setup.κ
      (-((1 / setup.ε) / 2)) (-setup.b) (-setup.d) setup.d setup.b ((1 / setup.ε) / 2)
      hFact}
    {e : ℝ ≃o ℝ}
    (hInit : @InitialBounds 1 (1 / setup.ε) s setup.c setup.κ
      (-((1 / setup.ε) / 2)) (-setup.b) (-setup.d) setup.d setup.b ((1 / setup.ε) / 2)
      weight hFact (modelScalarParameters _ weight_le) p e setup.ε setup.Bd setup.CF
      setup.cLambda setup.CLambda setup.bEnd setup.BEnd setup.ηp setup.stage setup.dStar)
    {h : ℝ → AddCircle (1 / setup.ε) → ℝ} {u : ℝ → Velocity (1 / setup.ε)}
    {π : ℝ → Pressure (1 / setup.ε)} {Z : ℝ → ℝ → ℝ}
    (hInitH : h 0 = p.val.val.continuousProfile)
    (hStokes0 : ClassicalStokes 1 1 (h 0) (u 0) (π 0)) :
    let be := closureConstant setup.CS05 1 (max 1 setup.Bd) μC (9 / 2) * setup.ε ^ 2
    let Tc := tension 1 1 h u π 0
    let m₀ := p.val.minHeight
    ∀ v : ℝ, |labelError 1 1 h u π Z 0 v / labelHeight h Z 0 v| ≤ be * (1 + |Tc / m₀|) := by
  let hl := liftCircle (1 / setup.ε) (h 0)
  have hL : 0 < 1 / setup.ε := div_pos zero_lt_one setup.hε
  have hCont10 : ContDiff ℝ 10 hl := by
    have hEq : hl = p.axialHeight := by simp only [hl, hInitH, PositiveInitialNeckClass.axialHeight]
    rw [hEq]
    exact p.val.val.contDiff_continuousProfile_lift 10 (by linarith only [setup.hs])
  have hCont7 : ContDiff ℝ 7 hl := hCont10.of_le (by norm_num)
  have hCont6 : ContDiff ℝ 6 hl := hCont10.of_le (by norm_num)
  have hScale10 (z : ℝ) : jetScale (9 / 2) 10 (fun k => jet hl k z) ≤ max 1 setup.Bd * setup.ε := by
    have hEq : hl = p.axialHeight := by simp only [hl, hInitH, PositiveInitialNeckClass.axialHeight]
    simpa only [hEq] using initial_jetScale_le setup.hBd setup.hε setup.hε₁ p hInit.jets z
  have hScaleδ10 (z : ℝ) : jetScale (9 / 2) 10 (fun k => jet hl k z) ≤ setup.δS05 :=
    (hScale10 z).trans (setup.hε_close.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hScaleδ6 (z : ℝ) : jetScale (9 / 2) 6 (fun k => jet hl k z) ≤ setup.δS05 :=
    (S05.Prop01JetScale.jetScale_mono (by norm_num : 6 ≤ 10) (9 / 2) _).trans (hScaleδ10 z)
  have hPos : ∀ z : AddCircle (1 / setup.ε), 0 < h 0 z := by
    rw [hInitH]
    exact p.property
  have hTenEq : stokesTension (h 0) (u 0) (π 0) = tension 1 1 h u π 0 := by
    simp only [stokesTension, tension, S02.Prop01.force]
  have hErrEq (z : ℝ) : stokesSectionError (h 0) (u 0) (π 0) z =
      S02.Prop01.sectionError 1 1 h u π z 0 := by
    simp only [stokesSectionError, S02.Prop01.sectionError,
      S02.Prop01.force, S02.Prop01.meanVelocity, S02.Prop01.flux]
  let m₀ := p.val.minHeight
  have hm₀_pos : 0 < m₀ := p.val.minHeight_pos
  have hMin_le (x : ℝ) : m₀ ≤ hl x := by
    have hPer : (1 / setup.ε) / 2 = -((1 / setup.ε) / 2) + (1 / setup.ε) := by ring
    simpa only [hl, hInitH, PositiveInitialNeckClass.axialHeight] using
      p.minHeight_le_axialHeight hPer x
  dsimp only
  intro v
  let z₀ := Z v 0
  obtain ⟨hR, hRem, _⟩ := setup.hS05_closure hL hPos hCont6 hCont10.contDiffOn hStokes0
    hScaleδ6 (fun z _ => hScaleδ10 z) (z₀ := z₀)
  rw [hTenEq] at hR hRem
  have hR' : ContDiffOn ℝ 4 (normalizedRemainder hl (fun x => S02.Prop01.sectionError 1 1 h u π x 0)
      (tension 1 1 h u π 0)) (S05.Prop01ClosureComparison.halfSlab hl z₀) := by
    refine hR.congr ?_
    intro x _
    dsimp only [normalizedRemainder, normalizedClosure, Pi.sub_apply]
    rw [hErrEq x]
  have hRem' : AppF.Lemma04ClosureBounds.RemainderPointwise hl
      (fun x => S02.Prop01.sectionError 1 1 h u π x 0) (tension 1 1 h u π 0) μC (9 / 2) setup.CS05 z₀ := by
    intro j hj
    have hEfun : stokesSectionError (h 0) (u 0) (π 0) = fun x => S02.Prop01.sectionError 1 1 h u π x 0 :=
      funext hErrEq
    simpa only [hEfun] using hRem j hj
  let Kenv := max 1 setup.Bd
  let F := 1 + |tension 1 1 h u π 0 / m₀|
  have hEnv : ClosureJetEnvelope hl (fun _ => setup.ε) (tension 1 1 h u π 0) μC (9 / 2) Kenv F z₀ :=
    { nonneg := fun _ => setup.hε.le
      scale := le_max_left _ _
      small := setup.hε_close.trans (min_le_left _ _)
      force_nonneg := by positivity
      force := fun x => by
        simp only [forceRatio]
        refine add_le_add le_rfl ?_
        rw [abs_div, abs_div, abs_of_pos (hm₀_pos.trans_le (hMin_le x)), abs_of_pos hm₀_pos]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hm₀_pos (hMin_le x)
      global_jets := fun x =>
        (S05.Prop01JetScale.jetScale_mono (by norm_num : 6 ≤ 10) (9 / 2) _).trans (hScale10 x)
      local_jets := fun x _ => hScale10 x
      screened := fun x => by
        have hExp : Real.exp (-μC * AppF.Lemma03.naturalDistance hl z₀ x / 4) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have hd : 0 ≤ AppF.Lemma03.naturalDistance hl z₀ x := by
            unfold AppF.Lemma03.naturalDistance
            exact abs_nonneg _
          have : 0 ≤ μC * AppF.Lemma03.naturalDistance hl z₀ x / 4 :=
            div_nonneg (mul_nonneg μC_pos.le hd) (by norm_num)
          linarith only [this]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hExp (Real.rpow_nonneg setup.hε.le _) }
  have hHalfOpen : IsOpen (S05.Prop01ClosureComparison.halfSlab hl z₀) := isOpen_Ioo
  have hz₀Mem : z₀ ∈ S05.Prop01ClosureComparison.halfSlab hl z₀ := by
    have hp : 0 < hl z₀ := hPos (z₀ : AddCircle (1 / setup.ε))
    exact ⟨by linarith only [hp], by linarith only [hp]⟩
  have hBound := abs_iterateD_closure_le hHalfOpen hz₀Mem hCont7.contDiffOn
    (fun x _ => hPos (x : AddCircle (1 / setup.ε))) μC_pos.le (by norm_num) setup.hCS05.le
    hR' hEnv hRem' (j := 0) (Nat.zero_le 4)
  have hIter0 : S05.Prop01WeightedEvaluation.iterateD hl 0
      (normalizedClosure hl (fun x => S02.Prop01.sectionError 1 1 h u π x 0)) z₀ =
      labelError 1 1 h u π Z 0 v / labelHeight h Z 0 v := by
    simp only [S05.Prop01WeightedEvaluation.iterateD, normalizedClosure]
    rfl
  have hMinExp : min ((2 + 0 : ℕ) : ℝ) (9 / 2 : ℝ) = (2 : ℝ) := by norm_num
  have hFactor : closureConstant setup.CS05 F Kenv μC (9 / 2) =
      closureConstant setup.CS05 1 Kenv μC (9 / 2) * F := by
    unfold closureConstant remainderConstant
    ring
  rw [hIter0, hMinExp, Real.rpow_two, hFactor] at hBound
  refine hBound.trans_eq ?_
  dsimp only [Kenv, F]
  ring

/-! ### Complete `t = 0` strict bootstrap package -/

/-- Bundles the maximal solution, `AppF.Lemma05Statement.Setting`, center curve,
targets `P`, physical fields `C`, and proves `RegularNeck (Icc 0 0)`, strict cutoff
containment, and strict initial `Bounds (· < ·) P C.toFields 0`. -/
theorem initial_bootstrap_bounds {s : ℝ} (setup : BootstrapSetup s)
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
            volumePeriod h 0 = p.volumePeriod ∧
            AppF.Lemma05BootstrapMinimum.curvatureLength deltaZero two_lt_deltaZero
              (labelHeight h Z) center (minimumHeight h Z center) 0 =
              p.val.curvatureScale deltaZero two_lt_deltaZero ∧
            (∀ t ∈ lifespan T, center t ∈ Icc origin (origin + volumePeriod h 0) ∧
              ∀ x : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t x) ∧
            S08.Prop01Bootstrap.IsInitialSublevelNeck (labelHeight h Z 0) setup.c origin
              (volumePeriod h 0) a b' ∧
            let H := labelHeight h Z
            let m₀ := H 0 (center 0)
            let l₀ := AppF.Lemma05BootstrapMinimum.curvatureLength deltaZero two_lt_deltaZero H center
              (minimumHeight h Z center) 0
            let P := targets setup.ηp (setup.CF * (m₀ ^ 3 / l₀) ^ 2)
              (heightCoordinate deltaZero (setup.c / m₀)) setup.ζc setup.V xStarTarget setup.ε
              setup.B setup.K
            let C := physicalFields hRed P (targets_delta _ _ _ _ _ _ _ _ _) a b' center
            RegularNeck (Icc 0 0) H center a b' ∧
            C.toFields.left 0 < -P.cutoff ∧ -P.cutoff ≤ P.cutoff ∧
              P.cutoff < C.toFields.right 0 ∧
            Bounds (· < ·) P C.toFields 0 := by
  let _ : Fact (0 < 1 / setup.ε) := setup.factPeriod
  obtain ⟨p, hpf, e, hInitTight⟩ := setup.hInitialTight f hf
  have hInit : InitialBounds (L₁ := 1) (modelScalarParameters _ weight_le) p e setup.ε setup.Bd setup.CF
      setup.cLambda setup.CLambda setup.bEnd setup.BEnd setup.ηp setup.stage setup.dStar :=
    { hInitTight with
      stage_height := hInitTight.stage_height.trans_le (min_le_left _ _)
      scalar_bounds := ⟨hInitTight.scalar_bounds.1, hInitTight.scalar_bounds.2.1,
        hInitTight.scalar_bounds.2.2.trans_le (min_le_left _ _)⟩ }
  have hL : 0 < 1 / setup.ε := div_pos zero_lt_one setup.hε
  have h10s : (10 : ℝ) + 3 / 2 < s := by linarith only [setup.hs]
  let h₀LH : LittleHolder (1 / setup.ε) 10 S08.Prop01Bootstrap.alphaStar :=
    p.val.val.littleHolder 10 S08.Prop01Bootstrap.alphaStar h10s (by norm_num) (by norm_num)
  have h₀Pos : ∀ z, 0 < h₀LH z := fun z => by
    change 0 < p.val.val.continuousProfile z
    exact p.property z
  obtain ⟨T, h, u, π, A, Z, hRed, hT_pos, hMax, hSmooth, hEvo, hAeq, S, hST, hSν, hSh, hSu, hSπ,
    hSA, hSZ⟩ := evolution_and_setting_of_maximal hS07 h₀LH h₀Pos
  have hInitH : h 0 = p.val.val.continuousProfile := by
    ext z
    exact congrFun hEvo.1 z
  have hPeriodEq : (1 / setup.ε) / 2 = -((1 / setup.ε) / 2) + (1 / setup.ε) := by ring
  obtain ⟨hA0, hZ0, hPer0, hH0, hInitNeck⟩ :=
    initialNeck_of_initialBounds hT_pos p hInitH hRed hAeq hPeriodEq hInit.label_neck
  let origin := p.labelCentre - p.volumePeriod / 2
  let a := p.labelLeft
  let b' := p.labelRight
  have h0T : (0 : ℝ) ∈ lifespan T := ⟨le_rfl, hT_pos⟩
  have hS_pos : 0 < volumePeriod h 0 := hPer0 ▸ p.volumePeriod_pos
  let _ : Fact (0 < volumePeriod h 0) := ⟨hS_pos⟩
  have hS_conc := hF5 hL S
  have hH_jets : JointSpatialJets 10 (fun (t : lifespan T) => labelHeight h Z t) := by
    cases hST; cases hSh; cases hSZ
    exact hS_conc.height_jets
  obtain ⟨rawCenter, hRawCenter⟩ := exists_minimizingLabel_on_lift (origin := origin) hRed hH_jets
  let center (t : ℝ) := if t = 0 then p.labelCentre else rawCenter t
  have hc0 : center 0 = p.labelCentre := by simp [center]
  have hCenterProp : ∀ t ∈ lifespan T, center t ∈ Icc origin (origin + volumePeriod h 0) ∧
      ∀ x : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t x := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      refine ⟨?_, fun x => ?_⟩
      · rw [hc0]
        exact hInitNeck.inLift ⟨p.labelLeft_lt_centre.le, p.labelCentre_lt_right.le⟩
      · rw [hc0, hH0, hH0]
        change p.labelHeight p.labelCentre ≤ p.axialHeight (p.labelIso.symm x)
        rw [p.labelHeight_centre]
        exact p.minHeight_le_axialHeight hPeriodEq _
    · simp only [center, ite_eq_right ht0]
      exact hRawCenter t ht
  have hReg0 : RegularNeck (Icc 0 0) (labelHeight h Z) center a b' :=
    regularNeck_at_zero hT_pos p setup.hs hInitH hRed hZ0 hH0 hc0
  let H := labelHeight h Z
  let m := minimumHeight h Z center
  let m₀ := H 0 (center 0)
  let ℓ := AppF.Lemma05BootstrapMinimum.curvatureLength deltaZero two_lt_deltaZero H center m
  let l₀ := ℓ 0
  let Λbar := heightCoordinate deltaZero (setup.c / m₀)
  let P := targets setup.ηp (setup.CF * (m₀ ^ 3 / l₀) ^ 2) Λbar setup.ζc setup.V
    xStarTarget setup.ε setup.B setup.K
  let C := physicalFields hRed P (targets_delta _ _ _ _ _ _ _ _ _) a b' center
  have hm0_eq : m₀ = p.val.minHeight := by
    change labelHeight h Z 0 (center 0) = p.val.minHeight
    rw [hc0, hH0]
    exact p.labelHeight_centre
  have hm0_pos : 0 < m₀ := hm0_eq ▸ p.val.minHeight_pos
  have hl0_eq : l₀ = p.val.curvatureScale deltaZero two_lt_deltaZero := by
    have hCurvEq : labelCurvature H 0 (center 0) =
        p.val.axialCurvature / p.val.minHeight ^ 4 := by
      have hAx : ContDiff ℝ 2 p.axialHeight :=
        p.val.val.contDiff_continuousProfile_lift 2 (by norm_num; linarith only [setup.hs])
      have hZiso : ∀ v : ℝ, HasDerivAt p.labelIso.symm ((p.axialHeight (p.labelIso.symm v) ^ 2)⁻¹) v := by
        intro v
        refine (hRed.inverseAxial v 0 h0T).congr_of_eventuallyEq (Eventually.of_forall fun w => (hZ0 w).symm) |>.congr_deriv ?_
        simp only [liftCircle, hInitH, hZ0]
        rfl
      have hAt : p.labelIso.symm p.labelCentre = p.val.minPoint := OrderIso.symm_apply_apply _ _
      have hp : 0 < p.axialHeight (p.labelIso.symm p.labelCentre) :=
        p.property ((p.labelIso.symm p.labelCentre : ℝ) : AddCircle (1 / setup.ε))
      have hC := labelCurvature_at_critical_of_inverseArea hAx hZiso hp
        (by rw [hAt]; exact p.val.singleNeck.min_critical)
      change deriv (deriv p.labelHeight) p.labelCentre = _ at hC
      change deriv (deriv (H 0)) (center 0) = _
      rw [show H 0 = p.labelHeight from funext hH0, hc0, hC, hAt]
      rfl
    unfold l₀ ℓ AppF.Lemma05BootstrapMinimum.curvatureLength AppF.InitialNeckClass.curvatureScale
    rw [show m 0 = m₀ from rfl, hm0_eq, hCurvEq]
    congr 1
    have hmNe : p.val.minHeight ≠ 0 := p.val.minHeight_pos.ne'
    have hCNe : p.val.axialCurvature ≠ 0 :=
      (lt_of_lt_of_le setup.hκ p.val.axialCurvature_ge).ne'
    field_simp [hmNe, hCNe]
  have hNormEq : ∀ ζ, H 0 (center 0 + l₀ * ζ) / m₀ = p.normalizedHeight deltaZero two_lt_deltaZero ζ := by
    intro ζ
    change labelHeight h Z 0 (center 0 + l₀ * ζ) / m₀ = _
    rw [hH0, hc0, hl0_eq, hm0_eq]
    rfl
  have hLeftEq : (a - center 0) / l₀ = p.rescaledLeft deltaZero two_lt_deltaZero := by
    rw [hc0, hl0_eq]
    rfl
  have hRightEq : (b' - center 0) / l₀ = p.rescaledRight deltaZero two_lt_deltaZero := by
    rw [hc0, hl0_eq]
    rfl
  have hl0_pos : 0 < l₀ := by
    rw [hl0_eq]
    exact p.val.curvatureScale_pos setup.hκ deltaZero two_lt_deltaZero
  have hΛbar_gt8 : 8 < Λbar := by
    simpa only [Λbar, hm0_eq] using (le_max_right _ _).trans_lt hInit.lower_endpoint
  have hΛbar_pos : 0 < Λbar := (by norm_num : (0 : ℝ) < 8).trans hΛbar_gt8
  have hCutoff_le : P.cutoff ≤ 1 / 16 := by
    change setup.ζc / 16 ≤ 1 / 16
    linarith only [setup.hζc₁]
  have hCutoff_pos : 0 < P.cutoff := div_pos setup.hζc (by norm_num)
  have hLeft0 : C.toFields.left 0 = -Λbar := by
    change signedLeft deltaZero H center m a 0 = -Λbar
    unfold signedLeft signedForward AppF.Lemma06ChartLimit.signedChart
    rw [ite_eq_left (hReg0.interior 0 ⟨le_rfl, le_rfl⟩).1]
    rw [show m 0 = m₀ from rfl, show H 0 a = labelHeight h Z 0 p.labelLeft from rfl, hInitNeck.leftEnd]
  have hRight0 : C.toFields.right 0 = Λbar := by
    change signedRight deltaZero H center m b' 0 = Λbar
    unfold signedRight signedForward AppF.Lemma06ChartLimit.signedChart
    rw [ite_eq_right (not_lt.mpr (hReg0.interior 0 ⟨le_rfl, le_rfl⟩).2.le)]
    rw [show m 0 = m₀ from rfl, show H 0 b' = labelHeight h Z 0 p.labelRight from rfl, hInitNeck.rightEnd]
  have hCutL : C.toFields.left 0 < -P.cutoff := by linarith only [hLeft0, hΛbar_gt8, hCutoff_le]
  have hCutMid : -P.cutoff ≤ P.cutoff := by linarith only [hCutoff_pos]
  have hCutR : P.cutoff < C.toFields.right 0 := by linarith only [hRight0, hΛbar_gt8, hCutoff_le]
  -- Initial PrefixConclusion at tb = 0 gives PhysicalNeckJets on Icc 0 0
  have hPref0 := hS_conc.prefixConclusion P (targets_delta _ _ _ _ _ _ _ _ _) a b' 0 center
    (by simpa only [hST] using h0T)
    (by simpa only [hSh, hSZ] using hReg0)
    (fun t ht x => by
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0
      change labelHeight S.h S.Z 0 (center 0) ≤ labelHeight S.h S.Z 0 x
      rw [hSh, hSZ]
      exact (hCenterProp 0 h0T).2 x)
  have hNeckJets0 : AppF.Lemma05BootstrapNeck.PhysicalNeckJets (Icc 0 0) deltaZero a b' H center m ℓ := by
    have h4 := hPref0.2.2.2.1
    rw [hSh, hSZ] at h4
    exact h4
  -- 1. Strict ScalarBounds at t = 0
  let phys0 : S04.Prop02.Chart :=
    { H := fun _ x => H 0 x
      E := fun _ x => labelError 1 1 h u π Z 0 x
      T := fun _ => tension 1 1 h u π 0
      m := fun _ => m₀
      l := fun _ => l₀
      centre := fun _ => center 0
      left := fun _ => C.toFields.left 0
      right := fun _ => C.toFields.right 0
      S := fun _ => e.symm
      slope := fun _ => deriv e.symm
      M₀ := fun _ => C.M₀ 0
      M₁ := fun _ => C.physicalM₁ 0
      W := fun _ _ => 0
      periodStart := a - volumePeriod h 0 / 4
      period := volumePeriod h 0
      neckStart := a
      neckEnd := b'
      Lh := Λbar
      Lb := Λbar
      c₀ := setup.c
      εM := P.εM
      εW := P.εM
      εI := 0 }
  have hH0_cont : Continuous (H 0) :=
    ((hH_jets.slices ⟨0, h0T⟩).of_le (by norm_num : (2 : ℕ∞ω) ≤ 10)).continuous
  have hE0_cont : Continuous (labelError 1 1 h u π Z 0) := by
    have hEj : JointSpatialJets 8 (fun (t : lifespan T) => labelError 1 1 h u π Z t) := by
      have hEjS := hS_conc.error_jets
      cases hST; cases hSh; cases hSu; cases hSπ; cases hSZ
      exact hEjS
    exact ((hEj.slices ⟨0, h0T⟩).of_le (by norm_num : (2 : ℕ∞ω) ≤ 8)).continuous
  have hPeriod0 : InitialPhysicalPeriod phys0 :=
    initialPhysicalPeriod_of_label_period hS_pos hm0_pos hH0_cont
      (fun x => hEvo.positive 0 h0T _) hE0_cont
      (labelHeight_periodic hRed h0T) (labelError_periodic hRed h0T)
      (by
        have hLaw := hRed.tensionLaw 0 h0T
        dsimp only at hLaw
        rw [one_mul] at hLaw
        exact hLaw)
  have hUncorrEq : uncorrectedTension phys0 = AppF.Prop01.initialTension p := by
    unfold uncorrectedTension AppF.Prop01.initialTension
    have hPerH : Function.Periodic (H 0) (volumePeriod h 0) := labelHeight_periodic hRed h0T
    have hIntEq (k : ℕ) : (∫ x in phys0.periodSet, (phys0.H 0 x ^ k)⁻¹) =
        ∫ x in Icc (p.labelIso (-((1 / setup.ε) / 2)))
          (p.labelIso (-((1 / setup.ε) / 2)) + p.volumePeriod), (p.labelHeight x ^ k)⁻¹ := by
      have hPerPow : Function.Periodic (fun x => (p.labelHeight x ^ k)⁻¹) p.volumePeriod := by
        intro x
        have hh := hPerH x
        simp only [H, hH0, hPer0] at hh
        simp only [hh]
      have hL1 : (∫ x in phys0.periodSet, (phys0.H 0 x ^ k)⁻¹) =
          ∫ x in (0 : ℝ)..p.volumePeriod, (p.labelHeight x ^ k)⁻¹ := by
        change (∫ x in Icc (a - volumePeriod h 0 / 4) (a - volumePeriod h 0 / 4 + volumePeriod h 0),
          (H 0 x ^ k)⁻¹) = _
        simp only [H, hH0, hPer0, MeasureTheory.integral_Icc_eq_integral_Ioc]
        rw [← intervalIntegral.integral_of_le (le_add_of_nonneg_right p.volumePeriod_pos.le)]
        simpa only [zero_add] using hPerPow.intervalIntegral_add_eq (a - p.volumePeriod / 4) 0
      have hL2 : (∫ x in Icc (p.labelIso (-((1 / setup.ε) / 2)))
          (p.labelIso (-((1 / setup.ε) / 2)) + p.volumePeriod), (p.labelHeight x ^ k)⁻¹) =
          ∫ x in (0 : ℝ)..p.volumePeriod, (p.labelHeight x ^ k)⁻¹ := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (le_add_of_nonneg_right p.volumePeriod_pos.le)]
        simpa only [zero_add] using hPerPow.intervalIntegral_add_eq _ 0
      exact hL1.trans hL2.symm
    change (∫ x in phys0.periodSet, (phys0.H 0 x ^ 3)⁻¹) /
        (m₀ * ∫ x in phys0.periodSet, (phys0.H 0 x ^ 4)⁻¹) = _
    rw [hIntEq 3, hIntEq 4, hm0_eq]
  have hqNear : |uncorrectedTension phys0 - qOfDelta deltaZero| < setup.ηp / 4 := by
    rw [hUncorrEq, AppF.Prop01PhysicalTension.qOfDelta_deltaZero_eq_selectedTension]
    exact hInit.tension
  have hη_le : setup.ηp ≤ 3 / 200 :=
    setup.hηp_mem.2.trans (by linarith only [weight_le])
  have hqUpper : uncorrectedTension phys0 < 3 / 2 :=
    initial_uncorrectedTension_lt_three_halves hη_le hqNear
  let be := closureConstant setup.CS05 1 (max 1 setup.Bd) μC (9 / 2) * setup.ε ^ 2
  have hbe_nonneg : 0 ≤ be := by
    have hcc : 0 ≤ closureConstant setup.CS05 1 (max 1 setup.Bd) μC (9 / 2) := by
      unfold closureConstant
      exact add_nonneg
        (mul_nonneg (mul_nonneg AppF.Lemma04ClosureBounds.quadraticConstant_pos.le zero_le_one)
          (Real.rpow_nonneg (by positivity) _))
        (AppF.Lemma04ClosureBounds.remainderConstant_nonneg setup.hCS05.le zero_le_one
          (by positivity) μC_pos.le)
    exact mul_nonneg hcc (sq_nonneg _)
  have hbe_small : be ≤ 1 / 1000 := setup.hε_be.trans (min_le_left _ _)
  have hbe_η : be ≤ setup.ηp / 32 := setup.hε_be.trans (min_le_right _ _)
  have hClosure0 : ∀ v ∈ phys0.periodSet, |phys0.E 0 v / phys0.H 0 v| ≤ be * (1 + |phys0.T 0 / phys0.m 0|) := by
    intro v _
    simpa only [phys0, hm0_eq] using
      initial_closure_bound_via_S05 setup setup.factPeriod hInit hInitH (hEvo.stokes 0 h0T) v
  have hMargin : b' - a < volumePeriod h 0 / 4 := by
    have hm := hInit.label_neck
    have hGapL : p.labelCentre - p.volumePeriod / 8 < p.labelLeft := hm.1
    have hGapR : p.labelRight < p.labelCentre + p.volumePeriod / 8 := hm.2
    rw [hPer0]
    linarith only [hGapL, hGapR]
  have hCentreMem : phys0.centre 0 ∈ phys0.periodSet := by
    have hInt := hReg0.interior 0 ⟨le_rfl, le_rfl⟩
    change center 0 ∈ Icc (a - volumePeriod h 0 / 4) (a - volumePeriod h 0 / 4 + volumePeriod h 0)
    exact ⟨by linarith only [hInt.1, hS_pos], by linarith only [hInt.2, hMargin, hS_pos]⟩
  have hBudgetPos : 0 < phys0.εM / P.κT := by
    have hεM : 0 < phys0.εM := by
      change 0 < setup.CF * (m₀ ^ 3 / l₀) ^ 2
      exact mul_pos setup.hCF (pow_pos (div_pos (pow_pos hm0_pos 3) hl0_pos) 2)
    have hκT : 0 < P.κT := mul_pos (by norm_num) S08.BootstrapNeckDecay.gammaC_pos
    exact div_pos hεM hκT
  have hσ0 : C.toFields.σ 0 = 0 := by
    simp [C, physicalFields, S08.TerminalMass.logarithmicTime]
  have hScalar0_phys := strict_initial_scalar_bounds (μ := P.μ) (γ₀ := P.γ₀) (a := P.a₀)
    (Λhat := C.toFields.Λhat) hPeriod0
    hE0_cont.continuousOn hCentreMem rfl hbe_nonneg hbe_small hbe_η setup.hηp_mem.1
    hqUpper hqNear hClosure0 hσ0
    hBudgetPos (by dsimp only [P, targets]; linarith only [two_lt_deltaZero])
    hΛbar_pos (by
      rw [show C.toFields.Λhat 0 = max |C.toFields.left 0| |C.toFields.right 0| from rfl,
        hLeft0, hRight0]
      simp [abs_of_pos hΛbar_pos])
  have hScalar0 : ScalarBounds (· < ·) P.ηp P.μ P.η₀ P.εM P.κT P.γ₀ P.a₀ P.Λbar
      C.toFields.σ C.toFields.p C.toFields.e C.toFields.Λhat C.toFields.M₁ univ 0 := by
    refine ⟨hScalar0_phys.1, ?_, ?_, hScalar0_phys.2.2.2⟩
    · intro s _
      let x := AddCircle.equivIco (volumePeriod h 0) phys0.periodStart s
      have hxMem : (x : ℝ) ∈ phys0.periodSet := by
        have hxI := x.property
        change (x : ℝ) ∈ Icc phys0.periodStart (phys0.periodStart + volumePeriod h 0)
        exact ⟨hxI.1, hxI.2.le⟩
      have hxCoe : ((x : ℝ) : AddCircle (volumePeriod h 0)) = s := AddCircle.coe_equivIco
      have heEq : C.toFields.e 0 s = phys0.E 0 x / phys0.H 0 x := by
        rw [← hxCoe]
        change circleField (labelError 1 1 h u π Z) _ 0 ((x : ℝ) : AddCircle (volumePeriod h 0)) /
          circleField (labelHeight h Z) _ 0 ((x : ℝ) : AddCircle (volumePeriod h 0)) = _
        rw [circleField_coe _ _ h0T, circleField_coe _ _ h0T]
      rw [heEq]
      exact hScalar0_phys.2.1 x hxMem
    · rw [hσ0, show modulationIntegral C.toFields.M₁ 0 = 0 from intervalIntegral.integral_same]
      exact hBudgetPos
  -- 2. Strict NeckBounds at t = 0
  have hLeft0_signed : signedLeft deltaZero H center m a 0 = -Λbar := hLeft0
  have hRight0_signed : signedRight deltaZero H center m b' 0 = Λbar := hRight0
  have hS_eq_e : ∀ y ∈ Icc (-Λbar) Λbar,
      normalizedNeckInverse deltaZero H center m ℓ a b' 0 y = e.symm y := by
    intro y hy
    have hy' : y ∈ Icc (-heightCoordinate deltaZero (setup.c / p.val.minHeight))
        (heightCoordinate deltaZero (setup.c / p.val.minHeight)) := by
      simpa only [Λbar, hm0_eq] using hy
    have hx_in : e.symm y ∈ Icc (p.rescaledLeft deltaZero two_lt_deltaZero)
        (p.rescaledRight deltaZero two_lt_deltaZero) := by
      rw [← hInit.signed_geometry.inverse_image]
      exact mem_image_of_mem _ hy'
    let x := e.symm y
    let s₀ := center 0 + l₀ * x
    have hs₀_in : s₀ ∈ Icc a b' := by
      have ha_res : (a - center 0) / l₀ ≤ x := hLeftEq.symm ▸ hx_in.1
      have hb_res : x ≤ (b' - center 0) / l₀ := hRightEq.symm ▸ hx_in.2
      exact ⟨by linarith only [(div_le_iff₀ hl0_pos).mp ha_res],
        by linarith only [(le_div_iff₀ hl0_pos).mp hb_res]⟩
    have hFwd_eq : signedForward deltaZero H center m 0 s₀ = y := by
      have hSign : s₀ < center 0 ↔ x < 0 := by
        dsimp only [s₀]
        constructor
        · intro hlt
          by_contra hge
          have : 0 ≤ l₀ * x := mul_nonneg hl0_pos.le (le_of_not_gt hge)
          linarith only [hlt, this]
        · intro hlt
          have : l₀ * x < 0 := mul_neg_of_pos_of_neg hl0_pos hlt
          linarith only [this]
      have hHeight : H 0 s₀ / m 0 = p.normalizedHeight deltaZero two_lt_deltaZero x := by
        dsimp only [s₀]
        rw [show m 0 = m₀ from rfl]
        exact hNormEq x
      change AppF.Lemma06ChartLimit.signedChart deltaZero (center 0) (H 0 s₀ / m 0) s₀ = y
      have hChartEq : AppF.Lemma06ChartLimit.signedChart deltaZero (center 0) (H 0 s₀ / m 0) s₀ =
          AppF.Lemma06ChartLimit.signedChart deltaZero 0
            (p.normalizedHeight deltaZero two_lt_deltaZero x) x := by
        dsimp only [AppF.Lemma06ChartLimit.signedChart]
        rw [hHeight]
        by_cases hlt : x < 0
        · rw [ite_eq_left (hSign.mpr hlt), ite_eq_left hlt]
        · rw [ite_eq_right (mt hSign.mp hlt), ite_eq_right hlt]
      rw [hChartEq]
      have hFwd := hInit.signed_geometry.forward_eq hx_in
      dsimp only at hFwd
      change AppF.Lemma06ChartLimit.signedChart deltaZero 0
          (p.normalizedHeight deltaZero two_lt_deltaZero (e.symm y)) (e.symm y) = y
      rw [← hFwd, e.apply_symm_apply]
    have hRaw := hNeckJets0.rawLeftInverse 0 ⟨le_rfl, le_rfl⟩ hs₀_in
    rw [hFwd_eq] at hRaw
    change (AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero H center m a b' 0 y - center 0) /
      l₀ = x
    rw [hRaw]
    dsimp only [s₀]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hl0_pos.ne']
  have hSjet_eq : ∀ j ≤ 4, ∀ y ∈ Icc (-Λbar) Λbar,
      C.toFields.Sjet j (0, y) = iteratedDeriv j e.symm y := by
    intro j hj y hy
    change signedInverseJet deltaZero H center m ℓ a b' j (0, y) = iteratedDeriv j e.symm y
    unfold signedInverseJet
    rw [hLeft0_signed, hRight0_signed]
    have hUniq : UniqueDiffOn ℝ (Icc (-Λbar) Λbar) := uniqueDiffOn_Icc (by linarith only [hΛbar_pos])
    have hEqW : EqOn (normalizedNeckInverse deltaZero H center m ℓ a b' 0) e.symm (Icc (-Λbar) Λbar) :=
      hS_eq_e
    have hDerivW := iteratedDerivWithin_congr hEqW hy (n := j)
    rw [hDerivW, iteratedDerivWithin_eq_iteratedDeriv hUniq
      ((hInit.inverse_smooth.of_le (by exact_mod_cast hj)).contDiffAt) hy]
  have hNeck0 : NeckBounds (· < ·) C.toFields.left C.toFields.right (C.toFields.Sjet 1)
      C.toFields.Sjet C.toFields.Xjet P.V P.xStar P.cutoff P.radius 0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      rw [hLeft0, hRight0] at hy
      have hBdS := (hInit.signed_geometry.inverse_jet_bounds y (by simpa only [Λbar, hm0_eq] using hy))
      have hS1 : C.toFields.Sjet 1 (0, y) = deriv e.symm y := by
        simpa only [iteratedDeriv_one] using hSjet_eq 1 (by norm_num) y hy
      rw [hS1]
      exact ⟨by linarith only [hBdS.1], by linarith only [hBdS.2.1]⟩
    · intro j hj y hy hCut
      rw [hLeft0, hRight0] at hy
      have hBdS := (hInit.signed_geometry.inverse_jet_bounds y (by simpa only [Λbar, hm0_eq] using hy)).2.2 j
        hj.1 hj.2
      have hSj : C.toFields.Sjet j (0, y) = iteratedDeriv j e.symm y :=
        hSjet_eq j (hj.2.trans (by norm_num)) y hy
      rw [hSj]
      have hLB : 0 < labelBracket y := by unfold labelBracket; positivity
      have hDiv : |iteratedDeriv j e.symm y| < (1 / 2) * labelBracket y ^ (1 - (j : ℝ)) := by
        have hj2 : 2 ≤ j := hj.1
        have hj1 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hPowEq : labelBracket y ^ (1 - (j : ℝ)) = (labelBracket y ^ (j - 1))⁻¹ := by
          rw [← Real.rpow_natCast (labelBracket y) (j - 1), ← Real.rpow_neg hLB.le, hj1]
          congr 1; ring
        rw [hPowEq]
        have hMulPos : 0 < labelBracket y ^ (j - 1) := pow_pos hLB _
        rw [← div_eq_mul_inv, lt_div_iff₀ hMulPos, mul_comm]
        exact hBdS
      have hVlt : (1 / 2 : ℝ) < 2 * P.V := by
        have : (1 : ℝ) ≤ P.V := setup.hV
        linarith only [this]
      exact hDiv.trans (mul_lt_mul_of_pos_right hVlt (Real.rpow_pos_of_pos hLB _))
    · intro j hj z hz
      have hj34 : 3 ≤ j ∧ j ≤ 4 := hj
      change -setup.ζc ≤ z ∧ z ≤ setup.ζc at hz
      have hz1 : z ∈ Icc (-1 : ℝ) 1 := ⟨by linarith only [hz.1, setup.hζc₁], by linarith only [hz.2, setup.hζc₁]⟩
      have hXeq : C.toFields.Xjet j (0, z) =
          iteratedDeriv j (p.normalizedHeight deltaZero two_lt_deltaZero) z := by
        change normalizedHeightJet H center m ℓ j (0, z) = _
        unfold normalizedHeightJet
        have hFun : (fun ζ => H 0 (center 0 + ℓ 0 * ζ) / m 0) =
            p.normalizedHeight deltaZero two_lt_deltaZero := by
          funext ζ
          rw [show m 0 = m₀ from rfl, show ℓ 0 = l₀ from rfl]
          exact hNormEq ζ
        rw [hFun]
      rw [hXeq]
      have hCoreCD : ContDiff ℝ j (p.normalizedHeight deltaZero two_lt_deltaZero) := by
        have hH6 : ContDiff ℝ 6 (H 0) :=
          ((hH_jets.slices ⟨0, h0T⟩).of_le (by exact_mod_cast (by norm_num : 6 ≤ 10)))
        have hFun : p.normalizedHeight deltaZero two_lt_deltaZero =
            fun ζ => H 0 (center 0 + l₀ * ζ) / m₀ := by
          funext ζ
          exact (hNormEq ζ).symm
        rw [hFun]
        exact ((hH6.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const m₀).of_le
          (by exact_mod_cast (hj34.2.trans (by norm_num : 4 ≤ 6)))
      have hSupLe : |iteratedDeriv j (p.normalizedHeight deltaZero two_lt_deltaZero) z| ≤
          initialCoreJetSup (p.normalizedHeight deltaZero two_lt_deltaZero) j :=
        le_csSup (isCompact_Icc.bddAbove_image (hCoreCD.continuous_iteratedDeriv j le_rfl).abs.continuousOn)
          (mem_image_of_mem _ hz1)
      have hCoreLt : initialCoreJetSup (p.normalizedHeight deltaZero two_lt_deltaZero) j <
          initialCoreJetSup (profile deltaZero two_lt_deltaZero) j + 1 / 2 :=
        hInit.core_jets j hj34.1 hj34.2
      have hRefLe : initialCoreJetSup (profile deltaZero two_lt_deltaZero) j ≤ selectedReferenceJetNorm := by
        change referenceJetNorm j ≤ max (referenceJetNorm 3) (referenceJetNorm 4)
        rcases (by omega : j = 3 ∨ j = 4) with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
      have hXStar : selectedReferenceJetNorm + 1 / 2 < 2 * xStarTarget := by
        unfold xStarTarget S08.BootstrapCoreSources.target
        have hCurv : 0 ≤ selectedCurvature ^ 2 := sq_nonneg _
        have hRef : 0 ≤ selectedReferenceJetNorm := selectedReferenceJetNorm_nonneg
        linarith only [hCurv, hRef]
      exact (hSupLe.trans_lt hCoreLt).trans ((add_le_add hRefLe le_rfl).trans_lt hXStar)
  -- 3. Strict whole-period jets and pair modulus at t = 0
  have hJets0_pw : ∀ j ∈ Icc (1 : ℕ) 4, ∀ x : AddCircle (volumePeriod h 0),
      |C.toFields.a 0 j x| ≤ P.B * P.ε ^ j := by
    intro j hj x
    obtain ⟨v, rfl⟩ := Quotient.exists_rep x
    change |circleField (labelJet h Z · j) _ 0 (v : AddCircle (volumePeriod h 0))| ≤ P.B * setup.ε ^ j
    rw [circleField_coe _ _ h0T]
    change |scaledEulerianJet (liftCircle (1 / setup.ε) (h 0)) j (Z v 0)| ≤ P.B * setup.ε ^ j
    rw [hInitH]
    have hJetLt := hInit.jets.2 j hj.1 (hj.2.trans (by norm_num)) (Z v 0)
    have hExpEq : initialJetExponent (9 / 2) j = (j : ℝ) := by
      unfold initialJetExponent
      rw [ite_eq_left (by exact_mod_cast hj.2.trans (by norm_num : 4 ≤ 5))]
    rw [hExpEq, Real.rpow_natCast] at hJetLt
    have hω : 0 < 3 - deltaZero := by linarith only [deltaZero_bounds.2]
    have hMinLe : min 1 (p.axialHeight (Z v 0)) ^ (3 - deltaZero) ≤ 1 :=
      Real.rpow_le_one (le_min zero_le_one (p.property _).le) (min_le_left _ _) hω.le
    have hBase : (setup.ε * min 1 (p.axialHeight (Z v 0)) ^ (3 - deltaZero)) ^ j ≤ setup.ε ^ j := by
      have hMul1 : setup.ε * min 1 (p.axialHeight (Z v 0)) ^ (3 - deltaZero) ≤ setup.ε := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hMinLe setup.hε.le
      exact pow_le_pow_left₀
        (mul_nonneg setup.hε.le (Real.rpow_nonneg (le_min zero_le_one (p.property _).le) _)) hMul1 j
    exact hJetLt.le.trans ((mul_le_mul_of_nonneg_left hBase setup.hBd.le).trans
      (mul_le_mul_of_nonneg_right setup.hB (pow_nonneg setup.hε.le j)))
  have hPair0 : ∀ x y : AddCircle (volumePeriod h 0),
      |C.toFields.a 0 4 x - C.toFields.a 0 4 y| ≤ P.pairTarget *
        AppE.Lemma01PairQuotient.pairScale P.ε (9 / 2) (4 * (3 - P.δ) - P.δ / 2) (1 / 2)
          (C.toFields.H 0 x) (C.toFields.H 0 y) (dist x y) := by
    have hPairRaw := initial_pair_modulus_of_volumeLabelReduction h0T hInitH
      (fun z => by rw [hInitH]; exact p.property _) hRed hInit.pair_modulus
    let hRed0 := S08.Prop01JetBridge.volumeLabelReduction_mono
      (D₁ := Icc (0 : ℝ) 0) (D₂ := lifespan T)
      (fun (_ : ℝ) hr => ⟨hr.1, (WithTop.coe_le_coe.mpr hr.2).trans_lt h0T.2⟩) hRed
    have ht0 : (0 : ℝ) ∈ Icc (0 : ℝ) 0 := ⟨le_rfl, le_rfl⟩
    intro x y
    induction x using Quotient.inductionOn with
    | _ rx =>
    induction y using Quotient.inductionOn with
    | _ ry =>
      have hxy := hPairRaw (rx : AddCircle (AppE.Lemma01Statement.volumePeriod h 0))
        (ry : AddCircle (AppE.Lemma01Statement.volumePeriod h 0))
      dsimp only at hxy
      rw [AppE.Lemma01Statement.jetOnCircle_coe hRed0 4 ht0 rx,
        AppE.Lemma01Statement.jetOnCircle_coe hRed0 4 ht0 ry,
        AppE.Lemma01Statement.heightOnCircle_coe hRed0 ht0 rx,
        AppE.Lemma01Statement.heightOnCircle_coe hRed0 ht0 ry] at hxy
      change |circleField (fun t => labelJet h Z t 4) _ 0 (rx : AddCircle (volumePeriod h 0)) -
          circleField (fun t => labelJet h Z t 4) _ 0 (ry : AddCircle (volumePeriod h 0))| ≤ _
      rw [circleField_coe _ _ h0T, circleField_coe _ _ h0T,
        show C.toFields.H 0 (rx : AddCircle (volumePeriod h 0)) = labelHeight h Z 0 rx from
          circleField_coe _ _ h0T rx,
        show C.toFields.H 0 (ry : AddCircle (volumePeriod h 0)) = labelHeight h Z 0 ry from
          circleField_coe _ _ h0T ry]
      change |labelJet h Z 0 4 rx - labelJet h Z 0 4 ry| ≤
        setup.K * AppE.Lemma01PairQuotient.pairScale setup.ε (9 / 2)
          (4 * (3 - deltaZero) - deltaZero / 2) (1 / 2)
          (labelHeight h Z 0 rx) (labelHeight h Z 0 ry)
          (dist (rx : AddCircle (volumePeriod h 0)) (ry : AddCircle (volumePeriod h 0)))
      have hxy' : |labelJet h Z 0 4 rx - labelJet h Z 0 4 ry| ≤
          selectedInitialPairConstant setup.Bd * AppE.Lemma01PairQuotient.pairScale setup.ε (9 / 2)
            (4 * (3 - deltaZero) - deltaZero / 2) (1 / 2)
            (labelHeight h Z 0 rx) (labelHeight h Z 0 ry)
            (dist (rx : AddCircle (volumePeriod h 0)) (ry : AddCircle (volumePeriod h 0))) := by
        dsimp only [AppE.Lemma01Statement.kappa, AppE.Lemma01Statement.meanExponent,
          AppE.Lemma01Statement.alpha, AppE.Lemma01Statement.delta,
          AppE.Lemma01Statement.volumePeriod, volumePeriod,
          labelJet, scaledEulerianJet, AppF.Lemma03.jet, labelHeight] at hxy ⊢
        exact hxy
      refine hxy'.trans (mul_le_mul_of_nonneg_right ?_
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg setup.hε.le _)
          (Real.rpow_nonneg (div_nonneg (add_nonneg (hEvo.positive 0 h0T _).le
            (hEvo.positive 0 h0T _).le) (by norm_num)) _)) (Real.rpow_nonneg dist_nonneg _)))
      have hK0 := (AppF.Prop01Model.selectedInitialPairConstant_pos setup.hBd.le).le
      linarith only [setup.hK, hK0]
  have hPeriod0_strict := S08.BootstrapJetStages.strict_period_bounds_of_improvements (P := P)
    (C := C.toFields) (t := 0) (setup.hBd.trans_le setup.hB) setup.hε
    (by
      change 0 < setup.K
      have hK0 := (AppF.Prop01Model.selectedInitialPairConstant_pos setup.hBd.le).le
      linarith only [setup.hK, hK0])
    (fun x => by
      obtain ⟨v, rfl⟩ := Quotient.exists_rep x
      change 0 < circleField (labelHeight h Z) _ 0 (v : AddCircle (volumePeriod h 0))
      rw [circleField_coe _ _ h0T]
      exact hEvo.positive 0 h0T _)
    hJets0_pw hPair0
  exact ⟨p, e, hpf, hInit, hInitTight, T, h, u, π, A, Z, hRed, hT_pos, hMax, hSmooth, hEvo,
    S, hST, hSν, hSh, hSu, hSπ, hSA, hSZ, origin, a, b', center, rfl, rfl, rfl, hc0,
    hm0_eq, hPer0, hl0_eq, hCenterProp, hInitNeck, hReg0, hCutL, hCutMid, hCutR,
    ⟨hScalar0, hNeck0, hPeriod0_strict.1, hPeriod0_strict.2⟩⟩

end DropFormation.Manuscript.S01.Theorem01Initial
