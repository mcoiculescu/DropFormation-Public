import DropFormation.Manuscript.S08.Prop01Statement
import DropFormation.Manuscript.S08.Prop01CoreBridge
import DropFormation.Manuscript.S08.Prop01SignedBridge
import DropFormation.Manuscript.S08.Prop01JetBridge
import DropFormation.Manuscript.S08.Prop01ChartBridge
import DropFormation.Manuscript.S07.Prop01Statement
import DropFormation.Manuscript.S04.Prop02Asymptotics
import DropFormation.Manuscript.AppF.Lemma02
import DropFormation.Manuscript.AppF.Lemma03
import DropFormation.Manuscript.AppF.Lemma04Statement
import DropFormation.Manuscript.AppF.Lemma05Statement
import DropFormation.Definitions.PeriodicSobolevEmbedding

/-!
# Assembly bridges for Proposition 8.1

Clean modular bridges feeding `DropFormation/Manuscript/S08/Prop01.lean`:
- Promoting `S08.Prop01Statement.Evolution` to `ContDiff ℝ ⊤`,
  `HasHigherGraphTimeRegularity 7`, and `AppF.Lemma05Statement.Setting` via `S07.Prop01Statement`;
- Recovering `center` continuity, `minimumHeight` derivative, and the clamped
  `lifespan T` extension `center'` whose logarithmic clock and `physicalFields`
  agree with `center` on `[0, tb]`;
- Constructing slice-wise `ProvisionalNeckChart`s, proving the neck scale upper
  bound, and assembling the `AppF.Lemma02` and `AppF.Lemma04` closure inputs.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter MeasureTheory

namespace DropFormation.Manuscript.S08.Prop01AssemblyBridge

open Similarity
open S02.Prop01 (VolumeLabelReduction sectionError tension)
open S03.Prop01 (deltaZero two_lt_deltaZero deltaZero_bounds)
open S04.Prop02Selected (weight weight_spec)
open S07.Prop01Statement (HasHigherGraphTimeRegularity IsUniqueMaximalPositiveEvolution)
open S08.BootstrapContinuation (lifespan)
open S08.BootstrapContinuationAssembly (Bounds Parameters)
open S08.BootstrapNeckDecay (gammaC gammaC_pos neck_parameter_decay)
open S08.BootstrapPointwiseJets (neckScaleCoefficient)
open S08.Prop01Bootstrap (ImprovedBounds ScalarImprovement targets xStarTarget)
open S08.Prop01ChartBridge (collar_neck_identities collar_of_regularNeck
  inverseMinimumClock_deriv_on_prefix labelHeight_joint_contDiffAt_on_prefix
  physicalChart provisionalPrefix_physicalChart)
open S08.Prop01Statement (Evolution weight_le)
open S08.TerminalMass (logarithmicTime)
open AppF (PositiveInitialNeckClass UniformInitialForcingCoefficient modelScalarParameters)
open AppF.Lemma02RawChart (ProvisionalNeckChart)
open AppF.Lemma03WindowEnergyForm (envelope jet naturalDistance)
open AppF.Lemma04Statement (ClosureEstimates ForcingEnvelope PointClosure RemainderHolder
  alphaStar kappa localScale omega)
open AppF.Lemma05BootstrapClock (clock_on_prefix inverseMinimumClock
  leftInvOn_inverseMinimumClock modulationInLogTime)
open AppF.Lemma05BootstrapFields (FixedCylinderData PhysicalFields minimumHeight physicalFields)
open AppF.Lemma05BootstrapMinimum (curvatureLength)
open AppF.Lemma05BootstrapNeck (normalizedNeckInverse signedForward signedLeft signedRight)
open AppF.Lemma05BootstrapPeriod (labelError labelHeight labelJet labelRemainder volumePeriod)
open AppF.Lemma05Statement (RegularNeck)
open AppF.Prop01 (InitialBounds)

private theorem alphaStar_eq_half : alphaStar = 1 / 2 := rfl

private theorem alphaStar_pos : 0 < alphaStar := by
  rw [alphaStar_eq_half]; norm_num

private theorem alphaStar_lt_one : alphaStar < 1 := by
  rw [alphaStar_eq_half]; norm_num

private theorem hasGraphTimeRegularity_mono {L : ℝ} [Fact (0 < L)] {D₁ D₂ : Set ℝ} {α : ℝ}
    {h : ℝ → AddCircle L → ℝ} (hSub : D₁ ⊆ D₂) (hReg : HasGraphTimeRegularity D₂ α h) :
    HasGraphTimeRegularity D₁ α h := by
  rcases hReg with ⟨v3, v2, dv2, hv3, hv2, hdv2, hEq, hDeriv⟩
  exact ⟨v3, v2, dv2, hv3.mono hSub, hv2.mono hSub, hdv2.mono hSub,
    fun t ht => hEq t (hSub ht), fun t ht => (hDeriv t (hSub ht)).mono hSub⟩

private theorem kinematicOn_mono {L : ℝ} [Fact (0 < L)] {D₁ D₂ : Set ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} (hSub : D₁ ⊆ D₂)
    (hKin : KinematicOn D₂ h u) : KinematicOn D₁ h u :=
  fun t ht z => (hKin t (hSub ht) z).mono hSub

private theorem eqOn_maximal_of_evolution {L : ℝ} [Fact (0 < L)]
    {T T_max : WithTop ℝ} {h₀ : AddCircle L → ℝ}
    {h h_max : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {π : ℝ → Pressure L}
    (hEv : Evolution T h₀ h u π)
    (hMax : IsUniqueMaximalPositiveEvolution 1 1 alphaStar T_max h₀ h_max) :
    (∀ t ∈ lifespan T, (t : WithTop ℝ) < T_max) ∧ Set.EqOn h h_max (lifespan T) := by
  have hSubMax : ∀ S : ℝ, 0 < S → (S : WithTop ℝ) ≤ T →
      (S : WithTop ℝ) ≤ T_max ∧ Set.EqOn h h_max (Ico 0 S) := by
    intro S hS hST
    have hSub : Ico (0 : ℝ) S ⊆ lifespan T := fun τ hτ =>
      ⟨hτ.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hτ.2) hST⟩
    have hPosEv : IsPositiveStokesEvolution 1 1 alphaStar S h₀ h :=
      ⟨hEv.initial, fun τ hτ z => hEv.positive τ (hSub hτ) z,
        hasGraphTimeRegularity_mono hSub hEv.regularity,
        u, π, fun τ hτ => hEv.stokes τ (hSub hτ), kinematicOn_mono hSub hEv.kinematic⟩
    exact hMax.2.2 S hS h hPosEv
  have hElem : ∀ t ∈ lifespan T, ∃ S : ℝ, 0 < S ∧ t < S ∧ (S : WithTop ℝ) ≤ T := by
    intro t ht
    cases T using WithTop.recTopCoe with
    | top => exact ⟨t + 1, by linarith [ht.1], lt_add_one t, le_top⟩
    | coe a =>
      have hta : t < a := WithTop.coe_lt_coe.mp ht.2
      exact ⟨a, ht.1.trans_lt hta, hta, le_rfl⟩
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨S, hS, htS, hST⟩ := hElem t ht
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr htS) (hSubMax S hS hST).1
  · obtain ⟨S, hS, htS, hST⟩ := hElem t ht
    exact (hSubMax S hS hST).2 ⟨ht.1, htS⟩

/-- Promote `S08.Prop01Statement.Evolution` to `ContDiff ℝ ⊤` on `(0, tb]`,
`HasHigherGraphTimeRegularity 7` on `lifespan T`, and an `AppF.Lemma05Statement.Setting`. -/
theorem evolution_higher_regularity_of_s07 {L₁ ε s κ b d c : ℝ}
    (hs : 23 / 2 < s) [Fact (0 < L₁ / ε)]
    (f : PositiveInitialNeckClass (L₁ / ε) s c κ (-(L₁ / ε / 2)) (-b) (-d) d b (L₁ / ε / 2))
    {T : WithTop ℝ} {h : ℝ → AddCircle (L₁ / ε) → ℝ}
    {u : ℝ → Velocity (L₁ / ε)} {π : ℝ → Pressure (L₁ / ε)} {A Z : ℝ → ℝ → ℝ}
    (hEv : Evolution T (fun z => f.val.val.continuousProfile z) h u π)
    (hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u π A Z)
    {tb : ℝ} (htb : tb ∈ lifespan T) (hS07 : S07.Prop01Statement.statement) :
    (∀ t ∈ Ioc 0 tb, ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle (L₁ / ε) (h t))) ∧
      HasHigherGraphTimeRegularity (lifespan T) 7 alphaStar h ∧
      ∃ S : AppF.Lemma05Statement.Setting (L₁ / ε),
        S.T = T ∧ S.ν = alphaStar ∧ S.h = h ∧ S.u = u ∧ S.π = π ∧ S.A = A ∧ S.Z = Z := by
  let L := L₁ / ε
  have hα₀ : 0 ≤ alphaStar := alphaStar_pos.le
  have hα₁ : alphaStar ≤ 1 := alphaStar_lt_one.le
  have h10 : (10 : ℝ) + 3 / 2 < s := by linarith
  have h3 : (3 : ℝ) + 3 / 2 < s := by linarith
  let h₀₁₀ : LittleHolder L 10 alphaStar := f.val.val.littleHolder 10 alphaStar h10 hα₀ hα₁
  let h₀₃ : LittleHolder L 3 alphaStar := f.val.val.littleHolder 3 alphaStar h3 hα₀ hα₁
  have h₀₁₀_pos : ∀ z : AddCircle L, 0 < h₀₁₀ z := fun z => f.property z
  have h₀₃_pos : ∀ z : AddCircle L, 0 < h₀₃ z := fun z => f.property z
  have hEq10 : (fun z => h₀₁₀ z) = fun z => f.val.val.continuousProfile z := rfl
  have hEq3 : (fun z => h₀₃ z) = fun z => f.val.val.continuousProfile z := rfl
  have hMain := hS07 L 1 1 zero_lt_one zero_lt_one alphaStar alphaStar_pos alphaStar_lt_one
  obtain ⟨T_max, h_max, hMax, hSmoothMax⟩ := hMain.1 h₀₃ h₀₃_pos
  obtain ⟨T_hi, h_hi, hHi, hRegHi⟩ := hMain.2.2.2 7 h₀₁₀ h₀₁₀_pos
  have hEv3 : Evolution T (fun z => h₀₃ z) h u π := hEq3 ▸ hEv
  have hEv10 : Evolution T (fun z => h₀₁₀ z) h u π := hEq10 ▸ hEv
  obtain ⟨hLtMax, hEqMax⟩ := eqOn_maximal_of_evolution hEv3 hMax
  obtain ⟨hLtHi, hEqHi⟩ := eqOn_maximal_of_evolution hEv10 hHi
  have hSmooth : ∀ t ∈ Ioc 0 tb, ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (h t)) := by
    intro t ht
    have ht_life : t ∈ lifespan T :=
      ⟨ht.1.le, lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht.2) htb.2⟩
    have hLiftEq : liftCircle L (h t) = fun x => liftCircle L (h_max t) x := by
      funext x
      simp only [liftCircle, hEqMax ht_life]
    rw [hLiftEq]
    have hCont := hSmoothMax.comp_contDiff (contDiff_const.prodMk contDiff_id :
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : ℝ => (t, x)))
    exact hCont (fun x => ⟨ht.1, hLtMax t ht_life⟩)
  have hReg7 : HasHigherGraphTimeRegularity (lifespan T) 7 alphaStar h := by
    rcases hRegHi with ⟨vHi, vLo, dvLo, hvHi, hvLo, hdvLo, hEqV, hDerivV⟩
    have hSub : lifespan T ⊆ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T_hi} :=
      fun t ht => ⟨ht.1, hLtHi t ht⟩
    refine ⟨vHi, vLo, dvLo, hvHi.mono hSub, hvLo.mono hSub, hdvLo.mono hSub, ?_, ?_⟩
    · intro t ht
      have hV := hEqV t (hSub ht)
      rw [hEqHi ht]
      exact hV
    · intro t ht
      exact (hDerivV t (hSub ht)).mono hSub
  have hT_pos : 0 < T := lt_of_le_of_lt (WithTop.coe_nonneg.mpr htb.1) htb.2
  let S_F5 : AppF.Lemma05Statement.Setting L :=
    { T := T
      T_pos := hT_pos
      ν := alphaStar
      hν₀ := alphaStar_pos
      hν₁ := alphaStar_lt_one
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
  exact ⟨hSmooth, hReg7, S_F5, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every `t ∈ Icc 0 tb` has `0 ≤ logarithmicTime m t`, because `m` is positive everywhere
on `lifespan T`. -/
theorem sigma_nonneg_on_prefix {L : ℝ} {T : WithTop ℝ}
    {h : ℝ → AddCircle L → ℝ} {Z : ℝ → ℝ → ℝ} {center : ℝ → ℝ} {tb : ℝ}
    (htb : tb ∈ lifespan T)
    (hPos : ∀ t ∈ lifespan T, ∀ z : AddCircle L, 0 < h t z)
    {t : ℝ} (ht : t ∈ Icc 0 tb) :
    0 ≤ logarithmicTime (minimumHeight h Z center) t := by
  unfold logarithmicTime
  refine intervalIntegral.integral_nonneg ht.1 fun τ hτ => ?_
  have hτ_life : τ ∈ lifespan T :=
    ⟨hτ.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr (hτ.2.trans ht.2)) htb.2⟩
  have hm_pos : 0 < minimumHeight h Z center τ :=
    hPos τ hτ_life (Z (center τ) τ : AddCircle L)
  positivity

theorem center_extension_and_fields_eq {L tb a b' : ℝ}
    (htb : 0 ≤ tb) [Fact (0 < L)]
    (S_F5 : AppF.Lemma05Statement.Setting L)
    (htb_life : tb ∈ lifespan S_F5.T)
    (cF5 : AppF.Lemma05Statement.conclusion S_F5)
    {center : ℝ → ℝ} (hReg : RegularNeck (Icc 0 tb) (labelHeight S_F5.h S_F5.Z) center a b')
    (P : Parameters) (hδ_lt : 2 < P.δ) (hδ : P.δ = deltaZero) (hμ : P.μ = weight)
    (hηp_le : P.ηp ≤ 3 * weight / 20) (hη₀ : P.η₀ = 3 / 200)
    (hBounds : ∀ t ∈ Icc 0 tb,
      Bounds (· ≤ ·) P (physicalFields S_F5.hRed P hδ_lt a b' center).toFields t) :
    let h := S_F5.h
    let u' := S_F5.u
    let π := S_F5.π
    let Z := S_F5.Z
    let T := S_F5.T
    let center' : ℝ → ℝ := fun t => if t ≤ tb then center t else center tb
    let C := physicalFields S_F5.hRed P hδ_lt a b' center
    let C' := physicalFields S_F5.hRed P hδ_lt a b' center'
    ContinuousOn center (Icc 0 tb) ∧
      ContinuousOn (minimumHeight h Z center) (Icc 0 tb) ∧
      ContinuousOn (minimumHeight h Z center') (lifespan T) ∧
      (∀ t ∈ lifespan T, 0 < minimumHeight h Z center' t) ∧
      (∀ t ∈ Ioo 0 tb,
        HasDerivAt (fun r => labelHeight h Z r (center' r))
          ((1 - (tension 1 1 h u' π t - labelError 1 1 h u' π Z t (center' t)) /
            labelHeight h Z t (center' t)) / 6) t) ∧
      (∀ t ∈ Icc 0 tb,
        |(tension 1 1 h u' π t - labelError 1 1 h u' π Z t (center' t)) /
          labelHeight h Z t (center' t) - qOfDelta deltaZero| ≤ 3 / 200 ∧
          ∀ s : ℝ, |labelError 1 1 h u' π Z t s / labelHeight h Z t s| ≤ 3 / 200) ∧
      (∀ t ∈ Icc 0 tb,
        C'.toFields.σ t = C.toFields.σ t ∧
        C'.toFields.p t = C.toFields.p t ∧
        C'.toFields.e t = C.toFields.e t ∧
        C'.toFields.H t = C.toFields.H t ∧
        C'.toFields.a t = C.toFields.a t ∧
        C'.toFields.left t = C.toFields.left t ∧
        C'.toFields.right t = C.toFields.right t ∧
        (∀ j y, C'.toFields.Sjet j (t, y) = C.toFields.Sjet j (t, y)) ∧
        (∀ j z, C'.toFields.Xjet j (t, z) = C.toFields.Xjet j (t, z)) ∧
        C'.toFields.Λhat t = C.toFields.Λhat t ∧
        C'.M₀ t = C.M₀ t ∧
        C'.physicalM₁ t = C.physicalM₁ t ∧
        S08.BootstrapContinuationScalar.modulationIntegral C'.toFields.M₁ (C'.toFields.σ t) =
          S08.BootstrapContinuationScalar.modulationIntegral C.toFields.M₁ (C.toFields.σ t)) := by
  classical
  let h := S_F5.h
  let u' := S_F5.u
  let π := S_F5.π
  let Z := S_F5.Z
  let T := S_F5.T
  let hRed := S_F5.hRed
  let hPos := S_F5.positive
  let H := labelHeight h Z
  let E := labelError 1 1 h u' π Z
  let Tc := tension 1 1 h u' π
  let m := minimumHeight h Z center
  let center' : ℝ → ℝ := fun t => if t ≤ tb then center t else center tb
  let m' := minimumHeight h Z center'
  let C := physicalFields hRed P hδ_lt a b' center
  let C' := physicalFields hRed P hδ_lt a b' center'
  have hIcc_sub : Icc 0 tb ⊆ lifespan S_F5.T := fun t ht =>
    ⟨ht.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr ht.2) htb_life.2⟩
  have hPers : ∀ t₀ ∈ Icc 0 tb,
      ContinuousWithinAt center (Icc 0 tb) t₀ ∧
      (t₀ ∈ Ioo 0 tb → DifferentiableAt ℝ center t₀) := by
    intro t₀ ht₀
    have ht₀_life : t₀ ∈ lifespan S_F5.T := hIcc_sub ht₀
    have hc_int : center t₀ ∈ interior (Icc a b') := by
      rw [interior_Icc]
      exact hReg.interior t₀ ht₀
    have hc_min : ∀ s ∈ Icc a b', s ≠ center t₀ → H t₀ (center t₀) < H t₀ s :=
      hReg.uniqueMinimum t₀ ht₀
    have hc_curv : 0 < deriv (deriv (H t₀)) (center t₀) := hReg.nondegenerate t₀ ht₀
    obtain ⟨sPers, hs₀, hsCont, hsEv, hDerivPers, _⟩ :=
      cF5.persistence t₀ (center t₀) (Icc a b') ht₀_life isCompact_Icc hc_int hc_min hc_curv
        two_lt_deltaZero
    have hsEq : center =ᶠ[𝓝[Icc 0 tb] t₀] sPers := by
      have hNhds : 𝓝[Icc 0 tb] t₀ ≤ 𝓝[lifespan S_F5.T] t₀ := nhdsWithin_mono t₀ hIcc_sub
      filter_upwards [hNhds hsEv, self_mem_nhdsWithin] with t ht_ev ht_icc
      have hc_mem : center t ∈ Icc a b' := Ioo_subset_Icc_self (hReg.interior t ht_icc)
      have hc_isMin : IsMinOn (H t) (Icc a b') (center t) := by
        intro s hs
        by_cases hne : s = center t
        · rw [hne]; exact (le_refl (H t (center t)))
        · exact (hReg.uniqueMinimum t ht_icc s hs hne).le
      exact ht_ev.2.2 (center t) hc_mem hc_isMin
    have hCont : ContinuousWithinAt center (Icc 0 tb) t₀ :=
      (hsCont.mono hIcc_sub).congr_of_eventuallyEq hsEq hs₀.symm
    refine ⟨hCont, fun ht₀_oo => ?_⟩
    have hIoo_nhds : Ioo 0 tb ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀_oo
    have hEq_nhds : center =ᶠ[𝓝 t₀] sPers := by
      have hSubNhds : 𝓝[Icc 0 tb] t₀ = 𝓝 t₀ :=
        nhdsWithin_eq_nhds.mpr (Filter.mem_of_superset hIoo_nhds Ioo_subset_Icc_self)
      rwa [← hSubNhds]
    obtain ⟨U, hU_mem, ds, _, _, _, _, _, hUDer⟩ := hDerivPers
    have hLife_nhds : lifespan S_F5.T ∈ 𝓝 t₀ :=
      Filter.mem_of_superset hIoo_nhds (Ioo_subset_Icc_self.trans hIcc_sub)
    have hU_nhds : U ∈ 𝓝 t₀ := by
      rw [nhdsWithin_eq_nhds.mpr hLife_nhds] at hU_mem
      exact hU_mem
    have ht₀_U : t₀ ∈ U := mem_of_mem_nhds hU_nhds
    have hsDiff : DifferentiableAt ℝ sPers t₀ :=
      ((hUDer t₀ ht₀_U).1.hasDerivAt hLife_nhds).differentiableAt
    exact hsDiff.congr_of_eventuallyEq hEq_nhds
  have hCenter_cont : ContinuousOn center (Icc 0 tb) :=
    fun t₀ ht₀ => (hPers t₀ ht₀).1
  have hH_cont_life : Continuous (fun q : (lifespan S_F5.T) × ℝ => H q.1 q.2) :=
    cF5.height_jets.continuous
  have hm_cont : ContinuousOn m (Icc 0 tb) := by
    change ContinuousOn (fun t => H t (center t)) (Icc 0 tb)
    have hComp : Continuous (fun t : Icc (0 : ℝ) tb => H t.1 (center t.1)) :=
      hH_cont_life.comp ((continuous_inclusion hIcc_sub).prodMk
        (continuousOn_iff_continuous_domRestrict.mp hCenter_cont))
    exact continuousOn_iff_continuous_domRestrict.mpr hComp
  have hCenter'_eq : EqOn center' center (Icc 0 tb) := fun t ht => by
    dsimp only [center']
    split_ifs with hle
    · rfl
    · exact absurd ht.2 hle
  have hCenter'_cont : ContinuousOn center' (lifespan S_F5.T) := by
    have hIci_cont : ContinuousOn center' (Ici tb) := by
      refine (continuousOn_const (c := center tb)).congr ?_
      intro t ht
      dsimp only [center']
      split_ifs with hle
      · rw [le_antisymm hle ht]
      · rfl
    have hUnion : ContinuousOn center' (Icc 0 tb ∪ Ici tb) :=
      (hCenter_cont.congr hCenter'_eq).union_of_isClosed hIci_cont isClosed_Icc isClosed_Ici
    have hSub : lifespan S_F5.T ⊆ Icc 0 tb ∪ Ici tb := fun t ht => by
      by_cases hle : t ≤ tb
      · exact Or.inl ⟨ht.1, hle⟩
      · exact Or.inr (le_of_not_ge hle)
    exact hUnion.mono hSub
  have hm'_cont : ContinuousOn m' (lifespan S_F5.T) := by
    change ContinuousOn (fun t => H t (center' t)) (lifespan S_F5.T)
    have hComp : Continuous (fun t : lifespan S_F5.T => H t.1 (center' t.1)) :=
      hH_cont_life.comp (continuous_id.prodMk (continuousOn_iff_continuous_domRestrict.mp hCenter'_cont))
    exact continuousOn_iff_continuous_domRestrict.mpr hComp
  have hm'_pos : ∀ t ∈ lifespan S_F5.T, 0 < m' t := fun t ht =>
    hPos t ht (S_F5.Z (center' t) t : AddCircle L)
  have hH_jets_tb : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => H t) := by
    let incl : Icc (0 : ℝ) tb → lifespan S_F5.T := fun t => ⟨t.1, hIcc_sub t.2⟩
    have hIncl : Continuous incl := continuous_subtype_val.subtype_mk _
    exact ⟨fun t => cF5.height_jets.slices (incl t),
      fun j hj => (cF5.height_jets.joint j hj).comp ((hIncl.comp continuous_fst).prodMk continuous_snd)⟩
  have hm'_deriv : ∀ t ∈ Ioo 0 tb,
      HasDerivAt (fun r => H r (center' r))
        ((1 - (Tc t - E t (center' t)) / H t (center' t)) / 6) t := by
    intro t ht
    have ht_icc : t ∈ Icc 0 tb := Ioo_subset_Icc_self ht
    have hIoo_nhds : Ioo 0 tb ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
    have hEq_nhds : (fun r => H r (center' r)) =ᶠ[𝓝 t] (fun r => H r (center r)) :=
      Eventually.mono hIoo_nhds fun r hr => by
        dsimp only [center']
        split_ifs with hle
        · rfl
        · exact absurd hr.2.le hle
    obtain ⟨hContAt, hDerivAt_t⟩ := labelHeight_joint_contDiffAt_on_prefix htb htb_life hH_jets_tb
      cF5.height_time_jets (n := 0) (Nat.zero_le 3) (t₀ := t) (x₀ := center t) ht
    simp only [iteratedDeriv_zero] at hContAt hDerivAt_t
    have hFDeriv : ∃ D : ℝ × ℝ →L[ℝ] ℝ,
        HasFDerivAt (fun q : ℝ × ℝ => H q.1 q.2) D (t, center t) :=
      ⟨_, (hContAt.differentiableAt (by norm_num)).hasFDerivAt⟩
    obtain ⟨D, hD⟩ := hFDeriv
    have hD10 : D (1, 0) = (1 / 6 : ℝ) * (1 - (Tc t - E t (center t)) / H t (center t)) := by
      have hPath : HasDerivAt (fun τ : ℝ => (τ, center t)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t (center t))
      exact (hD.comp_hasDerivAt t hPath).unique (by simpa only [Function.comp_def, H, Tc, E] using hDerivAt_t)
    have hD01 : D (0, 1) = 0 := by
      have hPath : HasDerivAt (fun x : ℝ => (t, x)) (0, 1) (center t) :=
        (hasDerivAt_const (center t) t).prodMk (hasDerivAt_id (center t))
      have hDerivS : HasDerivAt (H t) (D (0, 1)) (center t) := hD.comp_hasDerivAt (center t) hPath
      have hMinLocal : IsLocalMin (H t) (center t) := by
        have hIoo_ab : Ioo a b' ∈ 𝓝 (center t) := isOpen_Ioo.mem_nhds (hReg.interior t ht_icc)
        refine Eventually.mono hIoo_ab fun s hs => ?_
        by_cases hne : s = center t
        · rw [hne]
        · exact (hReg.uniqueMinimum t ht_icc s (Ioo_subset_Icc_self hs) hne).le
      exact hDerivS.deriv.symm.trans hMinLocal.deriv_eq_zero
    have hCDiff : DifferentiableAt ℝ center t := (hPers t ht_icc).2 ht
    have hPathC : HasDerivAt (fun r : ℝ => (r, center r)) (1, deriv center t) t :=
      (hasDerivAt_id t).prodMk hCDiff.hasDerivAt
    have hFull : HasDerivAt (fun r => H r (center r)) (D (1, deriv center t)) t := by
      simpa only [Function.comp_def] using hD.comp_hasDerivAt t hPathC
    have hDval : D (1, deriv center t) =
        (1 - (Tc t - E t (center' t)) / H t (center' t)) / 6 := by
      have hDecomp : (1, deriv center t) = (1, (0 : ℝ)) + deriv center t • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hDecomp, map_add, map_smul, hD10, hD01, smul_zero, add_zero]
      have hct : center' t = center t := hCenter'_eq ht_icc
      dsimp only [H, Tc, E] at hct ⊢
      rw [hct]; ring
    rw [hDval] at hFull
    exact hFull.congr_of_eventuallyEq hEq_nhds
  have hClosure_bd : ∀ t ∈ Icc 0 tb,
      |(Tc t - E t (center' t)) / H t (center' t) - qOfDelta deltaZero| ≤ 3 / 200 ∧
        ∀ s : ℝ, |E t s / H t s| ≤ 3 / 200 := by
    intro t ht
    have hBt := hBounds t ht
    have hσ_nn : 0 ≤ C.toFields.σ t := sigma_nonneg_on_prefix htb_life hPos ht
    have hp_le : |C.toFields.p t| ≤ 3 / 200 := by
      have hp1 : |C.toFields.p t| ≤ P.ηp * Real.exp (-P.μ * C.toFields.σ t) := hBt.1.1
      have hExp : Real.exp (-P.μ * C.toFields.σ t) ≤ 1 := by
        rw [Real.exp_le_one_iff, hμ]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr weight_spec.1.le) hσ_nn
      have hηp_nn : 0 ≤ P.ηp := by
        by_contra hlt
        push Not at hlt
        have : P.ηp * Real.exp (-P.μ * C.toFields.σ t) < 0 :=
          mul_neg_of_neg_of_pos hlt (Real.exp_pos _)
        linarith [abs_nonneg (C.toFields.p t), hp1]
      have hp2 : P.ηp * Real.exp (-P.μ * C.toFields.σ t) ≤ P.ηp :=
        mul_le_of_le_one_right hηp_nn hExp
      have hηp_small : P.ηp ≤ 3 / 200 :=
        hηp_le.trans (by linarith [weight_spec.2.1])
      exact hp1.trans (hp2.trans hηp_small)
    have hct : center' t = center t := hCenter'_eq ht
    refine ⟨?_, ?_⟩
    · dsimp only [H, Tc, E]
      rw [hct]
      dsimp only [C, physicalFields, minimumHeight] at hp_le
      rw [hδ] at hp_le
      exact hp_le
    · intro s
      have he_le : |C.toFields.e t (s : AddCircle (volumePeriod h 0))| ≤ P.η₀ :=
        hBt.1.2.1 (s : AddCircle (volumePeriod h 0)) (mem_univ _)
      have ht_life : t ∈ lifespan S_F5.T := hIcc_sub ht
      have he_eq : C.toFields.e t (s : AddCircle (volumePeriod h 0)) = E t s / H t s := by
        change AppF.Lemma05BootstrapPeriod.circleField E
            (fun _ hv => AppF.Lemma05BootstrapPeriod.labelError_periodic hRed hv) t
            (s : AddCircle (volumePeriod h 0)) /
          AppF.Lemma05BootstrapPeriod.circleField H
            (fun _ hv => AppF.Lemma05BootstrapPeriod.labelHeight_periodic hRed hv) t
            (s : AddCircle (volumePeriod h 0)) = E t s / H t s
        rw [AppF.Lemma05BootstrapPeriod.circleField_coe _ _ ht_life,
          AppF.Lemma05BootstrapPeriod.circleField_coe _ _ ht_life]
      rw [← he_eq, ← hη₀]
      exact he_le
  have hClock_eq : ∀ t ∈ Icc 0 tb, C'.toFields.σ t = C.toFields.σ t := by
    intro t ht
    change logarithmicTime m' t = logarithmicTime m t
    unfold logarithmicTime
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    have hτ_icc : τ ∈ Icc 0 tb := by
      rw [uIcc_of_le ht.1] at hτ
      exact ⟨hτ.1, hτ.2.trans ht.2⟩
    have hm_eq : m' τ = m τ := by
      simp only [m', m, minimumHeight, hCenter'_eq hτ_icc]
    rw [hm_eq]
  have hInvClock_eq : ∀ u ∈ Ioc 0 (logarithmicTime m tb),
      inverseMinimumClock S_F5.T m' u = inverseMinimumClock S_F5.T m u := by
    intro u hu
    have hu' : u ∈ Ioc 0 (logarithmicTime m' tb) := by
      rwa [show logarithmicTime m' tb = logarithmicTime m tb from hClock_eq tb ⟨htb, le_rfl⟩]
    have hm'_cont_tb : ContinuousOn m' (Icc 0 tb) := hm'_cont.mono hIcc_sub
    have hm'_pos_tb : ∀ τ ∈ Icc 0 tb, 0 < m' τ := fun τ hτ => hm'_pos τ (hIcc_sub hτ)
    obtain ⟨_, hStrictMono, hImage⟩ := clock_on_prefix htb hm'_cont_tb hm'_pos_tb
    have hu_img : u ∈ logarithmicTime m' '' Icc 0 tb := by
      rw [hImage]
      exact Ioc_subset_Icc_self hu'
    rcases hu_img with ⟨t₀, ht₀, rfl⟩
    have ht₀_life : t₀ ∈ lifespan S_F5.T := hIcc_sub ht₀
    have hLeft' : inverseMinimumClock S_F5.T m' (logarithmicTime m' t₀) = t₀ :=
      leftInvOn_inverseMinimumClock hm'_cont hm'_pos ht₀_life
    have hSame_t₀ : logarithmicTime m t₀ = logarithmicTime m' t₀ := (hClock_eq t₀ ht₀).symm
    let t₁ := inverseMinimumClock S_F5.T m (logarithmicTime m' t₀)
    have hEx_mem : ∃ t ∈ lifespan S_F5.T, logarithmicTime m t = logarithmicTime m' t₀ :=
      ⟨t₀, ht₀_life, hSame_t₀⟩
    have ht₁_mem : t₁ ∈ lifespan S_F5.T := Function.invFunOn_mem hEx_mem
    have ht₁_eq : logarithmicTime m t₁ = logarithmicTime m' t₀ :=
      Function.invFunOn_eq hEx_mem
    have ht₁_le : t₁ ≤ tb := by
      by_contra hgt
      push Not at hgt
      let g : ℝ → ℝ := fun τ => (6 * m τ)⁻¹
      by_cases hInt : IntervalIntegrable g volume 0 t₁
      · have hInt_tb : IntervalIntegrable g volume 0 tb :=
          hInt.mono_set (by rw [uIcc_of_le htb, uIcc_of_le (htb.trans hgt.le)]; exact Icc_subset_Icc_right hgt.le)
        have hInt_tail : IntervalIntegrable g volume tb t₁ :=
          hInt.mono_set (by rw [uIcc_of_le hgt.le, uIcc_of_le (htb.trans hgt.le)]; exact Icc_subset_Icc_left htb)
        have hSplit : logarithmicTime m t₁ = logarithmicTime m tb + ∫ τ in tb..t₁, g τ := by
          unfold logarithmicTime
          exact (intervalIntegral.integral_add_adjacent_intervals hInt_tb hInt_tail).symm
        have hTail_nn : 0 ≤ ∫ τ in tb..t₁, g τ := by
          refine intervalIntegral.integral_nonneg hgt.le fun τ hτ => ?_
          have hτ_life : τ ∈ lifespan S_F5.T :=
            ⟨htb.trans hτ.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hτ.2) ht₁_mem.2⟩
          have : 0 < m τ := hPos τ hτ_life (S_F5.Z (center τ) τ : AddCircle L)
          positivity
        have hTail_pos : 0 < ∫ τ in tb..t₁, g τ := by
          refine lt_of_le_of_ne hTail_nn fun hEq0 => ?_
          have hSet0 : ∫ τ in Ioc tb t₁, g τ = 0 := by
            rw [← intervalIntegral.integral_of_le hgt.le]
            exact hEq0.symm
          have hIntOn : IntegrableOn g (Ioc tb t₁) volume :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le hgt.le).mp hInt_tail
          have hNonneg : 0 ≤ᵐ[volume.restrict (Ioc tb t₁)] g := by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
            have hτ_life : τ ∈ lifespan S_F5.T :=
              ⟨htb.trans hτ.1.le, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hτ.2) ht₁_mem.2⟩
            have : 0 < m τ := hPos τ hτ_life (S_F5.Z (center τ) τ : AddCircle L)
            positivity
          have hAE0 : g =ᵐ[volume.restrict (Ioc tb t₁)] 0 :=
            (setIntegral_eq_zero_iff_of_nonneg_ae hNonneg hIntOn).mp hSet0
          have hFreq : ∃ τ ∈ Ioc tb t₁, g τ = 0 := by
            have hNe : volume (Ioc tb t₁) ≠ 0 := by
              rw [Real.volume_Ioc, ENNReal.ofReal_ne_zero_iff]
              linarith [hgt]
            have hAE' : ∀ᵐ τ ∂(volume.restrict (Ioc tb t₁)), τ ∈ Ioc tb t₁ ∧ g τ = 0 :=
              (ae_restrict_mem measurableSet_Ioc).and hAE0
            have hNz : NeZero (volume.restrict (Ioc tb t₁)) :=
              ⟨fun h0 => hNe (by simpa [Measure.restrict_apply measurableSet_Ioc] using h0)⟩
            exact hAE'.exists
          rcases hFreq with ⟨τ, hτ, hτ0⟩
          have hτ_life : τ ∈ lifespan S_F5.T :=
            ⟨htb.trans hτ.1.le, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hτ.2) ht₁_mem.2⟩
          have hmτ_pos : 0 < m τ := hPos τ hτ_life (S_F5.Z (center τ) τ : AddCircle L)
          have hgτ_pos : 0 < g τ := by dsimp only [g]; positivity
          linarith [hgτ_pos, hτ0]
        have hLt : logarithmicTime m tb < logarithmicTime m t₁ := by linarith [hSplit, hTail_pos]
        rw [ht₁_eq] at hLt
        exact absurd hLt (not_lt.mpr hu.2)
      · have hZero : logarithmicTime m t₁ = 0 := intervalIntegral.integral_undef hInt
        rw [ht₁_eq] at hZero
        linarith [hu'.1, hZero]
    have ht₁_icc : t₁ ∈ Icc 0 tb := ⟨ht₁_mem.1, ht₁_le⟩
    have hSame_t₁ : logarithmicTime m' t₁ = logarithmicTime m' t₀ := by
      have hEq1 : logarithmicTime m' t₁ = logarithmicTime m t₁ := hClock_eq t₁ ht₁_icc
      rw [hEq1, ht₁_eq]
    have ht₁_eq_t₀ : t₁ = t₀ := hStrictMono.injOn ht₁_icc ht₀ hSame_t₁
    exact hLeft'.trans ht₁_eq_t₀.symm
  have hSlice_eq : ∀ τ ∈ Icc 0 tb,
      center' τ = center τ ∧
      m' τ = m τ ∧
      curvatureLength P.δ hδ_lt H center' m' τ = curvatureLength P.δ hδ_lt H center m τ ∧
      signedLeft P.δ H center' m' a τ = signedLeft P.δ H center m a τ ∧
      signedRight P.δ H center' m' b' τ = signedRight P.δ H center m b' τ ∧
      AppF.Lemma05BootstrapNeck.rawNeckInverse P.δ H center' m' a b' τ =
        AppF.Lemma05BootstrapNeck.rawNeckInverse P.δ H center m a b' τ ∧
      normalizedNeckInverse P.δ H center' m' (curvatureLength P.δ hδ_lt H center' m') a b' τ =
        normalizedNeckInverse P.δ H center m (curvatureLength P.δ hδ_lt H center m) a b' τ ∧
      AppF.Lemma05BootstrapModulation.forcingInput E m'
          (AppF.Lemma05BootstrapNeck.rawNeckInverse P.δ H center' m' a b') τ =
        AppF.Lemma05BootstrapModulation.forcingInput E m
          (AppF.Lemma05BootstrapNeck.rawNeckInverse P.δ H center m a b') τ := by
    intro τ hτ
    have hct : center' τ = center τ := hCenter'_eq hτ
    have hm_t : m' τ = m τ := by dsimp only [m', m, minimumHeight]; rw [hct]
    have hℓ_t : curvatureLength P.δ hδ_lt H center' m' τ = curvatureLength P.δ hδ_lt H center m τ := by
      dsimp only [curvatureLength]; rw [hct, hm_t]
    have hFwd_t : signedForward P.δ H center' m' τ = signedForward P.δ H center m τ := by
      funext s; dsimp only [signedForward]; rw [hct, hm_t]
    have hL_t : signedLeft P.δ H center' m' a τ = signedLeft P.δ H center m a τ := by
      dsimp only [signedLeft]; rw [hFwd_t]
    have hR_t : signedRight P.δ H center' m' b' τ = signedRight P.δ H center m b' τ := by
      dsimp only [signedRight]; rw [hFwd_t]
    have hRaw_t : AppF.Lemma05BootstrapNeck.rawNeckInverse P.δ H center' m' a b' τ =
        AppF.Lemma05BootstrapNeck.rawNeckInverse P.δ H center m a b' τ := by
      funext y
      dsimp only [AppF.Lemma05BootstrapNeck.rawNeckInverse]
      rw [hFwd_t]
    have hNorm_t : normalizedNeckInverse P.δ H center' m' (curvatureLength P.δ hδ_lt H center' m') a b' τ =
        normalizedNeckInverse P.δ H center m (curvatureLength P.δ hδ_lt H center m) a b' τ := by
      funext y
      dsimp only [normalizedNeckInverse]
      rw [hRaw_t, hℓ_t, hct]
    have hFI_t : AppF.Lemma05BootstrapModulation.forcingInput E m'
          (AppF.Lemma05BootstrapNeck.rawNeckInverse P.δ H center' m' a b') τ =
        AppF.Lemma05BootstrapModulation.forcingInput E m
          (AppF.Lemma05BootstrapNeck.rawNeckInverse P.δ H center m a b') τ := by
      funext y
      dsimp only [AppF.Lemma05BootstrapModulation.forcingInput]
      rw [hRaw_t, hm_t]
    exact ⟨hct, hm_t, hℓ_t, hL_t, hR_t, hRaw_t, hNorm_t, hFI_t⟩
  refine ⟨hCenter_cont, hm_cont, hm'_cont, hm'_pos, hm'_deriv, hClosure_bd, fun t ht => ?_⟩
  obtain ⟨hct, hm_eq_t, hℓ_eq_t, hL_eq_t, hR_eq_t, _, hNorm_eq_t, hFI_eq_t⟩ := hSlice_eq t ht
  refine ⟨hClock_eq t ht, ?_, rfl, rfl, rfl, hL_eq_t, hR_eq_t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (Tc t - E t (center' t)) / m' t - qOfDelta P.δ = (Tc t - E t (center t)) / m t - qOfDelta P.δ
    rw [hct, hm_eq_t]
  · intro j y
    change iteratedDerivWithin j (normalizedNeckInverse P.δ H center' m'
        (curvatureLength P.δ hδ_lt H center' m') a b' t)
        (Icc (signedLeft P.δ H center' m' a t) (signedRight P.δ H center' m' b' t)) y =
      iteratedDerivWithin j (normalizedNeckInverse P.δ H center m
        (curvatureLength P.δ hδ_lt H center m) a b' t)
        (Icc (signedLeft P.δ H center m a t) (signedRight P.δ H center m b' t)) y
    rw [hNorm_eq_t, hL_eq_t, hR_eq_t]
  · intro j z
    change iteratedDeriv j (fun ζ => H t (center' t + curvatureLength P.δ hδ_lt H center' m' t * ζ) / m' t) z =
      iteratedDeriv j (fun ζ => H t (center t + curvatureLength P.δ hδ_lt H center m t * ζ) / m t) z
    rw [hct, hm_eq_t, hℓ_eq_t]
  · change max |signedLeft P.δ H center' m' a t| |signedRight P.δ H center' m' b' t| =
      max |signedLeft P.δ H center m a t| |signedRight P.δ H center m b' t|
    rw [hL_eq_t, hR_eq_t]
  · change AppF.Lemma05BootstrapModulation.modulationZero P.δ hδ_lt E m'
        (AppF.Lemma05BootstrapNeck.rawNeckInverse P.δ H center' m' a b')
        (normalizedNeckInverse P.δ H center' m' (curvatureLength P.δ hδ_lt H center' m') a b') t =
      AppF.Lemma05BootstrapModulation.modulationZero P.δ hδ_lt E m
        (AppF.Lemma05BootstrapNeck.rawNeckInverse P.δ H center m a b')
        (normalizedNeckInverse P.δ H center m (curvatureLength P.δ hδ_lt H center m) a b') t
    dsimp only [AppF.Lemma05BootstrapModulation.modulationZero]
    rw [hFI_eq_t, hNorm_eq_t]
  · change AppF.Lemma05BootstrapModulation.modulationOne P.δ hδ_lt E m'
        (AppF.Lemma05BootstrapNeck.rawNeckInverse P.δ H center' m' a b')
        (normalizedNeckInverse P.δ H center' m' (curvatureLength P.δ hδ_lt H center' m') a b') t =
      AppF.Lemma05BootstrapModulation.modulationOne P.δ hδ_lt E m
        (AppF.Lemma05BootstrapNeck.rawNeckInverse P.δ H center m a b')
        (normalizedNeckInverse P.δ H center m (curvatureLength P.δ hδ_lt H center m) a b') t
    dsimp only [AppF.Lemma05BootstrapModulation.modulationOne]
    rw [hFI_eq_t, hNorm_eq_t]
  · unfold S08.BootstrapContinuationScalar.modulationIntegral
    rw [hClock_eq t ht]
    have hσ_nn : 0 ≤ C.toFields.σ t := sigma_nonneg_on_prefix htb_life hPos ht
    rw [intervalIntegral.integral_of_le hσ_nn, intervalIntegral.integral_of_le hσ_nn]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hu_tb : u ∈ Ioc 0 (logarithmicTime m tb) := by
      refine ⟨hu.1, hu.2.trans ?_⟩
      change logarithmicTime m t ≤ logarithmicTime m tb
      have hEq_t : logarithmicTime m t = logarithmicTime m' t := (hClock_eq t ht).symm
      have hEq_tb : logarithmicTime m tb = logarithmicTime m' tb := (hClock_eq tb ⟨htb, le_rfl⟩).symm
      rw [hEq_t, hEq_tb]
      have hm'_cont_tb : ContinuousOn m' (Icc 0 tb) := hm'_cont.mono hIcc_sub
      have hm'_pos_tb : ∀ τ ∈ Icc 0 tb, 0 < m' τ := fun τ hτ => hm'_pos τ (hIcc_sub hτ)
      exact (clock_on_prefix htb hm'_cont_tb hm'_pos_tb).2.1.monotoneOn ht ⟨htb, le_rfl⟩ ht.2
    have hInv := hInvClock_eq u hu_tb
    have hM₁_t : C'.physicalM₁ (inverseMinimumClock S_F5.T m' u) =
        C.physicalM₁ (inverseMinimumClock S_F5.T m u) := by
      rw [hInv]
      let τ := inverseMinimumClock S_F5.T m u
      have hτ_tb : τ ∈ Icc 0 tb := by
        have hLeft' : inverseMinimumClock S_F5.T m' u ∈ Icc 0 tb := by
          have hOn := AppF.Lemma05BootstrapClock.inverseMinimumClock_on_prefix htb_life hm'_cont hm'_pos
          have hEq_tb : logarithmicTime m tb = logarithmicTime m' tb := (hClock_eq tb ⟨htb, le_rfl⟩).symm
          exact hOn.2 ⟨hu_tb.1.le, hEq_tb ▸ hu_tb.2⟩
        dsimp only [τ]
        rwa [← hInv]
      obtain ⟨_, _, _, _, _, _, hNormτ, hFIτ⟩ := hSlice_eq τ hτ_tb
      change AppF.Lemma05BootstrapModulation.modulationOne P.δ hδ_lt E m'
          (AppF.Lemma05BootstrapNeck.rawNeckInverse P.δ H center' m' a b')
          (normalizedNeckInverse P.δ H center' m' (curvatureLength P.δ hδ_lt H center' m') a b') τ =
        AppF.Lemma05BootstrapModulation.modulationOne P.δ hδ_lt E m
          (AppF.Lemma05BootstrapNeck.rawNeckInverse P.δ H center m a b')
          (normalizedNeckInverse P.δ H center m (curvatureLength P.δ hδ_lt H center m) a b') τ
      dsimp only [AppF.Lemma05BootstrapModulation.modulationOne]
      rw [hFIτ, hNormτ]
    change |C'.physicalM₁ (inverseMinimumClock S_F5.T m' u)| =
      |C.physicalM₁ (inverseMinimumClock S_F5.T m u)|
    rw [hM₁_t]

private lemma shape_comp_normalizedNeckInverse_eq_profile
    {tb S_per a b' r : ℝ}
    {H : ℝ → ℝ → ℝ} {center m : ℝ → ℝ}
    (htb : 0 ≤ tb) (hS : 0 < S_per) (hb_gap : b' - a < S_per / 4) (hr : 0 < r) (hrS : r < S_per / 8)
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => H t))
    (hPos : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, 0 < H t s)
    (hMin : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, H t (center t) ≤ H t s)
    (hm_eq : ∀ t ∈ Icc 0 tb, m t = H t (center t))
    (hReg : RegularNeck (Icc 0 tb) H center a b')
    (hReg_col : RegularNeck (Icc 0 tb) H center (a - r) (b' + r))
    {t y : ℝ} (ht : t ∈ Icc 0 tb)
    (hy : y ∈ Ioo (signedLeft deltaZero H center m (a - r) t)
      (signedRight deltaZero H center m (b' + r) t)) :
    let ℓ := curvatureLength deltaZero two_lt_deltaZero H center m
    H t (center t + ℓ t * normalizedNeckInverse deltaZero H center m ℓ (a - r) (b' + r) t y) / m t =
      Similarity.profile deltaZero two_lt_deltaZero y := by
  have hCol := collar_neck_identities htb hS hb_gap hr hrS hH_jets hPos hMin hm_eq hReg hReg_col
  have hm_pos : 0 < m t := (hCol.2.2.2.1 t ht).1
  have hℓ_pos : 0 < curvatureLength deltaZero two_lt_deltaZero H center m t := (hCol.2.2.2.1 t ht).2
  have hyMem : y ∈ Icc (signedLeft deltaZero H center m (a - r) t)
      (signedRight deltaZero H center m (b' + r) t) := Ioo_subset_Icc_self hy
  let S_raw := AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero H center m (a - r) (b' + r) t y
  have hArg : center t + curvatureLength deltaZero two_lt_deltaZero H center m t *
      normalizedNeckInverse deltaZero H center m
        (curvatureLength deltaZero two_lt_deltaZero H center m) (a - r) (b' + r) t y = S_raw := by
    dsimp only [normalizedNeckInverse, S_raw]
    rw [mul_div_cancel₀ _ hℓ_pos.ne']
    ring
  change H t (center t + curvatureLength deltaZero two_lt_deltaZero H center m t *
      normalizedNeckInverse deltaZero H center m
        (curvatureLength deltaZero two_lt_deltaZero H center m) (a - r) (b' + r) t y) / m t = _
  rw [hArg]
  have hFwdEq : signedForward deltaZero H center m t S_raw = y :=
    hCol.2.2.2.2.2.2.2.1.rawRightInverse t ht hyMem
  change AppF.Lemma06ChartLimit.signedChart deltaZero (center t) (H t S_raw / m t) S_raw = y at hFwdEq
  have hx1 : 1 ≤ H t S_raw / m t := (le_div_iff₀ hm_pos).mpr (by
    rw [one_mul, hm_eq t ht]; exact hMin t ht S_raw)
  have hAbs : Similarity.heightCoordinate deltaZero (H t S_raw / m t) = |y| := by
    by_cases hlt : S_raw < center t
    · rw [AppF.Lemma06ChartLimit.signedChart, ite_eq_left hlt] at hFwdEq
      have hPosHC : Similarity.heightCoordinate deltaZero (H t S_raw / m t) = -y := by
        linarith only [hFwdEq]
      rw [hPosHC, abs_of_nonpos (by
        linarith only [hPosHC, heightCoordinate_nonneg two_lt_deltaZero hx1])]
    · rw [AppF.Lemma06ChartLimit.signedChart, ite_eq_right hlt] at hFwdEq
      rw [hFwdEq, abs_of_nonneg (hFwdEq ▸ heightCoordinate_nonneg two_lt_deltaZero hx1)]
  exact eq_profile_of_heightCoordinate_eq two_lt_deltaZero hx1 hAbs

/-- Physical neck scale bounds, decay, and initial slope/scalar hypotheses on `[0, tb]`. -/
theorem neck_scale_bounds_on_prefix
    {L₁ ε tb S_per a b' r c CF s κ b d Bd cLambda CLambda bEnd BEnd ηp stage dStar
      ζc V xStar B K : ℝ}
    (hL₁ : 0 < L₁) (hε : 0 < ε) (htb : 0 ≤ tb) (hc : 0 < c)
    (hs : 23 / 2 < s) (hCF_nn : 0 ≤ CF)
    (hS_pos : 0 < S_per) (hb_gap : b' - a < S_per / 4) (hr : 0 < r) (hrS : r < S_per / 8)
    (hηp_le : ηp ≤ 3 * weight / 20)
    [hL_eq : Fact (0 < L₁ / ε)]
    (f : PositiveInitialNeckClass (L₁ / ε) s c κ (-(L₁ / ε / 2)) (-b) (-d) d b (L₁ / ε / 2))
    (e : ℝ ≃o ℝ)
    (hInit : InitialBounds (L₁ := L₁) (modelScalarParameters _ weight_le)
      f e ε Bd CF cLambda CLambda bEnd BEnd ηp stage dStar)
    {T : WithTop ℝ} {h : ℝ → AddCircle (L₁ / ε) → ℝ} {u' : ℝ → Velocity (L₁ / ε)}
    {π : ℝ → Pressure (L₁ / ε)} {A_red Z : ℝ → ℝ → ℝ}
    (hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u' π A_red Z)
    (hEv0 : h 0 = f.val.val.continuousProfile)
    (htb_life : tb ∈ lifespan T) (hS : S_per = volumePeriod h 0)
    {origin : ℝ} (center : ℝ → ℝ)
    (hSmallκ : (Prop01ChartBridge.physicalChart T h u' π Z center S_per a b' r c ε CF).εM ≤ 2 * gammaC / 2)
    (hInitNeck : Prop01Bootstrap.IsInitialSublevelNeck (labelHeight h Z 0) c origin S_per a b')
    (hmC_life : ContinuousOn (minimumHeight h Z center) (lifespan T))
    (hmPos_life : ∀ t ∈ lifespan T, 0 < minimumHeight h Z center t)
    (hm_eq : ∀ t ∈ Icc 0 tb, minimumHeight h Z center t = labelHeight h Z t (center t))
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t))
    (hE_jets : AppF.JointSpatialJets 8 (fun t : Icc (0 : ℝ) tb => labelError 1 1 h u' π Z t))
    (hTc_cont : ContinuousOn (tension 1 1 h u' π) (Icc 0 tb))
    (hPos : ∀ t ∈ Icc 0 tb, ∀ x : ℝ, 0 < labelHeight h Z t x)
    (hMin : ∀ t ∈ Icc 0 tb, ∀ x : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t x)
    (hReg : RegularNeck (Icc 0 tb) (labelHeight h Z) center a b')
    (hReg_col : RegularNeck (Icc 0 tb) (labelHeight h Z) center (a - r) (b' + r))
    (hHeightTime : ∀ (n : ℕ), n ≤ 8 → ∀ a₀ b₀ : ℝ, a₀ ≤ b₀ →
      let H := labelHeight h Z
      let Ht (t s : ℝ) := (1 / 6 : ℝ) *
        (1 - (tension 1 1 h u' π t - labelError 1 1 h u' π Z t s) / H t s)
      ∃ f g : ℝ → C(Icc a₀ b₀, ℝ),
        ContinuousOn f (lifespan T) ∧ ContinuousOn g (lifespan T) ∧
        (∀ t ∈ lifespan T, ∀ s : Icc a₀ b₀,
          f t s = iteratedDeriv n (H t) s ∧ g t s = iteratedDeriv n (Ht t) s) ∧
        ∀ t ∈ lifespan T, HasDerivWithinAt f (g t) (lifespan T) t)
    (hBounds : ∀ t ∈ Icc 0 tb,
      let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
      let P := targets ηp phys.εM phys.Lb ζc V xStar ε B K
      let C := physicalFields hRed P two_lt_deltaZero a b' center
      Bounds (· ≤ ·) P C.toFields t) :
    let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
    let σ := logarithmicTime (minimumHeight h Z center) tb
    S04.Prop02.InitialHypotheses (μ := weight) phys ∧
      phys.endpointBudget S08.BootstrapScalarParameters.parameters < 1 ∧
      phys.εM < S08.BootstrapScalarParameters.parameters.κ / 2 ∧
      phys.smallness weight < dStar ∧
      S06.Prop01.neckParameter phys 0 * S06.Prop01Tension.labelBracket phys.Lb ^ ((3 - deltaZero) / deltaZero) ≤
        CLambda * (2 * BEnd) ^ ((3 - deltaZero) / deltaZero) * ε ∧
      BootstrapForcingPrefix.ProvisionalPrefix phys σ weight ηp ∧
      (∀ u ∈ Icc 0 σ, Real.exp (-1) * cLambda * ε ≤ phys.m u ^ deltaZero / phys.l u) ∧
      (∀ u ∈ Icc 0 σ, phys.m u ^ deltaZero / phys.l u ≤ neckScaleCoefficient deltaZero CLambda * ε) ∧
      (∀ u ∈ Icc 0 σ, S06.Prop01.neckParameter phys u ≤
        Real.exp (4 / 5) * (CLambda * (2 * BEnd) ^ ((3 - deltaZero) / deltaZero) * ε) *
          Real.exp (-gammaC * u)) := by
  have : Fact (0 < S_per) := ⟨hS_pos⟩
  have hS_pos_per : Fact (0 < volumePeriod h 0) := ⟨hS ▸ hS_pos⟩
  let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
  let m := minimumHeight h Z center
  let σ := logarithmicTime m tb
  have hInitPhys := S08.Prop01ChartBridge.initialHypotheses_physicalChart_uncond
    (L₁ := L₁) (S_per := S_per) (a := a) (b' := b') (r := r)
    f hs hc hCF_nn hε e hInit hRed hEv0 htb_life hS hS_pos hInitNeck hReg hmC_life
    hmPos_life hm_eq hr hrS hH_jets hPos hMin hReg_col
  have hPref : BootstrapForcingPrefix.ProvisionalPrefix phys σ weight ηp :=
    provisionalPrefix_physicalChart hL₁ hε htb hS_pos hb_gap hr hrS hRed htb_life center
      hmC_life hmPos_life hm_eq hH_jets hE_jets hTc_cont hPos hMin hReg hReg_col hHeightTime
      hS_pos_per hBounds
  have hCol := collar_neck_identities htb hS_pos hb_gap hr hrS hH_jets hPos hMin hm_eq hReg hReg_col
  have hClock := inverseMinimumClock_deriv_on_prefix htb_life hmC_life hmPos_life
  have hm_u_pos : ∀ u ∈ Icc 0 σ, 0 < phys.m u := fun u hu =>
    (hCol.2.2.2.1 _ (hClock.2.2.2.2.1 hu)).1
  have hl_u_pos : ∀ u ∈ Icc 0 σ, 0 < phys.l u := fun u hu =>
    (hCol.2.2.2.1 _ (hClock.2.2.2.2.1 hu)).2
  have hInit_scale : cLambda * ε ≤ phys.m 0 ^ deltaZero / phys.l 0 ∧
      phys.m 0 ^ deltaZero / phys.l 0 ≤ CLambda * ε := by
    have hτ0 : inverseMinimumClock T m 0 = 0 := hClock.2.2.2.2.2.2.2.1
    obtain ⟨_, _, _, _, _, _, hm0_eq, hl0_eq, _, _, _⟩ :=
      S08.Prop01ChartBridge.initial_neck_alignment_uncond f hs hRed hEv0
        ⟨le_rfl, (WithTop.coe_le_coe.mpr htb).trans_lt htb_life.2⟩
        (hS ▸ hInitNeck) (hReg.interior 0 ⟨le_rfl, htb⟩) (hReg.uniqueMinimum 0 ⟨le_rfl, htb⟩)
    have hm0 : phys.m 0 = f.val.minHeight := by
      change minimumHeight h Z center (inverseMinimumClock T m 0) = _
      rw [hτ0, hm_eq 0 ⟨le_rfl, htb⟩, hm0_eq]
    have hl0 : phys.l 0 = f.val.curvatureScale deltaZero two_lt_deltaZero := by
      change curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center m
        (inverseMinimumClock T m 0) = _
      rw [hτ0]
      exact hl0_eq
    rw [hm0, hl0]
    exact ⟨hInit.inverse_scale.1.le, hInit.inverse_scale.2.le⟩
  have hEpsM_le : phys.εM ≤ 2 * gammaC / 2 := hSmallκ
  have hScaleLow : ∀ u ∈ Icc 0 σ, Real.exp (-1) * cLambda * ε ≤ phys.m u ^ deltaZero / phys.l u :=
    S08.Prop01ChartBridge.scale_ratio_lower_on_prefix hPref hηp_le hEpsM_le hm_u_pos hl_u_pos
      hInit_scale.1
  have hScaleUp : ∀ u ∈ Icc 0 σ, phys.m u ^ deltaZero / phys.l u ≤
      neckScaleCoefficient deltaZero CLambda * ε := by
    intro u hu
    have hSub : Icc 0 u ⊆ Icc 0 σ := Icc_subset_Icc_right hu.2
    have hp := hPref.tension_continuous.mono hSub
    have hM := hPref.modulation_continuous.mono hSub
    have hTension := BootstrapNeckDecay.integral_abs_tension_le_three_twentieths hu.1 weight_spec.1
      hηp_le hp (fun v hv => hPref.tension_bound v (hSub hv))
    have hκT : 0 < 2 * gammaC := mul_pos (by norm_num) gammaC_pos
    have hMod : (∫ v in (0 : ℝ)..u, |phys.M₁ v|) ≤ 1 / 2 :=
      (hPref.modulation_integral_bound u hu).trans ((div_le_iff₀ hκT).2 (by linarith only [hEpsM_le]))
    have hmLog (v : ℝ) (hv : v ∈ Ioo 0 u) :
        HasDerivAt (fun x => Real.log (phys.m x)) (-(qOfDelta deltaZero - 1) - phys.tension v) v := by
      have hv' : v ∈ Ioo 0 σ := ⟨hv.1, hv.2.trans_le hu.2⟩
      have hm₀ := hm_u_pos v ⟨hv.1.le, hv'.2.le⟩
      exact ((hPref.mass_law v hv').log hm₀.ne').congr_deriv (mul_div_cancel_right₀ _ hm₀.ne')
    have hlLog (v : ℝ) (hv : v ∈ Ioo 0 u) :
        HasDerivAt (fun x => Real.log (phys.l x))
          (-(deltaZero * (qOfDelta deltaZero - 1)) - phys.tension v - phys.M₁ v) v := by
      have hv' : v ∈ Ioo 0 σ := ⟨hv.1, hv.2.trans_le hu.2⟩
      have hl₀ := hl_u_pos v ⟨hv.1.le, hv'.2.le⟩
      exact ((hPref.scale_law v hv').log hl₀.ne').congr_deriv (mul_div_cancel_right₀ _ hl₀.ne')
    exact BootstrapPointwiseJets.neck_scale_upper_on_prefix (by linarith only [two_lt_deltaZero])
      hu.1 hε (fun v hv => hm_u_pos v (hSub hv)) (fun v hv => hl_u_pos v (hSub hv))
      (hPref.mass_continuous.mono hSub) (hPref.scale_continuous.mono hSub)
      hmLog hlLog (hp.intervalIntegrable_of_Icc hu.1) (hM.intervalIntegrable_of_Icc hu.1)
      hTension hMod hInit_scale.2
  have hNeckDecay : ∀ u ∈ Icc 0 σ, S06.Prop01.neckParameter phys u ≤
      Real.exp (4 / 5) * (CLambda * (2 * BEnd) ^ ((3 - deltaZero) / deltaZero) * ε) *
        Real.exp (-gammaC * u) := by
    intro u hu
    have hDec := BootstrapForcingPrefix.neck_decay_of_provisional_prefix hPref weight_spec.1
      hηp_le hEpsM_le hm_u_pos hl_u_pos hu
    have hNeck0_le : S06.Prop01.neckParameter phys 0 ≤
        CLambda * (2 * BEnd) ^ ((3 - deltaZero) / deltaZero) * ε := by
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
      have hN0_nn : 0 ≤ S06.Prop01.neckParameter phys 0 :=
        div_nonneg (pow_nonneg (hm_u_pos 0 ⟨le_rfl, hClock.1⟩).le 3)
          (hl_u_pos 0 ⟨le_rfl, hClock.1⟩).le
      exact (le_mul_of_one_le_right hN0_nn hPow_ge).trans hInitPhys.2.2.2.2.2.2.2.2.2
    refine hDec.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hNeck0_le (Real.exp_nonneg _)) (Real.exp_nonneg _)
  exact ⟨hInitPhys.2.2.2.2.2.1, hInitPhys.2.2.2.2.2.2.1, hInitPhys.2.2.2.2.2.2.2.1,
    hInitPhys.2.2.2.2.2.2.2.2.1, hInitPhys.2.2.2.2.2.2.2.2.2, hPref, hScaleLow, hScaleUp, hNeckDecay⟩

/-- Slice-wise `ProvisionalNeckChart` on one period of the fixed neck `Z(·, t) '' Icc a b'`. -/
def provisionalNeckChart_at_slice
    {L₁ ε tb S_per a b' r εM Λbar ηp ζc V B K : ℝ}
    (hL₁ : 0 < L₁) (hε : 0 < ε) (htb : 0 ≤ tb)
    (hS_pos : 0 < S_per) (hb_gap : b' - a < S_per / 4) (hr : 0 < r) (hrS : r < S_per / 8)
    (_hζc : 0 < ζc)
    {T : WithTop ℝ} {h : ℝ → AddCircle (L₁ / ε) → ℝ} {u' : ℝ → Velocity (L₁ / ε)}
    {π : ℝ → Pressure (L₁ / ε)} {A_red Z : ℝ → ℝ → ℝ}
    (hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u' π A_red Z)
    (htb_life : tb ∈ lifespan T) (center : ℝ → ℝ)
    (hm_eq : ∀ t ∈ Icc 0 tb, minimumHeight h Z center t = labelHeight h Z t (center t))
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t))
    (hPos : ∀ t ∈ Icc 0 tb, ∀ x : ℝ, 0 < labelHeight h Z t x)
    (hMin : ∀ t ∈ Icc 0 tb, ∀ x : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t x)
    (hReg : RegularNeck (Icc 0 tb) (labelHeight h Z) center a b')
    (hReg_col : RegularNeck (Icc 0 tb) (labelHeight h Z) center (a - r) (b' + r))
    {t : ℝ} (ht : t ∈ Icc 0 tb)
    (hBounds_t :
      let P := targets ηp εM Λbar ζc V xStarTarget ε B K
      let C := physicalFields hRed P two_lt_deltaZero a b' center
      Bounds (· ≤ ·) P C.toFields t) :
    let m := minimumHeight h Z center
    let ℓ := curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center m
    let g := liftCircle (L₁ / ε) (h t)
    ProvisionalNeckChart deltaZero two_lt_deltaZero ζc xStarTarget V (m t) (ℓ t)
      g (fun z => g z / m t) (fun z => (A_red z t - center t) / ℓ t) ((fun s => Z s t) '' Icc a b') := by
  have : Fact (0 < L₁ / ε) := ⟨div_pos hL₁ hε⟩
  let H := labelHeight h Z
  let m := minimumHeight h Z center
  let ℓ := curvatureLength deltaZero two_lt_deltaZero H center m
  let g := liftCircle (L₁ / ε) (h t)
  let P := targets ηp εM Λbar ζc V xStarTarget ε B K
  let C := physicalFields hRed P two_lt_deltaZero a b' center
  let Lf := signedLeft deltaZero H center m a t
  let Rf := signedRight deltaZero H center m b' t
  let Lf' := signedLeft deltaZero H center m (a - r) t
  let Rf' := signedRight deltaZero H center m (b' + r) t
  let S_norm := normalizedNeckInverse deltaZero H center m ℓ (a - r) (b' + r) t
  let S_ab := normalizedNeckInverse deltaZero H center m ℓ a b' t
  let neck₁ := (fun s => Z s t) '' Icc a b'
  have hCol := collar_neck_identities htb hS_pos hb_gap hr hrS hH_jets hPos hMin hm_eq hReg hReg_col
  have ht_life : t ∈ lifespan T := ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt htb_life.2⟩
  have hm_pos : 0 < m t := (hCol.2.2.2.1 t ht).1
  have hℓ_pos : 0 < ℓ t := (hCol.2.2.2.1 t ht).2
  have hOrd := hCol.2.2.2.2.2.2.2.2.1 t ht
  have hGeo_col := hCol.2.2.2.2.2.2.1
  have hJets_col := hCol.2.2.2.2.2.2.2.1
  have hHt_cd : ContDiff ℝ 10 (H t) := hH_jets.slices ⟨t, ht⟩
  let shape : ℝ → ℝ := fun ξ => H t (center t + ℓ t * ξ) / m t
  have hShape_cd : ContDiff ℝ 4 shape :=
    ((hHt_cd.of_le (by norm_num : (4 : ℕ∞ω) ≤ 10)).comp
      (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const (m t)
  have hSigned_mem : ∀ s ∈ Icc a b',
      signedForward deltaZero H center m t s ∈ Icc Lf Rf := by
    intro s hs
    have hab_ord : a < b' :=
      (hReg.interior 0 ⟨le_rfl, htb⟩).1.trans (hReg.interior 0 ⟨le_rfl, htb⟩).2
    have ha_col : a ∈ Icc (a - r) (b' + r) := ⟨by linarith only [hr], by linarith only [hab_ord, hr]⟩
    have hb_col : b' ∈ Icc (a - r) (b' + r) := ⟨by linarith only [hab_ord, hr], by linarith only [hr]⟩
    have hs_col : s ∈ Icc (a - r) (b' + r) := ⟨by linarith only [hs.1, hr], by linarith only [hs.2, hr]⟩
    have hMono := hJets_col.strictMono t ht
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · rfl
      · exact (hMono ha_col hs_col hlt).le
    · rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · rfl
      · exact (hMono hs_col hb_col hlt).le
  have hS_ab_eq : ∀ j ≤ 4, ∀ y ∈ Icc Lf Rf,
      C.toFields.Sjet j (t, y) = iteratedDeriv j S_norm y := by
    intro j hj y hy
    have hInt : y ∈ Ioo Lf' Rf' := ⟨lt_of_lt_of_le hOrd.1 hy.1, lt_of_le_of_lt hy.2 hOrd.2.2.2⟩
    have hRaw_eq : EqOn (AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero H center m a b' t)
        (AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero H center m (a - r) (b' + r) t)
        (Icc Lf Rf) :=
      fun z hz => (hCol.2.2.2.2.2.2.2.2.2.1 t ht z hz).2.2.2.1.symm
    have hNorm_eq : EqOn S_ab S_norm (Icc Lf Rf) := fun z hz => by
      dsimp only [S_ab, S_norm, normalizedNeckInverse]
      rw [hRaw_eq hz]
    have hS_cd : ContDiffAt ℝ 4 S_norm y :=
      (hJets_col.rawContDiff t ht |>.sub contDiffOn_const |>.div_const _).contDiffAt
        (Icc_mem_nhds hInt.1 hInt.2)
    have hUd : UniqueDiffOn ℝ (Icc Lf Rf) := uniqueDiffOn_Icc (hOrd.2.1.trans hOrd.2.2.1)
    change AppF.Lemma05BootstrapNeck.signedInverseJet deltaZero H center m ℓ a b' j (t, y) =
      iteratedDeriv j S_norm y
    dsimp only [AppF.Lemma05BootstrapNeck.signedInverseJet]
    rw [iteratedDerivWithin_congr hNorm_eq hy]
    exact iteratedDerivWithin_eq_iteratedDeriv hUd (hS_cd.of_le (by exact_mod_cast hj)) hy
  refine
    { axial := fun ξ => Z (center t + ℓ t * ξ) t
      shape := shape
      signed := fun z => signedForward deltaZero H center m t (A_red z t)
      inverse := S_norm
      domain := Ioo ((a - r - center t) / ℓ t) ((b' + r - center t) / ℓ t)
      open_domain := isOpen_Ioo
      shape_smooth := hShape_cd
      shape_positive := fun ξ _ => div_pos (hPos t ht _) hm_pos
      graph := fun ξ _ => by
        change g (Z (center t + ℓ t * ξ) t) = m t * (H t (center t + ℓ t * ξ) / m t)
        rw [mul_div_cancel₀ _ hm_pos.ne']
        rfl
      axial_jacobian := fun ξ _ => by
        have hLin : HasDerivAt (fun x : ℝ => center t + ℓ t * x) (ℓ t) ξ :=
          (hasDerivAt_const ξ (center t)).add ((hasDerivAt_const ξ (ℓ t)).mul (hasDerivAt_id ξ)) |>.congr_deriv (by ring)
        have hZ := hRed.inverseAxial (center t + ℓ t * ξ) t ht_life
        have hComp := hZ.comp ξ hLin
        refine hComp.congr_deriv ?_
        have hm_mul : m t * shape ξ = H t (center t + ℓ t * ξ) := mul_div_cancel₀ _ hm_pos.ne'
        rw [hm_mul]
        change (H t (center t + ℓ t * ξ) ^ 2)⁻¹ * ℓ t = ℓ t / H t (center t + ℓ t * ξ) ^ 2
        ring
      inverse_center := (hCol.2.2.2.2.2.2.2.2.2.2 t ht).1
      normalized_in_domain := by
        rintro z ⟨s, hs, rfl⟩
        have hA_eq : A_red (Z s t) t = s := hRed.inverseRight s t ht_life
        rw [hA_eq]
        exact ⟨(div_lt_div_iff_of_pos_right hℓ_pos).2 (by linarith only [hs.1, hr]),
          (div_lt_div_iff_of_pos_right hℓ_pos).2 (by linarith only [hs.2, hr])⟩
      axial_label := by
        rintro z ⟨s, _, rfl⟩
        have hA_eq : A_red (Z s t) t = s := hRed.inverseRight s t ht_life
        rw [hA_eq]
        change Z (center t + ℓ t * ((s - center t) / ℓ t)) t = Z s t
        rw [mul_div_cancel₀ _ hℓ_pos.ne']
        ring_nf
      normalized_shape := by
        rintro z ⟨s, _, rfl⟩
        have hA_eq : A_red (Z s t) t = s := hRed.inverseRight s t ht_life
        rw [hA_eq]
        change H t (center t + ℓ t * ((s - center t) / ℓ t)) / m t = g (Z s t) / m t
        rw [mul_div_cancel₀ _ hℓ_pos.ne']
        have hAdd : center t + (s - center t) = s := by ring
        rw [hAdd]
        rfl
      signed_label := by
        rintro z ⟨s, hs, rfl⟩
        have hA_eq : A_red (Z s t) t = s := hRed.inverseRight s t ht_life
        rw [hA_eq]
        have hs_col : s ∈ Icc (a - r) (b' + r) := ⟨by linarith only [hs.1, hr], by linarith only [hs.2, hr]⟩
        have hRaw := hJets_col.rawLeftInverse t ht hs_col
        change (AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero H center m (a - r) (b' + r) t
          (signedForward deltaZero H center m t s) - center t) / ℓ t = (s - center t) / ℓ t
        rw [hRaw]
      signed_profile := by
        rintro z ⟨s, hs, rfl⟩
        have hA_eq : A_red (Z s t) t = s := hRed.inverseRight s t ht_life
        rw [hA_eq]
        have hy_mem : signedForward deltaZero H center m t s ∈ Icc Lf Rf := hSigned_mem s hs
        have hy_oo : signedForward deltaZero H center m t s ∈ Ioo Lf' Rf' :=
          ⟨hOrd.1.trans_le hy_mem.1, hy_mem.2.trans_lt hOrd.2.2.2⟩
        refine Eventually.mono (Ioo_mem_nhds hy_oo.1 hy_oo.2) fun y hy => ?_
        exact shape_comp_normalizedNeckInverse_eq_profile htb hS_pos hb_gap hr hrS
          hH_jets hPos hMin hm_eq hReg hReg_col ht hy
      inverse_smooth := by
        rintro z ⟨s, hs, rfl⟩ w hw
        have hA_eq : A_red (Z s t) t = s := hRed.inverseRight s t ht_life
        rw [hA_eq] at hw
        have hy_mem : signedForward deltaZero H center m t s ∈ Icc Lf Rf := hSigned_mem s hs
        have hw_mem : w ∈ Icc Lf Rf := by
          have hSub : uIcc 0 (signedForward deltaZero H center m t s) ⊆ Icc Lf Rf :=
            uIcc_subset_Icc ⟨hOrd.2.1.le, hOrd.2.2.1.le⟩ hy_mem
          exact hSub hw
        exact (hCol.2.2.2.2.2.2.2.2.2.1 t ht w hw_mem).2.1
      inverse_slope := by
        rintro z ⟨s, hs, rfl⟩ w hw
        have hA_eq : A_red (Z s t) t = s := hRed.inverseRight s t ht_life
        rw [hA_eq] at hw
        have hy_mem : signedForward deltaZero H center m t s ∈ Icc Lf Rf := hSigned_mem s hs
        have hw_mem : w ∈ Icc Lf Rf := by
          have hSub : uIcc 0 (signedForward deltaZero H center m t s) ⊆ Icc Lf Rf :=
            uIcc_subset_Icc ⟨hOrd.2.1.le, hOrd.2.2.1.le⟩ hy_mem
          exact hSub hw
        have hSlope := hBounds_t.2.1.1 w hw_mem
        rw [hS_ab_eq 1 (by norm_num) w hw_mem, iteratedDeriv_one] at hSlope
        exact hSlope
      inverse_jet_bounds := by
        rintro z ⟨s, hs, rfl⟩ hCut j hj2 hj4
        have hA_eq : A_red (Z s t) t = s := hRed.inverseRight s t ht_life
        rw [hA_eq] at hCut ⊢
        let y := signedForward deltaZero H center m t s
        have hy_mem : y ∈ Icc Lf Rf := hSigned_mem s hs
        have hB := hBounds_t.2.1.2.1 j ⟨hj2, hj4⟩ y hy_mem hCut
        rw [hS_ab_eq j hj4 y hy_mem] at hB
        refine hB.trans_eq ?_
        let W := Real.sqrt (1 + y ^ 2)
        have hW : 0 < W := Real.sqrt_pos.mpr (by positivity)
        have hExp : (1 : ℝ) - (j : ℝ) = -((j - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
          ring
        change 2 * V * W ^ (1 - (j : ℝ)) = 2 * V / W ^ (j - 1)
        rw [hExp, Real.rpow_neg hW.le, Real.rpow_natCast, div_eq_mul_inv]
      shape_center_first := by
        rw [iteratedDeriv_one]
        have hLin : HasDerivAt (fun x : ℝ => center t + ℓ t * x) (ℓ t) 0 :=
          (hasDerivAt_const (0 : ℝ) (center t)).add ((hasDerivAt_const (0 : ℝ) (ℓ t)).mul (hasDerivAt_id 0)) |>.congr_deriv (by ring)
        have hH0 : HasDerivAt (H t) 0 (center t + ℓ t * 0) := by
          have hh := ((hHt_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ 10)).differentiable
            (by norm_num) (center t)).hasDerivAt
          rw [hGeo_col.stationary t ht] at hh
          simpa only [mul_zero, add_zero] using hh
        simpa only [Function.comp_apply, zero_mul, zero_div] using
          ((hH0.comp (0 : ℝ) hLin).div_const (m t)).deriv
      shape_center_second := by
        have hCurvDef : ℓ t ^ 2 = m t * deriv (deriv (Similarity.profile deltaZero two_lt_deltaZero)) 0 /
            deriv (deriv (H t)) (center t) := by
          unfold ℓ curvatureLength AppF.Lemma05Minimizer.labelCurvature AppF.Lemma05Minimizer.labelSlope
          rw [Real.sq_sqrt (div_nonneg
            (mul_nonneg (hCol.2.2.2.1 t ht).1.le
              (S08.Prop01ChartBridge.profile_deriv_two_zero_pos_and_forcingFactor two_lt_deltaZero).1.le)
            (hGeo_col.curvaturePositive t ht).le)]
        have hDiffg : deriv (deriv shape) 0 = ℓ t ^ 2 * deriv (deriv (H t)) (center t) / m t := by
          have hHt2 : ContDiff ℝ 2 (H t) := hHt_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ 10)
          have hTr : ContDiff ℝ 2 (fun x => H t (center t + x)) := hHt2.comp (contDiff_const.add contDiff_id)
          have hg' : shape = fun x => (fun w => H t (center t + w)) (ℓ t * x) / m t := rfl
          rw [← iteratedDeriv_one (f := deriv shape), ← iteratedDeriv_succ', hg',
            iteratedDeriv_div_const, iteratedDeriv_comp_const_mul hTr]
          change ℓ t ^ 2 * iteratedDeriv 2 (fun w => H t (center t + w)) (ℓ t * 0) / m t = _
          rw [mul_zero, iteratedDeriv_comp_const_add]
          dsimp only
          rw [add_zero, iteratedDeriv_succ, iteratedDeriv_one]
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
          iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hDiffg, hCurvDef,
          div_mul_cancel₀ _ (hGeo_col.curvaturePositive t ht).ne', mul_div_cancel_left₀ _ hm_pos.ne']
      core_bounds := by
        intro ξ hξ
        have h3 := hBounds_t.2.1.2.2 3 ⟨by decide, by decide⟩ ξ (abs_le.mp hξ)
        have h4 := hBounds_t.2.1.2.2 4 ⟨by decide, by decide⟩ ξ (abs_le.mp hξ)
        exact ⟨h3, h4⟩ }

private lemma zsmul_period_add {L : ℝ} {T : WithTop ℝ}
    {h : ℝ → AddCircle L → ℝ} {u' : ℝ → Velocity L} {π : ℝ → Pressure L}
    {A_red Z : ℝ → ℝ → ℝ} (hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u' π A_red Z)
    {t : ℝ} (ht : t ∈ lifespan T) (s : ℝ) (k : ℤ) :
    Z (s + k • volumePeriod h 0) t = Z s t + k • L := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_zsmul, one_zsmul, ← add_assoc, AppF.Lemma05BootstrapPeriod.inverse_add_volumePeriod hRed ht,
      ih, add_zsmul, one_zsmul, add_assoc]
  | pred k ih =>
    have h1 := AppF.Lemma05BootstrapPeriod.inverse_add_volumePeriod hRed ht
      (s + (-(k : ℤ) - 1) • volumePeriod h 0)
    have hArg : s + (-(k : ℤ) - 1) • volumePeriod h 0 + volumePeriod h 0 =
        s + -(k : ℤ) • volumePeriod h 0 := by
      simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
      ring
    rw [hArg, ih] at h1
    simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one] at h1 ⊢
    linarith only [h1]

private lemma periodic_jet {L : ℝ} {h : ℝ → ℝ} (hh : Function.Periodic h L) (j : ℕ) :
    Function.Periodic (jet h j) L := by
  intro z
  unfold jet
  have hShift := iteratedDeriv_comp_add_const j h L
  rw [show (fun v => h (v + L)) = h from funext hh] at hShift
  rw [hh z, (congrFun hShift z).symm]

/-- F.2 constant selection depending only on `(c, cLambda, CLambda, ζc, V, B, K, Hout)`. -/
theorem f2_constants_of_provisional
    {c cLambda CLambda ζc V B K Hout : ℝ}
    (hc : 0 < c) (hcLambda : 0 < cLambda) (hCLambda : 0 < CLambda)
    (hζc : 0 < ζc) (hζc₁ : ζc ≤ 1) (hV : 0 ≤ V) (hB : 1 ≤ 2 * B) (hK : 0 ≤ K) (hHout : 1 ≤ Hout) :
    ∃ Cσ ≥ (1 : ℝ), ∃ ε_F2 > (0 : ℝ), ∃ C₄ ≥ (0 : ℝ),
      ∃ D_chart > (0 : ℝ), ∃ P_chart > (0 : ℝ), ∃ N_chart ≥ (1 : ℝ),
        (∀ (h X ζ : ℝ → ℝ) (neck : Set ℝ) (m l : ℝ),
          ProvisionalNeckChart deltaZero two_lt_deltaZero ζc xStarTarget V m l h X ζ neck →
          Nonempty (AppF.Lemma02ChartBridge.NeckShapeChart deltaZero two_lt_deltaZero D_chart m l h X ζ neck)) ∧
        (∀ (h X ζ : ℝ → ℝ) (neck : Set ℝ) (m l : ℝ),
          ContDiff ℝ 4 h → 0 < m → 0 < l →
          AppF.Lemma02ChartBridge.NeckShapeChart deltaZero two_lt_deltaZero D_chart m l h X ζ neck →
          (∀ z ∈ neck, 0 < X z ∧ h z = m * X z ∧ X z ^ deltaZero ≤ P_chart * Real.sqrt (1 + (ζ z) ^ 2)) ∧
          (∀ z ∈ neck, ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
            |jet h j z| ≤ N_chart * (h z ^ 3 / (l * Real.sqrt (1 + (ζ z) ^ 2))) ^ j)) ∧
        ∀ (h X ζ m l p M₁ : ℝ → ℝ) (neck : Set ℝ) (sep : ℝ → ℝ → ℝ) (σ ε : ℝ),
          let w := fun z => localScale Cσ ε (h z)
          ContDiff ℝ 1 h → (∀ z, 0 < h z ∧ h z ≤ Hout) →
          0 < ε → ε ≤ ε_F2 → 0 ≤ σ →
          (∀ t ∈ Icc 0 σ, 0 < m t) → (∀ t ∈ Icc 0 σ, 0 < l t) →
          ContinuousOn m (Icc 0 σ) → ContinuousOn l (Icc 0 σ) →
          (∀ t ∈ Ioo 0 σ, HasDerivAt (fun u => Real.log (m u)) (-(qOfDelta deltaZero - 1) - p t) t) →
          (∀ t ∈ Ioo 0 σ, HasDerivAt (fun u => Real.log (l u))
            (-(deltaZero * (qOfDelta deltaZero - 1)) - p t - M₁ t) t) →
          IntervalIntegrable p volume 0 σ → IntervalIntegrable M₁ volume 0 σ →
          (∫ t in (0 : ℝ)..σ, |p t|) ≤ 3 / 20 →
          (∫ t in (0 : ℝ)..σ, |M₁ t|) ≤ 1 / 2 →
          (cLambda * ε ≤ m 0 ^ deltaZero / l 0 ∧ m 0 ^ deltaZero / l 0 ≤ CLambda * ε) →
          (∀ z ∈ neck, 0 < X z ∧ h z = m σ * X z ∧ X z ^ deltaZero ≤ P_chart * Real.sqrt (1 + (ζ z) ^ 2)) →
          (∀ z ∈ neck, ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
            |jet h j z| ≤ N_chart * (h z ^ 3 / (l σ * Real.sqrt (1 + (ζ z) ^ 2))) ^ j) →
          (∀ z ∉ neck, c ≤ h z) →
          (∀ z ∉ neck, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |jet h j z| ≤ 2 * B * ε ^ j) →
          (∀ x y, 0 ≤ sep x y ∧ sep x y ≤ AppF.Lemma02.labelLength h x y) →
          (∀ x y, |jet h 4 x - jet h 4 y| ≤
            2 * K * ε ^ kappa * ((h x + h y) / 2) ^ (4 * omega - deltaZero * alphaStar) *
              (sep x y) ^ alphaStar) →
          (∀ z, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |jet h j z| ≤ (w z) ^ j) ∧
          (∀ x y, naturalDistance h x y ≤ 1 → |jet h 4 x - jet h 4 y| ≤
            C₄ * (w x) ^ kappa * (naturalDistance h x y) ^ alphaStar) := by
  have hxstar : 0 ≤ xStarTarget := BootstrapCoreSources.target_pos _
    BootstrapCoreSources.selectedReferenceJetNorm_nonneg |>.le
  obtain ⟨D_chart, hD_chart, hShapeChart⟩ := AppF.Lemma02RawChart.shape_chart_of_provisional_bounds
    deltaZero two_lt_deltaZero hζc hζc₁ hxstar hV
  obtain ⟨P_chart, hP_chart, N_chart, hN_chart, hNeckEst⟩ :=
    AppF.Lemma02ChartBridge.neck_estimates_of_chart deltaZero two_lt_deltaZero D_chart
  have hδHigh : deltaZero < 9 / 4 := by
    have hd := deltaZero_bounds.2
    linarith only [hd]
  obtain ⟨Cσ, hCσ, ε_F2, hε_F2, C₄, hC₄, hRes⟩ :=
    AppF.Lemma02.result_of_normalizedNeckJets (χ := qOfDelta deltaZero - 1)
      two_lt_deltaZero hδHigh hcLambda hCLambda hP_chart hN_chart hB hc hHout hK
  refine ⟨Cσ, hCσ, ε_F2, hε_F2, C₄, hC₄, D_chart, hD_chart, P_chart, hP_chart, N_chart, hN_chart,
    hShapeChart, hNeckEst, ?_⟩
  intro h X ζ m l p M₁ neck sep σ ε
  dsimp only
  intro hh hBound hε hε_F2' hσ hm hl hmc hlc hmLog hlLog hp hM₁
    hpB hMB hi hShape hJet hExt hJetEx hSep hPair
  have hPair' : ∀ x y, |jet h 4 x - jet h 4 y| ≤
      2 * K * ε ^ (4 + (1 / 2 : ℝ)) * ((h x + h y) / 2) ^ (4 * (3 - deltaZero) - deltaZero * (1 / 2)) *
        (sep x y) ^ (1 / 2 : ℝ) := by
    simpa only [kappa, omega, alphaStar] using hPair
  obtain ⟨hEnvJ, _, hEnvH, _⟩ := hRes h X ζ m l p M₁ neck sep σ ε hh hBound hε hε_F2' hσ hm hl
    hmc hlc hmLog hlLog hp hM₁ hpB hMB hi hShape hJet hExt hJetEx hSep hPair'
  refine ⟨hEnvJ, fun x y hd => ?_⟩
  simpa only [localScale, kappa, alphaStar, omega] using hEnvH x y (hd.trans (by norm_num))

/-- Assembles the F.2 envelopes and F.4 closure/forcing-envelope estimates on `[0, tb]`. -/
theorem f2_and_f4_closure_on_prefix
    {L₁ ε tb S_per a b' r c Bd cLambda CLambda bEnd BEnd ηp stage dStar CF
      s κ b d ζc V B K Cσ ε_F2 C₄ D_chart P_chart N_chart C₅ CR0 ΨR Ce : ℝ}
    (hL₁ : 0 < L₁) (hε : 0 < ε) (hε_F2 : ε ≤ ε_F2) (htb : 0 ≤ tb)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hBd : 0 ≤ Bd) (hCLambda : 0 < CLambda)
    (hStage : stage ≤ Similarity.chiMin deltaZero * c / 4)
    (hζc : 0 < ζc) (hK : 0 ≤ K) (hCσ : 1 ≤ Cσ) (hC₄ : 0 ≤ C₄)
    (hs : 23 / 2 < s) (hCF_nn : 0 ≤ CF)
    (hS_pos : 0 < S_per) (hb_gap : b' - a < S_per / 4) (hr : 0 < r) (hrS : r < S_per / 8)
    (hηp_le : ηp ≤ 3 * weight / 20)
    (hShapeChart : ∀ (h X ζ : ℝ → ℝ) (neck : Set ℝ) (m l : ℝ),
      ProvisionalNeckChart deltaZero two_lt_deltaZero ζc xStarTarget V m l h X ζ neck →
      Nonempty (AppF.Lemma02ChartBridge.NeckShapeChart deltaZero two_lt_deltaZero D_chart m l h X ζ neck))
    (hNeckEst : ∀ (h X ζ : ℝ → ℝ) (neck : Set ℝ) (m l : ℝ),
      ContDiff ℝ 4 h → 0 < m → 0 < l →
      AppF.Lemma02ChartBridge.NeckShapeChart deltaZero two_lt_deltaZero D_chart m l h X ζ neck →
      (∀ z ∈ neck, 0 < X z ∧ h z = m * X z ∧ X z ^ deltaZero ≤ P_chart * Real.sqrt (1 + (ζ z) ^ 2)) ∧
      (∀ z ∈ neck, ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        |jet h j z| ≤ N_chart * (h z ^ 3 / (l * Real.sqrt (1 + (ζ z) ^ 2))) ^ j))
    (hF2 : ∀ (h X ζ m l p M₁ : ℝ → ℝ) (neck : Set ℝ) (sep : ℝ → ℝ → ℝ) (σ ε' : ℝ),
      let w := fun z => localScale Cσ ε' (h z)
      ContDiff ℝ 1 h → (∀ z, 0 < h z ∧ h z ≤ c + Bd * L₁ / 2 + 1) →
      0 < ε' → ε' ≤ ε_F2 → 0 ≤ σ →
      (∀ t ∈ Icc 0 σ, 0 < m t) → (∀ t ∈ Icc 0 σ, 0 < l t) →
      ContinuousOn m (Icc 0 σ) → ContinuousOn l (Icc 0 σ) →
      (∀ t ∈ Ioo 0 σ, HasDerivAt (fun u => Real.log (m u)) (-(qOfDelta deltaZero - 1) - p t) t) →
      (∀ t ∈ Ioo 0 σ, HasDerivAt (fun u => Real.log (l u))
        (-(deltaZero * (qOfDelta deltaZero - 1)) - p t - M₁ t) t) →
      IntervalIntegrable p volume 0 σ → IntervalIntegrable M₁ volume 0 σ →
      (∫ t in (0 : ℝ)..σ, |p t|) ≤ 3 / 20 →
      (∫ t in (0 : ℝ)..σ, |M₁ t|) ≤ 1 / 2 →
      (cLambda * ε' ≤ m 0 ^ deltaZero / l 0 ∧ m 0 ^ deltaZero / l 0 ≤ CLambda * ε') →
      (∀ z ∈ neck, 0 < X z ∧ h z = m σ * X z ∧ X z ^ deltaZero ≤ P_chart * Real.sqrt (1 + (ζ z) ^ 2)) →
      (∀ z ∈ neck, ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        |jet h j z| ≤ N_chart * (h z ^ 3 / (l σ * Real.sqrt (1 + (ζ z) ^ 2))) ^ j) →
      (∀ z ∉ neck, c ≤ h z) →
      (∀ z ∉ neck, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |jet h j z| ≤ 2 * B * ε' ^ j) →
      (∀ x y, 0 ≤ sep x y ∧ sep x y ≤ AppF.Lemma02.labelLength h x y) →
      (∀ x y, |jet h 4 x - jet h 4 y| ≤
        2 * K * ε' ^ kappa * ((h x + h y) / 2) ^ (4 * omega - deltaZero * alphaStar) *
          (sep x y) ^ alphaStar) →
      (∀ z, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |jet h j z| ≤ (w z) ^ j) ∧
      (∀ x y, naturalDistance h x y ≤ 1 → |jet h 4 x - jet h 4 y| ≤
        C₄ * (w x) ^ kappa * (naturalDistance h x y) ^ alphaStar))
    (hF4_concl : ∀ {L : ℝ} (hL : 0 < L),
      letI : Fact (0 < L) := ⟨hL⟩
      ∀ (S : AppF.Lemma04Statement.Setting L Bd C₄ Cσ),
        S.ε ≤ ε → AppF.Lemma04Statement.conclusion C₅ CR0 ΨR Ce S)
    [Fact (0 < L₁ / ε)]
    (f : PositiveInitialNeckClass (L₁ / ε) s c κ (-(L₁ / ε / 2)) (-b) (-d) d b (L₁ / ε / 2))
    (e : ℝ ≃o ℝ)
    (hInit : InitialBounds (L₁ := L₁) (modelScalarParameters _ weight_le)
      f e ε Bd CF cLambda CLambda bEnd BEnd ηp stage dStar)
    {T : WithTop ℝ} {h : ℝ → AddCircle (L₁ / ε) → ℝ} {u' : ℝ → Velocity (L₁ / ε)}
    {π : ℝ → Pressure (L₁ / ε)} {A_red Z : ℝ → ℝ → ℝ}
    (hEv : Evolution T (fun z => f.val.val.continuousProfile z) h u' π)
    (hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u' π A_red Z)
    (htb_life : tb ∈ lifespan T) (hS : S_per = volumePeriod h 0)
    {origin : ℝ} (center : ℝ → ℝ)
    (hSmallκ : (Prop01ChartBridge.physicalChart T h u' π Z center S_per a b' r c ε CF).εM ≤ 2 * gammaC / 2)
    (hInitNeck : Prop01Bootstrap.IsInitialSublevelNeck (labelHeight h Z 0) c origin S_per a b')
    (hmC_life : ContinuousOn (minimumHeight h Z center) (lifespan T))
    (hmPos_life : ∀ t ∈ lifespan T, 0 < minimumHeight h Z center t)
    (hm_eq : ∀ t ∈ Icc 0 tb, minimumHeight h Z center t = labelHeight h Z t (center t))
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t))
    (hE_jets : AppF.JointSpatialJets 8 (fun t : Icc (0 : ℝ) tb => labelError 1 1 h u' π Z t))
    (hG_jets : AppF.JointSpatialJets 10 (fun t : lifespan T => liftCircle (L₁ / ε) (h t)))
    (hTc_cont : ContinuousOn (tension 1 1 h u' π) (Icc 0 tb))
    (hPos : ∀ t ∈ Icc 0 tb, ∀ x : ℝ, 0 < labelHeight h Z t x)
    (hMin : ∀ t ∈ Icc 0 tb, ∀ x : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t x)
    (hReg : RegularNeck (Icc 0 tb) (labelHeight h Z) center a b')
    (hReg_col : RegularNeck (Icc 0 tb) (labelHeight h Z) center (a - r) (b' + r))
    (hHeightTime : ∀ (n : ℕ), n ≤ 8 → ∀ a₀ b₀ : ℝ, a₀ ≤ b₀ →
      let H := labelHeight h Z
      let Ht (t s : ℝ) := (1 / 6 : ℝ) *
        (1 - (tension 1 1 h u' π t - labelError 1 1 h u' π Z t s) / H t s)
      ∃ f g : ℝ → C(Icc a₀ b₀, ℝ),
        ContinuousOn f (lifespan T) ∧ ContinuousOn g (lifespan T) ∧
        (∀ t ∈ lifespan T, ∀ s : Icc a₀ b₀,
          f t s = iteratedDeriv n (H t) s ∧ g t s = iteratedDeriv n (Ht t) s) ∧
        ∀ t ∈ lifespan T, HasDerivWithinAt f (g t) (lifespan T) t)
    (hBounds : ∀ t ∈ Icc 0 tb,
      let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
      let P := targets ηp phys.εM phys.Lb ζc V xStarTarget ε B K
      let C := physicalFields hRed P two_lt_deltaZero a b' center
      Bounds (· ≤ ·) P C.toFields t)
    (hM_deriv : ∀ t ∈ Ioo 0 tb,
      HasDerivAt (fun r => labelHeight h Z r (center r))
        ((1 - (tension 1 1 h u' π t - labelError 1 1 h u' π Z t (center t)) /
          labelHeight h Z t (center t)) / 6) t) :
    (∀ t ∈ Icc 0 tb,
      (∀ z : ℝ, ∀ j ∈ Icc (1 : ℕ) 4,
        |jet (liftCircle (L₁ / ε) (h t)) j z| ≤ localScale Cσ ε (liftCircle (L₁ / ε) (h t) z) ^ j) ∧
      (∀ x y : ℝ, naturalDistance (liftCircle (L₁ / ε) (h t)) x y ≤ 1 →
        |jet (liftCircle (L₁ / ε) (h t)) 4 x - jet (liftCircle (L₁ / ε) (h t)) 4 y| ≤
          C₄ * localScale Cσ ε (liftCircle (L₁ / ε) (h t) x) ^ kappa *
            naturalDistance (liftCircle (L₁ / ε) (h t)) x y ^ alphaStar)) ∧
    (∀ t ∈ Icc 0 tb,
      (∀ x : ℝ, 0 < tension 1 1 h u' π t / labelHeight h Z t x ∧
        tension 1 1 h u' π t / labelHeight h Z t x < 3 / 2) ∧
      (1 ≤ tension 1 1 h u' π t / minimumHeight h Z center t ∧
        tension 1 1 h u' π t / minimumHeight h Z center t < 3 / 2) ∧
      (∀ x : ℝ, labelHeight h Z t x ≤ c + Bd * L₁ / 2 + 1) ∧
      (∀ x : ℝ, (x : AddCircle S_per) ∉ ((fun s : ℝ => (s : AddCircle S_per)) '' Icc a b') →
        c + (5 / 48 : ℝ) * t ≤ labelHeight h Z t x)) ∧
    AntitoneOn (minimumHeight h Z center) (Icc 0 tb) ∧
    ∀ t ∈ Icc 0 tb,
      ClosureEstimates C₅ CR0 ΨR Cσ ε (tension 1 1 h u' π t) (labelHeight h Z t)
        (labelError 1 1 h u' π Z t) (labelRemainder h u' π Z t) (fun j => labelJet h Z t j) ∧
      ForcingEnvelope Ce Cσ ε (labelHeight h Z t) (labelError 1 1 h u' π Z t) ∧
      RemainderHolder ΨR Cσ ε (liftCircle (L₁ / ε) (h t)) (labelHeight h Z t)
        (labelRemainder h u' π Z t) (fun s => Z s t) := by
  let _ := hCLambda
  let _ := hK
  let _ := hCσ
  let _ := hC₄
  let L := L₁ / ε
  have hL_pos : 0 < L := div_pos hL₁ hε
  let H := labelHeight h Z
  let E := labelError 1 1 h u' π Z
  let Tc := tension 1 1 h u' π
  let m := minimumHeight h Z center
  let ℓ := curvatureLength deltaZero two_lt_deltaZero H center m
  let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
  let P := targets ηp phys.εM phys.Lb ζc V xStarTarget ε B K
  let C := physicalFields hRed P two_lt_deltaZero a b' center
  have hS_pos_per : 0 < volumePeriod h 0 := hS ▸ hS_pos
  have h0_life : (0 : ℝ) ∈ lifespan T := ⟨le_rfl, (WithTop.coe_le_coe.mpr htb).trans_lt htb_life.2⟩
  have h0_Icc : (0 : ℝ) ∈ Icc 0 tb := ⟨le_rfl, htb⟩
  have hEv0 : h 0 = f.val.val.continuousProfile := hEv.initial
  have hCol := collar_neck_identities htb hS_pos hb_gap hr hrS hH_jets hPos hMin hm_eq hReg hReg_col
  have hScalePkg := neck_scale_bounds_on_prefix hL₁ hε htb hc hs hCF_nn hS_pos hb_gap hr hrS
    hηp_le f e hInit hRed hEv0 htb_life hS center hSmallκ hInitNeck hmC_life hmPos_life hm_eq
    hH_jets hE_jets hTc_cont hPos hMin hReg hReg_col hHeightTime hBounds
  have hPref := hScalePkg.2.2.2.2.2.1
  have hEpsM_le : phys.εM ≤ 2 * gammaC / 2 := hSmallκ
  have hClock := inverseMinimumClock_deriv_on_prefix htb_life hmC_life hmPos_life
  have hInitSlope : ∀ z : ℝ, |deriv (liftCircle L (h 0)) z| ≤ Bd * ε := fun z => by
    have hj1 := hInit.jets.2 1 (by decide) (by decide) z
    have h0_exp : AppF.Prop01Model.initialJetExponent (9 / 2) 1 = (1 : ℝ) := by
      simp only [AppF.Prop01Model.initialJetExponent, ite_eq_left (by decide : 1 ≤ 5), Nat.cast_one]
    rw [h0_exp, Real.rpow_one] at hj1
    have hPos0 : 0 ≤ f.val.val.continuousProfile (z : AddCircle L) :=
      (f.property (z : AddCircle L)).le
    have hEnv_le : envelope ε (3 - deltaZero) (liftCircle L f.val.val.continuousProfile z) ≤ ε := by
      unfold envelope
      have hω : 0 ≤ 3 - deltaZero := by linarith only [deltaZero_bounds.2]
      have hMin1 : min 1 (liftCircle L f.val.val.continuousProfile z) ^ (3 - deltaZero) ≤ 1 := by
        calc min 1 (liftCircle L f.val.val.continuousProfile z) ^ (3 - deltaZero)
            ≤ (1 : ℝ) ^ (3 - deltaZero) := Real.rpow_le_rpow
              (le_min zero_le_one hPos0) (min_le_left _ _) hω
          _ = 1 := Real.one_rpow _
      calc ε * min 1 (liftCircle L f.val.val.continuousProfile z) ^ (3 - deltaZero)
          ≤ ε * 1 := mul_le_mul_of_nonneg_left hMin1 hε.le
        _ = ε := mul_one _
    have hJet1 : |deriv (liftCircle L (h 0)) z| =
        |AppF.Prop01Model.scaledEulerianJet (liftCircle L f.val.val.continuousProfile) 1 z| := by
      rw [hEv0, AppF.Prop01Model.scaledEulerianJet, Nat.sub_self, pow_zero, one_mul, iteratedDeriv_one]
    rw [hJet1]
    exact hj1.le.trans (mul_le_mul_of_nonneg_left hEnv_le hBd)
  have hOuter₀ : ∀ z : ℝ, liftCircle L (h 0) z < c + Bd * L₁ / 2 + 1 := fun z => by
    rw [hEv0]
    exact hInit.outer_height z
  have hm₀_lt : H 0 (center 0) < stage := by
    obtain ⟨_, _, _, _, _, _, hm0_eq, _, _, _, _⟩ :=
      S08.Prop01ChartBridge.initial_neck_alignment_uncond f hs hRed hEv0 h0_life (hS ▸ hInitNeck)
        (hReg.interior 0 h0_Icc) (hReg.uniqueMinimum 0 h0_Icc)
    dsimp only [H]
    rw [hm0_eq]
    exact hInit.stage_height
  have hHc : ∀ s' : ℝ, ContinuousOn (fun t => H t s') (Icc 0 tb) := fun s' =>
    continuousOn_iff_continuous_domRestrict.mpr
      (hH_jets.continuous.comp (continuous_id.prodMk continuous_const))
  have hHd : ∀ s' : ℝ, ∀ t ∈ Icc 0 tb,
      HasDerivWithinAt (fun r => H r s')
        ((1 / 6 : ℝ) * (1 - (Tc t - E t s') / H t s')) (Icc 0 tb) t := by
    intro s' t ht
    obtain ⟨φ, ψ, _, _, hEq, hDeriv⟩ := hHeightTime 0 (Nat.zero_le 8) s' s' le_rfl
    let s₀ : Icc s' s' := ⟨s', le_rfl, le_rfl⟩
    have ht_life : t ∈ lifespan T := ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt htb_life.2⟩
    have hSub : Icc 0 tb ⊆ lifespan T := fun _ hr =>
      ⟨hr.1, (WithTop.coe_le_coe.mpr hr.2).trans_lt htb_life.2⟩
    let eval : C(Icc s' s', ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ s₀
    have hEval : HasDerivWithinAt (fun r => eval (φ r)) (eval (ψ t)) (Icc 0 tb) t :=
      eval.hasFDerivAt.comp_hasDerivWithinAt t ((hDeriv t ht_life).mono hSub)
    have hPhi_eq : EqOn (fun r => H r s') (fun r => eval (φ r)) (Icc 0 tb) := fun r hr => by
      have hr_life := hSub hr
      change H r s' = (φ r) s₀
      simpa only [iteratedDeriv_zero] using (hEq r hr_life s₀).1.symm
    have hPsi_eq : eval (ψ t) = (1 / 6 : ℝ) * (1 - (Tc t - E t s') / H t s') := by
      change (ψ t) s₀ = _
      simpa only [iteratedDeriv_zero] using (hEq t ht_life s₀).2
    rw [hPsi_eq] at hEval
    exact hEval.congr hPhi_eq (hPhi_eq ht)
  have hProv : ∀ t ∈ Icc 0 tb,
      |(Tc t - E t (center t)) / H t (center t) - qOfDelta deltaZero| ≤ 3 / 200 ∧
      ∀ s' : ℝ, |E t s' / H t s'| ≤ 3 / 200 := by
    intro t ht
    have ht_life : t ∈ lifespan T := ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt htb_life.2⟩
    have hBt := hBounds t ht
    have hσ_nn : 0 ≤ C.toFields.σ t := sigma_nonneg_on_prefix htb_life hEv.positive ht
    have hηp_small : ηp ≤ 3 / 200 := hηp_le.trans (by linarith [weight_spec.2.1])
    have hp1 : |C.toFields.p t| ≤ ηp * Real.exp (-weight * C.toFields.σ t) := hBt.1.1
    have hηp_nn : 0 ≤ ηp :=
      nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hp1) (Real.exp_pos _)
    have hp2 : ηp * Real.exp (-weight * C.toFields.σ t) ≤ ηp :=
      mul_le_of_le_one_right hηp_nn
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [weight_spec.1]) hσ_nn))
    refine ⟨?_, fun s' => ?_⟩
    · change |C.toFields.p t| ≤ 3 / 200
      exact hp1.trans (hp2.trans hηp_small)
    · have he := hBt.1.2.1 (s' : AddCircle (volumePeriod h 0)) (mem_univ _)
      change |C.toFields.e t (s' : AddCircle (volumePeriod h 0))| ≤ 3 / 200 at he
      simpa only [C, physicalFields, P, AppF.Lemma05BootstrapPeriod.circleField_coe _ _ ht_life,
        H, E] using he
  have hGlob := S08.Prop01ChartBridge.global_minimum_tension_height_cap hL₁ hε rfl hc hc₁ hBd
    hStage hRed htb_life hEv.positive
    (liftCircle_periodic (h 0))
    ((hG_jets.slices ⟨0, h0_life⟩).differentiable (by norm_num))
    hInitSlope hOuter₀ hS_pos_per (hS ▸ hInitNeck) hm₀_lt hReg hCol.2.1
    (fun t ht => (hM_deriv t ht).congr_deriv (by ring))
    hHc hHd hProv
  have hAnti : AntitoneOn m (Icc 0 tb) := fun x hx y hy hxy => by
    dsimp only [m]
    rw [hm_eq x hx, hm_eq y hy]
    exact hGlob.1 hx hy hxy
  have hEnv : ∀ t ∈ Icc 0 tb,
      (∀ z : ℝ, ∀ j ∈ Icc (1 : ℕ) 4,
        |jet (liftCircle L (h t)) j z| ≤ localScale Cσ ε (liftCircle L (h t) z) ^ j) ∧
      (∀ x y : ℝ, naturalDistance (liftCircle L (h t)) x y ≤ 1 →
        |jet (liftCircle L (h t)) 4 x - jet (liftCircle L (h t)) 4 y| ≤
          C₄ * localScale Cσ ε (liftCircle L (h t) x) ^ kappa *
            naturalDistance (liftCircle L (h t)) x y ^ alphaStar) := by
    intro t ht
    have ht_life : t ∈ lifespan T := ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt htb_life.2⟩
    let σt := logarithmicTime m t
    have hσt_mem : σt ∈ Icc 0 (logarithmicTime m tb) := by
      have hClock_t : C.toFields.σ t = σt := rfl
      rw [← hClock_t]
      exact hClock.2.2.2.1 ht
    have hσt_nn : 0 ≤ σt := hσt_mem.1
    have hSub : Icc 0 σt ⊆ Icc 0 (logarithmicTime m tb) := Icc_subset_Icc_right hσt_mem.2
    have hm_t : m t = phys.m σt := (congrArg m (hClock.2.2.2.2.2.1 t ht)).symm
    have hℓ_t : ℓ t = phys.l σt := (congrArg ℓ (hClock.2.2.2.2.2.1 t ht)).symm
    let g := liftCircle L (h t)
    have hg_cd : ContDiff ℝ 10 g := hG_jets.slices ⟨t, ht_life⟩
    have hg_cd4 : ContDiff ℝ 4 g := hg_cd.of_le (by norm_num)
    have hg_cd1 : ContDiff ℝ 1 g := hg_cd.of_le (by norm_num)
    let neck₁ := (fun s' => Z s' t) '' Icc a b'
    let neck_per : Set ℝ := {z : ℝ | (A_red z t : AddCircle S_per) ∈
      (fun x : ℝ => (x : AddCircle S_per)) '' Icc a b'}
    let X₀ : ℝ → ℝ := fun z => g z / m t
    let ζ₀ : ℝ → ℝ := fun z => (A_red z t - center t) / ℓ t
    have hU := provisionalNeckChart_at_slice hL₁ hε htb hS_pos hb_gap hr hrS hζc hRed htb_life
      center hm_eq hH_jets hPos hMin hReg hReg_col ht (hBounds t ht)
    obtain ⟨C_chart⟩ := hShapeChart g X₀ ζ₀ neck₁ (m t) (ℓ t) hU
    obtain ⟨hShape₁, hJet₁⟩ := hNeckEst g X₀ ζ₀ neck₁ (m t) (ℓ t)
      hg_cd4 (hCol.2.2.2.1 t ht).1 (hCol.2.2.2.1 t ht).2 C_chart
    let X_per : ℝ → ℝ := fun z => g z / phys.m σt
    let ζ_per : ℝ → ℝ := fun z => (toIcoMod hS_pos a (A_red z t) - center t) / phys.l σt
    have hBase_map : ∀ z ∈ neck_per,
        let s_base := toIcoMod hS_pos a (A_red z t)
        s_base ∈ Icc a b' ∧
          ∃ k : ℤ, z = Z s_base t + k • L ∧ g z = g (Z s_base t) ∧
            ∀ j : ℕ, jet g j z = jet g j (Z s_base t) := by
      rintro z ⟨s_wt, hs, hEqS⟩
      let s_base := toIcoMod hS_pos a (A_red z t)
      let k := toIcoDiv hS_pos a (A_red z t)
      have hDiv : s_base + k • S_per = A_red z t :=
        toIcoMod_add_toIcoDiv_zsmul hS_pos a (A_red z t)
      have hs_base_mem : s_base ∈ Ico a (a + S_per) := toIcoMod_mem_Ico hS_pos a (A_red z t)
      have hMod_eq : s_base = s_wt := by
        obtain ⟨m_int, hm_int⟩ := QuotientAddGroup.eq.mp hEqS.symm
        have hm' : -A_red z t + s_wt = m_int • S_per := hm_int.symm
        have hDiff : s_base - s_wt = (-(k + m_int)) • S_per := by
          simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_add] at hm' hDiv ⊢
          linarith only [hm', hDiv]
        have hDiff_abs : |s_base - s_wt| < S_per := abs_lt.mpr
          ⟨by linarith only [hs_base_mem.1, hs.2, hb_gap, hS_pos],
           by linarith only [hs_base_mem.2, hs.1]⟩
        have hZero : -(k + m_int) = 0 := by
          by_contra hne
          have hGe : (1 : ℝ) ≤ |((-(k + m_int) : ℤ) : ℝ)| := by
            exact_mod_cast Int.one_le_abs hne
          rw [hDiff, zsmul_eq_mul, abs_mul, abs_of_pos hS_pos] at hDiff_abs
          nlinarith only [hGe, hDiff_abs, hS_pos]
        rw [hZero, zero_zsmul] at hDiff
        linarith only [hDiff]
      refine ⟨by change s_base ∈ Icc a b'; rw [hMod_eq]; exact hs, ?_⟩
      have hz_eq : z = Z s_base t + k • L := by
        calc z = Z (A_red z t) t := (hRed.inverseLeft z t ht_life).symm
          _ = Z (s_base + k • volumePeriod h 0) t := by rw [← hS, hDiv]
          _ = Z s_base t + k • L := zsmul_period_add hRed ht_life _ k
      refine ⟨k, hz_eq, ?_, fun j => ?_⟩
      · calc g z = g (Z s_base t + k • L) := by rw [hz_eq]
          _ = g (Z s_base t) := (liftCircle_periodic (h t)).zsmul k _
      · calc jet g j z = jet g j (Z s_base t + k • L) := by rw [hz_eq]
          _ = jet g j (Z s_base t) := (periodic_jet (liftCircle_periodic (h t)) j).zsmul k _
    have hShape_per : ∀ z ∈ neck_per,
        0 < X_per z ∧ g z = phys.m σt * X_per z ∧
          X_per z ^ deltaZero ≤ P_chart * Real.sqrt (1 + (ζ_per z) ^ 2) := by
      intro z hz
      obtain ⟨hs_base, _, _, hg_eq, _⟩ := hBase_map z hz
      let zb := Z (toIcoMod hS_pos a (A_red z t)) t
      have hzb : zb ∈ neck₁ := ⟨_, hs_base, rfl⟩
      have hSh := hShape₁ zb hzb
      have hA_zb : A_red zb t = toIcoMod hS_pos a (A_red z t) :=
        hRed.inverseRight _ t ht_life
      have hX_eq : X_per z = X₀ zb := by
        dsimp only [X_per, X₀]
        rw [hg_eq, hm_t]
      have hζ_eq : ζ_per z = ζ₀ zb := by
        dsimp only [ζ_per, ζ₀]
        rw [hA_zb, hℓ_t]
      rw [hX_eq, hζ_eq]
      refine ⟨hSh.1, ?_, hSh.2.2⟩
      rw [hg_eq, ← hm_t]
      exact hSh.2.1
    have hJet_per : ∀ z ∈ neck_per, ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        |jet g j z| ≤ N_chart * (g z ^ 3 / (phys.l σt * Real.sqrt (1 + (ζ_per z) ^ 2))) ^ j := by
      intro z hz j hj1 hj4
      obtain ⟨hs_base, _, _, hg_eq, hj_eq⟩ := hBase_map z hz
      let zb := Z (toIcoMod hS_pos a (A_red z t)) t
      have hzb : zb ∈ neck₁ := ⟨_, hs_base, rfl⟩
      have hJt := hJet₁ zb hzb j hj1 hj4
      have hA_zb : A_red zb t = toIcoMod hS_pos a (A_red z t) :=
        hRed.inverseRight _ t ht_life
      have hζ_eq : ζ_per z = ζ₀ zb := by
        dsimp only [ζ_per, ζ₀]
        rw [hA_zb, hℓ_t]
      rw [hj_eq j, hζ_eq, hg_eq, ← hℓ_t]
      exact hJt
    have hEx_per : ∀ z ∉ neck_per, c ≤ g z := by
      intro z hz
      have hz_per : (A_red z t : AddCircle (volumePeriod h 0)) ∉
          ((fun x : ℝ => (x : AddCircle (volumePeriod h 0))) '' Icc a b') := by
        intro hmem
        apply hz
        change (A_red z t : AddCircle S_per) ∈ (fun x : ℝ => (x : AddCircle S_per)) '' Icc a b'
        rwa [hS]
      have hc_le := hGlob.2.2.1 t ht (A_red z t) hz_per
      have hGz : g z = H t (A_red z t) := by
        change liftCircle L (h t) z = liftCircle L (h t) (Z (A_red z t) t)
        rw [hRed.inverseLeft z t ht_life]
      rw [hGz]
      linarith only [hc_le, mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 48) ht.1]
    have hJetEx_per : ∀ z ∉ neck_per, ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        |jet g j z| ≤ 2 * B * ε ^ j := by
      intro z _ j hj1 hj4
      have hB := (hBounds t ht).2.2.1 j ⟨hj1, hj4⟩ (A_red z t : AddCircle (volumePeriod h 0))
      have ha_eq : C.toFields.a t j (A_red z t : AddCircle (volumePeriod h 0)) = jet g j z := by
        change AppF.Lemma05BootstrapPeriod.circleField
          (fun v => labelJet h Z v j) (fun _ hv => AppF.Lemma05BootstrapPeriod.labelJet_periodic hRed hv j)
          t (A_red z t : AddCircle (volumePeriod h 0)) = jet g j z
        rw [AppF.Lemma05BootstrapPeriod.circleField_coe _ _ ht_life]
        change jet g j (Z (A_red z t) t) = jet g j z
        rw [hRed.inverseLeft z t ht_life]
      rw [ha_eq] at hB
      exact hB
    let sep : ℝ → ℝ → ℝ := fun x y =>
      dist (A_red x t : AddCircle (volumePeriod h 0)) (A_red y t : AddCircle (volumePeriod h 0))
    have hSep_per : ∀ x y : ℝ, 0 ≤ sep x y ∧ sep x y ≤ AppF.Lemma02.labelLength g x y := by
      intro x y
      exact AppF.Lemma02Periodic.labelDistance_bounds hg_cd1.continuous
        (fun z => hRed.labelAxial z t ht_life) x y
    have hPair_per : ∀ x y : ℝ, |jet g 4 x - jet g 4 y| ≤
        2 * K * ε ^ kappa * ((g x + g y) / 2) ^ (4 * omega - deltaZero * alphaStar) *
          (sep x y) ^ alphaStar := by
      intro x y
      have hPosC : ∀ s' : AddCircle (volumePeriod h 0), 0 < C.toFields.H t s' := by
        intro s'
        induction s' using Quotient.inductionOn with
        | _ r' =>
          change 0 < AppF.Lemma05BootstrapPeriod.circleField (labelHeight h Z)
            (fun _ hv => AppF.Lemma05BootstrapPeriod.labelHeight_periodic hRed hv) t
            (r' : AddCircle (volumePeriod h 0))
          rw [AppF.Lemma05BootstrapPeriod.circleField_coe _ _ ht_life]
          exact hPos t ht r'
      have hK_nn : 0 ≤ 2 * K := by linarith only [hK]
      have hPQ := (S08.BootstrapContinuationPair.forall_naturalPairQuotient_le_iff
        (X := AddCircle (volumePeriod h 0)) hε alphaStar_pos hPosC hK_nn).mp
        (hBounds t ht).2.2.2 (A_red x t : AddCircle (volumePeriod h 0)) (A_red y t : AddCircle (volumePeriod h 0))
      have ha_x : C.toFields.a t 4 (A_red x t : AddCircle (volumePeriod h 0)) = jet g 4 x := by
        change AppF.Lemma05BootstrapPeriod.circleField
          (fun v => labelJet h Z v 4) (fun _ hv => AppF.Lemma05BootstrapPeriod.labelJet_periodic hRed hv 4)
          t (A_red x t : AddCircle (volumePeriod h 0)) = jet g 4 x
        rw [AppF.Lemma05BootstrapPeriod.circleField_coe _ _ ht_life]
        change jet g 4 (Z (A_red x t) t) = jet g 4 x
        rw [hRed.inverseLeft x t ht_life]
      have ha_y : C.toFields.a t 4 (A_red y t : AddCircle (volumePeriod h 0)) = jet g 4 y := by
        change AppF.Lemma05BootstrapPeriod.circleField
          (fun v => labelJet h Z v 4) (fun _ hv => AppF.Lemma05BootstrapPeriod.labelJet_periodic hRed hv 4)
          t (A_red y t : AddCircle (volumePeriod h 0)) = jet g 4 y
        rw [AppF.Lemma05BootstrapPeriod.circleField_coe _ _ ht_life]
        change jet g 4 (Z (A_red y t) t) = jet g 4 y
        rw [hRed.inverseLeft y t ht_life]
      have hH_x : C.toFields.H t (A_red x t : AddCircle (volumePeriod h 0)) = g x := by
        change AppF.Lemma05BootstrapPeriod.circleField (labelHeight h Z)
          (fun _ hv => AppF.Lemma05BootstrapPeriod.labelHeight_periodic hRed hv) t
          (A_red x t : AddCircle (volumePeriod h 0)) = g x
        rw [AppF.Lemma05BootstrapPeriod.circleField_coe _ _ ht_life]
        change liftCircle L (h t) (Z (A_red x t) t) = g x
        rw [hRed.inverseLeft x t ht_life]
      have hH_y : C.toFields.H t (A_red y t : AddCircle (volumePeriod h 0)) = g y := by
        change AppF.Lemma05BootstrapPeriod.circleField (labelHeight h Z)
          (fun _ hv => AppF.Lemma05BootstrapPeriod.labelHeight_periodic hRed hv) t
          (A_red y t : AddCircle (volumePeriod h 0)) = g y
        rw [AppF.Lemma05BootstrapPeriod.circleField_coe _ _ ht_life]
        change liftCircle L (h t) (Z (A_red y t) t) = g y
        rw [hRed.inverseLeft y t ht_life]
      rw [ha_x, ha_y, hH_x, hH_y] at hPQ
      refine hPQ.trans_eq ?_
      change 2 * K * AppE.Lemma01PairQuotient.pairScale ε (9 / 2)
          (4 * (3 - deltaZero) - deltaZero / 2) (1 / 2) (g x) (g y) (sep x y) =
        2 * K * ε ^ kappa * ((g x + g y) / 2) ^ (4 * omega - deltaZero * alphaStar) *
          (sep x y) ^ alphaStar
      have hPairExp : 4 * (3 - deltaZero) - deltaZero / 2 = 4 * omega - deltaZero * alphaStar := by
        change 4 * (3 - deltaZero) - deltaZero / 2 = 4 * (3 - deltaZero) - deltaZero * (1 / 2)
        ring
      have hK9 : kappa = (9 / 2 : ℝ) := by unfold kappa alphaStar; norm_num
      have hAeq : alphaStar = (1 / 2 : ℝ) := rfl
      rw [hPairExp, ← hK9, ← hAeq]
      dsimp only [AppE.Lemma01PairQuotient.pairScale]
      ring
    have hg_bd : ∀ z : ℝ, 0 < g z ∧ g z ≤ c + Bd * L₁ / 2 + 1 := fun z => by
      have hGz : g z = H t (A_red z t) := by
        change liftCircle L (h t) z = liftCircle L (h t) (Z (A_red z t) t)
        rw [hRed.inverseLeft z t ht_life]
      rw [hGz]
      exact ⟨hPos t ht (A_red z t), hGlob.2.2.2 t ht (A_red z t)⟩
    have hm_u_pos : ∀ u ∈ Icc 0 σt, 0 < phys.m u := fun u hu =>
      (hCol.2.2.2.1 _ (hClock.2.2.2.2.1 (hSub hu))).1
    have hl_u_pos : ∀ u ∈ Icc 0 σt, 0 < phys.l u := fun u hu =>
      (hCol.2.2.2.1 _ (hClock.2.2.2.2.1 (hSub hu))).2
    have hTension : (∫ u in (0 : ℝ)..σt, |phys.tension u|) ≤ 3 / 20 :=
      BootstrapNeckDecay.integral_abs_tension_le_three_twentieths hσt_nn weight_spec.1
        hηp_le (hPref.tension_continuous.mono hSub) (fun u hu => hPref.tension_bound u (hSub hu))
    have hκT : 0 < 2 * gammaC := mul_pos (by norm_num) gammaC_pos
    have hMod : (∫ u in (0 : ℝ)..σt, |phys.M₁ u|) ≤ 1 / 2 :=
      (hPref.modulation_integral_bound σt hσt_mem).trans ((div_le_iff₀ hκT).2 (by linarith only [hEpsM_le]))
    have hmLog (u : ℝ) (hu : u ∈ Ioo 0 σt) :
        HasDerivAt (fun w => Real.log (phys.m w)) (-(qOfDelta deltaZero - 1) - phys.tension u) u := by
      have hu' : u ∈ Ioo 0 (logarithmicTime m tb) := ⟨hu.1, hu.2.trans_le hσt_mem.2⟩
      have hm₀ := hm_u_pos u ⟨hu.1.le, hu.2.le⟩
      exact ((hPref.mass_law u hu').log hm₀.ne').congr_deriv (mul_div_cancel_right₀ _ hm₀.ne')
    have hlLog (u : ℝ) (hu : u ∈ Ioo 0 σt) :
        HasDerivAt (fun w => Real.log (phys.l w))
          (-(deltaZero * (qOfDelta deltaZero - 1)) - phys.tension u - phys.M₁ u) u := by
      have hu' : u ∈ Ioo 0 (logarithmicTime m tb) := ⟨hu.1, hu.2.trans_le hσt_mem.2⟩
      have hl₀ := hl_u_pos u ⟨hu.1.le, hu.2.le⟩
      exact ((hPref.scale_law u hu').log hl₀.ne').congr_deriv (mul_div_cancel_right₀ _ hl₀.ne')
    have hInit_scale : cLambda * ε ≤ phys.m 0 ^ deltaZero / phys.l 0 ∧
        phys.m 0 ^ deltaZero / phys.l 0 ≤ CLambda * ε := by
      have hτ0 : inverseMinimumClock T m 0 = 0 := hClock.2.2.2.2.2.2.2.1
      obtain ⟨_, _, _, _, _, _, hm0_eq, hl0_eq, _, _, _⟩ :=
        S08.Prop01ChartBridge.initial_neck_alignment_uncond f hs hRed hEv0 h0_life (hS ▸ hInitNeck)
          (hReg.interior 0 h0_Icc) (hReg.uniqueMinimum 0 h0_Icc)
      have hm0 : phys.m 0 = f.val.minHeight := by
        change minimumHeight h Z center (inverseMinimumClock T m 0) = _
        rw [hτ0, hm_eq 0 h0_Icc, hm0_eq]
      have hl0 : phys.l 0 = f.val.curvatureScale deltaZero two_lt_deltaZero := by
        change ℓ (inverseMinimumClock T m 0) = _
        rw [hτ0]
        exact hl0_eq
      rw [hm0, hl0]
      exact ⟨hInit.inverse_scale.1.le, hInit.inverse_scale.2.le⟩
    obtain ⟨hEnvJ, hEnvH⟩ := hF2 g X_per ζ_per phys.m phys.l phys.tension phys.M₁ neck_per sep σt ε
      hg_cd1 hg_bd hε hε_F2 hσt_nn hm_u_pos hl_u_pos
      (hPref.mass_continuous.mono hSub) (hPref.scale_continuous.mono hSub)
      hmLog hlLog ((hPref.tension_continuous.mono hSub).intervalIntegrable_of_Icc hσt_nn)
      ((hPref.modulation_continuous.mono hSub).intervalIntegrable_of_Icc hσt_nn)
      hTension hMod hInit_scale hShape_per hJet_per hEx_per hJetEx_per hSep_per hPair_per
    exact ⟨fun z j hj => hEnvJ z j hj.1 hj.2, hEnvH⟩
  have hTensWrap : ∀ t ∈ Icc 0 tb,
      (∀ x : ℝ, 0 < tension 1 1 h u' π t / labelHeight h Z t x ∧
        tension 1 1 h u' π t / labelHeight h Z t x < 3 / 2) ∧
      (1 ≤ tension 1 1 h u' π t / minimumHeight h Z center t ∧
        tension 1 1 h u' π t / minimumHeight h Z center t < 3 / 2) ∧
      (∀ x : ℝ, labelHeight h Z t x ≤ c + Bd * L₁ / 2 + 1) ∧
      (∀ x : ℝ, (x : AddCircle S_per) ∉ ((fun s : ℝ => (s : AddCircle S_per)) '' Icc a b') →
        c + (5 / 48 : ℝ) * t ≤ labelHeight h Z t x) := fun t ht => by
    have hGt := hGlob.2.1 t ht
    refine ⟨hGt.2.2.2, ?_, hGlob.2.2.2 t ht, fun x hx => ?_⟩
    · rw [hm_eq t ht]
      exact ⟨hGt.2.1, hGt.2.2.1⟩
    · have hx' : (x : AddCircle (volumePeriod h 0)) ∉
          ((fun s : ℝ => (s : AddCircle (volumePeriod h 0))) '' Icc a b') := by
        intro hmem
        apply hx
        rwa [hS]
      exact hGlob.2.2.1 t ht x hx'
  have h10 : (10 : ℝ) + 3 / 2 < s := by linarith only [hs]
  let h₀₁₀ : LittleHolder L 10 alphaStar := f.val.val.littleHolder 10 alphaStar h10 alphaStar_pos.le alphaStar_lt_one.le
  have hInitSmooth : ContDiff ℝ 11 (liftCircle L (h 0)) := by
    rw [hEv0]
    exact f.val.val.contDiff_continuousProfile_lift 11 (by push_cast; linarith only [hs])
  let S_F4 : AppF.Lemma04Statement.Setting L Bd C₄ Cσ :=
    { tb := tb
      ε := ε
      hε := hε
      T := T
      tb_mem := htb_life
      h₀ := h₀₁₀
      h := h
      u := u'
      π := π
      A := A_red
      Z := Z
      initial := hEv0
      initial_smooth := hInitSmooth
      positive := hEv.positive
      regularity := hEv.regularity
      stokes := hEv.stokes
      kinematic := hEv.kinematic
      hRed := hRed
      tension_ratio := fun t ht z => by
        have hT := (hTensWrap t ht).1 (A_red z t)
        have hGz : liftCircle L (h t) z = labelHeight h Z t (A_red z t) := by
          change liftCircle L (h t) z = liftCircle L (h t) (Z (A_red z t) t)
          rw [hRed.inverseLeft z t ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt htb_life.2⟩]
        rwa [hGz]
      error_small := fun t ht z => by
        have hErr := (hProv t ht).2 (A_red z t)
        have hGz : liftCircle L (h t) z = labelHeight h Z t (A_red z t) := by
          change liftCircle L (h t) z = liftCircle L (h t) (Z (A_red z t) t)
          rw [hRed.inverseLeft z t ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt htb_life.2⟩]
        have hEz : sectionError 1 1 h u' π z t = labelError 1 1 h u' π Z t (A_red z t) := by
          change sectionError 1 1 h u' π z t = sectionError 1 1 h u' π (Z (A_red z t) t) t
          rw [hRed.inverseLeft z t ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt htb_life.2⟩]
        rwa [hGz, hEz]
      envelope_jets := fun t ht => (hEnv t ht).1
      envelope_holder := fun t ht => (hEnv t ht).2
      initial_jets := fun z j hj => by
        have hj1 : 1 ≤ j := by exact Nat.le_trans (by decide) hj.1
        have hJ := (hInit.jets.2 j hj1 hj.2 z).le
        rw [hEv0]
        change |jet (liftCircle L f.val.val.continuousProfile) j z| ≤
          Bd * envelope ε omega (liftCircle L f.val.val.continuousProfile z) ^
            (if j ≤ 5 then (j : ℝ) else kappa)
        have hK9 : kappa = (9 / 2 : ℝ) := by unfold kappa alphaStar; norm_num
        rw [hK9]
        exact hJ }
  exact ⟨hEnv, hTensWrap, hAnti, hF4_concl hL_pos S_F4 le_rfl⟩

/-- Uniform `O(λ^{1/2})` core forcing bound on `Icc (-1/16) (1/16)` deduced from
`S06.Prop01.Hypotheses` (`B_s06`), `ClosureEstimates`, and scale/neck bounds. -/
theorem core_forcing_uniform_of_s06
    {L₁ ε tb S_per a b' r c CF C₅ CR0 ΨR Cσ cLowEff B_s06 K_core : ℝ}
    (hL₁ : 0 < L₁) (hε : 0 ≤ ε) (hL_pos : 0 < L₁ / ε)
    [Fact (0 < L₁ / ε)]
    (htb : 0 ≤ tb) (hS_pos : 0 < S_per) (hb_gap : b' - a < S_per / 4) (hr : 0 < r) (hrS : r < S_per / 8)
    (hcLow : 0 < cLowEff)
    {T : WithTop ℝ} {h : ℝ → AddCircle (L₁ / ε) → ℝ} {u' : ℝ → Velocity (L₁ / ε)}
    {π : ℝ → Pressure (L₁ / ε)} {A_red Z : ℝ → ℝ → ℝ}
    (hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u' π A_red Z)
    (htb_life : tb ∈ lifespan T) (center : ℝ → ℝ)
    (hmC_life : ContinuousOn (minimumHeight h Z center) (lifespan T))
    (hmPos_life : ∀ t ∈ lifespan T, 0 < minimumHeight h Z center t)
    (hm_eq : ∀ t ∈ Icc 0 tb, minimumHeight h Z center t = labelHeight h Z t (center t))
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t))
    (hE_jets : AppF.JointSpatialJets 8 (fun t : Icc (0 : ℝ) tb => labelError 1 1 h u' π Z t))
    (hR_jets : AppF.JointSpatialJets 8 (fun t : lifespan T => labelRemainder h u' π Z t))
    (hG_jets : AppF.JointSpatialJets 10 (fun t : lifespan T => liftCircle (L₁ / ε) (h t)))
    (hPos : ∀ t ∈ Icc 0 tb, ∀ x : ℝ, 0 < labelHeight h Z t x)
    (hMin : ∀ t ∈ Icc 0 tb, ∀ x : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t x)
    (hReg : RegularNeck (Icc 0 tb) (labelHeight h Z) center a b')
    (hReg_col : RegularNeck (Icc 0 tb) (labelHeight h Z) center (a - r) (b' + r))
    (hCoreStep : ∀ {L_d ε_d m l cc Tc : ℝ} {h_d : AddCircle L_d → ℝ} {Z_d E_d R_d : ℝ → ℝ}
        {a_d : ℕ → ℝ → ℝ},
      0 < m → 0 < l → m ^ (3 : ℕ) / l ≤ 1 →
      0 ≤ ε_d → Tc / m ∈ Icc 1 2 →
      cLowEff * ε_d ≤ m ^ deltaZero / l →
      ContDiff ℝ 10 (liftCircle L_d h_d) →
      ContDiff ℝ 10 (fun s => liftCircle L_d h_d (Z_d s)) →
      ContDiff ℝ 8 E_d →
      ContDiff ℝ 8 R_d →
      (∀ s : ℝ, 0 < liftCircle L_d h_d (Z_d s)) →
      (∀ s : ℝ, HasDerivAt Z_d ((liftCircle L_d h_d (Z_d s)) ^ 2)⁻¹ s) →
      (∀ s : ℝ, R_d s = E_d s - ((3 * liftCircle L_d h_d (Z_d s) + Tc) * liftCircle L_d h_d (Z_d s) *
        iteratedDeriv 2 (liftCircle L_d h_d) (Z_d s) +
        (liftCircle L_d h_d (Z_d s) - 3 * Tc) * deriv (liftCircle L_d h_d) (Z_d s) ^ 2) / 4) →
      (∀ j ∈ Icc 1 10, ∀ s : ℝ,
        a_d j s = AppF.Prop01Model.scaledEulerianJet (liftCircle L_d h_d) j (Z_d s)) →
      ClosureEstimates C₅ CR0 ΨR Cσ ε_d Tc (fun s => liftCircle L_d h_d (Z_d s)) E_d R_d a_d →
      (∀ ζ ∈ Icc (-1 / 16 : ℝ) (1 / 16),
        1 ≤ liftCircle L_d h_d (Z_d (cc + l * ζ)) / m ∧
        liftCircle L_d h_d (Z_d (cc + l * ζ)) / m ≤ Similarity.profile deltaZero two_lt_deltaZero 1) →
      (∀ j ≤ 4, ∀ ζ ∈ Icc (-1 / 16 : ℝ) (1 / 16),
        |iteratedDeriv j (fun z => liftCircle L_d h_d (Z_d (cc + l * z)) / m) ζ| ≤ B_s06) →
      ∀ j : ℕ, j = 3 ∨ j = 4 → ∀ ζ ∈ Icc (-1 / 16 : ℝ) (1 / 16),
        |iteratedDeriv j (fun z => E_d (cc + l * z) / liftCircle L_d h_d (Z_d (cc + l * z))) ζ| ≤
          K_core * (m ^ (3 : ℕ) / l) ^ (1 / 2 : ℝ))
    (hS06 : ∀ u ∈ Icc 0 (logarithmicTime (minimumHeight h Z center) tb),
      S06.Prop01.Hypotheses (physicalChart T h u' π Z center S_per a b' r c ε CF) u
        B_s06 (1 / 2) (1 / 4) 4)
    (hNeck_le_one : ∀ u ∈ Icc 0 (logarithmicTime (minimumHeight h Z center) tb),
      S06.Prop01.neckParameter (physicalChart T h u' π Z center S_per a b' r c ε CF) u ≤ 1)
    (hScaleLow : ∀ u ∈ Icc 0 (logarithmicTime (minimumHeight h Z center) tb),
      cLowEff * ε ≤
        (physicalChart T h u' π Z center S_per a b' r c ε CF).m u ^ deltaZero /
          (physicalChart T h u' π Z center S_per a b' r c ε CF).l u)
    (hTens_bd : ∀ t ∈ Icc 0 tb,
      1 ≤ tension 1 1 h u' π t / minimumHeight h Z center t ∧
        tension 1 1 h u' π t / minimumHeight h Z center t < 3 / 2)
    (hClos : ∀ t ∈ Icc 0 tb,
      ClosureEstimates C₅ CR0 ΨR Cσ ε (tension 1 1 h u' π t) (labelHeight h Z t)
        (labelError 1 1 h u' π Z t) (labelRemainder h u' π Z t) (fun j => labelJet h Z t j)) :
    let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
    ∀ u ∈ Icc 0 (logarithmicTime (minimumHeight h Z center) tb),
      ∀ j : ℕ, j = 3 ∨ j = 4 → ∀ ζ ∈ Icc (-1 / 16 : ℝ) (1 / 16),
        |iteratedDeriv j (fun z => phys.E u (phys.centre u + phys.l u * z) /
          phys.H u (phys.centre u + phys.l u * z)) ζ| ≤
          K_core * S06.Prop01.neckParameter phys u ^ (1 / 2 : ℝ) := by
  let _ := hL₁
  let _ := hL_pos
  let _ := hcLow
  let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
  let m := minimumHeight h Z center
  let τ := inverseMinimumClock T m
  have hClock := inverseMinimumClock_deriv_on_prefix htb_life hmC_life hmPos_life
  have hCol := collar_neck_identities htb hS_pos hb_gap hr hrS hH_jets hPos hMin hm_eq hReg hReg_col
  dsimp only
  intro u hu j hj ζ hζ
  have ht : τ u ∈ Icc 0 tb := hClock.2.2.2.2.1 hu
  have ht_life : τ u ∈ lifespan T := ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt htb_life.2⟩
  have hFix := hS06 u hu
  have hm_pos : 0 < phys.m u := hFix.mass_pos
  have hl_pos : 0 < phys.l u := hFix.scale_pos
  have hCore_sub_dom : Icc (-1 / 4 : ℝ) (1 / 4) ⊆ phys.domain u := fun y hy =>
    hFix.core_in_domain ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
  have hS_deriv : ∀ y ∈ Icc (-1 / 4 : ℝ) (1 / 4), HasDerivAt (phys.S u) (phys.slope u y) y :=
    fun y hy => hFix.chart_derivative y (hCore_sub_dom hy)
  have hS_cont : ContinuousOn (phys.S u) (Icc (-1 / 4) (1 / 4)) := fun y hy =>
    (hS_deriv y hy).continuousAt.continuousWithinAt
  have hS_strict : StrictMonoOn (phys.S u) (Icc (-1 / 4) (1 / 4)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (-1 / 4) (1 / 4)) hS_cont
    intro y hy
    rw [interior_Icc] at hy
    have hy' : y ∈ Icc (-1 / 4 : ℝ) (1 / 4) := Ioo_subset_Icc_self hy
    rw [(hS_deriv y hy').deriv]
    exact lt_of_lt_of_le (by norm_num) (hFix.chart_slope y (hCore_sub_dom hy')).1
  have hS_lo : phys.S u (-1 / 4) ≤ -1 / 16 := by
    obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope (phys.S u) (phys.slope u)
      (by norm_num : (-1 / 4 : ℝ) < 0)
      (hS_cont.mono (Icc_subset_Icc_right (by norm_num)))
      fun z hz => hS_deriv z ⟨hz.1.le, hz.2.le.trans (by norm_num)⟩
    have hξ_mem : ξ ∈ Icc (-1 / 4 : ℝ) (1 / 4) := ⟨hξ.1.le, hξ.2.le.trans (by norm_num)⟩
    have hSlope := (hFix.chart_slope ξ (hCore_sub_dom hξ_mem)).1
    have h0_sub : phys.S u 0 - phys.S u (-1 / 4) = (0 - (-1 / 4)) * phys.slope u ξ := by
      rw [hEq, mul_div_cancel₀ _ (by norm_num)]
    rw [hFix.centre_value] at h0_sub
    linarith only [h0_sub, hSlope]
  have hS_hi : (1 / 16 : ℝ) ≤ phys.S u (1 / 4) := by
    obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope (phys.S u) (phys.slope u)
      (by norm_num : (0 : ℝ) < 1 / 4)
      (hS_cont.mono (Icc_subset_Icc_left (by norm_num)))
      fun z hz => hS_deriv z ⟨(by norm_num : (-1 / 4 : ℝ) ≤ 0).trans hz.1.le, hz.2.le⟩
    have hξ_mem : ξ ∈ Icc (-1 / 4 : ℝ) (1 / 4) := ⟨(by norm_num : (-1 / 4 : ℝ) ≤ 0).trans hξ.1.le, hξ.2.le⟩
    have hSlope := (hFix.chart_slope ξ (hCore_sub_dom hξ_mem)).1
    have h0_sub : phys.S u (1 / 4) - phys.S u 0 = (1 / 4 - 0) * phys.slope u ξ := by
      rw [hEq, mul_div_cancel₀ _ (by norm_num)]
    rw [hFix.centre_value] at h0_sub
    linarith only [h0_sub, hSlope]
  have hIn_posCore : ∀ z ∈ Icc (-1 / 16 : ℝ) (1 / 16), z ∈ S06.Prop01.positionCore phys u 4 := by
    intro z hz
    have hz_iv : z ∈ Icc (phys.S u (-1 / 4)) (phys.S u (1 / 4)) :=
      ⟨hS_lo.trans hz.1, hz.2.trans hS_hi⟩
    obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4) hS_cont hz_iv
    refine ⟨y, ?_, rfl⟩
    change y ∈ Icc (-(4 : ℝ)⁻¹) (4 : ℝ)⁻¹
    norm_num at hy ⊢
    exact hy
  have hK_eq : S06.Prop01.positionCore phys u 4 = Icc (phys.S u (-1 / 4)) (phys.S u (1 / 4)) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      change y ∈ Icc (-(4 : ℝ)⁻¹) (4 : ℝ)⁻¹ at hy
      have hy' : y ∈ Icc (-1 / 4 : ℝ) (1 / 4) := by norm_num at hy ⊢; exact hy
      exact ⟨hS_strict.monotoneOn ⟨by norm_num, by norm_num⟩ hy' hy'.1,
        hS_strict.monotoneOn hy' ⟨by norm_num, by norm_num⟩ hy'.2⟩
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4) hS_cont hz
      refine ⟨y, ?_, rfl⟩
      change y ∈ Icc (-(4 : ℝ)⁻¹) (4 : ℝ)⁻¹
      norm_num at hy ⊢
      exact hy
  have hK_lt : phys.S u (-1 / 4) < phys.S u (1 / 4) :=
    hS_strict ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hK_udiff : UniqueDiffOn ℝ (S06.Prop01.positionCore phys u 4) := by
    rw [hK_eq]
    exact uniqueDiffOn_Icc hK_lt
  let g := liftCircle (L₁ / ε) (h (τ u))
  have hg_cd10 : ContDiff ℝ 10 g := hG_jets.slices ⟨τ u, ht_life⟩
  have hH_cd10 : ContDiff ℝ 10 (fun s => g (Z s (τ u))) := hH_jets.slices ⟨τ u, ht⟩
  have hX_cd4 : ContDiff ℝ 4 (fun z => g (Z (phys.centre u + phys.l u * z) (τ u)) / phys.m u) := by
    have hAff : ContDiff ℝ 10 (fun z : ℝ => phys.centre u + phys.l u * z) :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    exact ((hH_cd10.comp hAff).div_const (phys.m u)).of_le (by norm_num)
  have hX_bd : ∀ z ∈ Icc (-1 / 16 : ℝ) (1 / 16),
      1 ≤ g (Z (phys.centre u + phys.l u * z) (τ u)) / phys.m u ∧
      g (Z (phys.centre u + phys.l u * z) (τ u)) / phys.m u ≤
        Similarity.profile deltaZero two_lt_deltaZero 1 := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hIn_posCore z hz
    change y ∈ Icc (-(4 : ℝ)⁻¹) (4 : ℝ)⁻¹ at hy
    have hy' : y ∈ Icc (-1 / 4 : ℝ) (1 / 4) := by norm_num at hy ⊢; exact hy
    have hProf : phys.H u (phys.centre u + phys.l u * phys.S u y) / phys.m u =
        Similarity.profile deltaZero two_lt_deltaZero y :=
      hFix.chart_height y (hCore_sub_dom hy')
    change g (Z (phys.centre u + phys.l u * phys.S u y) (τ u)) / phys.m u =
        Similarity.profile deltaZero two_lt_deltaZero y at hProf
    rw [hProf]
    refine ⟨Similarity.one_le_profile deltaZero two_lt_deltaZero y, ?_⟩
    by_contra hlt
    have hLt : Similarity.profile deltaZero two_lt_deltaZero 1 <
        Similarity.profile deltaZero two_lt_deltaZero y := lt_of_not_ge hlt
    have h1 := Similarity.one_le_profile deltaZero two_lt_deltaZero 1
    have hy_ge := Similarity.one_le_profile deltaZero two_lt_deltaZero y
    have hHC : Similarity.heightCoordinate deltaZero (Similarity.profile deltaZero two_lt_deltaZero 1) <
        Similarity.heightCoordinate deltaZero (Similarity.profile deltaZero two_lt_deltaZero y) := by
      dsimp only [Similarity.heightCoordinate]
      have hSqrt : Real.sqrt (Similarity.profile deltaZero two_lt_deltaZero 1 - 1) <
          Real.sqrt (Similarity.profile deltaZero two_lt_deltaZero y - 1) :=
        Real.sqrt_lt_sqrt (sub_nonneg.mpr h1) (sub_lt_sub_right hLt 1)
      have hPow : (Similarity.profile deltaZero two_lt_deltaZero 1 + (2 * deltaZero - 1)) ^
            ((2 * deltaZero - 1) / 2) ≤
          (Similarity.profile deltaZero two_lt_deltaZero y + (2 * deltaZero - 1)) ^
            ((2 * deltaZero - 1) / 2) :=
        Real.rpow_le_rpow (by linarith only [h1, two_lt_deltaZero]) (by linarith only [hLt])
          (by linarith only [two_lt_deltaZero])
      have hPosPow : 0 < (Similarity.profile deltaZero two_lt_deltaZero y + (2 * deltaZero - 1)) ^
          ((2 * deltaZero - 1) / 2) :=
        Real.rpow_pos_of_pos (by linarith only [hy_ge, two_lt_deltaZero]) _
      exact (mul_le_mul_of_nonneg_left hPow (Real.sqrt_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right hSqrt hPosPow)
    rw [Similarity.heightCoordinate_profile, Similarity.heightCoordinate_profile] at hHC
    have hy_abs : |y| ≤ 1 / 4 := abs_le.mpr ⟨by linarith only [hy'.1], by linarith only [hy'.2]⟩
    rw [abs_of_pos zero_lt_one] at hHC
    linarith only [hHC, hy_abs]
  have hX_jets_bd : ∀ k ≤ 4, ∀ z ∈ Icc (-1 / 16 : ℝ) (1 / 16),
      |iteratedDeriv k (fun w => g (Z (phys.centre u + phys.l u * w) (τ u)) / phys.m u) z| ≤ B_s06 := by
    intro k hk z hz
    have hPt := hFix.height_local_pointwise k hk z (hIn_posCore z hz)
    have hCd : ContDiffAt ℝ (k : ℕ∞)
        (fun w => g (Z (phys.centre u + phys.l u * w) (τ u)) / phys.m u) z :=
      hX_cd4.contDiffAt.of_le (Nat.cast_le.mpr hk)
    have hEq_iv : iteratedDerivWithin k
        (S06.Prop01.normalizedPositionProfile phys u) (S06.Prop01.positionCore phys u 4) z =
        iteratedDeriv k (fun w => g (Z (phys.centre u + phys.l u * w) (τ u)) / phys.m u) z :=
      iteratedDerivWithin_eq_iteratedDeriv hK_udiff hCd (hIn_posCore z hz)
    rwa [hEq_iv] at hPt
  have hTc_mem : tension 1 1 h u' π (τ u) / phys.m u ∈ Icc 1 2 :=
    ⟨(hTens_bd (τ u) ht).1, (hTens_bd (τ u) ht).2.le.trans (by norm_num)⟩
  have hRem_eq : ∀ s : ℝ, labelRemainder h u' π Z (τ u) s =
      labelError 1 1 h u' π Z (τ u) s -
        ((3 * g (Z s (τ u)) + tension 1 1 h u' π (τ u)) * g (Z s (τ u)) * iteratedDeriv 2 g (Z s (τ u)) +
          (g (Z s (τ u)) - 3 * tension 1 1 h u' π (τ u)) * deriv g (Z s (τ u)) ^ 2) / 4 := fun s => by
    simp only [labelRemainder, labelError, g, iteratedDeriv_succ]
    rfl
  exact hCoreStep hm_pos hl_pos (hNeck_le_one u hu) hε hTc_mem (hScaleLow u hu)
    hg_cd10 hH_cd10 (hE_jets.slices ⟨τ u, ht⟩) (hR_jets.slices ⟨τ u, ht_life⟩)
    (fun s => hPos (τ u) ht s) (fun s => hRed.inverseAxial s (τ u) ht_life) hRem_eq
    (fun _ _ _ => rfl) (hClos (τ u) ht) hX_bd hX_jets_bd j hj ζ hζ

end DropFormation.Manuscript.S08.Prop01AssemblyBridge

