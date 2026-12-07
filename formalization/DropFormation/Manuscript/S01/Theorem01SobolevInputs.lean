import DropFormation.Definitions.PeriodicSobolevEmbedding
import DropFormation.Manuscript.AppF.Lemma05BootstrapFields
import DropFormation.Manuscript.AppF.Lemma05Statement
import DropFormation.Manuscript.AppF.Prop01
import DropFormation.Manuscript.S02.Prop01
import DropFormation.Manuscript.S04.Prop02Selected
import DropFormation.Manuscript.S05.Prop01Statement
import DropFormation.Manuscript.S07.Prop01Statement
import DropFormation.Manuscript.S08.BootstrapForcingPrefix
import DropFormation.Manuscript.S08.Prop01Conversion
import DropFormation.Manuscript.S08.Prop01Statement

/-!
# Sobolev setup, evolution extraction, and parameter choice for Theorem 1.1

Selects the bootstrap targets and initial-data neighborhood matching
`reference/manuscript/proof-bootstrap-support.tex` (`\ref{boot:order}`) and
`reference/manuscript/proof-bootstrap.tex` (`\ref{boot:closure}`), embeds
`H^s` (`s ≥ 12`) into `c^{10,α_*}` and `c^{3,α}`, and constructs the maximal
classical evolution, Stokes fields, volume-label reduction, initial sublevel
neck alignment, and `AppF.Lemma05Statement.Setting` on `lifespan T`.
-/

noncomputable section

namespace DropFormation.Manuscript.S01.Theorem01SobolevInputs

open Filter MeasureTheory Set
open scoped ContDiff Topology
open S02.Prop01 (VolumeLabelReduction)
open S02.Prop01Labels (volumeLabel)
open S03.Prop01 (deltaZero two_lt_deltaZero)
open S05.Prop01Rate (μC μC_pos)
open S07.Prop01AxialDerivative (lowerAxialOrder)
open S07.Prop01Statement (HasHigherGraphTimeRegularity IsUniqueMaximalPositiveEvolution)
open S08.BootstrapContinuation (lifespan)
open S08.Prop01Bootstrap (alphaStar IsInitialSublevelNeck xStarTarget)
open S08.Prop01Statement (Evolution weight_le)
open AppF (PositiveInitialNeckClass UniformInitialForcingCoefficient modelScalarParameters)
open AppF.Lemma05BootstrapPeriod (volumePeriod labelHeight)
open AppF.Prop01 (InitialBounds)
open AppF.Prop01Model (selectedInitialPairConstant)

/-! ### Higher graph regularity, uniqueness, and Stokes field extraction -/

/-- Continuous inclusion `c^{m,α} → c^{k,α}` for `k ≤ m`. -/
def lowerAxialOrderTo {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (k : ℕ) : (m : ℕ) → k ≤ m → LittleHolder L m α →L[ℝ] LittleHolder L k α
  | 0, h => by
    have hk : k = 0 := Nat.le_zero.mp h
    subst hk
    exact ContinuousLinearMap.id ℝ (LittleHolder L 0 α)
  | m + 1, h =>
    if hkm : k = m + 1 then
      hkm ▸ ContinuousLinearMap.id ℝ (LittleHolder L (m + 1) α)
    else
      (lowerAxialOrderTo hL hα₀ hα₁ k m (Nat.lt_succ_iff.mp (lt_of_le_of_ne h hkm))).comp
        (lowerAxialOrder hL hα₀ hα₁)

@[simp] theorem lowerAxialOrderTo_apply {L α : ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {k : ℕ} : ∀ (m : ℕ) (h : k ≤ m) (f : LittleHolder L m α) (z : AddCircle L),
      lowerAxialOrderTo hL hα₀ hα₁ k m h f z = f z
  | 0, h, f, z => by
    have hk : k = 0 := Nat.le_zero.mp h
    subst hk
    rfl
  | m + 1, h, f, z => by
    unfold lowerAxialOrderTo
    split_ifs with hkm
    · cases hkm
      rfl
    · simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
      rw [lowerAxialOrderTo_apply hL hα₀ hα₁ m _ (lowerAxialOrder hL hα₀ hα₁ f) z]
      rfl

/-- Level-`j` graph time regularity implies baseline `HasGraphTimeRegularity`. -/
theorem hasGraphTimeRegularity_of_higher {L : ℝ} [Fact (0 < L)] {times : Set ℝ}
    {j : ℕ} {α : ℝ} {h : ℝ → AddCircle L → ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hh : HasHigherGraphTimeRegularity times j α h) :
    HasGraphTimeRegularity times α h := by
  obtain ⟨vHi, vLo, dvLo, hvHi, hvLo, hdvLo, hEq, hDeriv⟩ := hh
  have hL : 0 < L := Fact.out
  let ιHi : LittleHolder L (j + 3) α →L[ℝ] LittleHolder L 3 α :=
    lowerAxialOrderTo hL hα₀ hα₁ 3 (j + 3) (Nat.le_add_left 3 j)
  let ιLo : LittleHolder L (j + 2) α →L[ℝ] LittleHolder L 2 α :=
    lowerAxialOrderTo hL hα₀ hα₁ 2 (j + 2) (Nat.le_add_left 2 j)
  refine ⟨fun t => ιHi (vHi t), fun t => ιLo (vLo t), fun t => ιLo (dvLo t),
    ιHi.continuous.comp_continuousOn hvHi, ιLo.continuous.comp_continuousOn hvLo,
    ιLo.continuous.comp_continuousOn hdvLo, ?_, ?_⟩
  · intro t ht
    constructor
    · ext z
      change ιHi (vHi t) z = h t z
      rw [lowerAxialOrderTo_apply]
      exact congrFun (hEq t ht).1 z
    · ext z
      change ιLo (vLo t) z = h t z
      rw [lowerAxialOrderTo_apply]
      exact congrFun (hEq t ht).2 z
  · intro t ht
    exact ιLo.hasFDerivAt.comp_hasDerivWithinAt t (hDeriv t ht)

/-- Two unique maximal positive evolutions from the same datum have the same
lifespan and agree everywhere on `lifespan T`. -/
theorem uniqueMaximal_eq {L : ℝ} [Fact (0 < L)] {η γ ν : ℝ}
    {T₁ T₂ : WithTop ℝ} {h₀ : AddCircle L → ℝ} {h₁ h₂ : ℝ → AddCircle L → ℝ}
    (u₁ : IsUniqueMaximalPositiveEvolution η γ ν T₁ h₀ h₁)
    (u₂ : IsUniqueMaximalPositiveEvolution η γ ν T₂ h₀ h₂) :
    T₁ = T₂ ∧ EqOn h₁ h₂ (lifespan T₁) := by
  have hLe : ∀ {A B : WithTop ℝ} {f g : ℝ → AddCircle L → ℝ},
      IsUniqueMaximalPositiveEvolution η γ ν A h₀ f →
      IsUniqueMaximalPositiveEvolution η γ ν B h₀ g →
      A ≤ B := by
    intro A B f g uA uB
    cases A using WithTop.recTopCoe with
    | top =>
      cases B using WithTop.recTopCoe with
      | top => exact le_rfl
      | coe b =>
        exfalso
        have hbPos : 0 < max b 0 + 1 := by positivity
        have hEv := uA.2.1 (max b 0 + 1) hbPos le_top
        have hLeB := (uB.2.2 (max b 0 + 1) hbPos f hEv).1
        have hReal : max b 0 + 1 ≤ b := WithTop.coe_le_coe.mp hLeB
        linarith only [le_max_left b 0, hReal]
    | coe a =>
      have ha : 0 < a := WithTop.coe_lt_coe.mp uA.1
      exact (uB.2.2 a ha f (uA.2.1 a ha le_rfl)).1
  have hT : T₁ = T₂ := le_antisymm (hLe u₁ u₂) (hLe u₂ u₁)
  refine ⟨hT, ?_⟩
  intro t ht
  have hEx : ∃ S : ℝ, 0 < S ∧ t < S ∧ (S : WithTop ℝ) ≤ T₁ := by
    cases T₁ using WithTop.recTopCoe with
    | top => exact ⟨t + 1, by linarith only [ht.1], lt_add_one t, le_top⟩
    | coe a =>
      have ha : t < a := WithTop.coe_lt_coe.mp ht.2
      exact ⟨a, ht.1.trans_lt ha, ha, le_rfl⟩
  obtain ⟨S, hSpos, htS, hST₁⟩ := hEx
  have hev₁ := u₁.2.1 S hSpos hST₁
  have hST₂ : (S : WithTop ℝ) ≤ T₂ := by rw [← hT]; exact hST₁
  exact (u₂.2.2 S hSpos h₁ hev₁).2 ⟨ht.1, htS⟩

private theorem uniqueDiffOn_lifespan (T : WithTop ℝ) :
    UniqueDiffOn ℝ (lifespan T) := by
  cases T using WithTop.recTopCoe with
  | top =>
    have hEq : lifespan (⊤ : WithTop ℝ) = Ici (0 : ℝ) := by
      ext t
      simp only [lifespan, mem_ofPred_eq, WithTop.coe_lt_top, and_true, mem_Ici]
    rw [hEq]
    exact uniqueDiffOn_Ici 0
  | coe a =>
    have hEq : lifespan (a : WithTop ℝ) = Ico (0 : ℝ) a := by
      ext t
      simp only [lifespan, mem_ofPred_eq, WithTop.coe_lt_coe, mem_Ico]
    rw [hEq]
    exact uniqueDiffOn_Ico 0 a

private theorem ordConnected_lifespan (T : WithTop ℝ) : OrdConnected (lifespan T) := by
  cases T using WithTop.recTopCoe with
  | top =>
    have hEq : lifespan (⊤ : WithTop ℝ) = Ici (0 : ℝ) := by
      ext t
      simp only [lifespan, mem_ofPred_eq, WithTop.coe_lt_top, and_true, mem_Ici]
    rw [hEq]
    exact ordConnected_Ici
  | coe a =>
    have hEq : lifespan (a : WithTop ℝ) = Ico (0 : ℝ) a := by
      ext t
      simp only [lifespan, mem_ofPred_eq, WithTop.coe_lt_coe, mem_Ico]
    rw [hEq]
    exact ordConnected_Ico

private theorem continuousOn_circleJet_path {L α : ℝ} [Fact (0 < L)] {k j : ℕ}
    (hj : j < k) {times : Set ℝ} {v : ℝ → LittleHolder L k α}
    (hv : ContinuousOn v times) :
    ContinuousOn (fun p : ℝ × ℝ => circleJet L j (v p.2) p.1) ((univ : Set ℝ) ×ˢ times) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_iff_continuousAt.mpr
  rintro ⟨⟨z₀, t₀⟩, ⟨_, ht₀⟩⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hSliceC : Continuous (circleJet L j (v t₀)) :=
    (v t₀).val.property.1.continuous_iteratedDeriv j (by exact_mod_cast hj.le)
  obtain ⟨δz, hδz, hzBall⟩ := Metric.continuousAt_iff.mp hSliceC.continuousAt (ε / 2) (half_pos hε)
  obtain ⟨δt, hδt, htBall⟩ := Metric.continuousWithinAt_iff.mp (hv t₀ ht₀) (ε / 2) (half_pos hε)
  refine ⟨min δz δt, lt_min hδz hδt, ?_⟩
  rintro ⟨⟨z, t⟩, ⟨_, ht⟩⟩ hDist
  change dist (z, t) (z₀, t₀) < min δz δt at hDist
  have hDistZ : dist z z₀ < δz :=
    (le_max_left (dist z z₀) (dist t t₀)).trans_lt (hDist.trans_le (min_le_left _ _))
  have hDistT : dist t t₀ < δt :=
    (le_max_right (dist z z₀) (dist t t₀)).trans_lt (hDist.trans_le (min_le_right _ _))
  have hZ : dist (circleJet L j (v t₀) z) (circleJet L j (v t₀) z₀) < ε / 2 :=
    hzBall hDistZ
  have hT : dist (v t) (v t₀) < ε / 2 := htBall ht hDistT
  have hJetT := (dist_circleJet_le_dist_holderProfile (L := L) (α := α) hj.le (v t).val (v t₀).val z).trans_lt hT
  change dist (circleJet L j (v t) z) (circleJet L j (v t₀) z₀) < ε
  exact (dist_triangle _ (circleJet L j (v t₀) z) _).trans_lt
    ((add_lt_add hJetT hZ).trans_eq (add_halves ε))

/-- Every `HasHigherGraphTimeRegularity (lifespan T) (j + 1) α h` gives joint `C^1`
differentiability on `univ ×ˢ lifespan T` for `VolumeLabelReduction`. -/
theorem hasFDerivWithinAt_of_higherGraphTimeRegularity {L : ℝ} [Fact (0 < L)]
    {T : WithTop ℝ} {j : ℕ} {α : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L}
    (hReg : HasHigherGraphTimeRegularity (lifespan T) (j + 1) α h)
    (hKin : KinematicOn (lifespan T) h u) :
    (∀ t ∈ lifespan T, ContDiff ℝ 2 (liftCircle L (h t))) ∧
    ∃ dh : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ,
      (∀ x ∈ (univ : Set ℝ) ×ˢ lifespan T,
        HasFDerivWithinAt (fun y : ℝ × ℝ => liftCircle L (h y.2) y.1) (dh x)
          ((univ : Set ℝ) ×ˢ lifespan T) x) ∧
      ContinuousOn dh ((univ : Set ℝ) ×ˢ lifespan T) ∧
      (∀ z t, t ∈ lifespan T → dh (z, t) (0, 1) = kinematicVelocity (h t) (u t) z) := by
  obtain ⟨vHi, vLo, dvLo, hvHi, _, hdvLo, hEq, hDeriv⟩ := hReg
  have hvLift (t : ℝ) (ht : t ∈ lifespan T) : liftCircle L (h t) = liftCircle L (vHi t) := by
    funext z
    exact congrArg (fun g : AddCircle L → ℝ => liftCircle L g z) (hEq t ht).1.symm
  have hAxis : ∀ t ∈ lifespan T, ContDiff ℝ 2 (liftCircle L (h t)) := fun t ht => by
    rw [hvLift t ht]
    exact (vHi t).val.property.1.of_le (by exact_mod_cast (by omega : 2 ≤ j + 1 + 3))
  let dx (p : ℝ × ℝ) : ℝ := circleJet L 1 (vHi p.2) p.1
  let dt (p : ℝ × ℝ) : ℝ := circleJet L 0 (dvLo p.2) p.1
  let dh (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
    dx p • ContinuousLinearMap.fst ℝ ℝ ℝ + dt p • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hdxCont : ContinuousOn dx ((univ : Set ℝ) ×ˢ lifespan T) :=
    continuousOn_circleJet_path (by omega : 1 < j + 1 + 3) hvHi
  have hdtCont : ContinuousOn dt ((univ : Set ℝ) ×ˢ lifespan T) :=
    continuousOn_circleJet_path (by omega : 0 < j + 1 + 2) hdvLo
  have hdhCont : ContinuousOn dh ((univ : Set ℝ) ×ˢ lifespan T) :=
    (hdxCont.smul continuousOn_const).add (hdtCont.smul continuousOn_const)
  have hdxEq {z t : ℝ} (ht : t ∈ lifespan T) : dx (z, t) = deriv (liftCircle L (h t)) z := by
    simp only [dx, circleJet, iteratedDeriv_one, hvLift t ht]
  have hTimeDeriv (z t : ℝ) (ht : t ∈ lifespan T) :
      HasDerivWithinAt (fun τ => liftCircle L (h τ) z) (dt (z, t)) (lifespan T) t := by
    let evalCLM : LittleHolder L (j + 1 + 2) α →L[ℝ] ℝ :=
      { toFun := fun v => v (z : AddCircle L)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := (lipschitzWith_holderProfile_eval (L := L) (k := j + 1 + 2) (α := α) z).continuous.comp
          continuous_subtype_val }
    have hd := evalCLM.hasFDerivAt.comp_hasDerivWithinAt t (hDeriv t ht)
    refine hd.congr
      (fun τ hτ => (congrArg (fun g : AddCircle L → ℝ => liftCircle L g z) (hEq τ hτ).2).symm)
      (congrArg (fun g : AddCircle L → ℝ => liftCircle L g z) (hEq t ht).2).symm
  have hKinMatch : ∀ z t, t ∈ lifespan T → dt (z, t) = kinematicVelocity (h t) (u t) z := by
    intro z t ht
    have hU := uniqueDiffOn_lifespan T t ht
    rw [← (hTimeDeriv z t ht).derivWithin hU, (hKin t ht z).derivWithin hU]
  have hJoint : ∀ x ∈ (univ : Set ℝ) ×ˢ lifespan T,
      HasFDerivWithinAt (fun y : ℝ × ℝ => liftCircle L (h y.2) y.1) (dh x)
        ((univ : Set ℝ) ×ˢ lifespan T) x := by
    rintro ⟨z₀, t₀⟩ ⟨_, ht₀⟩
    rw [hasFDerivWithinAt_iff_tendsto, Metric.tendsto_nhds]
    intro ε hε
    have hqPos : 0 < ε / 4 := by linarith only [hε]
    have hdxAt : ContinuousWithinAt dx ((univ : Set ℝ) ×ˢ lifespan T) (z₀, t₀) :=
      hdxCont (z₀, t₀) ⟨mem_univ _, ht₀⟩
    obtain ⟨δ₁, hδ₁, hdxBall⟩ :=
      Metric.continuousWithinAt_iff.mp hdxAt (ε / 4) hqPos
    have htSmall : ∀ᶠ τ in 𝓝[lifespan T] t₀,
        ‖liftCircle L (h τ) z₀ - liftCircle L (h t₀) z₀ - (τ - t₀) * dt (z₀, t₀)‖ ≤
          (ε / 4) * ‖τ - t₀‖ := by
      have hIsO := (hasDerivWithinAt_iff_isLittleO.mp (hTimeDeriv z₀ t₀ ht₀)).bound hqPos
      filter_upwards [hIsO] with τ hτ
      simpa only [smul_eq_mul] using hτ
    obtain ⟨δ₂, hδ₂, htBall⟩ := Metric.mem_nhdsWithin_iff.mp htSmall
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    rintro ⟨z, t⟩ hDist ⟨_, ht⟩
    have hDist₁ : dist (z, t) (z₀, t₀) < δ₁ := hDist.trans_le (min_le_left _ _)
    have hDist₂ : dist t t₀ < δ₂ :=
      (le_max_right (dist z z₀) (dist t t₀)).trans_lt (hDist.trans_le (min_le_right _ _))
    have hSpaceBound : ‖liftCircle L (h t) z - liftCircle L (h t) z₀ - (z - z₀) * dx (z₀, t₀)‖ ≤
        (ε / 4) * ‖z - z₀‖ := by
      let φ : ℝ → ℝ := fun ξ => liftCircle L (h t) ξ - ξ * dx (z₀, t₀)
      have hφDiff : ∀ ξ ∈ segment ℝ z₀ z, DifferentiableAt ℝ φ ξ := fun ξ _ =>
        ((hAxis t ht).differentiable (by norm_num) ξ).sub (differentiableAt_id.mul_const _)
      have hφDeriv : ∀ ξ ∈ segment ℝ z₀ z, ‖deriv φ ξ‖ ≤ ε / 4 := by
        intro ξ hξ
        have hξDistZ : dist ξ z₀ ≤ dist z z₀ := by
          rw [Real.dist_eq, Real.dist_eq]
          exact norm_sub_le_of_mem_segment hξ
        have hξDist : dist (ξ, t) (z₀, t₀) < δ₁ :=
          max_lt (hξDistZ.trans_lt ((le_max_left (dist z z₀) (dist t t₀)).trans_lt hDist₁))
            ((le_max_right (dist z z₀) (dist t t₀)).trans_lt hDist₁)
        have hdφ : deriv φ ξ = deriv (liftCircle L (h t)) ξ - dx (z₀, t₀) := by
          have h1 : HasDerivAt (liftCircle L (h t)) (deriv (liftCircle L (h t)) ξ) ξ :=
            ((hAxis t ht).differentiable (by norm_num) ξ).hasDerivAt
          have h2 : HasDerivAt (fun x : ℝ => x * dx (z₀, t₀)) (dx (z₀, t₀)) ξ := by
            have hId : HasDerivAt (fun x : ℝ => x) 1 ξ := hasDerivAt_id ξ
            simpa only [one_mul] using hId.mul_const (dx (z₀, t₀))
          exact (h1.sub h2).deriv
        rw [hdφ, ← hdxEq ht]
        exact (@hdxBall (ξ, t) ⟨mem_univ ξ, ht⟩ hξDist).le
      have hMV := Convex.norm_image_sub_le_of_norm_deriv_le hφDiff hφDeriv (convex_segment z₀ z)
        (left_mem_segment ℝ z₀ z) (right_mem_segment ℝ z₀ z)
      rw [show liftCircle L (h t) z - liftCircle L (h t) z₀ - (z - z₀) * dx (z₀, t₀) = φ z - φ z₀ by
        dsimp only [φ]; ring]
      exact hMV
    have hTimeBound : ‖liftCircle L (h t) z₀ - liftCircle L (h t₀) z₀ - (t - t₀) * dt (z₀, t₀)‖ ≤
        (ε / 4) * ‖t - t₀‖ := htBall ⟨hDist₂, ht⟩
    have hDecomp :
        liftCircle L (h t) z - liftCircle L (h t₀) z₀ - dh (z₀, t₀) ((z, t) - (z₀, t₀)) =
          (liftCircle L (h t) z - liftCircle L (h t) z₀ - (z - z₀) * dx (z₀, t₀)) +
          (liftCircle L (h t) z₀ - liftCircle L (h t₀) z₀ - (t - t₀) * dt (z₀, t₀)) := by
      simp only [dh, add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    have hNormZ : ‖z - z₀‖ ≤ ‖(z, t) - (z₀, t₀)‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact le_max_left _ _
    have hNormT : ‖t - t₀‖ ≤ ‖(z, t) - (z₀, t₀)‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact le_max_right _ _
    change dist (‖(z, t) - (z₀, t₀)‖⁻¹ *
        ‖liftCircle L (h t) z - liftCircle L (h t₀) z₀ - dh (z₀, t₀) ((z, t) - (z₀, t₀))‖) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    by_cases hZero : ‖(z, t) - (z₀, t₀)‖ = 0
    · simp only [hZero, inv_zero, zero_mul, hε]
    · have hPos : 0 < ‖(z, t) - (z₀, t₀)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hZero)
      have hTot : ‖liftCircle L (h t) z - liftCircle L (h t₀) z₀ - dh (z₀, t₀) ((z, t) - (z₀, t₀))‖ ≤
          (ε / 2) * ‖(z, t) - (z₀, t₀)‖ := by
        rw [hDecomp]
        refine (norm_add_le _ _).trans ?_
        have h1 := hSpaceBound.trans (mul_le_mul_of_nonneg_left hNormZ hqPos.le)
        have h2 := hTimeBound.trans (mul_le_mul_of_nonneg_left hNormT hqPos.le)
        linarith only [h1, h2]
      rw [mul_comm, ← div_eq_mul_inv, div_lt_iff₀ hPos]
      exact hTot.trans_lt (mul_lt_mul_of_pos_right (by linarith only [hε]) hPos)
  refine ⟨hAxis, dh, hJoint, hdhCont, ?_⟩
  intro z t ht
  simp only [dh, add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_zero, zero_add, mul_one]
  exact hKinMatch z t ht

/-- From `hS07` and a positive `h₀ ∈ c^{10, α_*}`, extract the maximal evolution
`T`, `h`, Stokes fields `(u, π)`, volume-label reduction `(A, Z)`, `Evolution`,
and `AppF.Lemma05Statement.Setting`. -/
theorem evolution_and_setting_of_maximal {L : ℝ} [Fact (0 < L)]
    (hS07 : S07.Prop01Statement.statement)
    (h₀ : LittleHolder L 10 alphaStar) (h₀_pos : ∀ z, 0 < h₀ z) :
    ∃ (T : WithTop ℝ) (h : ℝ → AddCircle L → ℝ) (u : ℝ → Velocity L) (π : ℝ → Pressure L)
      (A Z : ℝ → ℝ → ℝ), VolumeLabelReduction 1 1 (lifespan T) 0 h u π A Z ∧
      (0 : WithTop ℝ) < T ∧
      IsUniqueMaximalPositiveEvolution 1 1 alphaStar T (fun z => h₀ z) h ∧
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun tz : ℝ × ℝ => liftCircle L (h tz.1) tz.2)
        {tz : ℝ × ℝ | 0 < tz.1 ∧ (tz.1 : WithTop ℝ) < T} ∧
      Evolution T (fun z => h₀ z) h u π ∧
      A = volumeLabel (fun x τ => liftCircle L (h τ) x) (S02.Prop01.flux h u) 0 0 ∧
      ∃ S : AppF.Lemma05Statement.Setting L,
        S.T = T ∧ S.ν = alphaStar ∧ S.h = h ∧ S.u = u ∧ S.π = π ∧ S.A = A ∧ S.Z = Z := by
  classical
  have hα₀ : 0 ≤ alphaStar := by norm_num
  have hα₁ : alphaStar ≤ 1 := by norm_num
  have hMain := hS07 L 1 1 zero_lt_one zero_lt_one alphaStar (by norm_num) (by norm_num)
  have hL : 0 < L := Fact.out
  let h₀₃ : LittleHolder L 3 alphaStar := lowerAxialOrderTo hL hα₀ hα₁ 3 10 (by decide) h₀
  have h₀₃_pos : ∀ z, 0 < h₀₃ z := fun z => by
    rw [lowerAxialOrderTo_apply]
    exact h₀_pos z
  obtain ⟨T, h, hMax, hReg7⟩ := hMain.2.2.2 7 h₀ h₀_pos
  obtain ⟨T', h', hMax', hSmooth'⟩ := hMain.1 h₀₃ h₀₃_pos
  have h₀Eq : (fun z => h₀₃ z) = fun z => h₀ z := by
    funext z
    exact lowerAxialOrderTo_apply hL hα₀ hα₁ 10 (by decide) h₀ z
  have hMax'0 : IsUniqueMaximalPositiveEvolution 1 1 alphaStar T' (fun z => h₀ z) h' := by
    rwa [← h₀Eq]
  obtain ⟨hTeq, hhEq⟩ := uniqueMaximal_eq hMax hMax'0
  have hSmooth : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun tz : ℝ × ℝ => liftCircle L (h tz.1) tz.2)
      {tz : ℝ × ℝ | 0 < tz.1 ∧ (tz.1 : WithTop ℝ) < T} := by
    have hDom : {tz : ℝ × ℝ | 0 < tz.1 ∧ (tz.1 : WithTop ℝ) < T} =
        {tz : ℝ × ℝ | 0 < tz.1 ∧ (tz.1 : WithTop ℝ) < T'} := by
      simp only [hTeq]
    rw [hDom]
    refine hSmooth'.congr fun tz htz => ?_
    have hMem : tz.1 ∈ lifespan T := ⟨htz.1.le, hTeq ▸ htz.2⟩
    rw [hhEq hMem]
  have hWit : ∀ t : ℝ, t ∈ lifespan T →
      ∃ S : ℝ, 0 < S ∧ t < S ∧ (S : WithTop ℝ) ≤ T ∧
        ∃ (uS : ℝ → Velocity L) (pS : ℝ → Pressure L),
          (∀ τ ∈ Ico 0 S, ClassicalStokes 1 1 (h τ) (uS τ) (pS τ)) ∧
          KinematicOn (Ico 0 S) h uS := by
    intro t ht
    have hEx : ∃ S : ℝ, 0 < S ∧ t < S ∧ (S : WithTop ℝ) ≤ T := by
      cases T using WithTop.recTopCoe with
      | top => exact ⟨t + 1, by linarith only [ht.1], lt_add_one t, le_top⟩
      | coe a =>
        have ha : t < a := WithTop.coe_lt_coe.mp ht.2
        exact ⟨a, ht.1.trans_lt ha, ha, le_rfl⟩
    obtain ⟨S, hSpos, htS, hST⟩ := hEx
    have hev := hMax.2.1 S hSpos hST
    obtain ⟨uS, pS, hSt, hKin⟩ := hev.2.2.2
    exact ⟨S, hSpos, htS, hST, uS, pS, hSt, hKin⟩
  let u (t : ℝ) : Velocity L :=
    if ht : t ∈ lifespan T then (hWit t ht).choose_spec.2.2.2.choose t else fun _ => 0
  let π (t : ℝ) : Pressure L :=
    if ht : t ∈ lifespan T then (hWit t ht).choose_spec.2.2.2.choose_spec.choose t else fun _ => 0
  have hStokes : ∀ t ∈ lifespan T, ClassicalStokes 1 1 (h t) (u t) (π t) := by
    intro t ht
    simp only [u, π, dite_eq_left ht]
    have hSpec := (hWit t ht).choose_spec
    exact hSpec.2.2.2.choose_spec.choose_spec.1 t ⟨ht.1, hSpec.2.1⟩
  have hKin : KinematicOn (lifespan T) h u := by
    intro t ht z
    have hSpec := (hWit t ht).choose_spec
    let S := (hWit t ht).choose
    have hIco : Ico (0 : ℝ) S ∈ 𝓝[lifespan T] t := by
      have hSub : lifespan T ∩ Iio S ⊆ Ico (0 : ℝ) S := fun τ hτ => ⟨hτ.1.1, hτ.2⟩
      exact mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hSpec.2.1))) hSub
    have hk := hSpec.2.2.2.choose_spec.choose_spec.2 t ⟨ht.1, hSpec.2.1⟩ z
    have hu : u t = (hWit t ht).choose_spec.2.2.2.choose t := dite_eq_left ht
    rw [hu]
    exact hk.mono_of_mem_nhdsWithin hIco
  have hPos : ∀ t ∈ lifespan T, ∀ z, 0 < h t z := by
    intro t ht z
    have hSpec := (hWit t ht).choose_spec
    exact (hMax.2.1 _ hSpec.1 hSpec.2.2.1).2.1 t ⟨ht.1, hSpec.2.1⟩ z
  have hInit : h 0 = fun z => h₀ z := by
    have h0 : (0 : ℝ) ∈ lifespan T := ⟨le_rfl, hMax.1⟩
    have hSpec := (hWit 0 h0).choose_spec
    exact (hMax.2.1 _ hSpec.1 hSpec.2.2.1).1
  have hBaseReg : HasGraphTimeRegularity (lifespan T) alphaStar h :=
    hasGraphTimeRegularity_of_higher hα₀ hα₁ hReg7
  have hEvo : Evolution T (fun z => h₀ z) h u π := ⟨hInit, hPos, hBaseReg, hStokes, hKin⟩
  obtain ⟨hAxis, dh, hJoint, hdhCont, hKinMatch⟩ :=
    hasFDerivWithinAt_of_higherGraphTimeRegularity hReg7 hKin
  have h0Mem : (0 : ℝ) ∈ lifespan T := ⟨le_rfl, hMax.1⟩
  obtain ⟨A, Z, hAeq, hRed⟩ := S02.Prop01.result zero_lt_one zero_lt_one
    (ordConnected_lifespan T) (z₀ := 0) (t₀ := 0) h0Mem hPos hAxis hJoint hdhCont hStokes hKinMatch
  let S : AppF.Lemma05Statement.Setting L :=
    { T := T
      T_pos := hMax.1
      ν := alphaStar
      hν₀ := by norm_num
      hν₁ := by norm_num
      h := h
      u := u
      π := π
      A := A
      Z := Z
      positive := hPos
      regularity := hReg7
      stokes := hStokes
      kinematic := hKin
      hRed := hRed }
  exact ⟨T, h, u, π, A, Z, hRed, hMax.1, hMax, hSmooth, hEvo, hAeq, S, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Initial `t = 0` volume-label alignment -/

/-- At `t = 0`, the volume-label reduction anchored at `(z₀, t₀) = (0, 0)` matches
`PositiveInitialNeckClass.labelIso` and produces `IsInitialSublevelNeck`. -/
theorem initialNeck_of_initialBounds {L s c κ A0 a0 l0 r0 b0 B0 : ℝ} [Fact (0 < L)]
    {T : WithTop ℝ} (hT : (0 : WithTop ℝ) < T)
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {π : ℝ → Pressure L} {A Z : ℝ → ℝ → ℝ}
    (p : PositiveInitialNeckClass L s c κ A0 a0 l0 r0 b0 B0)
    (hInit : h 0 = p.val.val.continuousProfile)
    (hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u π A Z)
    (hAeq : A = volumeLabel (fun x τ => liftCircle L (h τ) x) (S02.Prop01.flux h u) 0 0)
    (hPeriod_eq : B0 = A0 + L) (hLabelMargin : p.LabelNeckMargin) :
    (∀ z, A z 0 = p.labelIso z) ∧
    (∀ v, Z v 0 = p.labelIso.symm v) ∧
    volumePeriod h 0 = p.volumePeriod ∧
    (∀ s : ℝ, labelHeight h Z 0 s = p.labelHeight s) ∧
    IsInitialSublevelNeck (labelHeight h Z 0) c (p.labelCentre - p.volumePeriod / 2)
      (volumePeriod h 0) p.labelLeft p.labelRight := by
  have h0 : (0 : ℝ) ∈ lifespan T := ⟨le_rfl, hT⟩
  have hA0 : ∀ z, A z 0 = p.labelIso z := by
    intro z
    rw [hAeq]
    change (∫ x in (0 : ℝ)..z, liftCircle L (h 0) x ^ 2) -
        (1 / Real.pi) * ∫ τ in (0 : ℝ)..0, S02.Prop01.flux h u 0 τ =
      (∫ x in (0 : ℝ)..z, liftCircle L p.val.val.continuousProfile x ^ 2) -
        (1 / Real.pi) * ∫ τ in (0 : ℝ)..0, (0 : ℝ)
    simp only [intervalIntegral.integral_same, mul_zero, sub_zero, hInit]
  have hZ0 : ∀ v, Z v 0 = p.labelIso.symm v := by
    intro v
    apply p.labelIso.injective
    rw [p.labelIso.apply_symm_apply, ← hA0]
    exact hRed.inverseRight v 0 h0
  have hPer0 : volumePeriod h 0 = p.volumePeriod := by
    unfold volumePeriod PositiveInitialNeckClass.volumePeriod
      AppF.Prop01Model.initialLabelPeriod S02.Prop01Labels.labelPeriod
    simp only [hInit]
  have hH0 : ∀ s : ℝ, labelHeight h Z 0 s = p.labelHeight s := by
    intro s
    simp only [labelHeight, Function.comp_apply, PositiveInitialNeckClass.labelHeight,
      PositiveInitialNeckClass.axialHeight, liftCircle, hInit, hZ0 s]
  refine ⟨hA0, hZ0, hPer0, hH0, ?_⟩
  rw [hPer0]
  have hOrd : p.labelLeft < p.labelRight := p.labelLeft_lt_centre.trans p.labelCentre_lt_right
  have hSub : Icc p.labelLeft p.labelRight ⊆
      Icc (p.labelCentre - p.volumePeriod / 2)
        (p.labelCentre - p.volumePeriod / 2 + p.volumePeriod) := by
    intro v hv
    have hp := p.volumePeriod_pos
    exact ⟨by linarith only [hLabelMargin.1, hp, hv.1],
      by linarith only [hLabelMargin.2, hp, hv.2]⟩
  have hLeft : labelHeight h Z 0 p.labelLeft = c := by
    rw [hH0]
    exact p.labelHeight_left
  have hRight : labelHeight h Z 0 p.labelRight = c := by
    rw [hH0]
    exact p.labelHeight_right
  have hInside : ∀ v ∈ Ioo p.labelLeft p.labelRight, labelHeight h Z 0 v < c := by
    intro v hv
    rw [hH0]
    have hx : p.labelIso.symm v ∈ Ioo p.val.leftCrossing p.val.rightCrossing := by
      refine ⟨?_, ?_⟩
      · have h1 : p.labelLeft < v := hv.1
        rw [PositiveInitialNeckClass.labelLeft] at h1
        simpa only [OrderIso.symm_apply_apply] using p.labelIso.symm.strictMono h1
      · have h2 : v < p.labelRight := hv.2
        rw [PositiveInitialNeckClass.labelRight] at h2
        simpa only [OrderIso.symm_apply_apply] using p.labelIso.symm.strictMono h2
    have hSub2 := ((Set.ext_iff.mp p.val.singleNeck.sublevel (p.labelIso.symm v)).mpr hx).2
    exact hSub2
  have hOutside : ∀ v ∈ Icc (p.labelCentre - p.volumePeriod / 2)
      (p.labelCentre - p.volumePeriod / 2 + p.volumePeriod) \ Icc p.labelLeft p.labelRight,
      c ≤ labelHeight h Z 0 v := by
    intro v hv
    rw [hH0]
    let x := p.labelIso.symm v
    let u := AddCircle.equivIco L A0 x
    have huCircle : ((u : ℝ) : AddCircle L) = (x : AddCircle L) := AddCircle.coe_equivIco
    have huMem : (u : ℝ) ∈ Icc A0 B0 := by
      rw [hPeriod_eq]
      exact ⟨u.property.1, u.property.2.le⟩
    have hxEq : p.labelHeight v = p.axialHeight u := by
      change liftCircle L p.val.val.continuousProfile x =
        liftCircle L p.val.val.continuousProfile u
      simp only [liftCircle, huCircle]
    have huNot : (u : ℝ) ∉ Ioo p.val.leftCrossing p.val.rightCrossing := by
      intro huIoo
      have hvCircle : (v : AddCircle p.volumePeriod) =
          (p.labelIso (u : ℝ) : AddCircle p.volumePeriod) := by
        have hShiftInt : ∃ n : ℤ, x = (u : ℝ) + n • L := by
          have hSub : ((x - (u : ℝ) : ℝ) : AddCircle L) = 0 := by
            rw [AddCircle.coe_sub, huCircle, sub_self]
          obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff L).mp hSub
          refine ⟨n, ?_⟩
          change n • L = x - (u : ℝ) at hn
          linarith only [hn]
        obtain ⟨n, hn⟩ := hShiftInt
        have hAn : p.labelIso x = p.labelIso (u : ℝ) + n • p.volumePeriod := by
          have hPerZ : ∀ m : ℤ, A ((u : ℝ) + m • L) 0 = A (u : ℝ) 0 + m • p.volumePeriod := by
            intro m
            induction m using Int.induction_on with
            | zero => simp
            | succ k hk =>
              rw [add_smul, one_smul, ← add_assoc, hRed.labelShift _ 0 h0, hk]
              change A (u : ℝ) 0 + (k : ℤ) • p.volumePeriod + volumePeriod h 0 = _
              rw [hPer0]
              simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one]
              ring
            | pred k hk =>
              have hSh := hRed.labelShift ((u : ℝ) - (k + 1 : ℤ) • L) 0 h0
              have hEq : (u : ℝ) - (k + 1 : ℤ) • L + L = (u : ℝ) - (k : ℤ) • L := by
                simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one]; ring
              rw [hEq] at hSh
              change A ((u : ℝ) + (-(k : ℤ)) • L) 0 =
                A (u : ℝ) 0 + (-(k : ℤ)) • p.volumePeriod at hk
              change A ((u : ℝ) - (k : ℤ) • L) 0 =
                A ((u : ℝ) - (k + 1 : ℤ) • L) 0 + volumePeriod h 0 at hSh
              rw [hPer0] at hSh
              simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_natCast, Int.cast_add,
                Int.cast_one, Int.cast_sub] at hk hSh ⊢
              rw [show (u : ℝ) + -(k : ℝ) * L = (u : ℝ) - (k : ℝ) * L by ring] at hk
              rw [show (u : ℝ) + (-(k : ℝ) - 1) * L = (u : ℝ) - ((k : ℝ) + 1) * L by ring]
              linarith only [hk, hSh]
          rw [← hA0, ← hA0, hn]
          exact hPerZ n
        have hAx : p.labelIso x = v := p.labelIso.apply_symm_apply v
        rw [hAx] at hAn
        rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
        exact ⟨n, by change n • p.volumePeriod = v - p.labelIso (u : ℝ); linarith only [hAn]⟩
      have hWin : p.labelIso (u : ℝ) ∈ Icc p.labelLeft p.labelRight :=
        ⟨(p.labelIso.strictMono huIoo.1).le, (p.labelIso.strictMono huIoo.2).le⟩
      have hWinDist : |p.labelIso (u : ℝ) - p.labelCentre| < p.volumePeriod / 8 := by
        rw [abs_lt]
        exact ⟨by linarith only [hLabelMargin.1, hWin.1], by linarith only [hLabelMargin.2, hWin.2]⟩
      have hvDist : |v - p.labelCentre| ≤ p.volumePeriod / 2 := by
        rw [abs_le]
        exact ⟨by linarith only [hv.1.1], by linarith only [hv.1.2]⟩
      have hDiffZero : ((v - p.labelIso (u : ℝ) : ℝ) : AddCircle p.volumePeriod) = 0 := by
        rw [AddCircle.coe_sub, hvCircle, sub_self]
      obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff p.volumePeriod).mp hDiffZero
      have hm0 : m = 0 := by
        by_contra hne
        have hAbs : p.volumePeriod ≤ |(m : ℝ) * p.volumePeriod| := by
          rw [abs_mul, abs_of_pos p.volumePeriod_pos]
          have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
          exact le_mul_of_one_le_left p.volumePeriod_pos.le hm1
        have hDiffLe : |v - p.labelIso (u : ℝ)| < p.volumePeriod := by
          have := (abs_sub_le v p.labelCentre (p.labelIso (u : ℝ))).trans_lt
            (add_lt_add_of_le_of_lt hvDist (by rwa [abs_sub_comm]))
          linarith only [this, p.volumePeriod_pos]
        rw [show v - p.labelIso (u : ℝ) = m • p.volumePeriod from hm.symm, zsmul_eq_mul] at hDiffLe
        exact hDiffLe.not_ge hAbs
      have hvEq : v = p.labelIso (u : ℝ) := by
        rw [hm0, zero_zsmul] at hm
        linarith only [hm]
      rw [hvEq] at hv
      exact hv.2 hWin
    rw [hxEq]
    by_contra hlt
    exact huNot ((Set.ext_iff.mp p.val.singleNeck.sublevel u).mp ⟨huMem, lt_of_not_ge hlt⟩)
  exact ⟨hOrd, hSub, hLeft, hRight, hInside, hOutside⟩

/-! ### Selecting all constants (`boot:order`) and initial neighborhood (`𝒰_ε^s`) -/

/-- The complete fixed-parameter bundle of `proof-bootstrap-support.tex` §`boot:order`
for a Sobolev exponent `s ≥ 12`, together with the open nonempty neighborhood
`U ⊆ H^s(𝕋_{1/ε})` and Proposition 5.1 initial-closure constants. -/
structure BootstrapSetup (s : ℝ) where
  hs : 23 / 2 < s
  c : ℝ
  hc : 0 < c
  hc₁ : c ≤ 1
  Bd : ℝ
  hBd : 0 < Bd
  cLambda : ℝ
  hcLambda : 0 < cLambda
  CLambda : ℝ
  hCLambda : 0 < CLambda
  bEnd : ℝ
  hbEnd : 0 < bEnd
  BEnd : ℝ
  hBEnd : 0 < BEnd
  ηp : ℝ
  hηp_mem : ηp ∈ Ioc (0 : ℝ) (3 * S04.Prop02Selected.weight / 20)
  dStar : ℝ
  hdStar : 0 < dStar
  dStarP2 : ℝ
  hdStarP2 : 0 < dStarP2
  hP2_result : ∀ (C : S04.Prop02.Chart) (times : Set ℝ),
    S04.Prop02.InitialHypotheses (μ := S04.Prop02Selected.weight) C →
    S04.Prop02.ChartHypotheses C (modelScalarParameters _ weight_le) times →
    C.εM ≤ (modelScalarParameters _ weight_le).κ / 2 →
    C.endpointBudget (modelScalarParameters _ weight_le) < 1 →
    C.smallness S04.Prop02Selected.weight < dStarP2 →
    times = Ici (0 : ℝ) → C.Limits (modelScalarParameters _ weight_le).κ
  ζc : ℝ
  hζc : 0 < ζc
  hζc₁ : ζc ≤ 1
  V : ℝ
  hV : 1 ≤ V
  B : ℝ
  hB : Bd ≤ B
  K : ℝ
  hK : selectedInitialPairConstant Bd + 1 ≤ K
  Cσ : ℝ
  C₅ : ℝ
  CR0 : ℝ
  ΨR : ℝ
  cLowEff : ℝ
  hcLowEff : cLowEff = Real.exp (-1) * cLambda
  B_X : ℝ
  hB_X : B_X = S08.Prop01Conversion.shapePointwiseBound
    (Similarity.profile deltaZero two_lt_deltaZero 1)
    (|C₅| * (|Cσ| / cLowEff) *
      Similarity.profile deltaZero two_lt_deltaZero 1 ^ AppF.Lemma04Statement.omega)
  B_H : ℝ
  hB_H_nn : 0 ≤ B_H
  hB_H_unif : ∀ {K_set : Set ℝ} {X : ℝ → ℝ},
    Convex ℝ K_set → K_set ⊆ Icc (-1) 1 → ContDiff ℝ 4 X →
    (∀ ζ ∈ K_set, 1 ≤ X ζ) →
    (∀ j ≤ 4, ∀ ζ ∈ K_set, |iteratedDeriv j X ζ| ≤ B_X) →
    (∀ ζ ∈ K_set, |AppF.Lemma02NeckAlgebra.jetPolynomial 4 (X ζ)
      (fun i => iteratedDeriv (i.val + 1) X ζ)| ≤
      (|C₅| * (|Cσ| / cLowEff) *
        Similarity.profile deltaZero two_lt_deltaZero 1 ^ AppF.Lemma04Statement.omega) ^ 4) →
    (∀ x ∈ K_set, ∀ y ∈ K_set,
      |AppF.Lemma02NeckAlgebra.jetPolynomial 4 (X y) (fun i => iteratedDeriv (i.val + 1) X y) -
        AppF.Lemma02NeckAlgebra.jetPolynomial 4 (X x) (fun i => iteratedDeriv (i.val + 1) X x)| ≤
        (2 * K * cLowEff⁻¹ ^ (4 + 1 / 2 : ℝ) *
          Similarity.profile deltaZero two_lt_deltaZero 1 ^ S08.Prop01Bootstrap.pairExponent) *
          |y - x| ^ (1 / 2 : ℝ)) →
    ∀ x ∈ K_set, ∀ y ∈ K_set,
      |iteratedDeriv 4 X y - iteratedDeriv 4 X x| ≤ B_H * |y - x| ^ (1 / 2 : ℝ)
  B_hyp : ℝ
  hB_hyp : B_hyp = max (max B_X B_H)
    (max
      (|ΨR| * max 1 ((|Cσ| / cLowEff) *
        Similarity.profile deltaZero two_lt_deltaZero 1 ^ AppF.Lemma04Statement.omega) ^
          (4 + 1 / 2 : ℝ))
      (3 * |CR0| * (|Cσ| / cLowEff) ^ 2))
  B_bulk : ℝ
  hB_bulk : B_bulk = 3 * |CR0| * Cσ ^ 2
  CF : ℝ
  hCF : 0 < CF
  CF_dec : ℝ
  hCF_dec_pos : 0 < CF_dec
  hCF_dec : CF_dec ≤ CF
  hDecaying : ∀ (C : S04.Prop02.Chart) {σ μ η ε_val : ℝ},
    S08.BootstrapForcingPrefix.ProvisionalPrefix C σ μ η →
    0 < μ → η ≤ 3 * μ / 20 → 0 < ε_val →
    C.εM ≤ (2 * S08.BootstrapNeckDecay.gammaC) / 2 → C.c₀ = c → 0 ≤ C.Lb →
    (∀ u ∈ Icc 0 σ, S06.Prop01.Hypotheses C u B_hyp (1 / 2) (1 / 4) 4) →
    S06.Prop01.neckParameter C 0 *
      S06.Prop01Tension.labelBracket C.Lb ^ ((3 - deltaZero) / deltaZero) ≤
      (CLambda * (2 * BEnd) ^ ((3 - deltaZero) / deltaZero)) * ε_val →
    1 / ε_val = (∫ s in C.periodStart..C.periodStart + C.period, (C.H 0 s ^ (2 : ℕ))⁻¹) →
    (∀ u ∈ Icc 0 σ, ∀ s ∈ C.periodSet, C.H u s ≤ c + Bd * 1 / 2 + 1) →
    (∀ u ∈ Icc 0 σ, ∀ s ∈ C.periodSet, |C.E u s / C.H u s| ≤ B_bulk * ε_val ^ (2 : ℕ)) →
    (∀ u ∈ Icc 0 σ, S08.BootstrapForcingPrefix.ForcingBounds C CF_dec ε_val u) ∧
    (∫ u in (0 : ℝ)..σ, |C.M₁ u|) ≤
      (1 - Real.exp (-(2 * S08.BootstrapNeckDecay.gammaC) * σ)) *
        ((CF_dec * S06.Prop01.neckParameter C 0 ^ (2 : ℕ)) /
          (2 * S08.BootstrapNeckDecay.gammaC))
  stage : ℝ
  hstage : 0 < stage
  ε : ℝ
  hε : 0 < ε
  hε₁ : ε ≤ 1
  hCLambda_eps : CLambda * ε ≤ 1
  hWindowSmall : max 1 |C₅| * (max 1 |Cσ| * ε) ≤ min (1 / 400) (S05.Prop01Rate.μC / 4)
  factPeriod : Fact (0 < 1 / ε)
  b : ℝ
  d : ℝ
  κ : ℝ
  hκ : 0 < κ
  CS05 : ℝ
  hCS05 : 0 < CS05
  δS05 : ℝ
  hδS05 : 0 < δS05
  hS05_closure : ∀ {L : ℝ} (hL : 0 < L) {h : AddCircle L → ℝ} {u : Velocity L} {p : Pressure L} {z₀ : ℝ},
    letI : Fact (0 < L) := ⟨hL⟩
    let hl := liftCircle L h
    let T := S05.Prop01Statement.stokesTension h u p
    let E := S05.Prop01Statement.stokesSectionError h u p
    (∀ z : AddCircle L, 0 < h z) →
    ContDiff ℝ 6 hl →
    ContDiffOn ℝ 10 hl (Icc (z₀ - hl z₀) (z₀ + hl z₀)) →
    ClassicalStokes 1 1 h u p →
    (∀ z : ℝ, S05.Prop01JetScale.jetScale (9 / 2) 6 (fun k => AppF.Lemma03.jet hl k z) ≤ δS05) →
    (∀ z ∈ Icc (z₀ - hl z₀) (z₀ + hl z₀),
      S05.Prop01JetScale.jetScale (9 / 2) 10 (fun k => AppF.Lemma03.jet hl k z) ≤ δS05) →
    ContDiffOn ℝ 4 (AppF.Lemma04ClosureBounds.normalizedRemainder hl E T)
      (S05.Prop01ClosureComparison.halfSlab hl z₀) ∧
    AppF.Lemma04ClosureBounds.RemainderPointwise hl E T μC (9 / 2) CS05 z₀ ∧
    S05.Prop01ClosureComparison.RemainderHolder hl E T μC (9 / 2) (1 / 2) CS05 z₀
  hε_close : max 1 Bd * ε ≤ min 1 (min δS05 (1 / 2))
  hε_be : (AppF.Lemma04ClosureBounds.closureConstant CS05 1 (max 1 Bd) μC (9 / 2)) * ε ^ 2 ≤
    min (1 / 1000) (ηp / 32)
  U : Set (@PeriodicSobolev (1 / ε) s factPeriod)
  hUOpen : IsOpen U
  hUNonempty : U.Nonempty
  hInitial : ∀ f ∈ U,
    ∃ p : @PositiveInitialNeckClass (1 / ε) s c κ (-((1 / ε) / 2)) (-b) (-d) d b ((1 / ε) / 2) factPeriod,
      p.val.val = f ∧ ∃ e : ℝ ≃o ℝ,
        @InitialBounds 1 (1 / ε) s c κ (-((1 / ε) / 2)) (-b) (-d) d b ((1 / ε) / 2)
          S04.Prop02Selected.weight factPeriod
          (modelScalarParameters _ weight_le) p e ε Bd CF
          cLambda CLambda bEnd BEnd ηp stage dStar
  hInitialTight : ∀ f ∈ U,
    ∃ p : @PositiveInitialNeckClass (1 / ε) s c κ (-((1 / ε) / 2)) (-b) (-d) d b ((1 / ε) / 2) factPeriod,
      p.val.val = f ∧ ∃ e : ℝ ≃o ℝ,
        @InitialBounds 1 (1 / ε) s c κ (-((1 / ε) / 2)) (-b) (-d) d b ((1 / ε) / 2)
          S04.Prop02Selected.weight factPeriod
          (modelScalarParameters _ weight_le) p e ε Bd CF
          cLambda CLambda bEnd BEnd ηp
          (min stage (Similarity.chiMin deltaZero * c / 4)) (min dStar dStarP2)
  hS08_step : ∀ (f : @PositiveInitialNeckClass (1 / ε) s c κ (-((1 / ε) / 2)) (-b) (-d) d b ((1 / ε) / 2) factPeriod)
      (e : ℝ ≃o ℝ),
      @InitialBounds 1 (1 / ε) s c κ (-((1 / ε) / 2)) (-b) (-d) d b ((1 / ε) / 2)
        S04.Prop02Selected.weight factPeriod
        (modelScalarParameters _ weight_le) f e ε Bd CF
        cLambda CLambda bEnd BEnd ηp stage dStar →
      ∀ (T : WithTop ℝ) (h : ℝ → AddCircle (1 / ε) → ℝ) (u : ℝ → Velocity (1 / ε))
        (π : ℝ → Pressure (1 / ε)),
        @Evolution (1 / ε) factPeriod T f.val.val.continuousProfile h u π →
      ∀ (A Z : ℝ → ℝ → ℝ) (_hRed : VolumeLabelReduction (L := 1 / ε) 1 1 (lifespan T) 0 h u π A Z)
        (origin a b' : ℝ) (center : ℝ → ℝ),
        IsInitialSublevelNeck (labelHeight h Z 0) c origin (volumePeriod h 0) a b' →
      let H := labelHeight h Z
      let m₀ := H 0 (center 0)
      let l₀ := AppF.Lemma05BootstrapMinimum.curvatureLength deltaZero two_lt_deltaZero H center
        (AppF.Lemma05BootstrapFields.minimumHeight h Z center) 0
      let P := S08.Prop01Bootstrap.targets ηp (CF * (m₀ ^ 3 / l₀) ^ 2)
        (Similarity.heightCoordinate deltaZero (c / m₀)) ζc V xStarTarget ε B K
      let C := AppF.Lemma05BootstrapFields.physicalFields _hRed P
        (S08.Prop01Bootstrap.targets_delta _ _ _ _ _ _ _ _ _) a b' center
      ∀ tb ∈ lifespan T, AppF.Lemma05Statement.RegularNeck (Icc 0 tb) H center a b' →
        (∀ t ∈ Icc 0 tb, S08.BootstrapContinuationAssembly.Bounds (· ≤ ·) P C.toFields t) →
        ∀ t ∈ Icc 0 tb,
          AppF.Lemma04Statement.ClosureEstimates C₅ CR0 ΨR Cσ ε
              (S02.Prop01.tension 1 1 h u π t) (H t)
              (AppF.Lemma05BootstrapPeriod.labelError 1 1 h u π Z t)
              (AppF.Lemma05BootstrapPeriod.labelRemainder h u π Z t)
              (fun j => AppF.Lemma05BootstrapPeriod.labelJet h Z t j) ∧
            S08.Prop01Bootstrap.ScalarImprovement P C.toFields C.M₀ C.physicalM₁ t ∧
            S08.Prop01Bootstrap.ImprovedBounds P C.toFields t

/-- Chooses all bootstrap parameters and the initial-data open set for `s ≥ 12`. -/
theorem selectBootstrapSetup {s : ℝ} (hs : 23 / 2 < s)
    (hS08 : S08.Prop01Statement.statement)
    (hS05 : S05.Prop01Statement.statement) :
    Nonempty (BootstrapSetup s) := by
  obtain ⟨ηp, hηp, dStar, hdStar, hAfterEta⟩ := hS08 1 zero_lt_one s hs
  obtain ⟨_, _, hAfterP2⟩ := S04.Prop02Selected.result
  obtain ⟨dStarP2, hdStarP2, hP2⟩ := hAfterP2 (modelScalarParameters _ weight_le)
  let dStar' := min dStar dStarP2
  have hdStar' : 0 < dStar' := lt_min hdStar hdStarP2
  obtain ⟨c, Bd, cLambda, CLambda, bEnd, BEnd, hc, hc₁, hBd, hcLambda, hCLambda, hbEnd, hBEnd,
    hAfterF1⟩ := AppF.Prop01.result zero_lt_one hs hηp.1 hdStar' weight_le
  obtain ⟨ζ₀, hζ₀, hAfterZeta⟩ := hAfterEta c Bd cLambda CLambda bEnd BEnd hc hc₁ hBd hcLambda
    hCLambda hbEnd hBEnd
  let ζc := min ζ₀ 1
  have hζc : 0 < ζc := lt_min hζ₀ zero_lt_one
  obtain ⟨V₀, hAfterV⟩ := hAfterZeta ζc ⟨hζc, min_le_left _ _⟩
  let V := max V₀ 1
  obtain ⟨B₀, hAfterB⟩ := hAfterV V (le_max_left _ _)
  let B := max B₀ Bd
  obtain ⟨K₀, hAfterK⟩ := hAfterB B (le_max_left _ _)
  let K := max K₀ (selectedInitialPairConstant Bd + 1)
  obtain ⟨Cσ, C₅, CR0, ΨR, forcingBound, forcingFloor, hForceNonneg, hAfterCF⟩ :=
    hAfterK K (le_max_left _ _)
  let cLowEff := Real.exp (-1) * cLambda
  have hcLowEff : 0 < cLowEff := mul_pos (Real.exp_pos _) hcLambda
  let M_X := Similarity.profile deltaZero two_lt_deltaZero 1
  have hM_X : 1 ≤ M_X := Similarity.one_le_profile deltaZero two_lt_deltaZero 1
  let C_a := |C₅| * (|Cσ| / cLowEff) * M_X ^ AppF.Lemma04Statement.omega
  have hC_a : 0 ≤ C_a := by positivity
  have hK_nn : 0 ≤ K := by
    have hK0 := (AppF.Prop01Model.selectedInitialPairConstant_pos hBd.le).le
    have hKge : selectedInitialPairConstant Bd + 1 ≤ K := le_max_right _ _
    linarith only [hK0, hKge]
  let C_pair := 2 * K * cLowEff⁻¹ ^ (4 + 1 / 2 : ℝ) * M_X ^ S08.Prop01Bootstrap.pairExponent
  have hC_pair : 0 ≤ C_pair := by positivity
  let B_X := S08.Prop01Conversion.shapePointwiseBound M_X C_a
  have hB_X_ge : 1 ≤ B_X :=
    (S08.Prop01Conversion.uniform_shape_pointwise_of_jetPolynomial hM_X hC_a).1
  obtain ⟨B_H, hB_H_nn, hB_H_unif⟩ :=
    S08.Prop01Conversion.uniform_fourth_holder_of_jetPolynomial hB_X_ge hC_a hC_pair
  let B_rem := |ΨR| * max 1 ((|Cσ| / cLowEff) * M_X ^ AppF.Lemma04Statement.omega) ^ (4 + 1 / 2 : ℝ)
  let B_rel := 3 * |CR0| * (|Cσ| / cLowEff) ^ 2
  let B_hyp := max (max B_X B_H) (max B_rem B_rel)
  have hB_hyp_nn : 0 ≤ B_hyp :=
    (zero_le_one.trans hB_X_ge).trans ((le_max_left _ _).trans (le_max_left _ _))
  let B_bulk := 3 * |CR0| * Cσ ^ 2
  have hB_bulk_nn : 0 ≤ B_bulk := by positivity
  let C_initial := CLambda * (2 * BEnd) ^ ((3 - deltaZero) / deltaZero)
  have hC_initial_nn : 0 ≤ C_initial := by positivity
  let Hout := c + Bd * 1 / 2 + 1
  have hHout_pos : 0 < Hout := by positivity
  obtain ⟨CF_dec, hCF_dec_pos, hDecaying⟩ :=
    S08.BootstrapForcingPrefix.exists_decaying_budgets_on_prefix
      (B := B_hyp) (Bbulk := B_bulk) (Cinitial := C_initial) (c₀ := c) (L₁ := 1) (Hout := Hout)
      hB_hyp_nn hB_bulk_nn hC_initial_nn hc zero_lt_one hHout_pos
  obtain ⟨CF, hCF, hCFfloor_max, hUnifForce, hAfterStage⟩ :=
    hAfterF1 forcingBound (max forcingFloor CF_dec) hForceNonneg
  have hCFfloor : forcingFloor ≤ CF := (le_max_left _ _).trans hCFfloor_max
  have hCF_dec : CF_dec ≤ CF := (le_max_right _ _).trans hCFfloor_max
  obtain ⟨stage, hstage, ε₀, hε₀, hS08_final⟩ := hAfterCF CF hCFfloor hUnifForce
  let stage' := min stage (Similarity.chiMin deltaZero * c / 4)
  have hstage' : 0 < stage' :=
    lt_min hstage (div_pos (mul_pos (S08.TerminalMass.chiMin_pos two_lt_deltaZero) hc) (by norm_num))
  obtain ⟨mStar, hmStar, hAfterM⟩ := hAfterStage stage' hstage'
  let m := mStar / 2
  have hm : 0 < m := half_pos hmStar
  have hmLt : m < mStar := half_lt_self hmStar
  obtain ⟨εStar, hεStar, hAfterEps⟩ := hAfterM m hm hmLt
  obtain ⟨CS05, hCS05, δS05, hδS05, hS05_cl⟩ :=
    hS05 (ν := 9 / 2) (α₅ := 1 / 2) (μ := μC) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) μC_pos le_rfl
  let Kenv := max 1 Bd
  have hKenv : 0 < Kenv := zero_lt_one.trans_le (le_max_left _ _)
  let εClose := (min 1 (min δS05 (1 / 2))) / Kenv
  have hεClose : 0 < εClose := div_pos (lt_min zero_lt_one (lt_min hδS05 (by norm_num))) hKenv
  let Ccl := AppF.Lemma04ClosureBounds.closureConstant CS05 1 Kenv μC (9 / 2)
  have hCcl_pos : 0 < Ccl + 1 := by
    have : 0 ≤ Ccl := by
      dsimp only [Ccl]
      unfold AppF.Lemma04ClosureBounds.closureConstant AppF.Lemma04ClosureBounds.remainderConstant
      have hQ := AppF.Lemma04ClosureBounds.quadraticConstant_pos
      exact add_nonneg
        (mul_nonneg (mul_nonneg hQ.le zero_le_one) (Real.rpow_nonneg hKenv.le _))
        (mul_nonneg (mul_nonneg (mul_nonneg hCS05.le zero_le_one) (Real.rpow_nonneg hKenv.le _))
          (add_nonneg (Real.rpow_nonneg μC_pos.le _) zero_le_one))
    linarith only [this]
  let εBe := Real.sqrt (min (1 / 1000) (ηp / 32) / (Ccl + 1))
  have hεBe : 0 < εBe := Real.sqrt_pos.mpr
    (div_pos (lt_min (by norm_num) (div_pos hηp.1 (by norm_num))) hCcl_pos)
  let εWin := min (1 / 400) (μC / 4) / (max 1 |C₅| * max 1 |Cσ|)
  have hεWin : 0 < εWin := div_pos (lt_min (by norm_num) (div_pos μC_pos (by norm_num)))
    (mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (zero_lt_one.trans_le (le_max_left _ _)))
  let εCap := min εBe (min 1 (min (1 / CLambda) εWin))
  have hεCap : 0 < εCap :=
    lt_min hεBe (lt_min zero_lt_one (lt_min (div_pos zero_lt_one hCLambda) hεWin))
  let ε := min (min ε₀ εStar) (min εClose εCap) / 2
  have hε : 0 < ε := half_pos (lt_min (lt_min hε₀ hεStar) (lt_min hεClose hεCap))
  have hε_le_min : ε < min (min ε₀ εStar) (min εClose εCap) :=
    half_lt_self (by positivity)
  have hε_eps0 : ε < ε₀ := hε_le_min.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε_epsStar : ε < εStar := hε_le_min.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε_close : ε < εClose := hε_le_min.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε_be_lt : ε < εBe :=
    hε_le_min.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε₁ : ε ≤ 1 :=
    (hε_le_min.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))).le
  have hCLambda_eps : CLambda * ε ≤ 1 := by
    have hε_inv : ε ≤ 1 / CLambda :=
      (hε_le_min.trans_le ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))).le
    calc
      CLambda * ε ≤ CLambda * (1 / CLambda) := mul_le_mul_of_nonneg_left hε_inv hCLambda.le
      _ = 1 := mul_one_div_cancel hCLambda.ne'
  have hWindowSmall : max 1 |C₅| * (max 1 |Cσ| * ε) ≤ min (1 / 400) (μC / 4) := by
    have hC_pos : 0 < max 1 |C₅| * max 1 |Cσ| :=
      mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (zero_lt_one.trans_le (le_max_left _ _))
    have hε_win : ε ≤ εWin :=
      (hε_le_min.trans_le ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))).le
    calc
      max 1 |C₅| * (max 1 |Cσ| * ε) = (max 1 |C₅| * max 1 |Cσ|) * ε := by ring
      _ ≤ (max 1 |C₅| * max 1 |Cσ|) * εWin := mul_le_mul_of_nonneg_left hε_win hC_pos.le
      _ = min (1 / 400) (μC / 4) := mul_div_cancel₀ _ hC_pos.ne'
  let factP : Fact (0 < (1 : ℝ) / ε) := ⟨div_pos zero_lt_one hε⟩
  obtain ⟨U, hUOpen, hUNonempty, _, b, d, κ, hκ, hInit⟩ :=
    @hAfterEps ε hε hε_epsStar
  have hKenvMul : Kenv * ε ≤ min 1 (min δS05 (1 / 2)) := by
    have := (mul_lt_mul_of_pos_left hε_close hKenv).le
    rwa [mul_div_cancel₀ _ hKenv.ne'] at this
  have hBeBound : Ccl * ε ^ 2 ≤ min (1 / 1000) (ηp / 32) := by
    have hSq : ε ^ 2 ≤ min (1 / 1000) (ηp / 32) / (Ccl + 1) := by
      have := pow_le_pow_left₀ hε.le hε_be_lt.le 2
      rwa [Real.sq_sqrt (div_pos (lt_min (by norm_num) (div_pos hηp.1 (by norm_num))) hCcl_pos).le] at this
    calc
      Ccl * ε ^ 2 ≤ (Ccl + 1) * ε ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ (Ccl + 1) * (min (1 / 1000) (ηp / 32) / (Ccl + 1)) :=
        mul_le_mul_of_nonneg_left hSq hCcl_pos.le
      _ = min (1 / 1000) (ηp / 32) := mul_div_cancel₀ _ hCcl_pos.ne'
  exact ⟨{
    hs := hs
    c := c
    hc := hc
    hc₁ := hc₁
    Bd := Bd
    hBd := hBd
    cLambda := cLambda
    hcLambda := hcLambda
    CLambda := CLambda
    hCLambda := hCLambda
    bEnd := bEnd
    hbEnd := hbEnd
    BEnd := BEnd
    hBEnd := hBEnd
    ηp := ηp
    hηp_mem := hηp
    dStar := dStar
    hdStar := hdStar
    dStarP2 := dStarP2
    hdStarP2 := hdStarP2
    hP2_result := fun C times hI hCh hεM hBud hSm ht =>
      (hP2 C times hI hCh hεM hBud hSm).2 ht
    ζc := ζc
    hζc := hζc
    hζc₁ := min_le_right _ _
    V := V
    hV := le_max_right _ _
    B := B
    hB := le_max_right _ _
    K := K
    hK := le_max_right _ _
    Cσ := Cσ
    C₅ := C₅
    CR0 := CR0
    ΨR := ΨR
    cLowEff := cLowEff
    hcLowEff := rfl
    B_X := B_X
    hB_X := rfl
    B_H := B_H
    hB_H_nn := hB_H_nn
    hB_H_unif := hB_H_unif
    B_hyp := B_hyp
    hB_hyp := rfl
    B_bulk := B_bulk
    hB_bulk := rfl
    CF := CF
    hCF := hCF
    CF_dec := CF_dec
    hCF_dec_pos := hCF_dec_pos
    hCF_dec := hCF_dec
    hDecaying := hDecaying
    stage := stage
    hstage := hstage
    ε := ε
    hε := hε
    hε₁ := hε₁
    hCLambda_eps := hCLambda_eps
    hWindowSmall := hWindowSmall
    factPeriod := factP
    b := b
    d := d
    κ := κ
    hκ := hκ
    CS05 := CS05
    hCS05 := hCS05
    δS05 := δS05
    hδS05 := hδS05
    hS05_closure := hS05_cl
    hε_close := hKenvMul
    hε_be := hBeBound
    U := U
    hUOpen := hUOpen
    hUNonempty := hUNonempty
    hInitial := fun f hf => by
      obtain ⟨p, hpf, e, hInitTight⟩ := @hInit f hf
      exact ⟨p, hpf, e,
        { hInitTight with
          stage_height := hInitTight.stage_height.trans_le (min_le_left _ _)
          scalar_bounds := ⟨hInitTight.scalar_bounds.1, hInitTight.scalar_bounds.2.1,
            hInitTight.scalar_bounds.2.2.trans_le (min_le_left _ _)⟩ }⟩
    hInitialTight := hInit
    hS08_step := hS08_final ε hε hε_eps0 κ b d }⟩

end DropFormation.Manuscript.S01.Theorem01SobolevInputs
