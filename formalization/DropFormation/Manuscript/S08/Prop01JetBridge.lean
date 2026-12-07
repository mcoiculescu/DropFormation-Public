import DropFormation.Manuscript.AppE.Lemma01ExteriorMaterial
import DropFormation.Manuscript.AppE.Lemma01Statement
import DropFormation.Manuscript.AppF.Lemma02
import DropFormation.Manuscript.AppF.Lemma04Statement
import DropFormation.Manuscript.AppF.Lemma05MixedTime
import DropFormation.Manuscript.AppF.Lemma05Statement
import DropFormation.Manuscript.AppF.Prop01
import DropFormation.Manuscript.S08.BootstrapJetStages
import DropFormation.Manuscript.S08.BootstrapScalarBounds
import DropFormation.Manuscript.S08.BootstrapScalarTimeStage
import DropFormation.Manuscript.S08.Prop01Bootstrap

/-!
# Whole-period jet and fourth-jet pair-modulus bridge (`S08/Prop01JetBridge`)

Connects the normalized Stokes evolution (`AppF.Lemma05Statement`) and closure
estimates (`AppF.Lemma04Statement`) to:
1. the scalar-time `ExteriorJetPrefix` hypotheses of `BootstrapJetStages`, yielding
   the stage cap `stage > 0` and undoubled whole-period jet bounds `|a_j| ≤ B ε^j`;
2. `AppE.Lemma01Statement.Setting`, yielding the undoubled pair-modulus bound
   `naturalPairQuotient ≤ K`.
-/

noncomputable section

namespace DropFormation.Manuscript.S08.Prop01JetBridge

open Set MeasureTheory Filter
open scoped ContDiff Topology
open S02.Prop01 (VolumeLabelReduction sectionError tension)
open S03.Prop01 (deltaZero two_lt_deltaZero deltaZero_bounds)
open AppE.Lemma01ExteriorMaterial (materialJet)
open AppE.Lemma01PairQuotient (pairScale)
open AppF (JointSpatialJets)
open AppF.Lemma03 (envelope jet naturalDistance)
open AppF.Lemma04Statement (ForcingEnvelope GradedJets PointClosure naturalDerivative)
open AppF.Lemma05BootstrapPeriod (volumePeriod labelHeight labelError labelJet
  labelHeight_periodic labelJet_periodic circleField circleField_coe
  jointSpatialJets_labelJet)
open AppF.Lemma05MixedTime (hasDerivWithinAt_iteratedDeriv_of_timeDerivative)
open AppF.Prop01 (InitialBounds)
open AppF.Prop01Model (initialLabelFourthJet selectedInitialPairConstant
  strictInitialJetProfiles initialJetExponent)
open BootstrapContinuation (lifespan)
open BootstrapContinuationPair (naturalPairQuotient forall_naturalPairQuotient_le_iff)
open BootstrapPointwiseJets (neckJetTarget pairJetCoefficient pairJetCoefficient_pos)
open BootstrapJetStages (ExteriorJetPrefix exists_stage_and_whole_period_jet_improvement)
open Prop01Bootstrap

/-- On a volume-label slice with `Z' = H^(-2)`, `labelJet` satisfies `a₁ = H² H_s`. -/
theorem labelJet_one_eq {g Z H : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hH : ∀ s, 0 < H s)
    (hGraph : ∀ s, H s = g (Z s)) (hZ : ∀ s, HasDerivAt Z ((H s ^ 2)⁻¹) s) (s : ℝ) :
    AppF.Prop01Model.scaledEulerianJet g 1 (Z s) = H s ^ 2 * deriv H s := by
  rw [AppF.Prop01Model.scaledEulerianJet, pow_zero, one_mul, iteratedDeriv_one]
  have hDiffg : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hD : deriv H s = deriv g (Z s) * (H s ^ 2)⁻¹ := by
    have hComp := (hDiffg (Z s)).hasDerivAt.comp s (hZ s)
    exact (hComp.congr_of_eventuallyEq (Eventually.of_forall hGraph)).deriv
  rw [hD]
  field_simp [(hH s).ne']

/-- On a volume-label slice with `Z' = H^(-2)`, `D a_j = (j - 1) a₁ a_j + a_{j+1}`. -/
theorem naturalDerivative_labelJet_succ {g Z H : ℝ → ℝ}
    (hg : ContDiff ℝ 5 g) (hH : ∀ s, 0 < H s)
    (hGraph : ∀ s, H s = g (Z s)) (hZ : ∀ s, HasDerivAt Z ((H s ^ 2)⁻¹) s)
    {j : ℕ} (hj₁ : 1 ≤ j) (hj₃ : j ≤ 3) (s : ℝ) :
    naturalDerivative H (fun x => AppF.Prop01Model.scaledEulerianJet g j (Z x)) s =
      ((j : ℝ) - 1) * AppF.Prop01Model.scaledEulerianJet g 1 (Z s) *
          AppF.Prop01Model.scaledEulerianJet g j (Z s) +
        AppF.Prop01Model.scaledEulerianJet g (j + 1) (Z s) := by
  have hDiffg : ∀ k ≤ 4, DifferentiableAt ℝ (iteratedDeriv k g) (Z s) := fun k hk =>
    hg.differentiable_iteratedDeriv k (by exact_mod_cast (by omega : k < 5)) (Z s)
  have hd0 : HasDerivAt g (deriv g (Z s)) (Z s) :=
    ((hg.differentiable (by norm_num)) (Z s)).hasDerivAt
  have hJetDeriv : HasDerivAt (fun z => AppF.Prop01Model.scaledEulerianJet g j z)
      (((j : ℝ) - 1) * g (Z s) ^ (j - 2) * deriv g (Z s) * iteratedDeriv j g (Z s) +
        g (Z s) ^ (j - 1) * iteratedDeriv (j + 1) g (Z s)) (Z s) := by
    change HasDerivAt (fun z => g z ^ (j - 1) * iteratedDeriv j g z) _ (Z s)
    have hd2 : HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) g (Z s)) (Z s) := by
      rw [iteratedDeriv_succ]
      exact (hDiffg j (by omega)).hasDerivAt
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl
    · simpa only [Nat.cast_one, sub_self, zero_mul, zero_add, Nat.sub_self, pow_zero, one_mul] using hd2
    · refine ((hd0.mul hd2).congr_of_eventuallyEq (Eventually.of_forall fun _ => by
        simp only [Nat.reduceSub, pow_one]; rfl)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_zero, pow_one]
      norm_num
    · refine (((hd0.pow 2).mul hd2).congr_of_eventuallyEq (Eventually.of_forall fun _ => by
        simp only [Nat.reduceSub]; rfl)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      norm_num
  have hComp : HasDerivAt (fun x => AppF.Prop01Model.scaledEulerianJet g j (Z x))
      ((((j : ℝ) - 1) * g (Z s) ^ (j - 2) * deriv g (Z s) * iteratedDeriv j g (Z s) +
        g (Z s) ^ (j - 1) * iteratedDeriv (j + 1) g (Z s)) * (H s ^ 2)⁻¹) s :=
    hJetDeriv.comp s (hZ s)
  rw [naturalDerivative, hComp.deriv]
  simp only [AppF.Prop01Model.scaledEulerianJet, iteratedDeriv_one, Nat.add_sub_cancel]
  rw [← hGraph s]
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl
  · simp only [Nat.cast_one, sub_self, zero_mul, zero_add, Nat.sub_self, pow_zero, one_mul]
    field_simp [(hH s).ne']
  · simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, show (2 : ℝ) - 1 = 1 by norm_num, one_mul]
    field_simp [(hH s).ne']
  · simp only [Nat.cast_ofNat, Nat.reduceSub, show (3 : ℝ) - 1 = 2 by norm_num]
    field_simp [(hH s).ne']

private theorem jointSpatialJets_timeSubset {n : ℕ} {D U : Set ℝ} {F : ℝ → ℝ → ℝ}
    (hF : JointSpatialJets n (fun (t : D) => F t)) (hUD : U ⊆ D) :
    JointSpatialJets n (fun (t : U) => F t) := by
  let lift (t : U) : D := ⟨t, hUD t.2⟩
  have hLift : Continuous lift := continuous_subtype_val.subtype_mk _
  exact ⟨fun t => hF.slices (lift t), fun j hj => (hF.joint j hj).comp
    ((hLift.comp continuous_fst).prodMk continuous_snd)⟩

private theorem jointSpatialJets_const_mul {T : Type*} [TopologicalSpace T] {n : ℕ}
    (c : ℝ) {f : T → ℝ → ℝ} (hf : JointSpatialJets n f) :
    JointSpatialJets n (fun t x => c * f t x) :=
  (JointSpatialJets.constant_in_space (continuous_const : Continuous fun _ : T => c)).mul hf

private theorem jointSpatialJets_sub {T : Type*} [TopologicalSpace T] {n : ℕ}
    {f g : T → ℝ → ℝ} (hf : JointSpatialJets n f) (hg : JointSpatialJets n g) :
    JointSpatialJets n (fun t x => f t x - g t x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private theorem nextAT_jets {U : Set ℝ} {k : ℕ} (j : ℕ)
    {H Ht a1 aj aT_j aT₁ : ℝ → ℝ → ℝ}
    (hH : JointSpatialJets (k + 1) (fun (t : U) => H t))
    (hHt : JointSpatialJets (k + 1) (fun (t : U) => Ht t))
    (hA1 : JointSpatialJets (k + 1) (fun (t : U) => a1 t))
    (hAj : JointSpatialJets (k + 1) (fun (t : U) => aj t))
    (hAT1 : JointSpatialJets (k + 1) (fun (t : U) => aT₁ t))
    (hATj : JointSpatialJets (k + 1) (fun (t : U) => aT_j t)) :
    JointSpatialJets k (fun (t : U) x =>
      3 * H t x ^ 2 * Ht t x * deriv (aj t) x + H t x ^ 3 * deriv (aT_j t) x -
        ((j : ℝ) - 1) * (aT₁ t x * aj t x + a1 t x * aT_j t x)) := by
  have hHk := hH.of_le (Nat.le_succ k)
  have hH2 : JointSpatialJets k (fun (t : U) x => H t.1 x ^ 2) := by
    simpa only [pow_two] using hHk.mul hHk
  have hH3 : JointSpatialJets k (fun (t : U) x => H t.1 x ^ 3) := by
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using hHk.mul (hHk.mul hHk)
  have hT1 := ((jointSpatialJets_const_mul (3 : ℝ) hH2).mul (hHt.of_le (Nat.le_succ k))).mul hAj.deriv
  have hT2 := hH3.mul hATj.deriv
  have hT3 := jointSpatialJets_const_mul ((j : ℝ) - 1)
    (((hAT1.of_le (Nat.le_succ k)).mul (hAj.of_le (Nat.le_succ k))).add
      ((hA1.of_le (Nat.le_succ k)).mul (hATj.of_le (Nat.le_succ k))))
  exact jointSpatialJets_sub (hT1.add hT2) hT3

private theorem continuousAt_hasDerivWithinAt_eval {D : Set ℝ} {s : ℝ} {f g : ℝ → C(Icc s s, ℝ)}
    {t : ℝ} (hf : HasDerivWithinAt f (g t) D t) :
    HasDerivWithinAt (fun r => f r ⟨s, le_rfl, le_rfl⟩) (g t ⟨s, le_rfl, le_rfl⟩) D t := by
  let ev : C(Icc s s, ℝ) →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun φ => φ ⟨s, le_rfl, le_rfl⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      cont := continuous_eval.comp (continuous_id.prodMk continuous_const) }
  exact ev.hasFDerivAt.comp_hasDerivWithinAt t hf

/-- The physical-time derivatives of `labelJet` through order 4 and the algebraic
material-jet identity `6 * H * ∂_t a_j = materialJet (T / H) (D^i e) a j`. -/
theorem labelJet_time_derivatives {L : ℝ} {T : WithTop ℝ} {tb : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {π : ℝ → Pressure L} {A Z : ℝ → ℝ → ℝ}
    (hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u π A Z)
    (htb : tb ∈ lifespan T)
    (hPos : ∀ t ∈ lifespan T, ∀ z, 0 < h t z)
    (hG_jets : JointSpatialJets 10 (fun (t : lifespan T) => liftCircle L (h t)))
    (hH_jets : JointSpatialJets 10 (fun (t : lifespan T) => labelHeight h Z t))
    (hE_jets : JointSpatialJets 8 (fun (t : lifespan T) => labelError 1 1 h u π Z t))
    (hT_cont : Continuous (fun t : lifespan T => tension 1 1 h u π t))
    (hHeight_time : ∀ (n : ℕ), n ≤ 8 → ∀ a b : ℝ, a ≤ b →
      let H := labelHeight h Z
      let Ht (t s : ℝ) := (1 / 6 : ℝ) *
        (1 - (tension 1 1 h u π t - labelError 1 1 h u π Z t s) / H t s)
      ∃ f g : ℝ → C(Icc a b, ℝ),
        ContinuousOn f (lifespan T) ∧ ContinuousOn g (lifespan T) ∧
        (∀ t ∈ lifespan T, ∀ s : Icc a b,
          f t s = iteratedDeriv n (H t) s ∧ g t s = iteratedDeriv n (Ht t) s) ∧
        ∀ t ∈ lifespan T, HasDerivWithinAt f (g t) (lifespan T) t) :
    ∃ aTime_phys : ℕ → ℝ → ℝ → ℝ,
      (∀ t ∈ Icc 0 tb, ∀ s : ℝ, ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        HasDerivWithinAt (fun r => labelJet h Z r j s) (aTime_phys j t s) (Icc 0 tb) t ∧
        6 * labelHeight h Z t s * aTime_phys j t s =
          materialJet (tension 1 1 h u π t / labelHeight h Z t s)
            (fun i => ((naturalDerivative (labelHeight h Z t))^[i])
              (fun x => labelError 1 1 h u π Z t x / labelHeight h Z t x) s)
            (fun i => labelJet h Z t i s) j) := by
  let U := Icc (0 : ℝ) tb
  let H := labelHeight h Z
  let E := labelError 1 1 h u π Z
  let Tc := tension 1 1 h u π
  let e (t x : ℝ) := E t x / H t x
  let G (t x : ℝ) := 1 - Tc t / H t x + e t x
  let Ht (t x : ℝ) := (1 / 6 : ℝ) * G t x
  let D (t : ℝ) := naturalDerivative (H t)
  let aT₁ (t x : ℝ) := 2 * H t x * Ht t x * deriv (H t) x + H t x ^ 2 * deriv (Ht t) x
  let nextAT (j : ℕ) (aT_j : ℝ → ℝ → ℝ) (t x : ℝ) :=
    3 * H t x ^ 2 * Ht t x * deriv (fun y => labelJet h Z t j y) x +
      H t x ^ 3 * deriv (aT_j t) x -
      ((j : ℝ) - 1) * (aT₁ t x * labelJet h Z t j x + labelJet h Z t 1 x * aT_j t x)
  let aT₂ := nextAT 1 aT₁
  let aT₃ := nextAT 2 aT₂
  let aT₄ := nextAT 3 aT₃
  let aTime_phys : ℕ → ℝ → ℝ → ℝ
    | 1 => aT₁
    | 2 => aT₂
    | 3 => aT₃
    | 4 => aT₄
    | _ => fun _ _ => 0
  have hSub : U ⊆ lifespan T := fun r hr =>
    ⟨hr.1, (WithTop.coe_le_coe.mpr hr.2).trans_lt htb.2⟩
  have hH_pos (t : ℝ) (ht : t ∈ lifespan T) (x : ℝ) : 0 < H t x := hPos t ht (Z x t : AddCircle L)
  have hH_u : JointSpatialJets 10 (fun (t : U) => H t) := jointSpatialJets_timeSubset hH_jets hSub
  have hE_u : JointSpatialJets 8 (fun (t : U) => E t) := jointSpatialJets_timeSubset hE_jets hSub
  have hT_u : Continuous (fun (t : U) => Tc t) :=
    hT_cont.comp (continuous_subtype_val.subtype_mk (fun t => hSub t.2))
  have hH_nz (t : U) (x : ℝ) : H t.1 x ≠ 0 := (hH_pos t.1 (hSub t.2) x).ne'
  have hInvH_u : JointSpatialJets 8 (fun (t : U) x => (H t.1 x)⁻¹) :=
    (hH_u.of_le (by norm_num)).inv hH_nz
  have he_u : JointSpatialJets 8 (fun (t : U) => e t) := hE_u.mul hInvH_u
  have hG_u : JointSpatialJets 8 (fun (t : U) => G t) :=
    (jointSpatialJets_sub
      (JointSpatialJets.constant_in_space (continuous_const : Continuous fun _ : U => (1 : ℝ)))
      ((JointSpatialJets.constant_in_space hT_u).mul hInvH_u)).add he_u
  have hHt_u : JointSpatialJets 8 (fun (t : U) => Ht t) := jointSpatialJets_const_mul (1 / 6 : ℝ) hG_u
  have hG_cd (t : ℝ) (ht : t ∈ lifespan T) : ContDiff ℝ 10 (liftCircle L (h t)) :=
    hG_jets.slices ⟨t, ht⟩
  have hA1_eq (t : ℝ) (ht : t ∈ lifespan T) (x : ℝ) :
      labelJet h Z t 1 x = H t x ^ 2 * deriv (H t) x :=
    labelJet_one_eq ((hG_cd t ht).of_le (by norm_num)) (hH_pos t ht)
      (fun _ => rfl) (fun s => hRed.inverseAxial s t ht) x
  have hAj_succ (t : ℝ) (ht : t ∈ lifespan T) {j : ℕ} (hj₁ : 1 ≤ j) (hj₃ : j ≤ 3) (x : ℝ) :
      labelJet h Z t (j + 1) x = H t x ^ 3 * deriv (fun y => labelJet h Z t j y) x -
        ((j : ℝ) - 1) * labelJet h Z t 1 x * labelJet h Z t j x := by
    have hD := naturalDerivative_labelJet_succ ((hG_cd t ht).of_le (by norm_num))
      (hH_pos t ht) (fun _ => rfl) (fun s => hRed.inverseAxial s t ht) hj₁ hj₃ x
    dsimp only [naturalDerivative, labelJet] at hD ⊢
    linarith [hD]
  have hA1_u : JointSpatialJets 9 (fun (t : U) => labelJet h Z t 1) := by
    have hPow : JointSpatialJets 9 (fun (t : U) x => H t.1 x ^ 2) := by
      simpa only [pow_two] using (hH_u.of_le (by norm_num)).mul (hH_u.of_le (by norm_num))
    have hProd := hPow.mul ((hH_u.of_le (by norm_num)).deriv)
    have hA1_fun (t : U) : labelJet h Z t.1 1 = fun y => H t.1 y ^ 2 * deriv (H t.1) y :=
      funext (hA1_eq t.1 (hSub t.2))
    refine ⟨fun t => ?_, fun k hk => ?_⟩
    · rw [hA1_fun t]
      exact hProd.slices t
    · have hEq : (fun p : U × ℝ => iteratedDeriv k (labelJet h Z p.1.1 1) p.2) =
          fun p => iteratedDeriv k (fun y => H p.1.1 y ^ 2 * deriv (H p.1.1) y) p.2 := by
        funext p; congr 1; exact hA1_fun p.1
      rw [hEq]
      exact hProd.joint k hk
  have hA_step {k : ℕ} {j : ℕ} (hj₁ : 1 ≤ j) (hj₃ : j ≤ 3)
      (hAj : JointSpatialJets (k + 1) (fun (t : U) => labelJet h Z t j)) (hk8 : k ≤ 8) :
      JointSpatialJets k (fun (t : U) => labelJet h Z t (j + 1)) := by
    have hH3 : JointSpatialJets k (fun (t : U) x => H t.1 x ^ 3) := by
      have hk10 : k ≤ 10 := by omega
      have hH_k := hH_u.of_le hk10
      simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using hH_k.mul (hH_k.mul hH_k)
    have hT1 := hH3.mul hAj.deriv
    have hT2 := jointSpatialJets_const_mul ((j : ℝ) - 1)
      ((hA1_u.of_le (by omega : k ≤ 9)).mul (hAj.of_le (Nat.le_succ k)))
    have hSubJ := jointSpatialJets_sub hT1 hT2
    have hStepFun (t : U) : labelJet h Z t.1 (j + 1) =
        fun y => H t.1 y ^ 3 * deriv (labelJet h Z t.1 j) y -
          ((j : ℝ) - 1) * (labelJet h Z t.1 1 y * labelJet h Z t.1 j y) := by
      funext y; linarith [hAj_succ t.1 (hSub t.2) hj₁ hj₃ y]
    refine ⟨fun t => ?_, fun m hm => ?_⟩
    · rw [hStepFun t]
      exact hSubJ.slices t
    · have hEq : (fun p : U × ℝ => iteratedDeriv m (labelJet h Z p.1.1 (j + 1)) p.2) =
          fun p => iteratedDeriv m (fun y => H p.1.1 y ^ 3 * deriv (labelJet h Z p.1.1 j) y -
            ((j : ℝ) - 1) * (labelJet h Z p.1.1 1 y * labelJet h Z p.1.1 j y)) p.2 := by
        funext p; congr 1; exact hStepFun p.1
      rw [hEq]
      exact hSubJ.joint m hm
  have hA2_u : JointSpatialJets 8 (fun (t : U) => labelJet h Z t 2) :=
    hA_step (by decide) (by decide) hA1_u (by decide)
  have hA3_u : JointSpatialJets 7 (fun (t : U) => labelJet h Z t 3) :=
    hA_step (by decide) (by decide) hA2_u (by decide)
  have hA4_u : JointSpatialJets 6 (fun (t : U) => labelJet h Z t 4) :=
    hA_step (by decide) (by decide) hA3_u (by decide)
  have hAT1_u : JointSpatialJets 7 (fun (t : U) => aT₁ t) := by
    have h2 : JointSpatialJets 7 (fun (t : U) x => 2 * H t.1 x * Ht t.1 x * deriv (H t.1) x) :=
      ((jointSpatialJets_const_mul (2 : ℝ) (hH_u.of_le (by decide : 7 ≤ 10))).mul
        (hHt_u.of_le (by decide : 7 ≤ 8))).mul ((hH_u.of_le (by decide : 7 + 1 ≤ 10)).deriv)
    have hH2 : JointSpatialJets 7 (fun (t : U) x => H t.1 x ^ 2) := by
      simpa only [pow_two] using
        (hH_u.of_le (by decide : 7 ≤ 10)).mul (hH_u.of_le (by decide : 7 ≤ 10))
    exact h2.add (hH2.mul ((hHt_u.of_le (by decide : 7 + 1 ≤ 8)).deriv))
  have hAT2_u : JointSpatialJets 6 (fun (t : U) => aT₂ t) :=
    nextAT_jets (a1 := fun r => labelJet h Z r 1) (aj := fun r => labelJet h Z r 1) 1
      (hH_u.of_le (by decide : 6 + 1 ≤ 10)) (hHt_u.of_le (by decide : 6 + 1 ≤ 8))
      (hA1_u.of_le (by decide : 6 + 1 ≤ 9)) (hA1_u.of_le (by decide : 6 + 1 ≤ 9))
      (hAT1_u.of_le (by decide : 6 + 1 ≤ 7)) (hAT1_u.of_le (by decide : 6 + 1 ≤ 7))
  have hAT3_u : JointSpatialJets 5 (fun (t : U) => aT₃ t) :=
    nextAT_jets (a1 := fun r => labelJet h Z r 1) (aj := fun r => labelJet h Z r 2) 2
      (hH_u.of_le (by decide : 5 + 1 ≤ 10)) (hHt_u.of_le (by decide : 5 + 1 ≤ 8))
      (hA1_u.of_le (by decide : 5 + 1 ≤ 9)) (hA2_u.of_le (by decide : 5 + 1 ≤ 8))
      (hAT1_u.of_le (by decide : 5 + 1 ≤ 7)) (hAT2_u.of_le (by decide : 5 + 1 ≤ 6))
  have hTime_H (n : ℕ) (hn : n ≤ 8) (t : ℝ) (ht : t ∈ U) (s : ℝ) :
      HasDerivWithinAt (fun r => iteratedDeriv n (H r) s) (iteratedDeriv n (Ht t) s) U t := by
    obtain ⟨f, g, _, _, hVal, hfDeriv⟩ := hHeight_time n hn s s le_rfl
    have hd := (continuousAt_hasDerivWithinAt_eval (hfDeriv t (hSub ht))).mono hSub
    refine hd.congr (fun r hr => ?_) ?_ |>.congr_deriv ?_
    · exact (hVal r (hSub hr) ⟨s, le_rfl, le_rfl⟩).1.symm
    · exact (hVal t (hSub ht) ⟨s, le_rfl, le_rfl⟩).1.symm
    · have hgEq := (hVal t (hSub ht) ⟨s, le_rfl, le_rfl⟩).2
      have hHt_eq (x : ℝ) : (1 / 6 : ℝ) * (1 - (Tc t - E t x) / H t x) = Ht t x := by
        dsimp only [Ht, G, e]
        ring
      have hHtFun : (fun x => (1 / 6 : ℝ) * (1 - (Tc t - E t x) / H t x)) = Ht t := funext hHt_eq
      dsimp only at hgEq
      rw [hHtFun] at hgEq
      exact hgEq
  have hTime_H0 (t : ℝ) (ht : t ∈ U) (s : ℝ) :
      HasDerivWithinAt (fun r => H r s) (Ht t s) U t := by
    simpa only [iteratedDeriv_zero] using hTime_H 0 (by decide) t ht s
  have hTime_H1 (t : ℝ) (ht : t ∈ U) (s : ℝ) :
      HasDerivWithinAt (fun r => deriv (H r) s) (deriv (Ht t) s) U t := by
    simpa only [iteratedDeriv_one] using hTime_H 1 (by decide) t ht s
  have hTime_1 (t : ℝ) (ht : t ∈ U) (s : ℝ) :
      HasDerivWithinAt (fun r => labelJet h Z r 1 s) (aT₁ t s) U t := by
    have hd := (((hTime_H0 t ht s).fun_pow 2).fun_mul (hTime_H1 t ht s)).congr
      (fun r hr => hA1_eq r (hSub hr) s) (hA1_eq t (hSub ht) s)
    refine hd.congr_deriv ?_
    dsimp only [aT₁]
    norm_num
  have hTime_step {j : ℕ} (hj₁ : 1 ≤ j) (hj₃ : j ≤ 3) {aT_j : ℝ → ℝ → ℝ}
      (hAj_u : JointSpatialJets 1 (fun (t : U) => labelJet h Z t j))
      (hATj_u : JointSpatialJets 1 (fun (t : U) => aT_j t))
      (hTime_j : ∀ t ∈ U, ∀ x, HasDerivWithinAt (fun r => labelJet h Z r j x) (aT_j t x) U t)
      (t : ℝ) (ht : t ∈ U) (s : ℝ) :
      HasDerivWithinAt (fun r => labelJet h Z r (j + 1) s) (nextAT j aT_j t s) U t := by
    have hD_aj : HasDerivWithinAt (fun r => deriv (fun y => labelJet h Z r j y) s)
        (deriv (aT_j t) s) U t := by
      simpa only [iteratedDeriv_one] using
        hasDerivWithinAt_iteratedDeriv_of_timeDerivative ordConnected_Icc hAj_u hATj_u hTime_j ⟨t, ht⟩ s
    have hH3_d := ((hTime_H0 t ht s).fun_pow 3).fun_mul hD_aj
    have hProd_d := ((hTime_1 t ht s).fun_mul (hTime_j t ht s)).const_mul ((j : ℝ) - 1)
    have hDiff := hH3_d.fun_sub hProd_d
    refine (hDiff.congr
      (fun r hr => by
        change labelJet h Z r (j + 1) s =
          H r s ^ 3 * deriv (fun y => labelJet h Z r j y) s -
            ((j : ℝ) - 1) * (labelJet h Z r 1 s * labelJet h Z r j s)
        linarith [hAj_succ r (hSub hr) hj₁ hj₃ s])
      (by
        change labelJet h Z t (j + 1) s =
          H t s ^ 3 * deriv (fun y => labelJet h Z t j y) s -
            ((j : ℝ) - 1) * (labelJet h Z t 1 s * labelJet h Z t j s)
        linarith [hAj_succ t (hSub ht) hj₁ hj₃ s])).congr_deriv ?_
    dsimp only [nextAT]
    ring
  have hTime_2 (t : ℝ) (ht : t ∈ U) (s : ℝ) :
      HasDerivWithinAt (fun r => labelJet h Z r 2 s) (aT₂ t s) U t :=
    hTime_step (by decide) (by decide) (hA1_u.of_le (by decide)) (hAT1_u.of_le (by decide))
      hTime_1 t ht s
  have hTime_3 (t : ℝ) (ht : t ∈ U) (s : ℝ) :
      HasDerivWithinAt (fun r => labelJet h Z r 3 s) (aT₃ t s) U t :=
    hTime_step (by decide) (by decide) (hA2_u.of_le (by decide)) (hAT2_u.of_le (by decide))
      hTime_2 t ht s
  have hTime_4 (t : ℝ) (ht : t ∈ U) (s : ℝ) :
      HasDerivWithinAt (fun r => labelJet h Z r 4 s) (aT₄ t s) U t :=
    hTime_step (by decide) (by decide) (hA3_u.of_le (by decide)) (hAT3_u.of_le (by decide))
      hTime_3 t ht s
  -- Material polynomial verification at each `(t, s)`
  have hMat (t : ℝ) (ht : t ∈ U) (s : ℝ) :
      ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        6 * H t s * aTime_phys j t s =
          materialJet (Tc t / H t s) (fun i => ((D t)^[i]) (e t) s) (fun i => labelJet h Z t i s) j := by
    have htL := hSub ht
    have hH_cd : ContDiff ℝ 10 (H t) := hH_jets.slices ⟨t, htL⟩
    have he_cd : ContDiff ℝ 8 (e t) := he_u.slices ⟨t, ht⟩
    have hA1_cd : ContDiff ℝ 9 (fun y => labelJet h Z t 1 y) := hA1_u.slices ⟨t, ht⟩
    have hA2_cd : ContDiff ℝ 8 (fun y => labelJet h Z t 2 y) := hA2_u.slices ⟨t, ht⟩
    have hA3_cd : ContDiff ℝ 7 (fun y => labelJet h Z t 3 y) := hA3_u.slices ⟨t, ht⟩
    have hDiffH (x : ℝ) : DifferentiableAt ℝ (H t) x := (hH_cd.differentiable (by norm_num)) x
    have hDiffE (k : ℕ) (hk : k ≤ 3) (x : ℝ) :
        DifferentiableAt ℝ (fun y => ((D t)^[k]) (e t) y) x := by
      have hc : ContDiff ℝ ((8 - k : ℕ) : ℕ∞ω) ((D t)^[k] (e t)) := by
        induction k with
        | zero => exact he_cd
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          have hc1 : ContDiff ℝ ((8 - k - 1 : ℕ) : ℕ∞ω) (deriv ((D t)^[k] (e t))) := by
            have hSubC : ((8 - k - 1 + 1 : ℕ) : ℕ∞ω) ≤ ((8 - k : ℕ) : ℕ∞ω) := by
              exact_mod_cast (by omega : 8 - k - 1 + 1 ≤ 8 - k)
            have h1 := ((ih (by omega)).of_le hSubC)
            rw [Nat.cast_add, Nat.cast_one] at h1
            exact (contDiff_succ_iff_deriv.mp h1).2.2
          have hH_sub : ContDiff ℝ ((8 - k - 1 : ℕ) : ℕ∞ω) (fun y => H t y ^ 3) :=
            ((hH_cd.of_le (by exact_mod_cast (by omega : 8 - k - 1 ≤ 10))).pow 3)
          change ContDiff ℝ ((8 - (k + 1) : ℕ) : ℕ∞ω)
            (fun x => H t x ^ 3 * deriv ((D t)^[k] (e t)) x)
          rw [show 8 - (k + 1) = 8 - k - 1 by omega]
          exact hH_sub.mul hc1
      exact hc.differentiable (by exact_mod_cast (by omega : 8 - k ≠ 0)) x
    -- Check `6 * H t x * aT₁ t x = materialJet ... 1` pointwise in `x`!
    let En (i : ℕ) (y : ℝ) := ((D t)^[i]) (e t) y
    let a (i : ℕ) (y : ℝ) := labelJet h Z t i y
    let θ (y : ℝ) := Tc t / H t y
    have hDθ (y : ℝ) : D t θ y = -θ y * a 1 y := by
      have hd : HasDerivAt θ (-Tc t * deriv (H t) y / H t y ^ 2) y := by
        have hInv := (hDiffH y).hasDerivAt.inv (hH_pos t htL y).ne'
        have hMul := hInv.const_mul (Tc t)
        refine hMul.congr_deriv ?_
        ring
      dsimp only [D, a]
      rw [naturalDerivative, hd.deriv, hA1_eq t htL y]
      dsimp only [θ]
      field_simp [(hH_pos t htL y).ne']
    have hDa (i : ℕ) (hi₁ : 1 ≤ i) (hi₃ : i ≤ 3) (y : ℝ) :
        D t (a i) y = ((i : ℝ) - 1) * a 1 y * a i y + a (i + 1) y :=
      naturalDerivative_labelJet_succ ((hG_cd t htL).of_le (by norm_num))
        (hH_pos t htL) (fun _ => rfl) (fun x => hRed.inverseAxial x t htL) hi₁ hi₃ y
    have hDiffθ (y : ℝ) : DifferentiableAt ℝ θ y :=
      ((hDiffH y).inv (hH_pos t htL y).ne').const_mul (Tc t)
    have hDiffa (i : ℕ) (hi : i ≤ 3) (y : ℝ) : DifferentiableAt ℝ (a i) y := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
      · have h0 : a 0 = H t := by
          funext z
          simp only [a, labelJet, AppF.Prop01Model.scaledEulerianJet, Nat.zero_sub, pow_zero,
            one_mul, iteratedDeriv_zero]
          rfl
        rw [h0]
        exact hDiffH y
      · exact (hA1_cd.differentiable (by norm_num)) y
      · exact (hA2_cd.differentiable (by norm_num)) y
      · exact (hA3_cd.differentiable (by norm_num)) y
    have hP1 (y : ℝ) : 6 * H t y * aT₁ t y = (2 - θ y + 2 * En 0 y) * a 1 y + En 1 y := by
      have hdHt : HasDerivAt (Ht t)
          ((1 / 6 : ℝ) * (Tc t * deriv (H t) y / H t y ^ 2 + deriv (e t) y)) y := by
        have hInv := (hDiffH y).hasDerivAt.inv (hH_pos t htL y).ne'
        have hTc := hInv.const_mul (Tc t)
        have hSubD := ((hasDerivAt_const y (1 : ℝ)).sub hTc).add (hDiffE 0 (by decide) y).hasDerivAt
        refine (hSubD.const_mul (1 / 6 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_) |>.congr_deriv ?_
        · dsimp only [Ht, G, e, Pi.sub_apply, Pi.add_apply, Pi.inv_apply, Function.iterate_zero,
            id_eq]
          ring
        · dsimp only [Pi.sub_apply, Pi.add_apply, Function.iterate_zero, id_eq]
          ring
      dsimp only [aT₁]
      rw [hdHt.deriv]
      have hHtVal : Ht t y = (1 / 6 : ℝ) * (1 - θ y + En 0 y) := by
        dsimp only [Ht, G, θ, En, Function.iterate_zero, id_eq]
      rw [hHtVal]
      have ha1Val : a 1 y = H t y ^ 2 * deriv (H t) y := hA1_eq t htL y
      have he1Val : En 1 y = H t y ^ 3 * deriv (e t) y := rfl
      rw [ha1Val, he1Val]
      dsimp only [θ, En]
      field_simp [(hH_pos t htL y).ne']
      ring
    have hP1_all (y : ℝ) : 6 * H t y * aT₁ t y =
        (2 - θ y + 2 * En 0 y) * a 1 y + En 1 y := hP1 y
    have hNext_eq {j : ℕ} {aT_j : ℝ → ℝ → ℝ} (haTj_d : ∀ y, DifferentiableAt ℝ (aT_j t) y)
        (y : ℝ) :
        6 * H t y * nextAT j aT_j t y =
          3 * G t y * D t (a j) y + D t (fun z => 6 * H t z * aT_j t z) y -
            (j : ℝ) * a 1 y * (6 * H t y * aT_j t y) -
            ((j : ℝ) - 1) * (6 * H t y * aT₁ t y) * a j y := by
      have hDP : deriv (fun z => 6 * H t z * aT_j t z) y =
          6 * deriv (H t) y * aT_j t y + 6 * H t y * deriv (aT_j t) y := by
        have hd := (((hDiffH y).hasDerivAt.const_mul 6).fun_mul (haTj_d y).hasDerivAt).deriv
        exact hd
      have hG6 : G t y = 6 * Ht t y := by dsimp only [Ht]; ring
      dsimp only [nextAT, D, naturalDerivative, a]
      rw [hDP, hG6, hA1_eq t htL y]
      ring
    let Q1 (y : ℝ) : ℝ := (2 - θ y + 2 * En 0 y) * a 1 y + En 1 y
    let Q2 (y : ℝ) : ℝ := (5 - 4 * θ y + 5 * En 0 y) * a 2 y +
      (2 * θ y - 2 * En 0 y - 2) * a 1 y ^ 2 + En 1 y * a 1 y + En 2 y
    let Q3 (y : ℝ) : ℝ := (8 - 7 * θ y + 8 * En 0 y) * a 3 y +
      (-6 * θ y + 4 * En 0 y + 4) * a 1 y ^ 3 +
      (10 * θ y - 8 * En 0 y - 8) * a 1 y * a 2 y +
      En 1 y * (-4 * a 1 y ^ 2 + 5 * a 2 y) - En 2 y * a 1 y + En 3 y
    have hD_Q1 (y : ℝ) : D t Q1 y =
        (2 - θ y + 2 * En 0 y) * D t (a 1) y + (-D t θ y + 2 * D t (En 0) y) * a 1 y +
          D t (En 1) y := by
      have hd1 : HasDerivAt (fun z => 2 - θ z + 2 * En 0 z)
          (-deriv θ y + 2 * deriv (En 0) y) y := by
        have h := ((hasDerivAt_const y (2 : ℝ)).fun_sub (hDiffθ y).hasDerivAt).fun_add
          ((hDiffE 0 (by decide) y).hasDerivAt.const_mul 2)
        exact h.congr_deriv (by ring)
      have hdQ := (hd1.fun_mul (hDiffa 1 (by decide) y).hasDerivAt).fun_add
        (hDiffE 1 (by decide) y).hasDerivAt
      dsimp only [D]
      rw [naturalDerivative, hdQ.deriv]
      dsimp only [naturalDerivative]
      ring
    have hP2_all (y : ℝ) : 6 * H t y * aT₂ t y = Q2 y := by
      have hAT1_d (z : ℝ) : DifferentiableAt ℝ (aT₁ t) z :=
        ((hAT1_u.slices ⟨t, ht⟩).differentiable (by norm_num)) z
      have hEq := hNext_eq (j := 1) hAT1_d y
      have hDerivEq : deriv (fun z => 6 * H t z * aT₁ t z) y = deriv Q1 y :=
        Filter.EventuallyEq.deriv_eq (Eventually.of_forall hP1_all)
      have hDQ : D t (fun z => 6 * H t z * aT₁ t z) y = D t Q1 y := by
        dsimp only [D, naturalDerivative]
        rw [hDerivEq]
      rw [hDQ, hD_Q1 y, hP1_all y] at hEq
      have hS1 := hDa 1 (by decide) (by decide) y
      have hDe0 : D t (En 0) y = En 1 y := rfl
      have hDe1 : D t (En 1) y = En 2 y := rfl
      rw [hEq, hDθ y, hDe0, hDe1, hS1]
      dsimp only [Q1, Q2, G, En, θ, a]
      norm_num
      ring
    have hD_Q2 (y : ℝ) : D t Q2 y =
        (5 - 4 * θ y + 5 * En 0 y) * D t (a 2) y + (-4 * D t θ y + 5 * D t (En 0) y) * a 2 y +
        (2 * D t θ y - 2 * D t (En 0) y) * a 1 y ^ 2 +
        (2 * θ y - 2 * En 0 y - 2) * (2 * a 1 y * D t (a 1) y) +
        D t (En 1) y * a 1 y + En 1 y * D t (a 1) y + D t (En 2) y := by
      have hd_c1 : HasDerivAt (fun z => 5 - 4 * θ z + 5 * En 0 z)
          (-4 * deriv θ y + 5 * deriv (En 0) y) y := by
        have h := ((hasDerivAt_const y (5 : ℝ)).fun_sub
          ((hDiffθ y).hasDerivAt.const_mul 4)).fun_add
          ((hDiffE 0 (by decide) y).hasDerivAt.const_mul 5)
        exact h.congr_deriv (by ring)
      have hd_c2 : HasDerivAt (fun z => 2 * θ z - 2 * En 0 z - 2)
          (2 * deriv θ y - 2 * deriv (En 0) y) y := by
        have h := (((hDiffθ y).hasDerivAt.const_mul 2).fun_sub
          ((hDiffE 0 (by decide) y).hasDerivAt.const_mul 2)).fun_sub (hasDerivAt_const y (2 : ℝ))
        exact h.congr_deriv (by ring)
      have hd_a1sq : HasDerivAt (fun z => a 1 z ^ 2) (2 * a 1 y * deriv (a 1) y) y := by
        simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
          (hDiffa 1 (by decide) y).hasDerivAt.fun_pow 2
      have hdQ := (((hd_c1.fun_mul (hDiffa 2 (by decide) y).hasDerivAt).fun_add
        (hd_c2.fun_mul hd_a1sq)).fun_add
        ((hDiffE 1 (by decide) y).hasDerivAt.fun_mul (hDiffa 1 (by decide) y).hasDerivAt)).fun_add
        (hDiffE 2 (by decide) y).hasDerivAt
      dsimp only [D]
      rw [naturalDerivative, hdQ.deriv]
      dsimp only [naturalDerivative]
      ring
    have hP3_all (y : ℝ) : 6 * H t y * aT₃ t y = Q3 y := by
      have hAT2_d (z : ℝ) : DifferentiableAt ℝ (aT₂ t) z :=
        ((hAT2_u.slices ⟨t, ht⟩).differentiable (by norm_num)) z
      have hEq := hNext_eq (j := 2) hAT2_d y
      have hDerivEq : deriv (fun z => 6 * H t z * aT₂ t z) y = deriv Q2 y :=
        Filter.EventuallyEq.deriv_eq (Eventually.of_forall hP2_all)
      have hDQ : D t (fun z => 6 * H t z * aT₂ t z) y = D t Q2 y := by
        dsimp only [D, naturalDerivative]
        rw [hDerivEq]
      rw [hDQ, hD_Q2 y, hP1_all y, hP2_all y] at hEq
      have hS1 := hDa 1 (by decide) (by decide) y
      have hS2 := hDa 2 (by decide) (by decide) y
      have hDe0 : D t (En 0) y = En 1 y := rfl
      have hDe1 : D t (En 1) y = En 2 y := rfl
      have hDe2 : D t (En 2) y = En 3 y := rfl
      rw [hEq, hDθ y, hDe0, hDe1, hDe2, hS1, hS2]
      dsimp only [Q1, Q2, Q3, G, En, θ, a]
      norm_num
      ring
    have hD_Q3 (y : ℝ) : D t Q3 y =
        (8 - 7 * θ y + 8 * En 0 y) * D t (a 3) y + (-7 * D t θ y + 8 * D t (En 0) y) * a 3 y +
        (-6 * D t θ y + 4 * D t (En 0) y) * a 1 y ^ 3 +
        (-6 * θ y + 4 * En 0 y + 4) * (3 * a 1 y ^ 2 * D t (a 1) y) +
        (10 * D t θ y - 8 * D t (En 0) y) * a 1 y * a 2 y +
        (10 * θ y - 8 * En 0 y - 8) * (D t (a 1) y * a 2 y + a 1 y * D t (a 2) y) +
        D t (En 1) y * (-4 * a 1 y ^ 2 + 5 * a 2 y) +
        En 1 y * (-8 * a 1 y * D t (a 1) y + 5 * D t (a 2) y) -
        (D t (En 2) y * a 1 y + En 2 y * D t (a 1) y) + D t (En 3) y := by
      have hd_c1 : HasDerivAt (fun z => 8 - 7 * θ z + 8 * En 0 z)
          (-7 * deriv θ y + 8 * deriv (En 0) y) y := by
        have h := ((hasDerivAt_const y (8 : ℝ)).fun_sub
          ((hDiffθ y).hasDerivAt.const_mul 7)).fun_add
          ((hDiffE 0 (by decide) y).hasDerivAt.const_mul 8)
        exact h.congr_deriv (by ring)
      have hd_c2 : HasDerivAt (fun z => -6 * θ z + 4 * En 0 z + 4)
          (-6 * deriv θ y + 4 * deriv (En 0) y) y := by
        have h := (((hDiffθ y).hasDerivAt.const_mul (-6 : ℝ)).fun_add
          ((hDiffE 0 (by decide) y).hasDerivAt.const_mul 4)).fun_add (hasDerivAt_const y (4 : ℝ))
        exact h.congr_deriv (by ring)
      have hd_a1cu : HasDerivAt (fun z => a 1 z ^ 3) (3 * a 1 y ^ 2 * deriv (a 1) y) y := by
        simpa only [Nat.cast_ofNat, Nat.reduceSub] using
          (hDiffa 1 (by decide) y).hasDerivAt.fun_pow 3
      have hd_c3 : HasDerivAt (fun z => (10 * θ z - 8 * En 0 z - 8) * a 1 z)
          ((10 * deriv θ y - 8 * deriv (En 0) y) * a 1 y +
            (10 * θ y - 8 * En 0 y - 8) * deriv (a 1) y) y := by
        have hc := (((hDiffθ y).hasDerivAt.const_mul 10).fun_sub
          ((hDiffE 0 (by decide) y).hasDerivAt.const_mul 8)).fun_sub (hasDerivAt_const y (8 : ℝ))
        exact (hc.congr_deriv (by ring)).fun_mul (hDiffa 1 (by decide) y).hasDerivAt
      have hd_a1sq : HasDerivAt (fun z => -4 * a 1 z ^ 2 + 5 * a 2 z)
          (-8 * a 1 y * deriv (a 1) y + 5 * deriv (a 2) y) y := by
        have h1 := ((hDiffa 1 (by decide) y).hasDerivAt.fun_pow 2).const_mul (-4 : ℝ)
        have h2 := (hDiffa 2 (by decide) y).hasDerivAt.const_mul 5
        exact (h1.fun_add h2).congr_deriv (by ring)
      have hdQ := (((((hd_c1.fun_mul (hDiffa 3 (by decide) y).hasDerivAt).fun_add
        (hd_c2.fun_mul hd_a1cu)).fun_add
        (hd_c3.fun_mul (hDiffa 2 (by decide) y).hasDerivAt)).fun_add
        ((hDiffE 1 (by decide) y).hasDerivAt.fun_mul hd_a1sq)).fun_sub
        ((hDiffE 2 (by decide) y).hasDerivAt.fun_mul (hDiffa 1 (by decide) y).hasDerivAt)).fun_add
        (hDiffE 3 (by decide) y).hasDerivAt
      dsimp only [D]
      rw [naturalDerivative, hdQ.deriv]
      dsimp only [naturalDerivative]
      ring
    have hP4_s : 6 * H t s * aT₄ t s =
        materialJet (θ s) (fun i => En i s) (fun i => a i s) 4 := by
      have hAT3_d (z : ℝ) : DifferentiableAt ℝ (aT₃ t) z :=
        ((hAT3_u.slices ⟨t, ht⟩).differentiable (by norm_num)) z
      have hEq := hNext_eq (j := 3) hAT3_d s
      have hDerivEq : deriv (fun z => 6 * H t z * aT₃ t z) s = deriv Q3 s :=
        Filter.EventuallyEq.deriv_eq (Eventually.of_forall hP3_all)
      have hDQ : D t (fun z => 6 * H t z * aT₃ t z) s = D t Q3 s := by
        dsimp only [D, naturalDerivative]
        rw [hDerivEq]
      rw [hDQ, hD_Q3 s, hP1_all s, hP3_all s] at hEq
      have hS1 := hDa 1 (by decide) (by decide) s
      have hS2 := hDa 2 (by decide) (by decide) s
      have hS3 := hDa 3 (by decide) (by decide) s
      have hDe0 : D t (En 0) s = En 1 s := rfl
      have hDe1 : D t (En 1) s = En 2 s := rfl
      have hDe2 : D t (En 2) s = En 3 s := rfl
      have hDe3 : D t (En 3) s = En 4 s := rfl
      rw [hEq, hDθ s, hDe0, hDe1, hDe2, hDe3, hS1, hS2, hS3]
      simp only [materialJet, AppE.Lemma01Material.remainder]
      dsimp only [Q3, G, θ, En, a]
      norm_num
      ring
    intro j hj₁ hj₄
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl
    · simpa [aTime_phys, materialJet, θ, En, a] using hP1_all s
    · simpa [aTime_phys, materialJet, Q2, θ, En, a] using hP2_all s
    · simpa [aTime_phys, materialJet, Q3, θ, En, a] using hP3_all s
    · exact hP4_s
  refine ⟨aTime_phys, fun t ht s j hj₁ hj₄ => ⟨?_, ?_⟩⟩
  · rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl
    · exact hTime_1 t ht s
    · exact hTime_2 t ht s
    · exact hTime_3 t ht s
    · exact hTime_4 t ht s
  · have hM := hMat t ht s j hj₁ hj₄
    dsimp only [H, Tc, E, e, D] at hM
    exact hM

/-- Restricting a `VolumeLabelReduction` to a subset of its time interval. -/
theorem volumeLabelReduction_mono {L η γ t₀ : ℝ} {D₁ D₂ : Set ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {π : ℝ → Pressure L} {A Z : ℝ → ℝ → ℝ}
    (hSub : D₁ ⊆ D₂) (hRed : S02.Prop01.VolumeLabelReduction η γ D₂ t₀ h u π A Z) :
    S02.Prop01.VolumeLabelReduction η γ D₁ t₀ h u π A Z where
  forceBalance z t ht := hRed.forceBalance z t (hSub ht)
  massBalance z t ht := (hRed.massBalance z t (hSub ht)).mono hSub
  labelAxial z t ht := hRed.labelAxial z t (hSub ht)
  labelTime z t ht := (hRed.labelTime z t (hSub ht)).mono hSub
  labelTransport z t ht := (hRed.labelTransport z t (hSub ht)).mono hSub
  conservedVolume t ht := hRed.conservedVolume t (hSub ht)
  labelShift z t ht := hRed.labelShift z t (hSub ht)
  inverseLeft z t ht := hRed.inverseLeft z t (hSub ht)
  inverseRight l t ht := hRed.inverseRight l t (hSub ht)
  inverseAxial l t ht := hRed.inverseAxial l t (hSub ht)
  inverseTime l t ht := (hRed.inverseTime l t (hSub ht)).mono hSub
  radiusLaw l t ht := (hRed.radiusLaw l t (hSub ht)).mono hSub
  periodLength t ht := hRed.periodLength t (hSub ht)
  tensionLaw t ht := hRed.tensionLaw t (hSub ht)

/-- Initial fourth-jet pair modulus transported from `f.labelIso` to any `VolumeLabelReduction`
by constant shift on the volume circle. -/
theorem initial_pair_modulus_of_volumeLabelReduction
    {L s c κ A₀ a l r b B Kinit ε : ℝ} [Fact (0 < L)]
    {f : AppF.PositiveInitialNeckClass L s c κ A₀ a l r b B}
    {T : WithTop ℝ} {tb : ℝ} {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L}
    {π : ℝ → Pressure L} {A Z : ℝ → ℝ → ℝ}
    (htb : tb ∈ lifespan T) (hInit : h 0 = f.val.val.continuousProfile)
    (hPos0 : ∀ z : ℝ, 0 < liftCircle L (h 0) z)
    (hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u π A Z)
    (hPair : ∀ x y : ℝ,
      |initialLabelFourthJet f.axialHeight f.labelIso.symm y -
          initialLabelFourthJet f.axialHeight f.labelIso.symm x| ≤
        Kinit * ε ^ (9 / 2 : ℝ) *
          ((f.labelHeight x + f.labelHeight y) / 2) ^ (4 * (3 - deltaZero) - deltaZero / 2) *
          (dist (x : AddCircle f.volumePeriod) (y : AddCircle f.volumePeriod)) ^ (1 / 2 : ℝ)) :
    ∀ x y : AddCircle (AppE.Lemma01Statement.volumePeriod h 0),
      let hRed' := volumeLabelReduction_mono
        (fun (_ : ℝ) hr => (⟨hr.1, (WithTop.coe_le_coe.mpr hr.2).trans_lt htb.2⟩ : _ ∈ lifespan T)) hRed
      |AppE.Lemma01Statement.jetOnCircle hRed' 4 0 x -
          AppE.Lemma01Statement.jetOnCircle hRed' 4 0 y| ≤
        Kinit * pairScale ε AppE.Lemma01Statement.kappa
          AppE.Lemma01Statement.meanExponent AppE.Lemma01Statement.alpha
          (AppE.Lemma01Statement.heightOnCircle hRed' 0 x)
          (AppE.Lemma01Statement.heightOnCircle hRed' 0 y) (dist x y) := by
  have hSub : Icc 0 tb ⊆ lifespan T := fun _ hr =>
    ⟨hr.1, (WithTop.coe_le_coe.mpr hr.2).trans_lt htb.2⟩
  have ht0 : (0 : ℝ) ∈ lifespan T := ⟨le_rfl, (WithTop.coe_le_coe.mpr htb.1).trans_lt htb.2⟩
  have ht0' : (0 : ℝ) ∈ Icc 0 tb := ⟨le_rfl, htb.1⟩
  let hRed' := volumeLabelReduction_mono hSub hRed
  have hPeriodEq : AppE.Lemma01Statement.volumePeriod h 0 = f.volumePeriod := by
    simp only [AppE.Lemma01Statement.volumePeriod, AppF.PositiveInitialNeckClass.volumePeriod,
      AppF.Prop01Model.initialLabelPeriod, S02.Prop01Labels.labelPeriod]
    simp_rw [hInit]
  let cShift : ℝ := A (f.labelIso.symm 0) 0 - 0
  have hDerivDiff (r : ℝ) : HasDerivAt (fun x => A (f.labelIso.symm x) 0 - x) 0 r := by
    have hA := (hRed.labelAxial (f.labelIso.symm r) 0 ht0).comp r
      (AppF.Prop01Model.hasDerivAt_initialLabelIso_symm Fact.out f.val.val.continuousProfile f.property r)
    refine (hA.sub (hasDerivAt_id r)).congr_deriv ?_
    have hPos_r : liftCircle L (h 0) (f.labelIso.symm r) ≠ 0 := (hPos0 _).ne'
    simp_rw [hInit] at hPos_r ⊢
    change liftCircle L f.val.val.continuousProfile (f.labelIso.symm r) ^ 2 *
      (liftCircle L f.val.val.continuousProfile (f.labelIso.symm r) ^ (2 : ℕ))⁻¹ - 1 = 0
    field_simp [hPos_r]
    ring
  have hShiftEq (r : ℝ) : A (f.labelIso.symm r) 0 - r = cShift :=
    is_const_of_deriv_eq_zero (fun x => (hDerivDiff x).differentiableAt)
      (fun x => (hDerivDiff x).deriv) r 0
  have hZEq (t : ℝ) : Z t 0 = f.labelIso.symm (t - cShift) := by
    have h1 := hShiftEq (f.labelIso (Z t 0))
    rw [f.labelIso.symm_apply_apply, hRed.inverseRight t 0 ht0] at h1
    have hIso : f.labelIso (Z t 0) = t - cShift := by linarith only [h1]
    rw [← hIso]
    exact (f.labelIso.symm_apply_apply _).symm
  intro x y
  induction x using Quotient.inductionOn with
  | _ rx =>
  induction y using Quotient.inductionOn with
  | _ ry =>
    dsimp only
    rw [AppE.Lemma01Statement.jetOnCircle_coe hRed' 4 ht0' rx,
      AppE.Lemma01Statement.jetOnCircle_coe hRed' 4 ht0' ry,
      AppE.Lemma01Statement.heightOnCircle_coe hRed' ht0' rx,
      AppE.Lemma01Statement.heightOnCircle_coe hRed' ht0' ry]
    have hJetEq (r : ℝ) : jet (liftCircle L (h 0)) 4 (Z r 0) =
        initialLabelFourthJet f.axialHeight f.labelIso.symm (r - cShift) := by
      simp only [jet, AppF.Prop01Model.scaledEulerianJet, initialLabelFourthJet,
        AppF.PositiveInitialNeckClass.axialHeight, hInit, hZEq r]
    have hHeightEq (r : ℝ) : liftCircle L (h 0) (Z r 0) = f.labelHeight (r - cShift) := by
      simp only [AppF.PositiveInitialNeckClass.labelHeight,
        AppF.PositiveInitialNeckClass.axialHeight, hInit, hZEq r]
      rfl
    rw [hJetEq rx, hJetEq ry, hHeightEq rx, hHeightEq ry, abs_sub_comm]
    have hDistEq : dist ((rx - cShift : ℝ) : AddCircle f.volumePeriod)
        ((ry - cShift : ℝ) : AddCircle f.volumePeriod) =
        dist (rx : AddCircle (AppE.Lemma01Statement.volumePeriod h 0))
          (ry : AddCircle (AppE.Lemma01Statement.volumePeriod h 0)) := by
      have hPer : ∀ {P₁ P₂ : ℝ}, P₁ = P₂ → ∀ (a b : ℝ),
          dist (a : AddCircle P₁) (b : AddCircle P₁) =
            dist (a : AddCircle P₂) (b : AddCircle P₂) := by
        intro P₁ P₂ hEq a b; subst hEq; rfl
      rw [← hPer hPeriodEq (rx - cShift) (ry - cShift)]
      simp only [AddCircle.coe_sub]
      rw [dist_sub_right]
    have hP := hPair (rx - cShift) (ry - cShift)
    rw [hDistEq] at hP
    simpa only [AppE.Lemma01PairQuotient.pairScale, AppE.Lemma01Statement.kappa,
      AppE.Lemma01Statement.meanExponent, AppE.Lemma01Statement.delta,
      AppE.Lemma01Statement.alpha, mul_assoc] using hP

/-- Selecting the initial-pair target `K_E1` from `AppE.Lemma01Statement` before
`Cσ, C₅, CR0, ΨR` are chosen. -/
theorem pair_constant_of_e1 (hE1 : AppE.Lemma01Statement.statement)
    {Kinit N F c₀ Bd : ℝ} (hKinit : 0 ≤ Kinit) (hN : 1 ≤ N) (hF : 0 < F) :
    ∃ K > (0 : ℝ), ∀ (C : AppE.Lemma01Statement.Constants), ∃ εE1 > (0 : ℝ),
      ∀ S : AppE.Lemma01Statement.Setting Kinit (pairJetCoefficient deltaZero N F c₀ Bd) C,
        S.ε ≤ εE1 → AppE.Lemma01Statement.conclusion S K :=
  hE1 hKinit (fun j _ => (pairJetCoefficient_pos hN hF j).le)

/-- Whole-period undoubled pointwise jet bounds (`|a_j| ≤ B ε^j`) and fourth-jet
pair modulus (`naturalPairQuotient ≤ K`) from `AppE.Lemma01Statement` and `BootstrapJetStages`. -/
theorem whole_period_jets_and_pair_of_stage
    (C : AppE.Lemma01Statement.Constants)
    {Kinit N F Hout Bd c₀ B K : ℝ}
    (_hKinit : 0 ≤ Kinit) (_hN : 1 ≤ N) (_hF : 0 < F) (hc₀ : 0 < c₀) (hBd : 0 ≤ Bd)
    (hBdInit : Bd ≤ C.BdInit) (hK : 0 < K)
    (hB : neckJetTarget deltaZero N F Hout ≤ B) (hBExt : Bd + 1 ≤ B)
    (hE1 : ∃ εE1 > (0 : ℝ),
      ∀ S : AppE.Lemma01Statement.Setting Kinit (pairJetCoefficient deltaZero N F c₀ Bd) C,
        S.ε ≤ εE1 → AppE.Lemma01Statement.conclusion S K) :
    ∃ stage > (0 : ℝ), ∃ ε₁ > (0 : ℝ),
      stage ≤ Similarity.chiMin deltaZero * c₀ / 4 ∧
      ∀ {L : ℝ} (hL : 0 < L),
        letI : Fact (0 < L) := ⟨hL⟩
        ∀ {s c κ A₀ a_i l_i r_i b_i B_i : ℝ}
          {f : AppF.PositiveInitialNeckClass L s c κ A₀ a_i l_i r_i b_i B_i}
          {tb ε : ℝ} {T : WithTop ℝ} {h : ℝ → AddCircle L → ℝ}
          {u : ℝ → Velocity L} {π : ℝ → Pressure L} {A Z : ℝ → ℝ → ℝ}
          {center : ℝ → ℝ} {neck : Set (AddCircle (volumePeriod h 0))},
          0 < ε → ε ≤ ε₁ →
          tb ∈ lifespan T →
          h 0 = f.val.val.continuousProfile →
          ∀ (hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u π A Z),
          (∀ t ∈ lifespan T, ∀ z, 0 < h t z) →
          (∀ t ∈ lifespan T, ClassicalStokes 1 1 (h t) (u t) (π t)) →
          (∀ t ∈ Ioc 0 tb, ContDiff ℝ ∞ (liftCircle L (h t))) →
          JointSpatialJets 10 (fun (t : lifespan T) => liftCircle L (h t)) →
          JointSpatialJets 10 (fun (t : lifespan T) => labelHeight h Z t) →
          JointSpatialJets 8 (fun (t : lifespan T) => labelError 1 1 h u π Z t) →
          Continuous (fun t : lifespan T => tension 1 1 h u π t) →
          (∀ (n : ℕ), n ≤ 8 → ∀ a b : ℝ, a ≤ b →
            let H := labelHeight h Z
            let Ht (t s : ℝ) := (1 / 6 : ℝ) *
              (1 - (tension 1 1 h u π t - labelError 1 1 h u π Z t s) / H t s)
            ∃ φ ψ : ℝ → C(Icc a b, ℝ),
              ContinuousOn φ (lifespan T) ∧ ContinuousOn ψ (lifespan T) ∧
              (∀ t ∈ lifespan T, ∀ x : Icc a b,
                φ t x = iteratedDeriv n (H t) x ∧ ψ t x = iteratedDeriv n (Ht t) x) ∧
              ∀ t ∈ lifespan T, HasDerivWithinAt φ (ψ t) (lifespan T) t) →
          (∀ z : ℝ, ∀ j ∈ Icc (1 : ℕ) 11,
            |jet (liftCircle L (h 0)) j z| ≤
              Bd * envelope ε (3 - deltaZero) (liftCircle L (h 0) z) ^ initialJetExponent (9 / 2) j) →
          (∀ x y : ℝ,
            |initialLabelFourthJet f.axialHeight f.labelIso.symm y -
                initialLabelFourthJet f.axialHeight f.labelIso.symm x| ≤
              Kinit * ε ^ (9 / 2 : ℝ) *
                ((f.labelHeight x + f.labelHeight y) / 2) ^ (4 * (3 - deltaZero) - deltaZero / 2) *
                (dist (x : AddCircle f.volumePeriod) (y : AddCircle f.volumePeriod)) ^ (1 / 2 : ℝ)) →
          (∀ t ∈ Icc 0 tb, labelHeight h Z t (center t) ≤ stage) →
          (∀ t ∈ Icc 0 tb, ∀ x : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t x) →
          ContinuousOn (fun t => labelHeight h Z t (center t)) (Icc 0 tb) →
          (∀ t ∈ Icc 0 tb, HasDerivWithinAt (fun r => labelHeight h Z r (center r))
            ((1 - (tension 1 1 h u π t - labelError 1 1 h u π Z t (center t)) /
                labelHeight h Z t (center t)) / 6) (Icc 0 tb) t) →
          (∀ t ∈ Icc 0 tb,
            |((tension 1 1 h u π t - labelError 1 1 h u π Z t (center t)) /
                labelHeight h Z t (center t)) - Similarity.qOfDelta deltaZero| ≤
              C.ηp * Real.exp (-C.μ * TerminalMass.logarithmicTime (fun r => labelHeight h Z r (center r)) t)) →
          (∀ t ∈ Icc 0 tb, ∀ x : ℝ, labelHeight h Z t x ≤ C.Hout) →
          (∀ t ∈ Icc 0 tb, ∀ x : ℝ,
            0 < tension 1 1 h u π t / labelHeight h Z t x ∧
              tension 1 1 h u π t / labelHeight h Z t x < 3 / 2) →
          (∀ t ∈ Icc 0 tb,
            1 ≤ tension 1 1 h u π t / labelHeight h Z t (center t) ∧
              tension 1 1 h u π t / labelHeight h Z t (center t) < 3 / 2) →
          (∀ t ∈ Icc 0 tb, ∀ x : ℝ,
            |labelError 1 1 h u π Z t x / labelHeight h Z t x| ≤ 1 / 400) →
          (∀ t ∈ Icc 0 tb, ∀ x : ℝ, ∀ i : ℕ, i ≤ 4 →
            |((naturalDerivative (labelHeight h Z t))^[i])
                (fun y => labelError 1 1 h u π Z t y / labelHeight h Z t y) x| ≤
              C.Ce * envelope (C.Cσ * ε) omega (labelHeight h Z t x) ^ min (2 + (i : ℝ)) kappa) →
          (∀ t ∈ Icc 0 tb, ∀ z : ℝ, ∀ j ∈ Icc (1 : ℕ) 7,
            |jet (liftCircle L (h t)) j z| ≤
              (C.C₅ * envelope (C.Cσ * ε) omega (liftCircle L (h t) z)) ^ min (j : ℝ) kappa) →
          (∀ t ∈ Icc 0 tb, ∀ z : ℝ, ∀ j ∈ Icc (1 : ℕ) 4,
            |jet (liftCircle L (h t)) j z| ≤ envelope (C.Cσ * ε) omega (liftCircle L (h t) z) ^ j) →
          (∀ t ∈ Icc 0 tb, ∀ x y : ℝ, naturalDistance (liftCircle L (h t)) x y ≤ 1 →
            |jet (liftCircle L (h t)) 4 x - jet (liftCircle L (h t)) 4 y| ≤
              C.C₄ * envelope (C.Cσ * ε) omega (liftCircle L (h t) x) ^ kappa *
                naturalDistance (liftCircle L (h t)) x y ^ alphaStar) →
          (∀ t ∈ Icc 0 tb, ∀ x ∈ neck, ∀ j ∈ Icc (1 : ℕ) 4,
            |circleField (fun v => labelJet h Z v j) (fun _ hv => labelJet_periodic hRed hv j) t x| ≤
              (N * F ^ j) * (ε * circleField (labelHeight h Z) (fun _ hv => labelHeight_periodic hRed hv) t x ^ (3 - deltaZero)) ^ j ∧
            |circleField (fun v => labelJet h Z v j) (fun _ hv => labelJet_periodic hRed hv j) t x| ≤
              neckJetTarget deltaZero N F Hout * ε ^ j) →
          (∀ t ∈ Icc 0 tb, ∀ x ∉ neck,
            c₀ ≤ circleField (labelHeight h Z) (fun _ hv => labelHeight_periodic hRed hv) t x) →
          (∀ t ∈ Icc 0 tb, ∀ x : AddCircle (volumePeriod h 0), ∀ j ∈ Icc (1 : ℕ) 4,
            |circleField (fun v => labelJet h Z v j) (fun _ hv => labelJet_periodic hRed hv j) t x| ≤
              2 * B * ε ^ j) →
          (∀ t ∈ Icc 0 tb, ∀ x : AddCircle (volumePeriod h 0), ∀ j ∈ Icc (1 : ℕ) 4,
            |circleField (fun v => labelJet h Z v j) (fun _ hv => labelJet_periodic hRed hv j) t x| ≤
              B * ε ^ j) ∧
          (∀ t ∈ Icc 0 tb, ∀ x y : AddCircle (volumePeriod h 0),
            naturalPairQuotient ε kappa (4 * (3 - deltaZero) - deltaZero / 2) alphaStar
              (circleField (labelHeight h Z) (fun _ hv => labelHeight_periodic hRed hv) t)
              (circleField (fun v => labelJet h Z v 4) (fun _ hv => labelJet_periodic hRed hv 4) t)
              x y ≤ K) := by
  have hη₀ : (3 / 200 : ℝ) < Similarity.qOfDelta deltaZero - 1 := by
    have hδ₁ : 0 < deltaZero - 1 := by linarith only [deltaZero_bounds.1]
    have hDenom : 0 < 2 * (deltaZero - 1) := mul_pos (by norm_num) hδ₁
    have hχ : Similarity.qOfDelta deltaZero - 1 = 1 / (2 * (deltaZero - 1)) := by
      unfold Similarity.qOfDelta
      field_simp [hδ₁.ne']
      ring
    have hLo : 0.4255 ≤ Similarity.qOfDelta deltaZero - 1 := by
      rw [hχ]
      exact (le_div_iff₀ hDenom).mpr (by linarith only [deltaZero_bounds.2])
    linarith only [hLo]
  have hδ₃ : deltaZero ≤ 3 := by linarith only [deltaZero_bounds.2]
  obtain ⟨_, _, stage, hStagePos, hStageTime, _, hWhole⟩ :=
    exists_stage_and_whole_period_jet_improvement two_lt_deltaZero hδ₃ hc₀ hBd hB hBExt hη₀
      C.Ce_nonneg C.one_le_Cσ
  obtain ⟨εE1, hεE1, hConclE1⟩ := hE1
  refine ⟨stage, hStagePos, min (1 / C.Cσ) εE1,
    lt_min (one_div_pos.mpr (zero_lt_one.trans_le C.one_le_Cσ)) hεE1, hStageTime, ?_⟩
  intro L hL s c κ A₀ a_i l_i r_i b_i B_i f tb ε T h u π A Z center neck
    hε hε₁ htb hInit hRed hPos hStokes hSmooth hG_jets hH_jets hE_jets hT_cont hHeight_time
    hInitJets hInitPair hStage_le hMin hM_cont hM_deriv hTensionDecay
    hHout hTensionRatio hMinTension hErrSmall hClosure hGraded hEnvJets hEnvHolder
    hNeckPts hOutHeight hProvisional
  have : Fact (0 < L) := ⟨hL⟩
  have hCσ_ε : C.Cσ * ε ≤ 1 := by
    have h1 : ε ≤ 1 / C.Cσ := hε₁.trans (min_le_left _ _)
    rw [mul_comm]
    exact (le_div_iff₀ (zero_lt_one.trans_le C.one_le_Cσ)).mp h1
  have hεE1_le : ε ≤ εE1 := hε₁.trans (min_le_right _ _)
  have hSub : Icc 0 tb ⊆ lifespan T := fun _ hr =>
    ⟨hr.1, (WithTop.coe_le_coe.mpr hr.2).trans_lt htb.2⟩
  have htb0 : (0 : ℝ) ∈ Icc 0 tb := ⟨le_rfl, htb.1⟩
  obtain ⟨aTime_phys, hTimePhys⟩ := labelJet_time_derivatives hRed htb hPos hG_jets hH_jets hE_jets
    hT_cont hHeight_time
  -- Step 1: undoubled whole-period jets at every `t ∈ [0, tb]` using scalar time `u = r / 6`
  have hPointwise (t : ℝ) (ht : t ∈ Icc 0 tb) :
      (∀ x : AddCircle (volumePeriod h 0), ∀ j ∈ Icc (1 : ℕ) 4,
        |circleField (fun v => labelJet h Z v j) (fun _ hv => labelJet_periodic hRed hv j) t x| ≤
          B * ε ^ j) ∧
      (∀ x : AddCircle (volumePeriod h 0), ∀ j ∈ Icc (1 : ℕ) 4,
        |circleField (fun v => labelJet h Z v j) (fun _ hv => labelJet_periodic hRed hv j) t x| ≤
          pairJetCoefficient deltaZero N F c₀ Bd j *
            (ε * circleField (labelHeight h Z) (fun _ hv => labelHeight_periodic hRed hv) t x ^
              (3 - deltaZero)) ^ j) := by
    let uEnd := t / 6
    have huEnd : 0 ≤ uEnd := div_nonneg ht.1 (by norm_num)
    let neckR : Set ℝ := {r : ℝ | (r : AddCircle (volumePeriod h 0)) ∈ neck}
    let H_u (v r : ℝ) := labelHeight h Z (6 * v) r
    let T_u (v : ℝ) := tension 1 1 h u π (6 * v)
    let m_u (v : ℝ) := labelHeight h Z (6 * v) (center (6 * v))
    let p_u (v : ℝ) :=
      (tension 1 1 h u π (6 * v) - labelError 1 1 h u π Z (6 * v) (center (6 * v))) /
        labelHeight h Z (6 * v) (center (6 * v)) - Similarity.qOfDelta deltaZero
    let a_u (j : ℕ) (v r : ℝ) := labelJet h Z (6 * v) j r
    let aTime_u (j : ℕ) (v r : ℝ) := 6 * aTime_phys j (6 * v) r
    let E_u (i : ℕ) (v r : ℝ) :=
      ((naturalDerivative (labelHeight h Z (6 * v)))^[i])
        (fun y => labelError 1 1 h u π Z (6 * v) y / labelHeight h Z (6 * v) y) r
    have hMap6 : MapsTo (fun v : ℝ => 6 * v) (Icc 0 uEnd) (Icc 0 tb) := fun v hv =>
      ⟨mul_nonneg (by norm_num) hv.1, by dsimp only [uEnd] at hv; linarith only [hv.2, ht.2]⟩
    have hm0_le : m_u 0 ≤ stage := by simpa [m_u] using hStage_le 0 htb0
    have hmEnd_pos : 0 < m_u uEnd := by
      dsimp only [m_u]
      rw [show 6 * uEnd = t by dsimp only [uEnd]; ring]
      exact hPos t (hSub ht) (Z (center t) t : AddCircle L)
    have hm_cont : ContinuousOn m_u (Icc 0 uEnd) :=
      hM_cont.comp (continuous_const.mul continuous_id).continuousOn hMap6
    have hm_law : ∀ v ∈ Ioo 0 uEnd, HasDerivAt m_u (-((Similarity.qOfDelta deltaZero - 1) + p_u v)) v := by
      intro v hv
      dsimp only [uEnd] at hv
      have h6v : 6 * v ∈ Icc 0 tb := hMap6 (Ioo_subset_Icc_self hv)
      have hLin : HasDerivAt (fun r : ℝ => 6 * r) 6 v := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id v).const_mul (6 : ℝ)
      have hm_at := (hM_deriv (6 * v) h6v).hasDerivAt
        (Icc_mem_nhds (mul_pos (by norm_num) hv.1) (by linarith only [hv.2, ht.2]))
      have hd := hm_at.comp v hLin
      refine hd.congr_deriv ?_
      dsimp only [p_u]
      ring
    have hp_lo : ∀ v ∈ Ioo 0 uEnd, -(3 / 200 : ℝ) ≤ p_u v := by
      intro v hv
      have h6v : 6 * v ∈ Icc 0 tb := hMap6 (Ioo_subset_Icc_self hv)
      have hDec := hTensionDecay (6 * v) h6v
      have hLogNonneg : 0 ≤ TerminalMass.logarithmicTime (fun r => labelHeight h Z r (center r)) (6 * v) := by
        unfold TerminalMass.logarithmicTime
        apply intervalIntegral.integral_nonneg h6v.1
        intro r hr
        exact inv_nonneg.mpr (mul_nonneg (by norm_num) (hPos r (hSub ⟨hr.1, hr.2.trans h6v.2⟩) _).le)
      have hExp : Real.exp (-C.μ * TerminalMass.logarithmicTime
          (fun r => labelHeight h Z r (center r)) (6 * v)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr C.μ_pos.le) hLogNonneg)
      have hEta : C.ηp ≤ 3 / 200 := by
        linarith only [C.ηp_le, C.μ_le]
      have hAbs : |p_u v| ≤ 3 / 200 := hDec.trans
        ((mul_le_mul_of_nonneg_left hExp C.ηp_pos.le).trans (by linarith only [hEta]))
      exact (abs_le.mp hAbs).1
    have hKappa : AppF.Lemma04Statement.kappa = 9 / 2 := by
      unfold AppF.Lemma04Statement.kappa AppF.Lemma04Statement.alphaStar
      norm_num
    have hExt : ExteriorJetPrefix B Bd C.Ce C.Cσ deltaZero c₀ uEnd ε neckR H_u T_u a_u aTime_u E_u :=
      { height := fun r hr v hv => by
          have h6v := hMap6 hv
          have hOut := hOutHeight (6 * v) h6v (r : AddCircle (volumePeriod h 0)) hr
          rwa [circleField_coe _ _ (hSub h6v)] at hOut
        tension := fun r _ v hv => hTensionRatio (6 * v) (hMap6 hv) r
        closure_recovery := fun r _ v hv i hi => by
          have hC := hClosure (6 * v) (hMap6 hv) r i hi
          rw [hKappa] at hC
          simpa only [E_u, AppF.Lemma04Statement.omega] using hC
        provisional := fun r _ v hv i hi₁ hi₄ => by
          have h6v := hMap6 hv
          have hP := hProvisional (6 * v) h6v (r : AddCircle (volumePeriod h 0)) i ⟨hi₁, hi₄⟩
          rwa [circleField_coe _ _ (hSub h6v)] at hP
        material := fun r _ v hv j hj₁ hj₄ => by
          have hM := (hTimePhys (6 * v) (hMap6 hv) r j hj₁ hj₄).2
          dsimp only [H_u, aTime_u, T_u, E_u, a_u]
          linarith only [hM]
        initial := fun r _ j hj₁ hj₄ => by
          have hI := hInitJets (Z r 0) j ⟨by omega, by omega⟩
          have hj5 : initialJetExponent (9 / 2) j = (j : ℝ) := by
            simp only [initialJetExponent, ite_eq_left (by omega : j ≤ 5)]
          rw [hj5, Real.rpow_natCast] at hI
          change |AppF.Prop01Model.scaledEulerianJet (liftCircle L (h 0)) j (Z r 0)| ≤
            Bd * (ε * min 1 (liftCircle L (h 0) (Z r 0)) ^ (3 - deltaZero)) ^ j at hI
          simpa only [a_u, mul_zero, labelJet, H_u,
            labelHeight, envelope, AppF.Lemma03.envelope] using hI
        derivative := fun r _ j hj₁ hj₄ v hv => by
          have hLin : HasDerivWithinAt (fun r_1 : ℝ => 6 * r_1) 6 (Icc 0 uEnd) v :=
            ((hasDerivAt_id v).const_mul (6 : ℝ)).hasDerivWithinAt.congr_deriv (by ring)
          have hD := (hTimePhys (6 * v) (hMap6 hv) r j hj₁ hj₄).1.comp v hLin hMap6
          refine hD.congr_deriv ?_
          dsimp only [aTime_u]
          ring }
    have hWholeRes := hWhole ℝ neckR H_u T_u m_u p_u a_u aTime_u E_u uEnd ε huEnd hε hCσ_ε hm0_le
      hmEnd_pos hm_cont hm_law hp_lo
      (fun r => by
        dsimp only [H_u]
        rw [show 6 * uEnd = t by dsimp only [uEnd]; ring]
        exact hPos t (hSub ht) (Z r t : AddCircle L))
      (fun r hr j hj₁ hj₄ => by
        have hNp := hNeckPts t ht (r : AddCircle (volumePeriod h 0)) hr j ⟨hj₁, hj₄⟩
        rw [circleField_coe _ _ (hSub ht), circleField_coe _ _ (hSub ht)] at hNp
        simpa only [a_u, H_u, show 6 * uEnd = t by dsimp only [uEnd]; ring] using hNp)
      hExt
    constructor
    · intro x j hj
      induction x using Quotient.inductionOn with
      | _ r =>
        rw [circleField_coe _ _ (hSub ht)]
        have hR := (hWholeRes r j hj.1 hj.2).1
        simpa only [a_u, show 6 * uEnd = t by dsimp only [uEnd]; ring] using hR
    · intro x j hj
      induction x using Quotient.inductionOn with
      | _ r =>
        rw [circleField_coe _ _ (hSub ht), circleField_coe _ _ (hSub ht)]
        have hR := (hWholeRes r j hj.1 hj.2).2
        simpa only [a_u, H_u, show 6 * uEnd = t by dsimp only [uEnd]; ring] using hR
  -- Step 2: invoke `hConclE1` on `S_E1 : AppE.Lemma01Statement.Setting`
  have hKappa : AppF.Lemma04Statement.kappa = 9 / 2 := by
    unfold AppF.Lemma04Statement.kappa AppF.Lemma04Statement.alphaStar
    norm_num
  let hRed' := volumeLabelReduction_mono hSub hRed
  let S_E1 : AppE.Lemma01Statement.Setting Kinit (pairJetCoefficient deltaZero N F c₀ Bd) C :=
    { L := L
      hL := hL
      tEnd := tb
      htEnd := htb.1
      ε := ε
      hε := hε
      h := h
      u := u
      π := π
      A := A
      Z := Z
      hRed := hRed'
      hPos := fun t ht' z => hPos t (hSub ht') z
      hStokes := fun t ht' => hStokes t (hSub ht')
      hSmooth := hSmooth
      hEulerianJets := jointSpatialJets_timeSubset (F := fun t => liftCircle L (h t)) hG_jets hSub
      hErrorJets := jointSpatialJets_timeSubset (F := fun t => labelError 1 1 h u π Z t) hE_jets hSub
      hTensionCont := (continuousOn_iff_continuous_domRestrict.mpr hT_cont).mono hSub
      center := center
      m := fun t => labelHeight h Z t (center t)
      m_eq := fun _ _ => rfl
      m_min := fun t ht' s => hMin t ht' s
      m_deriv := fun t ht' => hM_deriv t ht'
      height_upper := fun t ht' s => hHout t ht' s
      tension_ratio := fun t ht' s => hTensionRatio t ht' s
      min_tension_ratio := fun t ht' => hMinTension t ht'
      tension_decay := fun t ht' => hTensionDecay t ht'
      error_small := fun t ht' s => hErrSmall t ht' s
      closure_jets := fun t ht' s i hi => by
        have hC := hClosure t ht' s i hi
        rw [hKappa] at hC
        change |((AppD.Lemma02PhysicalFrame.labelDerivative (fun x => liftCircle L (h t) (Z x t)))^[i])
            (fun x => sectionError 1 1 h u π (Z x t) t / liftCircle L (h t) (Z x t)) s| ≤
          C.Ce * envelope (C.Cσ * ε) AppE.Lemma01Statement.omega (liftCircle L (h t) (Z s t)) ^
            min (2 + (i : ℝ)) AppE.Lemma01Statement.kappa
        have hO : AppE.Lemma01Statement.omega = AppF.Lemma04Statement.omega := rfl
        have hK9 : AppE.Lemma01Statement.kappa = 9 / 2 := rfl
        rw [hO, hK9]
        exact hC
      graded_jets := fun t ht' z j hj => by
        have hG := hGraded t ht' z j hj
        rw [hKappa] at hG
        simpa only [AppE.Lemma01Statement.omega, AppE.Lemma01Statement.delta,
          AppE.Lemma01Statement.kappa, AppF.Lemma04Statement.omega] using hG
      envelope_jets := fun t ht' z j hj => by
        simpa only [AppE.Lemma01Statement.omega, AppE.Lemma01Statement.delta,
          AppF.Lemma04Statement.omega] using
          hEnvJets t ht' z j hj
      envelope_holder := fun t ht' x y hd => by
        have hH := hEnvHolder t ht' x y hd
        rw [hKappa] at hH
        simpa only [AppE.Lemma01Statement.omega, AppE.Lemma01Statement.delta,
          AppE.Lemma01Statement.kappa, AppE.Lemma01Statement.alpha,
          AppF.Lemma04Statement.omega, AppF.Lemma04Statement.alphaStar] using hH
      initial_fifth_jet := fun z => by
        have hI := hInitJets z 5 ⟨by decide, by decide⟩
        have h5 : initialJetExponent (9 / 2) 5 = ((5 : ℕ) : ℝ) := by
          simp only [initialJetExponent, ite_eq_left (by decide : 5 ≤ 5), Nat.cast_ofNat]
        rw [h5, Real.rpow_natCast] at hI
        have hEnv0 : 0 ≤ envelope ε AppE.Lemma01Statement.omega (liftCircle L (h 0) z) ^ (5 : ℕ) := by
          apply pow_nonneg
          unfold envelope
          exact mul_nonneg hε.le (Real.rpow_nonneg
            (le_min zero_le_one (hPos 0 ⟨le_rfl, (WithTop.coe_le_coe.mpr htb.1).trans_lt htb.2⟩ _).le) _)
        have hI' : |jet (liftCircle L (h 0)) 5 z| ≤
            Bd * envelope ε AppE.Lemma01Statement.omega (liftCircle L (h 0) z) ^ (5 : ℕ) := by
          simpa only [AppE.Lemma01Statement.omega, AppE.Lemma01Statement.delta] using hI
        exact hI'.trans (mul_le_mul_of_nonneg_right hBdInit hEnv0)
      initial_pair_modulus :=
        initial_pair_modulus_of_volumeLabelReduction htb hInit
          (fun z => hPos 0 ⟨le_rfl, (WithTop.coe_le_coe.mpr htb.1).trans_lt htb.2⟩ (z : AddCircle L))
          hRed hInitPair
      pointwise_jets := fun t ht' x j hj => by
        induction x using Quotient.inductionOn with
        | _ r =>
          rw [AppE.Lemma01Statement.jetOnCircle_coe hRed' j ht' r,
            AppE.Lemma01Statement.heightOnCircle_coe hRed' ht' r]
          have hP := (hPointwise t ht').2 (r : AddCircle (volumePeriod h 0)) j hj
          rwa [circleField_coe _ _ (hSub ht'), circleField_coe _ _ (hSub ht')] at hP }
  have hPairConcl := hConclE1 S_E1 hεE1_le
  refine ⟨fun t ht x j hj => (hPointwise t ht).1 x j hj, ?_⟩
  intro t ht x y
  have hPosC (z : AddCircle (volumePeriod h 0)) :
      0 < circleField (labelHeight h Z) (fun _ hv => labelHeight_periodic hRed hv) t z := by
    induction z using Quotient.inductionOn with
    | _ r =>
      rw [circleField_coe _ _ (hSub ht)]
      exact hPos t (hSub ht) (Z r t : AddCircle L)
  refine (forall_naturalPairQuotient_le_iff hε (by norm_num : (0 : ℝ) < alphaStar) hPosC hK.le).mpr ?_ x y
  intro x' y'
  induction x' using Quotient.inductionOn with
  | _ rx =>
  induction y' using Quotient.inductionOn with
  | _ ry =>
    have hC := hPairConcl t ht (rx : AddCircle (AppE.Lemma01Statement.volumePeriod h 0))
      (ry : AddCircle (AppE.Lemma01Statement.volumePeriod h 0))
    rw [AppE.Lemma01Statement.jetOnCircle_coe hRed' 4 ht rx,
      AppE.Lemma01Statement.jetOnCircle_coe hRed' 4 ht ry,
      AppE.Lemma01Statement.heightOnCircle_coe hRed' ht rx,
      AppE.Lemma01Statement.heightOnCircle_coe hRed' ht ry] at hC
    rw [circleField_coe _ _ (hSub ht), circleField_coe _ _ (hSub ht),
      circleField_coe _ _ (hSub ht), circleField_coe _ _ (hSub ht)]
    change |labelJet h Z t 4 rx - labelJet h Z t 4 ry| ≤
      K * pairScale ε (9 / 2) (4 * (3 - deltaZero) - deltaZero / 2) (1 / 2)
        (labelHeight h Z t rx) (labelHeight h Z t ry)
        (dist (rx : AddCircle (volumePeriod h 0)) (ry : AddCircle (volumePeriod h 0))) at hC
    rw [hKappa]
    exact hC

end DropFormation.Manuscript.S08.Prop01JetBridge
