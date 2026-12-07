import DropFormation.Manuscript.AppD.Lemma02
import DropFormation.Manuscript.AppD.Lemma01
import DropFormation.Manuscript.AppD.Lemma02Statement
import DropFormation.Manuscript.AppE.Lemma01ContactSequence
import DropFormation.Manuscript.AppE.Lemma01Damping
import DropFormation.Manuscript.AppE.Lemma01ExteriorJetBound
import DropFormation.Manuscript.AppE.Lemma01ExteriorJetIntegral
import DropFormation.Manuscript.AppE.Lemma01ExteriorJets
import DropFormation.Manuscript.AppE.Lemma01ExteriorMaterial
import DropFormation.Manuscript.AppE.Lemma01FirstContactRate
import DropFormation.Manuscript.AppE.Lemma01FirstContactSeparation
import DropFormation.Manuscript.AppE.Lemma01FourthJetArc
import DropFormation.Manuscript.AppE.Lemma01Material
import DropFormation.Manuscript.AppE.Lemma01PairAffineHistoryTests
import DropFormation.Manuscript.AppE.Lemma01PairArc
import DropFormation.Manuscript.AppE.Lemma01PairArcBounds
import DropFormation.Manuscript.AppE.Lemma01PairClock
import DropFormation.Manuscript.AppE.Lemma01PairClockCompactness
import DropFormation.Manuscript.AppE.Lemma01PairClockConstruction
import DropFormation.Manuscript.AppE.Lemma01PairCompactKernelPairing
import DropFormation.Manuscript.AppE.Lemma01PairCompactTestExtension
import DropFormation.Manuscript.AppE.Lemma01PairCoordinate
import DropFormation.Manuscript.AppE.Lemma01PairDampedEvolution
import DropFormation.Manuscript.AppE.Lemma01PairFrameConvolution
import DropFormation.Manuscript.AppE.Lemma01PairFrameLimit
import DropFormation.Manuscript.AppE.Lemma01PairFreezeError
import DropFormation.Manuscript.AppE.Lemma01PairFrozenAgreement
import DropFormation.Manuscript.AppE.Lemma01PairFrozenRealization
import DropFormation.Manuscript.AppE.Lemma01PairFrozenSpacetimeContinuity
import DropFormation.Manuscript.AppE.Lemma01PairHeightLimit
import DropFormation.Manuscript.AppE.Lemma01PairHistory
import DropFormation.Manuscript.AppE.Lemma01PairHistoryCases
import DropFormation.Manuscript.AppE.Lemma01PairHistoryContradiction
import DropFormation.Manuscript.AppE.Lemma01PairHistoryJetBounds
import DropFormation.Manuscript.AppE.Lemma01PairHistoryJets
import DropFormation.Manuscript.AppE.Lemma01PairHistoryScale
import DropFormation.Manuscript.AppE.Lemma01PairHistoryTime
import DropFormation.Manuscript.AppE.Lemma01PairJetCompactness
import DropFormation.Manuscript.AppE.Lemma01PairKernelLimit
import DropFormation.Manuscript.AppE.Lemma01PairKernelSymbol
import DropFormation.Manuscript.AppE.Lemma01PairKernelWeakTest
import DropFormation.Manuscript.AppE.Lemma01PairLowerJets
import DropFormation.Manuscript.AppE.Lemma01PairNormalizedEquation
import DropFormation.Manuscript.AppE.Lemma01PairPhysicalCoordinate
import DropFormation.Manuscript.AppE.Lemma01PairPhysicalShift
import DropFormation.Manuscript.AppE.Lemma01PairQuotient
import DropFormation.Manuscript.AppE.Lemma01PairSpacetimeLimit
import DropFormation.Manuscript.AppE.Lemma01PairTerminal
import DropFormation.Manuscript.AppE.Lemma01PairUniformFreezeError
import DropFormation.Manuscript.AppE.Lemma01PairWeakCoefficients
import DropFormation.Manuscript.AppE.Lemma01PairWeight
import DropFormation.Manuscript.AppE.Lemma01PairWeightedProfileLimit
import DropFormation.Manuscript.AppE.Lemma01Statement
import DropFormation.Manuscript.AppF.Lemma05BootstrapPeriod
import DropFormation.Manuscript.AppF.Lemma05InverseLabelContinuity
import DropFormation.Manuscript.AppF.Lemma05MixedTime

/-!
# Appendix E, Lemma E.1 (`far:lemma`)

Propagation of the fourth-jet Hölder-weighted pair modulus bound along the
bootstrap trajectory, deduced from Lemma D.1 (`AppD.Lemma01.result`),
Lemma D.2 (`AppD.Lemma02Statement.statement`), and the background
bootstrap setting of Lemma F.5 (`AppF.Lemma05Statement.statement`).
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppE.Lemma01

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap Topology
open DropFormation.Manuscript.AppD.Lemma02PhysicalFrame (labelDerivative)
open DropFormation.Manuscript.AppE.Lemma01Statement
open DropFormation.Manuscript.AppF (JointSpatialJets)
open DropFormation.Manuscript.AppF.Lemma03 (envelope jet naturalDistance)
open DropFormation.Manuscript.AppF.Lemma05BootstrapPeriod
  (labelError labelHeight labelJet labelJet_periodic labelHeight_periodic labelError_periodic)
open DropFormation.Manuscript.AppF.Lemma05InverseLabelContinuity (continuous_volumeLabel_inverse)
open DropFormation.Manuscript.AppF.Lemma05MixedTime (hasDerivWithinAt_iteratedDeriv_of_timeDerivative)
open DropFormation.Manuscript.AppF.Prop01Model (scaledEulerianJet)
open DropFormation.Manuscript.S02.Prop01 (VolumeLabelReduction sectionError tension)
open DropFormation.Manuscript.S03.Prop01 (deltaZero_bounds one_lt_selectedTension selectedTension)
open DropFormation.Manuscript.S03.Prop01Tail (delta)

noncomputable section

section ExponentBounds

private theorem delta_bounds :
    21748717006384 / 10000000000000 < Lemma01Statement.delta ∧
      Lemma01Statement.delta < 21748717006661 / 10000000000000 := by
  have h := deltaZero_bounds
  exact ⟨by unfold Lemma01Statement.delta; linarith only [h.1],
    by unfold Lemma01Statement.delta; linarith only [h.2]⟩

private theorem delta_mem_Icc : Lemma01Statement.delta ∈ Icc (1 : ℝ) 3 := by
  have ⟨hLo, hHi⟩ := delta_bounds
  exact ⟨by linarith only [hLo], by linarith only [hHi]⟩

private theorem omega_mem_Ioo : omega ∈ Ioo (0 : ℝ) 1 := by
  have ⟨hLo, hHi⟩ := delta_bounds
  exact ⟨by unfold omega; linarith only [hHi], by unfold omega; linarith only [hLo]⟩

private theorem alpha_mem_Ioo : alpha ∈ Ioo (0 : ℝ) 1 := by
  unfold alpha
  constructor <;> norm_num

private theorem kappa_eq : kappa = 4 + alpha := by
  unfold kappa alpha
  norm_num

private theorem kappa_lt_five : kappa < 5 := by
  unfold kappa
  norm_num

private theorem meanExponent_mem_Ioo : meanExponent ∈ Ioo (1 : ℝ) 3 := by
  have ⟨hLo, hHi⟩ := delta_bounds
  simpa only [meanExponent, omega, alpha, mul_one_div] using
    Lemma01Damping.meanHeightExponent_mem_Ioo Lemma01Statement.delta hLo hHi

private theorem meanExponent_mem_Icc : meanExponent ∈ Icc (0 : ℝ) 3 :=
  ⟨by linarith only [meanExponent_mem_Ioo.1], meanExponent_mem_Ioo.2.le⟩

private theorem qInf_eq_selectedTension : qInf = selectedTension := by
  have hq : 1 < selectedTension := one_lt_selectedTension
  have hne : selectedTension - 1 ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hDelta : Lemma01Statement.delta = 1 + 1 / (2 * (selectedTension - 1)) := rfl
  unfold qInf Similarity.qOfDelta
  rw [hDelta]
  field_simp [hne]
  ring

private theorem qInf_lower : (142557838419 : ℝ) / 100000000000 < qInf := by
  rw [qInf_eq_selectedTension]
  have h : (1.42557838419 : ℝ) < selectedTension :=
    DropFormation.Manuscript.S03.Prop01.result.choose_spec.choose_spec.2.2.1
  linarith only [h]

end ExponentBounds

section PhysicalFields

private def rawHeight {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) (t s : ℝ) : ℝ :=
  labelHeight S.h S.Z t s

private def rawJet {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) (j : ℕ) (t s : ℝ) : ℝ :=
  labelJet S.h S.Z t j s

private def rawErrorRatio {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) (t s : ℝ) : ℝ :=
  sectionError 1 1 S.h S.u S.π (S.Z s t) t / rawHeight S t s

private def rawClosure {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) (i : ℕ) (t s : ℝ) : ℝ :=
  ((labelDerivative (rawHeight S t))^[i]) (rawErrorRatio S t) s

private theorem rawHeight_pos {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) {t : ℝ} (ht : t ∈ Icc 0 S.tEnd) (s : ℝ) :
    0 < rawHeight S t s :=
  S.hPos t ht (S.Z s t : AddCircle S.L)

private theorem periodic_deriv_self {S : ℝ} {f : ℝ → ℝ} (hf : Function.Periodic f S) :
    Function.Periodic (deriv f) S := by
  intro x
  rw [← deriv_comp_add_const f S x, show (fun y => f (y + S)) = f from funext hf]

private theorem labelDerivative_periodic {S : ℝ} {H f : ℝ → ℝ}
    (hH : Function.Periodic H S) (hf : Function.Periodic f S) :
    Function.Periodic (labelDerivative H f) S := by
  intro x
  simp only [labelDerivative, hH x, periodic_deriv_self hf x]

private theorem rawClosure_periodic {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) (i : ℕ) {t : ℝ} (ht : t ∈ Icc 0 S.tEnd) :
    Function.Periodic (rawClosure S i t) (volumePeriod S.h 0) := by
  have hHPer : Function.Periodic (rawHeight S t) (volumePeriod S.h 0) :=
    labelHeight_periodic S.hRed ht
  have hEPer : Function.Periodic (rawErrorRatio S t) (volumePeriod S.h 0) := by
    intro s
    have hErr := labelError_periodic S.hRed ht s
    simp only [rawErrorRatio]
    rw [hHPer s]
    exact congrArg (· / rawHeight S t s) hErr
  induction i with
  | zero => exact fun s => by simpa only [rawClosure, Function.iterate_zero, id_eq] using hEPer s
  | succ i ih =>
    intro s
    unfold rawClosure
    rw [Function.iterate_succ_apply']
    exact labelDerivative_periodic hHPer ih s

private theorem heightOnCircle_coe {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) {t : ℝ} (ht : t ∈ Icc 0 S.tEnd) (s : ℝ) :
    heightOnCircle S.hRed t (s : AddCircle (volumePeriod S.h 0)) = rawHeight S t s := by
  simp only [heightOnCircle, dite_eq_left ht, Function.Periodic.lift_coe, rawHeight, labelHeight]

private theorem jetOnCircle_coe {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 S.tEnd) (s : ℝ) :
    jetOnCircle S.hRed j t (s : AddCircle (volumePeriod S.h 0)) = rawJet S j t s := by
  simp only [jetOnCircle, dite_eq_left ht, Function.Periodic.lift_coe, rawJet, labelJet,
    scaledEulerianJet, jet]

private theorem rawJet_eq_jet {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) (j : ℕ) (t s : ℝ) :
    rawJet S j t s = jet (liftCircle S.L (S.h t)) j (S.Z s t) := by
  rw [rawJet, labelJet, scaledEulerianJet, jet]

private theorem jointSpatialJets_pow {A : Type*} [TopologicalSpace A]
    {n : ℕ} {F : A → ℝ → ℝ} (hF : JointSpatialJets n F) (k : ℕ) :
    JointSpatialJets n (fun t s => F t s ^ k) := by
  induction k with
  | zero =>
    simpa only [pow_zero] using JointSpatialJets.constant_in_space (A := A) continuous_const
  | succ k ih =>
    simpa only [pow_succ] using ih.mul hF

private theorem inverseSpatialJets_of_reduction {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) :
    JointSpatialJets 11 (fun (t : Icc 0 S.tEnd) s => S.Z s t) := by
  let G := fun (t : Icc 0 S.tEnd) => liftCircle S.L (S.h t)
  let Z' := fun (t : Icc 0 S.tEnd) s => S.Z s t
  have hCont : Continuous (fun q : Icc 0 S.tEnd × ℝ => Z' q.1 q.2) :=
    continuous_volumeLabel_inverse S.hRed S.hPos
  have hAux : ∀ n ≤ 10, JointSpatialJets (n + 1) Z' := by
    intro n hn
    induction n with
    | zero =>
      apply JointSpatialJets.of_deriv hCont
        (fun t s => (S.hRed.inverseAxial s t.1 t.2).differentiableAt)
      have hEq : (fun t => deriv (Z' t)) = fun t s => (G t (Z' t s) ^ 2)⁻¹ :=
        funext fun t => funext fun s => (S.hRed.inverseAxial s t.1 t.2).deriv
      rw [hEq]
      have hComp := (S.hEulerianJets.of_le (by omega)).comp (JointSpatialJets.zero hCont)
      simpa only [pow_two] using (hComp.mul hComp).inv
        (fun t s => mul_ne_zero (S.hPos t.1 t.2 _).ne' (S.hPos t.1 t.2 _).ne')
    | succ n ih =>
      have hZ : JointSpatialJets (n + 1) Z' := ih (by omega)
      apply JointSpatialJets.of_deriv hZ.continuous
        (fun t s => (S.hRed.inverseAxial s t.1 t.2).differentiableAt)
      have hEq : (fun t => deriv (Z' t)) = fun t s => (G t (Z' t s) ^ 2)⁻¹ :=
        funext fun t => funext fun s => (S.hRed.inverseAxial s t.1 t.2).deriv
      rw [hEq]
      have hComp := (S.hEulerianJets.of_le (by omega)).comp hZ
      simpa only [pow_two] using (hComp.mul hComp).inv
        (fun t s => mul_ne_zero (S.hPos t.1 t.2 _).ne' (S.hPos t.1 t.2 _).ne')
  exact hAux 10 le_rfl

private theorem jointSpatialJets_rawHeight {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) :
    JointSpatialJets 10 (fun (t : Icc 0 S.tEnd) => rawHeight S t) :=
  S.hEulerianJets.comp ((inverseSpatialJets_of_reduction S).of_le (by omega))

private theorem jointSpatialJets_iteratedDeriv {T : Type*} [TopologicalSpace T]
    {m j : ℕ} {F : T → ℝ → ℝ} (hF : JointSpatialJets (m + j) F) :
    JointSpatialJets m (fun t => iteratedDeriv j (F t)) := by
  induction j generalizing m F with
  | zero => simpa only [Nat.add_zero, iteratedDeriv_zero] using hF
  | succ j ih =>
    have hF' : JointSpatialJets (m + j + 1) F :=
      hF.of_le (by omega)
    simpa only [iteratedDeriv_succ'] using ih hF'.deriv

private theorem jointSpatialJets_rawJet {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) {j : ℕ} (hj : j ≤ 10) :
    JointSpatialJets (10 - j) (fun (t : Icc 0 S.tEnd) => rawJet S j t) := by
  have hG : JointSpatialJets ((10 - j) + j) (fun (t : Icc 0 S.tEnd) => liftCircle S.L (S.h t)) :=
    S.hEulerianJets.of_le (by omega)
  have hDeriv := jointSpatialJets_iteratedDeriv hG
  have hZ := (inverseSpatialJets_of_reduction S).of_le (show 10 - j ≤ 11 by omega)
  have hH := (jointSpatialJets_rawHeight S).of_le (show 10 - j ≤ 10 by omega)
  have hPow := jointSpatialJets_pow hH (j - 1)
  have hComp := hDeriv.comp hZ
  have hEq : (fun (t : Icc 0 S.tEnd) s => rawJet S j t s) =
      fun (t : Icc 0 S.tEnd) s => rawHeight S t s ^ (j - 1) * iteratedDeriv j (liftCircle S.L (S.h t)) (S.Z s t) :=
    rfl
  rw [hEq]
  exact hPow.mul hComp

private theorem jointSpatialJets_rawErrorRatio {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) :
    JointSpatialJets 8 (fun (t : Icc 0 S.tEnd) => rawErrorRatio S t) := by
  have hH := (jointSpatialJets_rawHeight S).of_le (k := 8) (by omega)
  exact S.hErrorJets.mul (hH.inv (fun t s => (rawHeight_pos S t.2 s).ne'))

private theorem jointSpatialJets_rawClosure {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) {i : ℕ} (hi : i ≤ 8) :
    JointSpatialJets (8 - i) (fun (t : Icc 0 S.tEnd) => rawClosure S i t) := by
  induction i with
  | zero =>
    have hEq : (fun (t : Icc 0 S.tEnd) => rawClosure S 0 t) =
        fun (t : Icc 0 S.tEnd) => rawErrorRatio S t := by
      funext t s
      simp only [rawClosure, Function.iterate_zero, id_eq]
    rw [hEq, Nat.sub_zero]
    exact jointSpatialJets_rawErrorRatio S
  | succ i ih =>
    have hPrev : JointSpatialJets ((8 - (i + 1)) + 1)
        (fun (t : Icc 0 S.tEnd) => rawClosure S i t) :=
      (ih (by omega)).of_le (k := (8 - (i + 1)) + 1) (by omega)
    have hH := jointSpatialJets_pow ((jointSpatialJets_rawHeight S).of_le (k := 8 - (i + 1)) (by omega)) 3
    have hStep := hH.mul hPrev.deriv
    have hEq : (fun (t : Icc 0 S.tEnd) => rawClosure S (i + 1) t) =
        fun (t : Icc 0 S.tEnd) s => rawHeight S t s ^ 3 * deriv (rawClosure S i t) s := by
      funext t s
      simp only [rawClosure, Function.iterate_succ_apply', labelDerivative]
      rfl
    rw [hEq]
    exact hStep

private theorem hasDerivAt_rawHeight {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) {t : ℝ} (ht : t ∈ Icc 0 S.tEnd) (s : ℝ) :
    HasDerivAt (rawHeight S t) (rawJet S 1 t s / rawHeight S t s ^ 2) s := by
  have hG : ContDiff ℝ 10 (liftCircle S.L (S.h t)) := S.hEulerianJets.slices ⟨t, ht⟩
  have hGD : HasDerivAt (liftCircle S.L (S.h t)) (deriv (liftCircle S.L (S.h t)) (S.Z s t)) (S.Z s t) :=
    (hG.differentiable (by norm_num) (S.Z s t)).hasDerivAt
  have hComp := hGD.comp s (S.hRed.inverseAxial s t ht)
  refine hComp.congr_deriv ?_
  rw [rawJet_eq_jet, jet, Nat.sub_self, pow_zero, one_mul, iteratedDeriv_one, div_eq_mul_inv]
  simp only [rawHeight, labelHeight]

private theorem hasDerivAt_rawJet {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) {t : ℝ} (ht : t ∈ Icc 0 S.tEnd) {j : ℕ} (hj₁ : 1 ≤ j) (hj₉ : j ≤ 9) (s : ℝ) :
    HasDerivAt (rawJet S j t)
      ((((j : ℝ) - 1) * rawJet S 1 t s * rawJet S j t s + rawJet S (j + 1) t s) /
        rawHeight S t s ^ 3) s := by
  have hG : ContDiff ℝ 10 (liftCircle S.L (S.h t)) := S.hEulerianJets.slices ⟨t, ht⟩
  have hDj : Differentiable ℝ (iteratedDeriv j (liftCircle S.L (S.h t))) :=
    hG.differentiable_iteratedDeriv j (by exact_mod_cast (show j < 10 by omega))
  have hZ := S.hRed.inverseAxial s t ht
  have hH := hasDerivAt_rawHeight S ht s
  have hPow := hH.pow (j - 1)
  have hIter : HasDerivAt (fun x => iteratedDeriv j (liftCircle S.L (S.h t)) (S.Z x t))
      (iteratedDeriv (j + 1) (liftCircle S.L (S.h t)) (S.Z s t) * (rawHeight S t s ^ 2)⁻¹) s := by
    have hComp := (hDj (S.Z s t)).hasDerivAt.comp s hZ
    rw [iteratedDeriv_succ]
    exact hComp
  have hProd := hPow.mul hIter
  refine hProd.congr_deriv ?_
  have hjne : j ≠ 0 := Nat.ne_of_gt hj₁
  have hHne : rawHeight S t s ≠ 0 := (rawHeight_pos S ht s).ne'
  rw [rawJet_eq_jet, rawJet_eq_jet, rawJet_eq_jet]
  unfold jet
  simp only [Nat.add_sub_cancel]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjne
  cases k with
  | zero =>
    rw [Nat.succ_eq_add_one, Nat.zero_add]
    norm_num
    simp only [rawHeight, labelHeight]
    have hLne : liftCircle S.L (S.h t) (S.Z s t) ≠ 0 := by simpa only [rawHeight, labelHeight] using hHne
    field_simp [hLne]
  | succ k =>
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, rawHeight, labelHeight, Pi.pow_apply,
      iteratedDeriv_one, Nat.cast_add, Nat.cast_one, pow_add, pow_one, pow_two]
    have hLne : liftCircle S.L (S.h t) (S.Z s t) ≠ 0 := by simpa only [rawHeight, labelHeight] using hHne
    field_simp [hLne]
    ring

private theorem hasDerivAt_rawClosure {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) {t : ℝ} (ht : t ∈ Icc 0 S.tEnd) {i : ℕ} (hi : i ≤ 7) (s : ℝ) :
    HasDerivAt (rawClosure S i t) (rawClosure S (i + 1) t s / rawHeight S t s ^ 3) s := by
  have hJ := jointSpatialJets_rawClosure S (show i ≤ 8 by omega)
  have hDiff : DifferentiableAt ℝ (rawClosure S i t) s :=
    (hJ.slices ⟨t, ht⟩).differentiable (by exact_mod_cast (by omega : 8 - i ≠ 0)) s
  have hD := hDiff.hasDerivAt
  refine hD.congr_deriv ?_
  have hHne : rawHeight S t s ≠ 0 := (rawHeight_pos S ht s).ne'
  simp only [rawClosure, Function.iterate_succ_apply', labelDerivative]
  change deriv ((labelDerivative (rawHeight S t))^[i] (rawErrorRatio S t)) s =
    rawHeight S t s ^ 3 * deriv ((labelDerivative (rawHeight S t))^[i] (rawErrorRatio S t)) s /
      rawHeight S t s ^ 3
  field_simp [hHne]

private def rawHeightTime {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) (t s : ℝ) : ℝ :=
  (1 - tension 1 1 S.h S.u S.π t / rawHeight S t s + rawErrorRatio S t s) / 6

private theorem jointSpatialJets_rawHeightTime {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) :
    JointSpatialJets 8 (fun (t : Icc 0 S.tEnd) => rawHeightTime S t) := by
  have hTCont : Continuous (fun t : Icc 0 S.tEnd => tension 1 1 S.h S.u S.π t) :=
    continuousOn_iff_continuous_domRestrict.mp S.hTensionCont
  have hT := JointSpatialJets.constant_in_space (n := 8) hTCont
  have hOne := JointSpatialJets.constant_in_space (A := Icc 0 S.tEnd) (n := 8)
    (continuous_const (y := (1 : ℝ)))
  have hSixth := JointSpatialJets.constant_in_space (A := Icc 0 S.tEnd) (n := 8)
    (continuous_const (y := (6 : ℝ)⁻¹))
  have hH := (jointSpatialJets_rawHeight S).of_le (k := 8) (by omega)
  have hInvH := hH.inv (fun t s => (rawHeight_pos S t.2 s).ne')
  have hE := jointSpatialJets_rawErrorRatio S
  have hEq : (fun (t : Icc 0 S.tEnd) => rawHeightTime S t) =
      fun (t : Icc 0 S.tEnd) s =>
        (1 + -(tension 1 1 S.h S.u S.π t * (rawHeight S t s)⁻¹) + rawErrorRatio S t s) * 6⁻¹ := by
    funext t s
    simp only [rawHeightTime, div_eq_mul_inv, sub_eq_add_neg]
  rw [hEq]
  exact ((hOne.add (hT.mul hInvH).neg).add hE).mul hSixth

private def rawMaterialRate {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) (j : ℕ) (t s : ℝ) : ℝ :=
  Lemma01ExteriorMaterial.materialJet (tension 1 1 S.h S.u S.π t / rawHeight S t s)
    (fun i => rawClosure S i t s) (fun i => rawJet S i t s) j / (6 * rawHeight S t s)

private theorem jointSpatialJets_rawMaterialRate {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) {j : ℕ} (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) :
    JointSpatialJets 4 (fun (t : Icc 0 S.tEnd) => rawMaterialRate S j t) := by
  have hTCont : Continuous (fun t : Icc 0 S.tEnd => tension 1 1 S.h S.u S.π t) :=
    continuousOn_iff_continuous_domRestrict.mp S.hTensionCont
  have hT := JointSpatialJets.constant_in_space (n := 4) hTCont
  have hH := (jointSpatialJets_rawHeight S).of_le (k := 4) (by omega)
  have hθ : JointSpatialJets 4 (fun (t : Icc 0 S.tEnd) s => tension 1 1 S.h S.u S.π t / rawHeight S t s) :=
    by simpa only [div_eq_mul_inv] using hT.mul (hH.inv (fun t s => (rawHeight_pos S t.2 s).ne'))
  have hDen : JointSpatialJets 4 (fun (t : Icc 0 S.tEnd) s => (6 * rawHeight S t s)⁻¹) := by
    have h6 := JointSpatialJets.constant_in_space (A := Icc 0 S.tEnd) (n := 4)
      (continuous_const (y := (6 : ℝ)))
    exact (h6.mul hH).inv (fun t s => mul_ne_zero (by norm_num) (rawHeight_pos S t.2 s).ne')
  have hE (i : ℕ) (hi : i ≤ 4) : JointSpatialJets 4 (fun (t : Icc 0 S.tEnd) => rawClosure S i t) :=
    (jointSpatialJets_rawClosure S (by omega)).of_le (k := 4) (by omega)
  have hA (i : ℕ) (hi : i ≤ 4) : JointSpatialJets 4 (fun (t : Icc 0 S.tEnd) => rawJet S i t) :=
    (jointSpatialJets_rawJet S (by omega)).of_le (k := 4) (by omega)
  have hNum : JointSpatialJets 4 (fun (t : Icc 0 S.tEnd) s =>
      Lemma01ExteriorMaterial.materialJet (tension 1 1 S.h S.u S.π t / rawHeight S t s)
        (fun i => rawClosure S i t s) (fun i => rawJet S i t s) j) := by
    let c (r : ℝ) : JointSpatialJets 4 (fun (_ : Icc 0 S.tEnd) (_ : ℝ) => r) :=
      JointSpatialJets.constant_in_space (A := Icc 0 S.tEnd) (n := 4) continuous_const
    have ha1 := hA 1 (by decide)
    have ha2 := hA 2 (by decide)
    have ha3 := hA 3 (by decide)
    have ha4 := hA 4 (by decide)
    have he0 := hE 0 (by decide)
    have he1 := hE 1 (by decide)
    have he2 := hE 2 (by decide)
    have he3 := hE 3 (by decide)
    have he4 := hE 4 (by decide)
    have hr : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hr with rfl | rfl | rfl | rfl
    · have hEq : (fun (t : Icc 0 S.tEnd) s =>
          Lemma01ExteriorMaterial.materialJet (tension 1 1 S.h S.u S.π t / rawHeight S t s)
            (fun i => rawClosure S i t s) (fun i => rawJet S i t s) 1) =
          fun (t : Icc 0 S.tEnd) s =>
            ((2 : ℝ) + -(tension 1 1 S.h S.u S.π t / rawHeight S t s) +
              (2 : ℝ) * rawClosure S 0 t s) * rawJet S 1 t s + rawClosure S 1 t s := by
        funext t s
        simp only [Lemma01ExteriorMaterial.materialJet, sub_eq_add_neg]
      rw [hEq]
      exact ((((c 2).add hθ.neg).add ((c 2).mul he0)).mul ha1).add he1
    · have hEq : (fun (t : Icc 0 S.tEnd) s =>
          Lemma01ExteriorMaterial.materialJet (tension 1 1 S.h S.u S.π t / rawHeight S t s)
            (fun i => rawClosure S i t s) (fun i => rawJet S i t s) 2) =
          fun (t : Icc 0 S.tEnd) s =>
            ((5 : ℝ) + -((4 : ℝ) * (tension 1 1 S.h S.u S.π t / rawHeight S t s)) +
              (5 : ℝ) * rawClosure S 0 t s) * rawJet S 2 t s +
            ((2 : ℝ) * (tension 1 1 S.h S.u S.π t / rawHeight S t s) +
              -((2 : ℝ) * rawClosure S 0 t s) + -(2 : ℝ)) * (rawJet S 1 t s * rawJet S 1 t s) +
            rawClosure S 1 t s * rawJet S 1 t s + rawClosure S 2 t s := by
        funext t s
        simp only [Lemma01ExteriorMaterial.materialJet, sub_eq_add_neg, pow_two]
      rw [hEq]
      exact ((((((c 5).add ((c 4).mul hθ).neg).add ((c 5).mul he0)).mul ha2).add
        (((((c 2).mul hθ).add ((c 2).mul he0).neg).add (c 2).neg).mul (ha1.mul ha1))).add
        (he1.mul ha1)).add he2
    · have hEq : (fun (t : Icc 0 S.tEnd) s =>
          Lemma01ExteriorMaterial.materialJet (tension 1 1 S.h S.u S.π t / rawHeight S t s)
            (fun i => rawClosure S i t s) (fun i => rawJet S i t s) 3) =
          fun (t : Icc 0 S.tEnd) s =>
            ((8 : ℝ) + -((7 : ℝ) * (tension 1 1 S.h S.u S.π t / rawHeight S t s)) +
              (8 : ℝ) * rawClosure S 0 t s) * rawJet S 3 t s +
            (-((6 : ℝ) * (tension 1 1 S.h S.u S.π t / rawHeight S t s)) +
              (4 : ℝ) * rawClosure S 0 t s + (4 : ℝ)) *
              (rawJet S 1 t s * (rawJet S 1 t s * rawJet S 1 t s)) +
            ((10 : ℝ) * (tension 1 1 S.h S.u S.π t / rawHeight S t s) +
              -((8 : ℝ) * rawClosure S 0 t s) + -(8 : ℝ)) * (rawJet S 1 t s * rawJet S 2 t s) +
            rawClosure S 1 t s * ((-(4 : ℝ)) * (rawJet S 1 t s * rawJet S 1 t s) +
              (5 : ℝ) * rawJet S 2 t s) +
            -(rawClosure S 2 t s * rawJet S 1 t s) + rawClosure S 3 t s := by
        funext t s
        simp only [Lemma01ExteriorMaterial.materialJet, sub_eq_add_neg, pow_three, pow_two]
        ring
      rw [hEq]
      exact (((((((((c 8).add ((c 7).mul hθ).neg).add ((c 8).mul he0)).mul ha3).add
        (((((c 6).mul hθ).neg.add ((c 4).mul he0)).add (c 4)).mul
          (ha1.mul (ha1.mul ha1)))).add
        (((((c 10).mul hθ).add ((c 8).mul he0).neg).add (c 8).neg).mul (ha1.mul ha2))).add
        (he1.mul (((c (-4)).mul (ha1.mul ha1)).add ((c 5).mul ha2)))).add
        (he2.mul ha1).neg)).add he3
    · have hEq : (fun (t : Icc 0 S.tEnd) s =>
          Lemma01ExteriorMaterial.materialJet (tension 1 1 S.h S.u S.π t / rawHeight S t s)
            (fun i => rawClosure S i t s) (fun i => rawJet S i t s) 4) =
          fun (t : Icc 0 S.tEnd) s =>
            ((11 : ℝ) + -((10 : ℝ) * (tension 1 1 S.h S.u S.π t / rawHeight S t s)) +
              (11 : ℝ) * rawClosure S 0 t s) * rawJet S 4 t s +
            (((24 : ℝ) * (tension 1 1 S.h S.u S.π t / rawHeight S t s) +
              (-12 : ℝ) * rawClosure S 0 t s + (-12 : ℝ)) *
              (rawJet S 1 t s * (rawJet S 1 t s * (rawJet S 1 t s * rawJet S 1 t s))) +
            ((-48 : ℝ) * (tension 1 1 S.h S.u S.π t / rawHeight S t s) +
              (28 : ℝ) * rawClosure S 0 t s + (28 : ℝ)) *
              (rawJet S 1 t s * rawJet S 1 t s * rawJet S 2 t s) +
            ((20 : ℝ) * (tension 1 1 S.h S.u S.π t / rawHeight S t s) +
              (-14 : ℝ) * rawClosure S 0 t s + (-14 : ℝ)) *
              (rawJet S 1 t s * rawJet S 3 t s) +
            ((10 : ℝ) * (tension 1 1 S.h S.u S.π t / rawHeight S t s) +
              (-8 : ℝ) * rawClosure S 0 t s + (-8 : ℝ)) *
              (rawJet S 2 t s * rawJet S 2 t s) +
            rawClosure S 1 t s *
              ((16 : ℝ) * (rawJet S 1 t s * (rawJet S 1 t s * rawJet S 1 t s)) +
                (-26 : ℝ) * (rawJet S 1 t s * rawJet S 2 t s) +
                (11 : ℝ) * rawJet S 3 t s) +
            rawClosure S 2 t s *
              ((-1 : ℝ) * (rawJet S 1 t s * rawJet S 1 t s) + (4 : ℝ) * rawJet S 2 t s) +
            (-4 : ℝ) * (rawClosure S 3 t s * rawJet S 1 t s)) + rawClosure S 4 t s := by
        funext t s
        simp only [Lemma01ExteriorMaterial.materialJet, Lemma01Material.remainder]
        ring
      rw [hEq]
      have hLead := ((((c 11).add ((c 10).mul hθ).neg).add ((c 11).mul he0)).mul ha4)
      have ha1_2 := ha1.mul ha1
      have ha1_3 := ha1.mul ha1_2
      have ha1_4 := ha1.mul ha1_3
      let t1 := ((((c 24).mul hθ).add ((c (-12)).mul he0)).add (c (-12))).mul ha1_4
      let t2 := ((((c (-48)).mul hθ).add ((c 28).mul he0)).add (c 28)).mul (ha1_2.mul ha2)
      let t3 := ((((c 20).mul hθ).add ((c (-14)).mul he0)).add (c (-14))).mul (ha1.mul ha3)
      let t4 := ((((c 10).mul hθ).add ((c (-8)).mul he0)).add (c (-8))).mul (ha2.mul ha2)
      let t5 := he1.mul ((((c 16).mul ha1_3).add ((c (-26)).mul (ha1.mul ha2))).add ((c 11).mul ha3))
      let t6 := he2.mul (((c (-1)).mul ha1_2).add ((c 4).mul ha2))
      let t7 := (c (-4)).mul (he3.mul ha1)
      have hRem := (((((t1.add t2).add t3).add t4).add t5).add t6).add t7
      exact (hLead.add hRem).add he4
  have hEq : (fun (t : Icc 0 S.tEnd) => rawMaterialRate S j t) =
      fun (t : Icc 0 S.tEnd) s =>
        ((fun (t : Icc 0 S.tEnd) s =>
          Lemma01ExteriorMaterial.materialJet (tension 1 1 S.h S.u S.π t / rawHeight S t s)
            (fun i => rawClosure S i t s) (fun i => rawJet S i t s) j) t s) *
          (6 * rawHeight S t s)⁻¹ := by
    funext t s
    simp only [rawMaterialRate, div_eq_mul_inv]
  rw [hEq]
  exact hNum.mul hDen

private theorem hasDerivAt_theta {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) {t : ℝ} (ht : t ∈ Icc 0 S.tEnd) (s : ℝ) :
    HasDerivAt (fun x => tension 1 1 S.h S.u S.π t / rawHeight S t x)
      (-(tension 1 1 S.h S.u S.π t / rawHeight S t s * rawJet S 1 t s) / rawHeight S t s ^ 3) s := by
  have hHne : rawHeight S t s ≠ 0 := (rawHeight_pos S ht s).ne'
  refine ((hasDerivAt_const s (tension 1 1 S.h S.u S.π t)).div
    (hasDerivAt_rawHeight S ht s) hHne).congr_deriv ?_
  field_simp [hHne]
  ring

private theorem hasDerivWithinAt_rawJet_material {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) {j : ℕ} (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) :
    ∀ t ∈ Icc 0 S.tEnd, ∀ s : ℝ,
      HasDerivWithinAt (fun τ => rawJet S j τ s) (rawMaterialRate S j t s) (Icc 0 S.tEnd) t := by
  have hHTime : ∀ u ∈ Icc 0 S.tEnd, ∀ x,
      HasDerivWithinAt (fun τ => rawHeight S τ x) (rawHeightTime S u x) (Icc 0 S.tEnd) u := by
    intro u hu x
    refine (S.hRed.radiusLaw x u hu).congr_deriv ?_
    have hHne : rawHeight S u x ≠ 0 := (rawHeight_pos S hu x).ne'
    simp only [rawHeight, labelHeight, rawHeightTime, rawErrorRatio]
    field_simp [hHne]
    ring
  have hHDeriv := hasDerivWithinAt_iteratedDeriv_of_timeDerivative (times := Icc 0 S.tEnd)
    ordConnected_Icc ((jointSpatialJets_rawHeight S).of_le (k := 1) (by omega))
    ((jointSpatialJets_rawHeightTime S).of_le (k := 1) (by omega)) hHTime
  have hj1 : ∀ u ∈ Icc 0 S.tEnd, ∀ x,
      HasDerivWithinAt (fun τ => rawJet S 1 τ x) (rawMaterialRate S 1 u x) (Icc 0 S.tEnd) u := by
    intro u hu x
    have hHne : rawHeight S u x ≠ 0 := (rawHeight_pos S hu x).ne'
    have hH0 := hHTime u hu x
    have hHd : HasDerivWithinAt (fun τ => deriv (rawHeight S τ) x) (deriv (rawHeightTime S u) x)
        (Icc 0 S.tEnd) u := by
      simpa only [iteratedDeriv_one] using hHDeriv ⟨u, hu⟩ x
    have hSpaceHt : HasDerivAt (rawHeightTime S u)
        (((tension 1 1 S.h S.u S.π u / rawHeight S u x * rawJet S 1 u x +
          rawClosure S 1 u x) / rawHeight S u x ^ 3) / 6) x := by
      have hSub := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_theta S hu x)
      have hSum := hSub.add (hasDerivAt_rawClosure S hu (i := 0) (by decide) x)
      refine (hSum.div_const 6).congr_deriv ?_
      ring
    have hDerivEq : deriv (rawHeightTime S u) x =
        ((tension 1 1 S.h S.u S.π u / rawHeight S u x * rawJet S 1 u x +
          rawClosure S 1 u x) / rawHeight S u x ^ 3) / 6 :=
      hSpaceHt.deriv
    have hProd := (hH0.pow 2).mul hHd
    have hCongr : HasDerivWithinAt (fun τ => rawJet S 1 τ x)
        (2 * rawHeight S u x ^ 1 * rawHeightTime S u x * deriv (rawHeight S u) x +
          rawHeight S u x ^ 2 * deriv (rawHeightTime S u) x) (Icc 0 S.tEnd) u := by
      refine hProd.congr_of_mem (fun τ hτ => ?_) hu
      have hHτ : rawHeight S τ x ≠ 0 := (rawHeight_pos S hτ x).ne'
      have hD := (hasDerivAt_rawHeight S hτ x).deriv
      rw [Pi.mul_apply, Pi.pow_apply, hD]
      rw [rawJet_eq_jet, jet, Nat.sub_self, pow_zero, one_mul, iteratedDeriv_one]
      field_simp [hHτ]
    refine hCongr.congr_deriv ?_
    rw [hDerivEq, (hasDerivAt_rawHeight S hu x).deriv]
    simp only [rawMaterialRate, Lemma01ExteriorMaterial.materialJet, rawHeightTime, pow_one]
    change 2 * rawHeight S u x *
        ((1 - tension 1 1 S.h S.u S.π u / rawHeight S u x + rawClosure S 0 u x) / 6) *
        (rawJet S 1 u x / rawHeight S u x ^ 2) +
        rawHeight S u x ^ 2 *
          (((tension 1 1 S.h S.u S.π u / rawHeight S u x * rawJet S 1 u x +
            rawClosure S 1 u x) / rawHeight S u x ^ 3) / 6) =
      ((2 - tension 1 1 S.h S.u S.π u / rawHeight S u x + 2 * rawClosure S 0 u x) *
        rawJet S 1 u x + rawClosure S 1 u x) / (6 * rawHeight S u x)
    field_simp [hHne]
    ring
  have hStep : ∀ k, 1 ≤ k → k ≤ 3 →
      (∀ u ∈ Icc 0 S.tEnd, ∀ x,
        HasDerivWithinAt (fun τ => rawJet S k τ x) (rawMaterialRate S k u x) (Icc 0 S.tEnd) u) →
      (∀ u ∈ Icc 0 S.tEnd, ∀ x,
        HasDerivWithinAt (fun τ => rawJet S (k + 1) τ x)
          (rawMaterialRate S (k + 1) u x) (Icc 0 S.tEnd) u) := by
    intro k hk₁ hk₃ hPrev u hu x
    have hHne : rawHeight S u x ≠ 0 := (rawHeight_pos S hu x).ne'
    have hDerivK := hasDerivWithinAt_iteratedDeriv_of_timeDerivative (times := Icc 0 S.tEnd)
      ordConnected_Icc ((jointSpatialJets_rawJet S (by omega)).of_le (k := 1) (by omega))
      ((jointSpatialJets_rawMaterialRate S hk₁ (by omega)).of_le (k := 1) (by omega)) hPrev
    have hKd : HasDerivWithinAt (fun τ => deriv (rawJet S k τ) x)
        (deriv (rawMaterialRate S k u) x) (Icc 0 S.tEnd) u := by
      simpa only [iteratedDeriv_one] using hDerivK ⟨u, hu⟩ x
    have hH0 := hHTime u hu x
    have h10 := hj1 u hu x
    have hk0 := hPrev u hu x
    have hNextEq : ∀ τ ∈ Icc 0 S.tEnd, rawJet S (k + 1) τ x =
        (((fun τ => rawHeight S τ x) ^ 3 * fun τ => deriv (rawJet S k τ) x) -
          (fun y => ((k : ℝ) - 1) * rawJet S 1 y x) * fun τ => rawJet S k τ x) τ := by
      intro τ hτ
      have hHτ : rawHeight S τ x ≠ 0 := (rawHeight_pos S hτ x).ne'
      rw [Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, Pi.pow_apply,
        (hasDerivAt_rawJet S hτ hk₁ (by omega) x).deriv]
      field_simp [hHτ]
      ring
    have hRaw := (((hH0.pow 3).mul hKd).sub ((h10.const_mul ((k : ℝ) - 1)).mul hk0)).congr_of_mem
      hNextEq hu
    refine hRaw.congr_deriv ?_
    have hH := hasDerivAt_rawHeight S hu x
    have hθ := hasDerivAt_theta S hu x
    have he0 := hasDerivAt_rawClosure S hu (i := 0) (by decide) x
    have he1 := hasDerivAt_rawClosure S hu (i := 1) (by decide) x
    have he2 := hasDerivAt_rawClosure S hu (i := 2) (by decide) x
    have he3 := hasDerivAt_rawClosure S hu (i := 3) (by decide) x
    have ha1 := hasDerivAt_rawJet S hu (j := 1) (by decide) (by decide) x
    have ha2 := hasDerivAt_rawJet S hu (j := 2) (by decide) (by decide) x
    have ha3 := hasDerivAt_rawJet S hu (j := 3) (by decide) (by decide) x
    have hkCases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hkCases with rfl | rfl | rfl
    · have hNumD := ((((hasDerivAt_const x (2 : ℝ)).sub hθ).add (he0.const_mul 2)).mul ha1).add he1
      have hRateD' := (hNumD.div (hH.const_mul 6) (mul_ne_zero (by norm_num) hHne)).deriv
      rw [show deriv (rawMaterialRate S 1 u) x = _ from by
        change deriv (fun y => ((2 - tension 1 1 S.h S.u S.π u / rawHeight S u y +
          2 * rawClosure S 0 u y) * rawJet S 1 u y + rawClosure S 1 u y) /
          (6 * rawHeight S u y)) x = _
        exact hRateD']
      rw [(hasDerivAt_rawJet S hu le_rfl (by decide) x).deriv]
      simp only [Nat.cast_one, sub_self, zero_mul, zero_add, Nat.reduceSub,
        sub_zero, rawMaterialRate, Lemma01ExteriorMaterial.materialJet, rawHeightTime, rawErrorRatio,
        Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
      have hE0 : rawClosure S 0 u x = sectionError 1 1 S.h S.u S.π (S.Z x u) u / rawHeight S u x := rfl
      rw [← hE0]
      field_simp [hHne]
      ring
    · have hNumD :=
        ((((((hasDerivAt_const x (5 : ℝ)).sub (hθ.const_mul 4)).add (he0.const_mul 5)).mul ha2).add
          ((((hθ.const_mul 2).sub (he0.const_mul 2)).sub (hasDerivAt_const x 2)).mul
            (ha1.pow 2))).add (he1.mul ha1)).add he2
      have hRateD' := (hNumD.div (hH.const_mul 6) (mul_ne_zero (by norm_num) hHne)).deriv
      rw [show deriv (rawMaterialRate S 2 u) x = _ from by
        change deriv (fun y => ((5 - 4 * (tension 1 1 S.h S.u S.π u / rawHeight S u y) +
          5 * rawClosure S 0 u y) * rawJet S 2 u y +
          (2 * (tension 1 1 S.h S.u S.π u / rawHeight S u y) - 2 * rawClosure S 0 u y - 2) *
            rawJet S 1 u y ^ 2 + rawClosure S 1 u y * rawJet S 1 u y + rawClosure S 2 u y) /
          (6 * rawHeight S u y)) x = _
        exact hRateD']
      rw [(hasDerivAt_rawJet S hu (by decide) (by decide) x).deriv]
      simp only [Nat.cast_ofNat, Nat.reduceSub, rawMaterialRate, Lemma01ExteriorMaterial.materialJet,
        rawHeightTime, rawErrorRatio,
        Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
      have hE0 : rawClosure S 0 u x = sectionError 1 1 S.h S.u S.π (S.Z x u) u / rawHeight S u x := rfl
      rw [← hE0]
      field_simp [hHne]
      ring
    · have hNumD :=
        (((((((hasDerivAt_const x (8 : ℝ)).sub (hθ.const_mul 7)).add (he0.const_mul 8)).mul ha3).add
          ((((hθ.const_mul (-6)).add (he0.const_mul 4)).add (hasDerivAt_const x 4)).mul
            (ha1.pow 3))).add
          (((((hθ.const_mul 10).sub (he0.const_mul 8)).sub (hasDerivAt_const x 8)).mul ha1).mul ha2)).add
          (he1.mul (((ha1.pow 2).const_mul (-4)).add (ha2.const_mul 5)))).sub (he2.mul ha1) |>.add he3
      have hRateD' := (hNumD.div (hH.const_mul 6) (mul_ne_zero (by norm_num) hHne)).deriv
      rw [show deriv (rawMaterialRate S 3 u) x = _ from by
        change deriv (fun y => ((8 - 7 * (tension 1 1 S.h S.u S.π u / rawHeight S u y) +
          8 * rawClosure S 0 u y) * rawJet S 3 u y +
          (-6 * (tension 1 1 S.h S.u S.π u / rawHeight S u y) + 4 * rawClosure S 0 u y + 4) *
            rawJet S 1 u y ^ 3 +
          (10 * (tension 1 1 S.h S.u S.π u / rawHeight S u y) - 8 * rawClosure S 0 u y - 8) *
            rawJet S 1 u y * rawJet S 2 u y +
          rawClosure S 1 u y * (-4 * rawJet S 1 u y ^ 2 + 5 * rawJet S 2 u y) -
            rawClosure S 2 u y * rawJet S 1 u y + rawClosure S 3 u y) /
          (6 * rawHeight S u y)) x = _
        exact hRateD']
      rw [(hasDerivAt_rawJet S hu (by decide) (by decide) x).deriv]
      simp only [Nat.cast_ofNat, Nat.reduceSub, rawMaterialRate, Lemma01ExteriorMaterial.materialJet,
        Lemma01Material.remainder, rawHeightTime, rawErrorRatio,
        Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
      have hE0 : rawClosure S 0 u x = sectionError 1 1 S.h S.u S.π (S.Z x u) u / rawHeight S u x := rfl
      rw [← hE0]
      field_simp [hHne]
      ring
  have hj2 := hStep 1 le_rfl (by decide) hj1
  have hj3 := hStep 2 (by decide) (by decide) hj2
  have hj4 := hStep 3 (by decide) le_rfl hj3
  have hr : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hr with rfl | rfl | rfl | rfl
  · exact hj1
  · exact hj2
  · exact hj3
  · exact hj4

private theorem continuousOn_circleLift_of_joint {P : ℝ} [Fact (0 < P)] {D : Set ℝ}
    {f : ℝ → ℝ → ℝ} (_hf : ∀ t ∈ D, Function.Periodic (f t) P)
    (hCont : Continuous (fun q : D × ℝ => f q.1 q.2))
    (g : ℝ → AddCircle P → ℝ) (hg : ∀ t ∈ D, ∀ x : ℝ, g t (x : AddCircle P) = f t x) :
    ContinuousOn (fun q : ℝ × AddCircle P => g q.1 q.2) (D ×ˢ univ) := by
  let π : ℝ → AddCircle P := fun x => (x : AddCircle P)
  have hπ : IsOpenQuotientMap π := QuotientAddGroup.isOpenQuotientMap_mk
  have hSub : Continuous (fun q : D × AddCircle P => g q.1 q.2) := by
    let Q : D × AddCircle P → ℝ := fun q => g q.1 q.2
    have hEq : Q ∘ Prod.map id π = fun p : D × ℝ => f p.1 p.2 := by
      funext p
      exact hg p.1.1 p.1.2 p.2
    have hQ : Continuous (Q ∘ Prod.map id π) := by
      rw [hEq]
      exact hCont
    exact (IsOpenQuotientMap.id.prodMap hπ).continuous_comp_iff.mp hQ
  rw [continuousOn_iff_continuous_domRestrict]
  let ψ : (D ×ˢ (univ : Set (AddCircle P))) → D × AddCircle P :=
    fun q => (⟨q.1.1, q.2.1⟩, q.1.2)
  have hψ : Continuous ψ :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  exact hSub.comp hψ

private theorem circlePairScore_continuousOn {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) [Fact (0 < volumePeriod S.h 0)] :
    ContinuousOn
      (fun p : ℝ × (AddCircle (volumePeriod S.h 0) × AddCircle (volumePeriod S.h 0)) =>
        Lemma01PairQuotient.pairModulus S.ε kappa meanExponent alpha (S.m p.1)
          (heightOnCircle S.hRed p.1) (jetOnCircle S.hRed 4 p.1) p.2.1 p.2.2)
      (Icc 0 S.tEnd ×ˢ univ) := by
  let P := volumePeriod S.h 0
  let D := Icc (0 : ℝ) S.tEnd
  have hHCont : ContinuousOn
      (fun q : ℝ × AddCircle (volumePeriod S.h 0) => heightOnCircle S.hRed q.1 q.2) (D ×ˢ univ) :=
    @continuousOn_circleLift_of_joint (volumePeriod S.h 0) inferInstance D (rawHeight S)
      (fun t ht => labelHeight_periodic S.hRed ht)
      (jointSpatialJets_rawHeight S).continuous (heightOnCircle S.hRed)
      (fun t ht x => heightOnCircle_coe S ht x)
  have haCont : ContinuousOn
      (fun q : ℝ × AddCircle (volumePeriod S.h 0) => jetOnCircle S.hRed 4 q.1 q.2) (D ×ˢ univ) :=
    @continuousOn_circleLift_of_joint (volumePeriod S.h 0) inferInstance D (rawJet S 4)
      (fun t ht => labelJet_periodic S.hRed ht 4)
      (jointSpatialJets_rawJet S (by decide)).continuous (jetOnCircle S.hRed 4)
      (fun t ht x => jetOnCircle_coe S 4 ht x)
  have hmCont : ContinuousOn S.m D := fun t ht => (S.m_deriv t ht).continuousWithinAt
  have hHPos : ∀ t ∈ D, ∀ x : AddCircle P, 0 < heightOnCircle S.hRed t x := by
    intro t ht x
    induction x using Quotient.inductionOn with
    | _ x =>
      change 0 < heightOnCircle S.hRed t (x : AddCircle P)
      rw [heightOnCircle_coe S ht x]
      exact rawHeight_pos S ht x
  let d4 (t : ℝ) (x : ℝ) : ℝ := deriv (rawJet S 4 t) x
  have hd4Per : ∀ t ∈ D, Function.Periodic (d4 t) P := fun t ht =>
    periodic_deriv_self (labelJet_periodic S.hRed ht 4)
  have hd4Cont : Continuous (fun q : D × ℝ => d4 q.1 q.2) := by
    simpa only [d4, iteratedDeriv_one] using (jointSpatialJets_rawJet S (by decide)).joint 1 (by decide)
  let cd4 := AppF.Lemma05BootstrapPeriod.circleField d4 hd4Per
  have hcd4Cont : ContinuousOn (fun q : ℝ × AddCircle P => cd4 q.1 q.2) (D ×ˢ univ) :=
    AppF.Lemma05BootstrapPeriod.continuousOn_circleField hd4Per hd4Cont
  have hCompact : IsCompact (D ×ˢ (univ : Set (AddCircle P))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨B, hB⟩ := hCompact.bddAbove_image hcd4Cont.norm
  let Lmax := max B 0
  have hLip : ∀ t ∈ D, ∀ x y : AddCircle P,
      |jetOnCircle S.hRed 4 t x - jetOnCircle S.hRed 4 t y| ≤ Lmax * dist x y := by
    intro t ht x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        change |jetOnCircle S.hRed 4 t (x : AddCircle P) -
            jetOnCircle S.hRed 4 t (y : AddCircle P)| ≤
          Lmax * dist (x : AddCircle P) (y : AddCircle P)
        rw [jetOnCircle_coe S 4 ht x, jetOnCircle_coe S 4 ht y]
        obtain ⟨k, hk⟩ := AppF.exists_shortestPeriodShift P y x
        let x' := x - (k : ℝ) * P
        have hx' : rawJet S 4 t x' = rawJet S 4 t x :=
          (labelJet_periodic S.hRed ht 4).sub_int_mul_eq k
        change |x' - y| = dist (y : AddCircle P) (x : AddCircle P) at hk
        have hD4 : Differentiable ℝ (rawJet S 4 t) :=
          ((jointSpatialJets_rawJet S (by decide)).slices ⟨t, ht⟩).differentiable (by decide)
        have hBd (z : ℝ) : ‖deriv (rawJet S 4 t) z‖ ≤ Lmax := by
          have hz : ‖cd4 t (z : AddCircle P)‖ ≤ B :=
            hB (mem_image_of_mem (fun q : ℝ × AddCircle P => ‖cd4 q.1 q.2‖)
              (show (t, (z : AddCircle P)) ∈ D ×ˢ univ from ⟨ht, mem_univ _⟩))
          simpa only [cd4, AppF.Lemma05BootstrapPeriod.circleField_coe d4 hd4Per ht, d4] using
            hz.trans (le_max_left _ _)
        have hMVT := (convex_univ : Convex ℝ univ).norm_image_sub_le_of_norm_deriv_le
          (fun z _ => hD4 z) (fun z _ => hBd z) (mem_univ y) (mem_univ x')
        simpa only [Real.norm_eq_abs, hx', hk, dist_comm (y : AddCircle P) (x : AddCircle P)] using
          hMVT
  exact Lemma01PairQuotient.continuousOn_pairModulus S.hε alpha_mem_Ioo.1 alpha_mem_Ioo.2
    hHCont hHPos hmCont haCont hLip

private theorem hasDerivAt_of_left_hasDerivWithinAt {f : ℝ → ℝ} {t₀ t d : ℝ} (ht : t₀ < t)
    (hf : HasDerivWithinAt f d (Icc t₀ t) t) :
    let fExt := fun τ : ℝ => if τ ≤ t then f τ else f t + d * (τ - t)
    (∀ τ ≤ t, fExt τ = f τ) ∧ HasDerivAt fExt d t := by
  intro fExt
  have hEq : ∀ τ ≤ t, fExt τ = f τ := fun τ hτ => by simp only [fExt, hτ, ↓reduceIte]
  have hLeft : HasDerivWithinAt fExt d (Iic t) t := by
    have hIic : HasDerivWithinAt f d (Iic t) t := by
      have hMem : Icc t₀ t ∈ 𝓝[Iic t] t := by
        refine mem_nhdsWithin.mpr ⟨Ioi t₀, isOpen_Ioi, ht, fun x ⟨hx1, hx2⟩ => ⟨hx1.le, hx2⟩⟩
      exact hf.mono_of_mem_nhdsWithin hMem
    exact hIic.congr (fun τ hτ => hEq τ hτ) (hEq t le_rfl)
  have hRight : HasDerivWithinAt fExt d (Ici t) t := by
    have hLin : HasDerivAt (fun τ => f t + d * (τ - t)) d t := by
      simpa only [mul_one] using (((hasDerivAt_id' t).sub_const t).const_mul d).const_add (f t)
    have hEqR : EqOn fExt (fun τ => f t + d * (τ - t)) (Ici t) := by
      intro τ (hτ : t ≤ τ)
      by_cases hlt : τ ≤ t
      · have hτt : τ = t := le_antisymm hlt hτ
        subst hτt
        simp [fExt]
      · simp only [fExt, hlt, ↓reduceIte]
    exact hLin.hasDerivWithinAt.congr hEqR (by simp [fExt])
  have hUnion := hLeft.union hRight
  rw [Iic_union_Ici] at hUnion
  exact ⟨hEq, hUnion.hasDerivAt Filter.univ_mem⟩

end PhysicalFields

section SeparationBounds

private def uniformBoundU (U : ℕ → ℝ) : ℝ :=
  max 1 (max (U 1) (max (U 2) (max (U 3) (U 4))))

private theorem one_le_uniformBoundU (U : ℕ → ℝ) : 1 ≤ uniformBoundU U :=
  le_max_left _ _

private theorem le_uniformBoundU (U : ℕ → ℝ) {j : ℕ} (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) :
    U j ≤ uniformBoundU U := by
  have h : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  · exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)

private def shortArcWidth (U : ℕ → ℝ) : ℝ :=
  1 / (250 * Lemma01Statement.delta * uniformBoundU U)

private theorem shortArcWidth_pos (U : ℕ → ℝ) : 0 < shortArcWidth U := by
  unfold shortArcWidth
  have hδ : 0 < Lemma01Statement.delta := by linarith only [delta_mem_Icc.1]
  have hU : 0 < uniformBoundU U := lt_of_lt_of_le zero_lt_one (one_le_uniformBoundU U)
  positivity

private theorem shortArcThreshold_le {U : ℕ → ℝ} (_hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j) :
    Lemma01Statement.delta * U 1 * shortArcWidth U ≤ 1 / 250 := by
  have hδ : 0 < Lemma01Statement.delta := by linarith only [delta_mem_Icc.1]
  have hUm : 0 < uniformBoundU U := lt_of_lt_of_le zero_lt_one (one_le_uniformBoundU U)
  have hU1 : U 1 ≤ uniformBoundU U := le_uniformBoundU U (by decide) (by decide)
  unfold shortArcWidth
  have hDen : 0 < 250 * Lemma01Statement.delta * uniformBoundU U := by positivity
  calc
    Lemma01Statement.delta * U 1 * (1 / (250 * Lemma01Statement.delta * uniformBoundU U))
      ≤ Lemma01Statement.delta * uniformBoundU U *
          (1 / (250 * Lemma01Statement.delta * uniformBoundU U)) := by
        gcongr
    _ = 1 / 250 := by field_simp [hδ.ne', hUm.ne']

private noncomputable def remainderConst (U : ℕ → ℝ) : ℝ :=
  (Lemma01PairLowerJets.exists_remainderDerivative_bounds (U := 2 * uniformBoundU U)
    (by linarith only [one_le_uniformBoundU U])).choose

private theorem remainderConst_spec (U : ℕ → ℝ) :
    0 ≤ remainderConst U ∧
      ∀ {b r θ e e₁ e₂ e₃ e₄ a₁ a₂ a₃ a₄ E : ℝ},
        0 < b → |r| ≤ 1 → 0 ≤ E →
          |a₁| ≤ 2 * uniformBoundU U * b → |a₂| ≤ 2 * uniformBoundU U * b ^ 2 →
          |a₃| ≤ 2 * uniformBoundU U * b ^ 3 → |a₄| ≤ 2 * uniformBoundU U * b ^ 4 →
          |e| ≤ E → |e₁| ≤ E * b → |e₂| ≤ E * b ^ 2 → |e₃| ≤ E * b ^ 3 → |e₄| ≤ E * b ^ 4 →
          |Lemma01PairLowerJets.remainderDerivative r θ 0 0 0 0 0 a₁ a₂ a₃ a₄| ≤
            remainderConst U * (1 + |θ|) * b ^ 5 ∧
          |Lemma01PairLowerJets.remainderDerivative r θ e e₁ e₂ e₃ e₄ a₁ a₂ a₃ a₄ -
            Lemma01PairLowerJets.remainderDerivative r θ 0 0 0 0 0 a₁ a₂ a₃ a₄| ≤
            remainderConst U * E * b ^ 5 :=
  (Lemma01PairLowerJets.exists_remainderDerivative_bounds (U := 2 * uniformBoundU U)
    (by linarith only [one_le_uniformBoundU U])).choose_spec

private theorem remainderConst_bound (U : ℕ → ℝ)
    {b r θ e e₁ e₂ e₃ e₄ a₁ a₂ a₃ a₄ E : ℝ}
    (hb : 0 < b) (hr : |r| ≤ 1) (hE : 0 ≤ E)
    (ha₁ : |a₁| ≤ 2 * uniformBoundU U * b) (ha₂ : |a₂| ≤ 2 * uniformBoundU U * b ^ 2)
    (ha₃ : |a₃| ≤ 2 * uniformBoundU U * b ^ 3) (ha₄ : |a₄| ≤ 2 * uniformBoundU U * b ^ 4)
    (he : |e| ≤ E) (he₁ : |e₁| ≤ E * b) (he₂ : |e₂| ≤ E * b ^ 2)
    (he₃ : |e₃| ≤ E * b ^ 3) (he₄ : |e₄| ≤ E * b ^ 4) :
    |Lemma01PairLowerJets.remainderDerivative r θ 0 0 0 0 0 a₁ a₂ a₃ a₄| ≤
      remainderConst U * (1 + |θ|) * b ^ 5 ∧
    |Lemma01PairLowerJets.remainderDerivative r θ e e₁ e₂ e₃ e₄ a₁ a₂ a₃ a₄ -
      Lemma01PairLowerJets.remainderDerivative r θ 0 0 0 0 0 a₁ a₂ a₃ a₄| ≤
      remainderConst U * E * b ^ 5 :=
  (remainderConst_spec U).2 hb hr hE ha₁ ha₂ ha₃ ha₄ he he₁ he₂ he₃ he₄

private noncomputable def lowLevelBound (U : ℕ → ℝ) : ℝ :=
  2 * (7 * remainderConst U + 2 * uniformBoundU U * (193 * uniformBoundU U + 11)) *
    (2 * shortArcWidth U) ^ (1 - alpha)

private theorem lowLevelBound_nonneg (U : ℕ → ℝ) : 0 ≤ lowLevelBound U := by
  have h1 := (remainderConst_spec U).1
  have h2 := one_le_uniformBoundU U
  have h3 := (shortArcWidth_pos U).le
  have h4 : 0 ≤ 1 - alpha := by linarith only [alpha_mem_Ioo.2]
  unfold lowLevelBound
  positivity

private noncomputable def contactLevel (Kinit : ℝ) (U : ℕ → ℝ) : ℝ :=
  max (Kinit + 1)
    (max (2 * U 4 * (2 : ℝ) ^ (4 * omega) / shortArcWidth U ^ alpha + 1)
      (lowLevelBound U + 2))

private theorem contactLevel_pos {Kinit : ℝ} (hKinit : 0 ≤ Kinit) (U : ℕ → ℝ) :
    0 < contactLevel Kinit U := by
  have h1 : 0 < Kinit + 1 := by linarith
  exact lt_of_lt_of_le h1 (le_max_left _ _)

private theorem envelope_le_scale {A H : ℝ} (hA : 0 ≤ A) (hH : 0 < H) :
    envelope A omega H ≤ A * H ^ omega := by
  unfold envelope
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (le_min zero_le_one hH.le) (min_le_right _ _) omega_mem_Ioo.1.le) hA

private theorem envelope_le_one {A H : ℝ} (_hA : 0 ≤ A) (hH : 0 < H) (hSmall : A ≤ 1) :
    envelope A omega H ≤ 1 := by
  unfold envelope
  have hMin : min 1 H ≤ 1 := min_le_left _ _
  have hNonneg : 0 ≤ min 1 H := le_min zero_le_one hH.le
  have hPow : min 1 H ^ omega ≤ 1 := Real.rpow_le_one hNonneg hMin omega_mem_Ioo.1.le
  calc
    A * min 1 H ^ omega ≤ 1 * 1 := mul_le_mul hSmall hPow (Real.rpow_nonneg hNonneg _) zero_le_one
    _ = 1 := one_mul 1

private theorem closure_bound_of_small {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) {t : ℝ} (ht : t ∈ Icc 0 S.tEnd)
    (hCeSmall : C.Ce * (1 + C.Cσ) ^ kappa *
      (S.ε * max 1 C.Hout ^ omega) ^ (1 / 2 : ℝ) ≤ 1 / 4)
    (hScaleSmall : C.Cσ * S.ε * max 1 C.Hout ^ omega ≤ 1)
    (z : ℝ) {b₁ : ℝ} (hb : S.ε * rawHeight S t z ^ omega ≤ 1.01 * b₁) (hb₁ : 0 < b₁) :
    ∀ i ≤ 4, |rawClosure S i t z| ≤ (1 / 2 : ℝ) * b₁ ^ i := by
  have hHpos : 0 < rawHeight S t z := rawHeight_pos S ht z
  have hHout : rawHeight S t z ≤ C.Hout := S.height_upper t ht z
  have hHmax : rawHeight S t z ≤ max 1 C.Hout := hHout.trans (le_max_right _ _)
  have hMaxPos : 0 < max 1 C.Hout := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCσpos : 0 < C.Cσ := lt_of_lt_of_le zero_lt_one C.one_le_Cσ
  have hwPos : 0 ≤ envelope (C.Cσ * S.ε) omega (rawHeight S t z) := by
    unfold envelope
    exact mul_nonneg (mul_nonneg hCσpos.le S.hε.le)
      (Real.rpow_nonneg (le_min zero_le_one hHpos.le) _)
  have hwLe1 : envelope (C.Cσ * S.ε) omega (rawHeight S t z) ≤ 1 := by
    unfold envelope
    have hPow : min 1 (rawHeight S t z) ^ omega ≤ (max 1 C.Hout) ^ omega :=
      Real.rpow_le_rpow (le_min zero_le_one hHpos.le) ((min_le_right _ _).trans hHmax)
        omega_mem_Ioo.1.le
    calc
      C.Cσ * S.ε * min 1 (rawHeight S t z) ^ omega
        ≤ C.Cσ * S.ε * (max 1 C.Hout) ^ omega :=
          mul_le_mul_of_nonneg_left hPow (mul_nonneg hCσpos.le S.hε.le)
      _ ≤ 1 := hScaleSmall
  have hwScale : envelope (C.Cσ * S.ε) omega (rawHeight S t z) ≤
      (1 + C.Cσ) * (1.01 * b₁) := by
    have hLe := envelope_le_scale (mul_nonneg hCσpos.le S.hε.le) hHpos
    calc
      envelope (C.Cσ * S.ε) omega (rawHeight S t z)
        ≤ C.Cσ * (S.ε * rawHeight S t z ^ omega) := by linarith only [hLe]
      _ ≤ (1 + C.Cσ) * (1.01 * b₁) :=
        mul_le_mul (by linarith) hb (mul_nonneg S.hε.le (Real.rpow_nonneg hHpos.le _)) (by linarith)
  have hwMax : envelope (C.Cσ * S.ε) omega (rawHeight S t z) ≤
      (1 + C.Cσ) * (S.ε * max 1 C.Hout ^ omega) := by
    have hLe := envelope_le_scale (mul_nonneg hCσpos.le S.hε.le) hHpos
    have hRpow : S.ε * rawHeight S t z ^ omega ≤ S.ε * max 1 C.Hout ^ omega :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hHpos.le hHmax omega_mem_Ioo.1.le) S.hε.le
    calc
      envelope (C.Cσ * S.ε) omega (rawHeight S t z)
        ≤ C.Cσ * (S.ε * rawHeight S t z ^ omega) := by linarith only [hLe]
      _ ≤ (1 + C.Cσ) * (S.ε * max 1 C.Hout ^ omega) :=
        mul_le_mul (by linarith) hRpow (mul_nonneg S.hε.le (Real.rpow_nonneg hHpos.le _))
          (by linarith)
  intro i hi
  have hClo : |rawClosure S i t z| ≤
      C.Ce * envelope (C.Cσ * S.ε) omega (rawHeight S t z) ^ min ((2 + i : ℕ) : ℝ) kappa := by
    have hPowEq : min (2 + (i : ℝ)) kappa = min ((2 + i : ℕ) : ℝ) kappa := by
      congr 1
      push_cast
      ring
    rw [← hPowEq]
    exact S.closure_jets t ht z i hi
  have hMinPow : (i : ℝ) + (1 / 2 : ℝ) ≤ min ((2 + i : ℕ) : ℝ) kappa := by
    apply le_min
    · have : (i : ℝ) + 2 = ((2 + i : ℕ) : ℝ) := by push_cast; ring
      linarith
    · rw [kappa_eq, show alpha = 1 / 2 by rfl]
      have : (i : ℝ) ≤ 4 := by exact_mod_cast hi
      linarith
  have hWpow : envelope (C.Cσ * S.ε) omega (rawHeight S t z) ^ min ((2 + i : ℕ) : ℝ) kappa ≤
      envelope (C.Cσ * S.ε) omega (rawHeight S t z) ^ ((i : ℝ) + (1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge' hwPos hwLe1 (by positivity) hMinPow
  have hSplit : envelope (C.Cσ * S.ε) omega (rawHeight S t z) ^ ((i : ℝ) + (1 / 2 : ℝ)) =
      envelope (C.Cσ * S.ε) omega (rawHeight S t z) ^ (1 / 2 : ℝ) *
        envelope (C.Cσ * S.ε) omega (rawHeight S t z) ^ i := by
    rw [Real.rpow_add' hwPos (by positivity), ← Real.rpow_natCast, mul_comm]
  have hHalf : C.Ce * envelope (C.Cσ * S.ε) omega (rawHeight S t z) ^ (1 / 2 : ℝ) ≤
      C.Ce * ((1 + C.Cσ) * (S.ε * max 1 C.Hout ^ omega)) ^ (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hwPos hwMax (by norm_num)) C.Ce_nonneg
  have hHalf2 : C.Ce * ((1 + C.Cσ) * (S.ε * max 1 C.Hout ^ omega)) ^ (1 / 2 : ℝ) ≤
      (1 / 4 : ℝ) / (1 + C.Cσ) ^ (4 : ℕ) := by
    have hOneC : (1 : ℝ) ≤ 1 + C.Cσ := by linarith only [C.one_le_Cσ]
    have hPowC : (1 + C.Cσ) ^ (1 / 2 : ℝ) * (1 + C.Cσ) ^ (4 : ℝ) = (1 + C.Cσ) ^ kappa := by
      rw [← Real.rpow_add (by linarith), kappa_eq, show alpha = 1 / 2 by rfl]
      congr 1
      ring
    rw [Real.mul_rpow (by linarith)
      (mul_nonneg S.hε.le (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _))]
    have hPow4 : (1 + C.Cσ) ^ (4 : ℕ) = (1 + C.Cσ) ^ (4 : ℝ) := (Real.rpow_natCast _ 4).symm
    rw [hPow4, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) 4)]
    calc
      C.Ce * ((1 + C.Cσ) ^ (1 / 2 : ℝ) * (S.ε * max 1 C.Hout ^ omega) ^ (1 / 2 : ℝ)) *
          (1 + C.Cσ) ^ (4 : ℝ)
        = C.Ce * ((1 + C.Cσ) ^ (1 / 2 : ℝ) * (1 + C.Cσ) ^ (4 : ℝ)) *
            (S.ε * max 1 C.Hout ^ omega) ^ (1 / 2 : ℝ) := by ring
      _ = C.Ce * (1 + C.Cσ) ^ kappa * (S.ε * max 1 C.Hout ^ omega) ^ (1 / 2 : ℝ) := by
        rw [hPowC]
      _ ≤ 1 / 4 := hCeSmall
  have hPowI : envelope (C.Cσ * S.ε) omega (rawHeight S t z) ^ i ≤
      ((1 + C.Cσ) * (1.01 * b₁)) ^ i :=
    pow_le_pow_left₀ hwPos hwScale i
  have hOnePow : (1 + C.Cσ) ^ i ≤ (1 + C.Cσ) ^ (4 : ℕ) :=
    pow_le_pow_right₀ (by linarith only [C.one_le_Cσ]) hi
  have h101 : (1.01 : ℝ) ^ i ≤ (1.01 : ℝ) ^ (4 : ℕ) :=
    pow_le_pow_right₀ (by norm_num) hi
  calc
    |rawClosure S i t z|
      ≤ C.Ce * envelope (C.Cσ * S.ε) omega (rawHeight S t z) ^ min ((2 + i : ℕ) : ℝ) kappa := hClo
    _ ≤ C.Ce * (envelope (C.Cσ * S.ε) omega (rawHeight S t z) ^ (1 / 2 : ℝ) *
        envelope (C.Cσ * S.ε) omega (rawHeight S t z) ^ i) := by
        rw [← hSplit]
        exact mul_le_mul_of_nonneg_left hWpow C.Ce_nonneg
    _ = (C.Ce * envelope (C.Cσ * S.ε) omega (rawHeight S t z) ^ (1 / 2 : ℝ)) *
        envelope (C.Cσ * S.ε) omega (rawHeight S t z) ^ i := by ring
    _ ≤ ((1 / 4 : ℝ) / (1 + C.Cσ) ^ (4 : ℕ)) * (((1 + C.Cσ) * (1.01 * b₁)) ^ i) :=
        mul_le_mul (hHalf.trans hHalf2) hPowI (pow_nonneg hwPos i)
          (div_nonneg (by norm_num) (pow_nonneg (by linarith only [C.one_le_Cσ]) 4))
    _ = (1 / 4 : ℝ) * ((1 + C.Cσ) ^ i / (1 + C.Cσ) ^ (4 : ℕ)) * ((1.01 : ℝ) ^ i * b₁ ^ i) := by
        rw [mul_pow, mul_pow]
        ring
    _ ≤ (1 / 4 : ℝ) * 1 * ((1.01 : ℝ) ^ (4 : ℕ) * b₁ ^ i) := by
        gcongr
        · exact div_le_one_of_le₀ hOnePow (pow_nonneg (by linarith only [C.one_le_Cσ]) 4)
    _ ≤ (1 / 2 : ℝ) * b₁ ^ i := by
        have hbPow : 0 ≤ b₁ ^ i := pow_nonneg hb₁.le i
        nlinarith only [hbPow, show (1.01 : ℝ) ^ (4 : ℕ) = 1.04060401 by norm_num]

private theorem contact_separation_bounds {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (S : Setting Kinit U C) [Fact (0 < volumePeriod S.h 0)]
    (hCeSmall : C.Ce * (1 + C.Cσ) ^ kappa *
      (S.ε * max 1 C.Hout ^ omega) ^ (1 / 2 : ℝ) ≤ 1 / 4)
    (hScaleSmall : C.Cσ * S.ε * max 1 C.Hout ^ omega ≤ 1)
    {t : ℝ} (ht : t ∈ Ioc 0 S.tEnd)
    {x y : AddCircle (volumePeriod S.h 0)}
    (hContact :
      Lemma01PairQuotient.pairModulus S.ε kappa meanExponent alpha (S.m t)
        (heightOnCircle S.hRed t) (jetOnCircle S.hRed 4 t) x y = contactLevel Kinit U)
    (hBefore :
      ∀ τ ∈ Icc 0 t, ∀ z w : AddCircle (volumePeriod S.h 0),
        Lemma01PairQuotient.pairModulus S.ε kappa meanExponent alpha (S.m τ)
          (heightOnCircle S.hRed τ) (jetOnCircle S.hRed 4 τ) z w ≤ contactLevel Kinit U) :
    let L := contactLevel Kinit U
    let U₅ := (C.C₅ * C.Cσ) ^ kappa
    let A := 256 * (3 * U 1 * U 4 + U₅)
    let C_high := C.Ce * C.Cσ ^ kappa
    ∃ u v : ℝ,
      (u : AddCircle (volumePeriod S.h 0)) = x ∧
      (v : AddCircle (volumePeriod S.h 0)) = y ∧
      |v - u| = dist x y ∧
      0 < dist x y ∧
      0 < rawHeight S t u ∧
      0 < rawHeight S t v ∧
      (∀ z ∈ uIcc u v, |rawHeight S t z / rawHeight S t u - 1| ≤ 0.01) ∧
      (let b₁ := S.ε * rawHeight S t u ^ omega
       let d := dist x y / rawHeight S t u ^ 3
       b₁ * d ≤ 2 * shortArcWidth U ∧
       d ∈ Icc ((L / (2 * A)) ^ (1 / (1 - alpha))) ((10 * C_high + 1) ^ (1 / alpha))) := by
  have htIcc : t ∈ Icc 0 S.tEnd := Ioc_subset_Icc_self ht
  have hContact' :
      Lemma01PairQuotient.pairModulus S.ε kappa meanExponent alpha (S.m t)
        (heightOnCircle S.hRed t) (jetOnCircle S.hRed 4 t) x y = contactLevel Kinit U := hContact
  have hBefore' :
      ∀ τ ∈ Icc 0 t, ∀ z w : AddCircle (volumePeriod S.h 0),
        Lemma01PairQuotient.pairModulus S.ε kappa meanExponent alpha (S.m τ)
          (heightOnCircle S.hRed τ) (jetOnCircle S.hRed 4 τ) z w ≤ contactLevel Kinit U := hBefore
  have hDerivZ : ∀ z : ℝ, HasDerivAt (fun w : ℝ => heightOnCircle S.hRed t (w : AddCircle (volumePeriod S.h 0)))
      (jetOnCircle S.hRed 1 t (z : AddCircle (volumePeriod S.h 0)) /
        heightOnCircle S.hRed t (z : AddCircle (volumePeriod S.h 0)) ^ 2) z := by
    intro z
    have hEq : (fun w : ℝ => heightOnCircle S.hRed t (w : AddCircle (volumePeriod S.h 0))) =
        rawHeight S t := funext (heightOnCircle_coe S htIcc)
    rw [hEq, heightOnCircle_coe S htIcc z, jetOnCircle_coe S 1 htIcc z]
    exact hasDerivAt_rawHeight S htIcc z
  have hHcirclePos : ∀ z : AddCircle (volumePeriod S.h 0), 0 < heightOnCircle S.hRed t z := by
    intro z
    induction z using Quotient.inductionOn with
    | _ z =>
      change 0 < heightOnCircle S.hRed t (z : AddCircle (volumePeriod S.h 0))
      rw [heightOnCircle_coe S htIcc z]
      exact rawHeight_pos S htIcc z
  have hmLe : S.m t ≤ heightOnCircle S.hRed t x := by
    induction x using Quotient.inductionOn with
    | _ x₀ =>
      change S.m t ≤ heightOnCircle S.hRed t (x₀ : AddCircle (volumePeriod S.h 0))
      rw [heightOnCircle_coe S htIcc x₀]
      exact S.m_min t htIcc x₀
  have hLongLt : 2 * U 4 * (2 : ℝ) ^ (4 * omega) / shortArcWidth U ^ alpha < contactLevel Kinit U := by
    have h1 : 2 * U 4 * (2 : ℝ) ^ (4 * omega) / shortArcWidth U ^ alpha <
        2 * U 4 * (2 : ℝ) ^ (4 * omega) / shortArcWidth U ^ alpha + 1 := by linarith
    exact lt_of_lt_of_le h1 ((le_max_left _ _).trans (le_max_right _ _))
  have hqExp : 4 * (3 - Lemma01Statement.delta) - Lemma01Statement.delta * alpha ∈ Icc (0 : ℝ) 3 := by
    simpa only [meanExponent, omega, alpha, mul_one_div] using meanExponent_mem_Icc
  have hShort := Lemma01FirstContactSeparation.shortLift_at_contact
    (S := volumePeriod S.h 0) (ε := S.ε) (δ := Lemma01Statement.delta) (α := alpha)
    (m := S.m t) (c := shortArcWidth U) (U₁ := U 1) (U₄ := U 4) (L := contactLevel Kinit U)
    S.hε delta_mem_Icc alpha_mem_Ioo.1.le (shortArcWidth_pos U)
    (hU 1 (by decide)) (hU 4 (by decide)) (shortArcThreshold_le hU) hqExp
    hHcirclePos hmLe hDerivZ
    (fun z => by simpa only [pow_one, omega] using S.pointwise_jets t htIcc z 1 (by decide))
    (fun z => by
      simpa only [omega, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
        S.pointwise_jets t htIcc z 4 (by decide))
    (contactLevel_pos hKinit U) (by simpa only [omega] using hLongLt)
    (by simpa only [kappa_eq, meanExponent, omega, alpha, mul_one_div] using hContact')
  obtain ⟨hdPos, hArc, hNlo, hNhi, u, v, hu, hv, huv, hRatioArc⟩ := hShort
  have hDistPos : 0 < dist x y := by
    have hHupos : 0 < heightOnCircle S.hRed t x := hHcirclePos x
    rw [← div_pos_iff_of_pos_right (pow_pos hHupos 3)]
    exact hdPos
  have hH₁pos : 0 < rawHeight S t u := by
    rw [← heightOnCircle_coe S htIcc u, hu]
    exact hHcirclePos x
  have hH₂pos : 0 < rawHeight S t v := by
    rw [← heightOnCircle_coe S htIcc v, hv]
    exact hHcirclePos y
  have hRatioReal : ∀ z ∈ uIcc u v, |rawHeight S t z / rawHeight S t u - 1| ≤ 0.01 := by
    intro z hz
    have h := hRatioArc z hz
    rw [heightOnCircle_coe S htIcc z, ← hu, heightOnCircle_coe S htIcc u] at h
    exact h
  let H₁ := rawHeight S t u
  let H₂ := rawHeight S t v
  let b₁ := S.ε * H₁ ^ omega
  let d := dist x y / H₁ ^ 3
  let N := Lemma01PairQuotient.pairScale S.ε kappa meanExponent alpha H₁ H₂ (dist x y)
  have hH₁ne : H₁ ≠ 0 := hH₁pos.ne'
  have hH₂ne : H₂ ≠ 0 := hH₂pos.ne'
  have hEqH₁ : heightOnCircle S.hRed t x = H₁ := by
    rw [← hu, heightOnCircle_coe S htIcc u]
  have hEqH₂ : heightOnCircle S.hRed t y = H₂ := by
    rw [← hv, heightOnCircle_coe S htIcc v]
  have hb₁Pos : 0 < b₁ := mul_pos S.hε (Real.rpow_pos_of_pos hH₁pos _)
  have hdPos' : 0 < d := div_pos hDistPos (pow_pos hH₁pos 3)
  have hNlo' : b₁ ^ kappa * d ^ alpha / 2 ≤ N := by
    simpa only [b₁, d, N, H₁, H₂, hEqH₁, hEqH₂, kappa_eq, omega, meanExponent, alpha, mul_one_div]
      using hNlo
  have hRatioBz : ∀ z ∈ uIcc u v, S.ε * rawHeight S t z ^ omega ≤ 1.01 * b₁ := by
    intro z hz
    have hzRatio := (abs_le.mp (hRatioReal z hz)).2
    have hHzLe : rawHeight S t z ≤ 1.01 * H₁ := by
      have : rawHeight S t z / H₁ ≤ 1.01 := by linarith
      exact (div_le_iff₀ hH₁pos).mp this
    have hPow : rawHeight S t z ^ omega ≤ (1.01 * H₁) ^ omega :=
      Real.rpow_le_rpow (rawHeight_pos S htIcc z).le hHzLe omega_mem_Ioo.1.le
    rw [Real.mul_rpow (by norm_num) hH₁pos.le] at hPow
    have h101 : (1.01 : ℝ) ^ omega ≤ 1.01 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 1.01) omega_mem_Ioo.2.le
    calc
      S.ε * rawHeight S t z ^ omega
        ≤ S.ε * ((1.01 : ℝ) ^ omega * H₁ ^ omega) :=
          mul_le_mul_of_nonneg_left hPow S.hε.le
      _ ≤ S.ε * (1.01 * H₁ ^ omega) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h101 (Real.rpow_nonneg hH₁pos.le _)) S.hε.le
      _ = 1.01 * b₁ := by ring
  have hSmallZ : ∀ z ∈ uIcc u v, S.ε * rawHeight S t z ^ omega ≤ 1 := by
    intro z hz
    have hHzMax : rawHeight S t z ≤ max 1 C.Hout := (S.height_upper t htIcc z).trans (le_max_right _ _)
    have hPow : rawHeight S t z ^ omega ≤ max 1 C.Hout ^ omega :=
      Real.rpow_le_rpow (rawHeight_pos S htIcc z).le hHzMax omega_mem_Ioo.1.le
    have hCσ : 1 ≤ C.Cσ := C.one_le_Cσ
    calc
      S.ε * rawHeight S t z ^ omega
        ≤ S.ε * max 1 C.Hout ^ omega := mul_le_mul_of_nonneg_left hPow S.hε.le
      _ ≤ C.Cσ * (S.ε * max 1 C.Hout ^ omega) :=
          le_mul_of_one_le_left (mul_nonneg S.hε.le (Real.rpow_nonneg (by positivity) _)) hCσ
      _ = C.Cσ * S.ε * max 1 C.Hout ^ omega := by ring
      _ ≤ 1 := hScaleSmall
  have haJetArc : ∀ z ∈ uIcc u v, ∀ j ∈ Icc (1 : ℕ) 4,
      |rawJet S j t z| ≤ U j * (S.ε * rawHeight S t z ^ omega) ^ j := by
    intro z _ j hj
    have h := S.pointwise_jets t htIcc (z : AddCircle (volumePeriod S.h 0)) j hj
    rwa [jetOnCircle_coe S j htIcc z, heightOnCircle_coe S htIcc z] at h
  have hU₅nonneg : 0 ≤ (C.C₅ * C.Cσ) ^ kappa :=
    Real.rpow_nonneg (mul_nonneg (by linarith only [C.one_le_C₅]) (by linarith only [C.one_le_Cσ])) _
  have ha5Arc : ∀ z ∈ uIcc u v,
      |rawJet S 5 t z| ≤ (C.C₅ * C.Cσ) ^ kappa * (S.ε * rawHeight S t z ^ omega) ^ kappa := by
    intro z _
    have hGr := S.graded_jets t htIcc (S.Z z t) 5 (by decide)
    have hMin5 : min ((5 : ℕ) : ℝ) kappa = kappa := by
      rw [Nat.cast_ofNat]
      exact min_eq_right kappa_lt_five.le
    rw [← rawJet_eq_jet, hMin5] at hGr
    change |rawJet S 5 t z| ≤
        (C.C₅ * envelope (C.Cσ * S.ε) omega (rawHeight S t z)) ^ kappa at hGr
    have hwLe := envelope_le_scale (mul_nonneg (by linarith only [C.one_le_Cσ]) S.hε.le)
      (rawHeight_pos S htIcc z)
    have hProd : C.C₅ * envelope (C.Cσ * S.ε) omega (rawHeight S t z) ≤
        (C.C₅ * C.Cσ) * (S.ε * rawHeight S t z ^ omega) := by
      calc
        C.C₅ * envelope (C.Cσ * S.ε) omega (rawHeight S t z)
          ≤ C.C₅ * (C.Cσ * S.ε * rawHeight S t z ^ omega) :=
            mul_le_mul_of_nonneg_left hwLe (by linarith only [C.one_le_C₅])
        _ = (C.C₅ * C.Cσ) * (S.ε * rawHeight S t z ^ omega) := by ring
    refine hGr.trans ((Real.rpow_le_rpow ?_ hProd (by linarith only [kappa_eq, alpha_mem_Ioo.1])).trans_eq ?_)
    · unfold envelope
      exact mul_nonneg (by linarith only [C.one_le_C₅])
        (mul_nonneg (mul_nonneg (by linarith only [C.one_le_Cσ]) S.hε.le)
          (Real.rpow_nonneg (le_min zero_le_one (rawHeight_pos S htIcc z).le) _))
    · rw [Real.mul_rpow (mul_nonneg (by linarith only [C.one_le_C₅]) (by linarith only [C.one_le_Cσ]))
        (mul_nonneg S.hε.le (Real.rpow_nonneg (rawHeight_pos S htIcc z).le _))]
  have hJetDiff := @Lemma01FourthJetArc.fourthJet_increment_on_shortArc
    (rawHeight S t) (rawJet S 1 t) (rawJet S 4 t) (rawJet S 5 t)
    u v S.ε omega kappa (U 1) (U 4) ((C.C₅ * C.Cσ) ^ kappa)
    S.hε ⟨omega_mem_Ioo.1.le, omega_mem_Ioo.2.le⟩
    ⟨by linarith only [kappa_eq, alpha_mem_Ioo.1], kappa_lt_five.le⟩
    (hU 1 (by decide)) (hU 4 (by decide)) hU₅nonneg
    (fun z _ => rawHeight_pos S htIcc z) hRatioReal hSmallZ
    (fun z hz => by simpa only [pow_one] using haJetArc z hz 1 (by decide))
    (fun z hz => haJetArc z hz 4 (by decide))
    ha5Arc
    (fun z _ => by
      simpa only [show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num] using
        hasDerivAt_rawJet S htIcc (j := 4) (by decide) (by decide) z)
  rw [huv] at hJetDiff
  let A_const := 256 * (3 * U 1 * U 4 + (C.C₅ * C.Cσ) ^ kappa)
  have hA_pos : 0 < A_const := by
    have hU₅p : 0 < (C.C₅ * C.Cσ) ^ kappa :=
      Real.rpow_pos_of_pos (mul_pos (by linarith only [C.one_le_C₅]) (by linarith only [C.one_le_Cσ])) _
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (hU 1 (by decide))) (hU 4 (by decide))
    dsimp only [A_const]
    linarith only [this, hU₅p]
  -- Now apply first-contact rate differential inequality at σ = t / 6
  let σ : ℝ := t / 6
  have hσ : 0 < σ := div_pos ht.1 (by norm_num)
  let mRaw (τ : ℝ) : ℝ := S.m (6 * τ)
  let H₁Raw (τ : ℝ) : ℝ := rawHeight S (6 * τ) u
  let H₂Raw (τ : ℝ) : ℝ := rawHeight S (6 * τ) v
  let a₁Raw (τ : ℝ) : ℝ := rawJet S 4 (6 * τ) u
  let a₂Raw (τ : ℝ) : ℝ := rawJet S 4 (6 * τ) v
  let Q₀ : ℝ := tension 1 1 S.h S.u S.π t / S.m t
  let ec₀ : ℝ := rawErrorRatio S t (S.center t)
  let s₀ : ℝ := Q₀ - 1 - ec₀
  let e₁₀ : ℝ := rawClosure S 0 t u
  let e₂₀ : ℝ := rawClosure S 0 t v
  let θ₂₀ : ℝ := tension 1 1 S.h S.u S.π t / H₂
  let P (z : ℝ) : ℝ := Lemma01Material.remainder
    (tension 1 1 S.h S.u S.π t / rawHeight S t z)
    (rawClosure S 0 t z) (rawClosure S 1 t z) (rawClosure S 2 t z) (rawClosure S 3 t z)
    (rawJet S 1 t z) (rawJet S 2 t z) (rawJet S 3 t z)
  let P₁ := P u
  let P₂ := P v
  let E₁ := rawClosure S 4 t u
  let E₂ := rawClosure S 4 t v
  have hmPos : 0 < S.m t := by
    rw [S.m_eq t htIcc]
    exact rawHeight_pos S htIcc (S.center t)
  have htEq : 6 * σ = t := by simp only [σ]; ring
  have hMap : MapsTo (fun τ : ℝ => 6 * τ) (Icc 0 σ) (Icc 0 S.tEnd) := fun τ ⟨h1, h2⟩ =>
    ⟨by linarith, by linarith only [h2, ht.2, htEq]⟩
  have hScal : HasDerivWithinAt (fun τ : ℝ => 6 * τ) 6 (Icc 0 σ) σ :=
    (((hasDerivAt_const σ (6 : ℝ)).mul (hasDerivAt_id' σ)).congr_deriv (by ring)).hasDerivWithinAt
  have hmDerivRaw : HasDerivWithinAt mRaw (-s₀) (Icc 0 σ) σ := by
    have hComp := HasDerivWithinAt.comp σ (by rw [htEq]; exact S.m_deriv t htIcc) hScal hMap
    refine hComp.congr_deriv ?_
    simp only [Q₀, ec₀, s₀, rawErrorRatio, rawHeight, labelHeight, S.m_eq t htIcc]
    have hmNe : liftCircle S.L (S.h t) (S.Z (S.center t) t) ≠ 0 := by
      simpa only [S.m_eq t htIcc] using hmPos.ne'
    field_simp [hmNe]
    ring
  have hH₁DerivRaw : HasDerivWithinAt H₁Raw (1 - Q₀ * (S.m t / H₁) + e₁₀) (Icc 0 σ) σ := by
    have hComp := HasDerivWithinAt.comp σ (by rw [htEq]; exact S.hRed.radiusLaw u t htIcc)
      hScal hMap
    refine hComp.congr_deriv ?_
    simp only [Q₀, H₁, e₁₀, rawClosure, Function.iterate_zero, id_eq, rawErrorRatio,
      rawHeight, labelHeight]
    field_simp [hmPos.ne', hH₁pos.ne']
    ring
  have hH₂DerivRaw : HasDerivWithinAt H₂Raw (1 - θ₂₀ + e₂₀) (Icc 0 σ) σ := by
    have hComp := HasDerivWithinAt.comp σ (by rw [htEq]; exact S.hRed.radiusLaw v t htIcc)
      hScal hMap
    refine hComp.congr_deriv ?_
    simp only [θ₂₀, H₂, e₂₀, rawClosure, Function.iterate_zero, id_eq, rawErrorRatio,
      rawHeight, labelHeight]
    field_simp [hH₂pos.ne']
    ring
  let mExt := fun τ : ℝ => if τ ≤ σ then mRaw τ else mRaw σ + (-s₀) * (τ - σ)
  let H₁Ext := fun τ : ℝ => if τ ≤ σ then H₁Raw τ else H₁Raw σ + (1 - Q₀ * (S.m t / H₁) + e₁₀) * (τ - σ)
  let H₂Ext := fun τ : ℝ => if τ ≤ σ then H₂Raw τ else H₂Raw σ + (1 - θ₂₀ + e₂₀) * (τ - σ)
  have hmExt := hasDerivAt_of_left_hasDerivWithinAt hσ hmDerivRaw
  have hmExtEq : ∀ τ ≤ σ, mExt τ = mRaw τ := hmExt.1
  have hmExtDeriv : HasDerivAt mExt (-s₀) σ := hmExt.2
  have hH₁Ext := hasDerivAt_of_left_hasDerivWithinAt hσ hH₁DerivRaw
  have hH₁ExtEq : ∀ τ ≤ σ, H₁Ext τ = H₁Raw τ := hH₁Ext.1
  have hH₁ExtDeriv : HasDerivAt H₁Ext (1 - Q₀ * (S.m t / H₁) + e₁₀) σ := hH₁Ext.2
  have hH₂Ext := hasDerivAt_of_left_hasDerivWithinAt hσ hH₂DerivRaw
  have hH₂ExtEq : ∀ τ ≤ σ, H₂Ext τ = H₂Raw τ := hH₂Ext.1
  have hH₂ExtDeriv : HasDerivAt H₂Ext (1 - θ₂₀ + e₂₀) σ := hH₂Ext.2
  have ha₁DerivRaw : HasDerivWithinAt a₁Raw
      (((11 - 10 * (Q₀ * (S.m t / H₁)) + 11 * e₁₀) * a₁Raw σ + P₁ + E₁) / H₁) (Icc 0 σ) σ := by
    have hComp := HasDerivWithinAt.comp σ
      (by rw [htEq]; exact hasDerivWithinAt_rawJet_material S (j := 4) (by decide) le_rfl t htIcc u)
      hScal hMap
    refine hComp.congr_deriv ?_
    simp only [a₁Raw, σ, show 6 * (t / 6) = t by ring, rawMaterialRate,
      Lemma01ExteriorMaterial.materialJet, Q₀, H₁, e₁₀, P₁, P, E₁,
      rawClosure, Function.iterate_zero, id_eq, rawErrorRatio]
    field_simp [hmPos.ne', hH₁pos.ne']
  have ha₂DerivRaw : HasDerivWithinAt a₂Raw
      (((11 - 10 * θ₂₀ + 11 * e₂₀) * a₂Raw σ + P₂ + E₂) / H₂) (Icc 0 σ) σ := by
    have hComp := HasDerivWithinAt.comp σ
      (by rw [htEq]; exact hasDerivWithinAt_rawJet_material S (j := 4) (by decide) le_rfl t htIcc v)
      hScal hMap
    refine hComp.congr_deriv ?_
    simp only [a₂Raw, σ, show 6 * (t / 6) = t by ring, rawMaterialRate,
      Lemma01ExteriorMaterial.materialJet, θ₂₀, H₂, e₂₀, P₂, P, E₂,
      rawClosure, Function.iterate_zero, id_eq, rawErrorRatio]
    field_simp [hH₂pos.ne']
  have hmExtAt : mExt σ = S.m t := by rw [hmExtEq σ le_rfl]; simp only [mRaw, σ, show 6 * (t / 6) = t by ring]
  have hH₁ExtAt : H₁Ext σ = H₁ := by rw [hH₁ExtEq σ le_rfl]; dsimp only [H₁Raw, H₁]; rw [htEq]
  have hH₂ExtAt : H₂Ext σ = H₂ := by rw [hH₂ExtEq σ le_rfl]; dsimp only [H₂Raw, H₂]; rw [htEq]
  have hsLower : (4105 : ℝ) / 10000 ≤ s₀ := by
    have hLogPos : 0 ≤ DropFormation.Manuscript.S08.TerminalMass.logarithmicTime S.m t := by
      unfold DropFormation.Manuscript.S08.TerminalMass.logarithmicTime
      apply intervalIntegral.integral_nonneg ht.1.le
      intro τ hτ
      have hτPos : 0 < S.m τ := by
        rw [S.m_eq τ ⟨hτ.1, hτ.2.trans ht.2⟩]
        exact rawHeight_pos S ⟨hτ.1, hτ.2.trans ht.2⟩ (S.center τ)
      positivity
    have hDec := S.tension_decay t htIcc
    have hChi := Lemma01Damping.chi_add_p_lower_of_bootstrap qInf
      ((tension 1 1 S.h S.u S.π t - sectionError 1 1 S.h S.u S.π (S.Z (S.center t) t) t) / S.m t - qInf)
      C.ηp C.μ (DropFormation.Manuscript.S08.TerminalMass.logarithmicTime S.m t)
      qInf_lower C.ηp_pos.le C.ηp_le C.μ_pos.le C.μ_le hLogPos (by simpa only [neg_mul] using hDec)
    have hsEq : s₀ = qInf - 1 +
        ((tension 1 1 S.h S.u S.π t - sectionError 1 1 S.h S.u S.π (S.Z (S.center t) t) t) / S.m t - qInf) := by
      simp only [s₀, Q₀, ec₀, rawErrorRatio, rawHeight, labelHeight, S.m_eq t htIcc]
      ring
    rwa [hsEq]
  have he₁Bd : |e₁₀| ≤ 1 / 400 := by
    simpa only [e₁₀, rawClosure, Function.iterate_zero, id_eq, rawErrorRatio, rawHeight, labelHeight]
      using S.error_small t htIcc u
  have he₂Bd : |e₂₀| ≤ 1 / 400 := by
    simpa only [e₂₀, rawClosure, Function.iterate_zero, id_eq, rawErrorRatio, rawHeight, labelHeight]
      using S.error_small t htIcc v
  have hecBd : |ec₀| ≤ 1 / 400 := by
    have h := S.error_small t htIcc (S.center t)
    simpa only [ec₀, rawErrorRatio, rawHeight, labelHeight, S.m_eq t htIcc] using h
  have hHRatio : |H₂ / H₁ - 1| ≤ 1 / 100 := by
    simpa only [H₂, H₁, show (1 : ℝ) / 100 = 0.01 by norm_num] using hRatioReal v right_mem_uIcc
  have hθ₂Mem : θ₂₀ ∈ Icc (0 : ℝ) (3 / 2) := by
    have htr := S.tension_ratio t htIcc v
    change 0 < tension 1 1 S.h S.u S.π t / rawHeight S t v ∧
      tension 1 1 S.h S.u S.π t / rawHeight S t v < 3 / 2 at htr
    exact ⟨htr.1.le, htr.2.le⟩
  have hPairContact :
      Lemma01PairWeight.pairFactor S.ε kappa meanExponent alpha (dist x y) (mExt σ) (H₁Ext σ) (H₂Ext σ) *
        |a₁Raw σ - a₂Raw σ| = contactLevel Kinit U := by
    have hContact'' : Lemma01PairWeight.pairFactor S.ε kappa meanExponent alpha (dist x y)
        (S.m t) (heightOnCircle S.hRed t x) (heightOnCircle S.hRed t y) *
        |rawJet S 4 t u - rawJet S 4 t v| = contactLevel Kinit U := by
      have hC := hContact'
      rw [Lemma01PairQuotient.pairModulus] at hC
      rw [Lemma01PairWeight.pairFactor]
      calc
        Lemma01PairQuotient.firstLabelWeight (S.m t) (heightOnCircle S.hRed t x) /
            Lemma01PairQuotient.pairScale S.ε kappa meanExponent alpha
              (heightOnCircle S.hRed t x) (heightOnCircle S.hRed t y) (dist x y) *
            |rawJet S 4 t u - rawJet S 4 t v|
          = Lemma01PairQuotient.firstLabelWeight (S.m t) (heightOnCircle S.hRed t x) *
              (|jetOnCircle S.hRed 4 t x - jetOnCircle S.hRed 4 t y| /
                Lemma01PairQuotient.pairScale S.ε kappa meanExponent alpha
                  (heightOnCircle S.hRed t x) (heightOnCircle S.hRed t y) (dist x y)) := by
            rw [← jetOnCircle_coe S 4 htIcc u, ← jetOnCircle_coe S 4 htIcc v, hu, hv]
            ring
        _ = contactLevel Kinit U := by simpa only [← mul_div_assoc] using hC
    rw [hmExtAt, hH₁ExtAt, hH₂ExtAt, ← hEqH₁, ← hEqH₂]
    dsimp only [a₁Raw, a₂Raw]
    rwa [htEq]
  have hPairBefore : ∀ τ ∈ Icc 0 σ,
      Lemma01PairWeight.pairFactor S.ε kappa meanExponent alpha (dist x y) (mExt τ) (H₁Ext τ) (H₂Ext τ) *
        |a₁Raw τ - a₂Raw τ| ≤ contactLevel Kinit U := by
    intro τ ⟨hτ₀, hτσ⟩
    have h6τ : 6 * τ ∈ Icc 0 t := ⟨by linarith, by linarith only [hτσ, htEq]⟩
    have h6τEnd : 6 * τ ∈ Icc 0 S.tEnd := ⟨h6τ.1, h6τ.2.trans ht.2⟩
    rw [hmExtEq τ hτσ, hH₁ExtEq τ hτσ, hH₂ExtEq τ hτσ]
    have hb := hBefore' (6 * τ) h6τ x y
    have hLHS :
        Lemma01PairWeight.pairFactor S.ε kappa meanExponent alpha (dist x y)
            (mRaw τ) (H₁Raw τ) (H₂Raw τ) * |a₁Raw τ - a₂Raw τ| =
          Lemma01PairQuotient.pairModulus S.ε kappa meanExponent alpha (S.m (6 * τ))
            (heightOnCircle S.hRed (6 * τ)) (jetOnCircle S.hRed 4 (6 * τ)) x y := by
      rw [← hu, ← hv]
      simp only [mRaw, H₁Raw, H₂Raw, a₁Raw, a₂Raw, Lemma01PairWeight.pairFactor,
        Lemma01PairQuotient.pairModulus, heightOnCircle_coe S h6τEnd u,
        heightOnCircle_coe S h6τEnd v, jetOnCircle_coe S 4 h6τEnd u, jetOnCircle_coe S 4 h6τEnd v]
      rw [hu, hv]
      ring
    rw [hLHS]
    exact hb
  have hQ₀Nonneg : 0 ≤ Q₀ := by
    have hmt := S.min_tension_ratio t htIcc
    exact (zero_le_one.trans hmt.1)
  have hRate := Lemma01FirstContactRate.pair_firstContact_level_le_error
    (H₁ := H₁Ext) (H₂ := H₂Ext) (m := mExt) (a₁ := a₁Raw) (a₂ := a₂Raw)
    (ε := S.ε) (κ := kappa) (q := meanExponent) (α := alpha) (ell := dist x y)
    (t₀ := 0) (t := σ) (Q := Q₀) (s := s₀) (e₁ := e₁₀) (e₂ := e₂₀) (ec := ec₀) (θ₂ := θ₂₀)
    (P₁ := P₁) (P₂ := P₂) (E₁ := E₁) (E₂ := E₂) (L := contactLevel Kinit U)
    hσ S.hε hDistPos (by rwa [hH₁ExtAt]) (by rwa [hH₂ExtAt]) (by rwa [hmExtAt])
    (by rw [hmExtAt, hH₁ExtAt]; exact S.m_min t htIcc u)
    ⟨meanExponent_mem_Ioo.1.le, meanExponent_mem_Ioo.2.le⟩
    hQ₀Nonneg (by simp only [s₀]; ring) hsLower he₁Bd he₂Bd hecBd
    (by rw [hH₁ExtAt, hH₂ExtAt]; exact hHRatio) hθ₂Mem
    (by rw [hmExtAt, hH₁ExtAt, hH₂ExtAt]; simp only [Q₀, θ₂₀]; field_simp [hmPos.ne', hH₁ne, hH₂ne])
    hmExtDeriv
    (by rwa [hmExtAt, hH₁ExtAt])
    hH₂ExtDeriv
    (by rwa [hH₁ExtAt, hmExtAt])
    (by rw [hH₂ExtAt]; exact ha₂DerivRaw)
    (contactLevel_pos hKinit U)
    hPairContact
    hPairBefore
  rw [hH₁ExtAt, hH₂ExtAt] at hRate
  -- Bound low / N ≤ lowLevelBound U
  have hH_ge_099 : ∀ z ∈ uIcc u v, 0.99 * H₁ ≤ rawHeight S t z := by
    intro z hz
    have h := (abs_le.mp (hRatioReal z hz)).1
    have hDiv : 0.99 ≤ rawHeight S t z / H₁ := by linarith
    exact (le_div_iff₀ hH₁pos).mp hDiv
  have hH_le_101 : ∀ z ∈ uIcc u v, rawHeight S t z ≤ 1.01 * H₁ := by
    intro z hz
    have h := (abs_le.mp (hRatioReal z hz)).2
    have hDiv : rawHeight S t z / H₁ ≤ 1.01 := by linarith
    exact (div_le_iff₀ hH₁pos).mp hDiv
  have hCloArc : ∀ z ∈ uIcc u v, ∀ i ≤ 4, |rawClosure S i t z| ≤ (1 / 2 : ℝ) * b₁ ^ i :=
    fun z hz => closure_bound_of_small S htIcc hCeSmall hScaleSmall z (hRatioBz z hz) hb₁Pos
  have hP_deriv : ∀ z ∈ uIcc u v,
      HasDerivAt (fun w => P w / rawHeight S t w)
        (Lemma01PairLowerJets.remainderDerivative 1
          (tension 1 1 S.h S.u S.π t / rawHeight S t z)
          (rawClosure S 0 t z) (rawClosure S 1 t z) (rawClosure S 2 t z)
          (rawClosure S 3 t z) (rawClosure S 4 t z)
          (rawJet S 1 t z) (rawJet S 2 t z) (rawJet S 3 t z) (rawJet S 4 t z) /
          rawHeight S t z ^ 4) z := by
    intro z _
    have hθD := hasDerivAt_theta S htIcc z
    exact Lemma01PairLowerJets.hasDerivAt_remainder_div_height (rawHeight_pos S htIcc z)
      (hasDerivAt_rawHeight S htIcc z) hθD
      (hasDerivAt_rawClosure S htIcc (i := 0) (by decide) z)
      (hasDerivAt_rawClosure S htIcc (i := 1) (by decide) z)
      (hasDerivAt_rawClosure S htIcc (i := 2) (by decide) z)
      (hasDerivAt_rawClosure S htIcc (i := 3) (by decide) z)
      (by simpa only [Nat.cast_one, sub_self, zero_mul, zero_add] using
        hasDerivAt_rawJet S htIcc (j := 1) (by decide) (by decide) z)
      (by simpa only [show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, one_mul] using
        hasDerivAt_rawJet S htIcc (j := 2) (by decide) (by decide) z)
      (by simpa only [show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num] using
        hasDerivAt_rawJet S htIcc (j := 3) (by decide) (by decide) z)
  have hU_ge1 : 1 ≤ uniformBoundU U := one_le_uniformBoundU U
  have hU_nonneg : 0 ≤ uniformBoundU U := zero_le_one.trans hU_ge1
  have hP_deriv_bound : ∀ z ∈ uIcc u v,
      ‖Lemma01PairLowerJets.remainderDerivative 1
        (tension 1 1 S.h S.u S.π t / rawHeight S t z)
        (rawClosure S 0 t z) (rawClosure S 1 t z) (rawClosure S 2 t z)
        (rawClosure S 3 t z) (rawClosure S 4 t z)
        (rawJet S 1 t z) (rawJet S 2 t z) (rawJet S 3 t z) (rawJet S 4 t z) /
        rawHeight S t z ^ 4‖ ≤ 7 * remainderConst U * b₁ ^ 5 / H₁ ^ 4 := by
    intro z hz
    have hBzNonneg : 0 ≤ S.ε * rawHeight S t z ^ omega :=
      mul_nonneg S.hε.le (Real.rpow_nonneg (rawHeight_pos S htIcc z).le _)
    have hA_eff (j : ℕ) (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) :
        |rawJet S j t z| ≤ 2 * uniformBoundU U * b₁ ^ j := by
      have h1 := haJetArc z hz j ⟨hj₁, hj₄⟩
      have h2 : U j ≤ uniformBoundU U := le_uniformBoundU U hj₁ hj₄
      have hPowB : (S.ε * rawHeight S t z ^ omega) ^ j ≤ (1.01 * b₁) ^ j :=
        pow_le_pow_left₀ hBzNonneg (hRatioBz z hz) j
      have h101 : (1.01 : ℝ) ^ j ≤ 2 :=
        (pow_le_pow_right₀ (by norm_num) hj₄).trans (by norm_num)
      calc
        |rawJet S j t z| ≤ U j * (1.01 * b₁) ^ j :=
          h1.trans (mul_le_mul_of_nonneg_left hPowB (hU j ⟨hj₁, hj₄⟩))
        _ ≤ uniformBoundU U * ((1.01 : ℝ) ^ j * b₁ ^ j) := by
          rw [mul_pow]
          gcongr
        _ ≤ uniformBoundU U * (2 * b₁ ^ j) := by
          gcongr
        _ = 2 * uniformBoundU U * b₁ ^ j := by ring
    have hE_eff (i : ℕ) (hi : i ≤ 4) : |rawClosure S i t z| ≤ 1 * b₁ ^ i :=
      (hCloArc z hz i hi).trans (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hb₁Pos.le i))
    have hRemB := remainderConst_bound U
      (b := b₁) (r := 1) (θ := tension 1 1 S.h S.u S.π t / rawHeight S t z)
      (e := rawClosure S 0 t z) (e₁ := rawClosure S 1 t z) (e₂ := rawClosure S 2 t z)
      (e₃ := rawClosure S 3 t z) (e₄ := rawClosure S 4 t z)
      (a₁ := rawJet S 1 t z) (a₂ := rawJet S 2 t z) (a₃ := rawJet S 3 t z) (a₄ := rawJet S 4 t z)
      (E := 1)
      hb₁Pos (by norm_num) zero_le_one
      (by simpa only [pow_one] using hA_eff 1 (by decide) (by decide))
      (hA_eff 2 (by decide) (by decide))
      (hA_eff 3 (by decide) (by decide))
      (hA_eff 4 (by decide) (by decide))
      (by simpa only [pow_zero, one_mul] using hE_eff 0 (by decide))
      (by simpa only [pow_one] using hE_eff 1 (by decide))
      (hE_eff 2 (by decide))
      (hE_eff 3 (by decide))
      (hE_eff 4 (by decide))
    have hθB : |tension 1 1 S.h S.u S.π t / rawHeight S t z| ≤ 3 / 2 := by
      have htr := S.tension_ratio t htIcc z
      change 0 < tension 1 1 S.h S.u S.π t / rawHeight S t z ∧
        tension 1 1 S.h S.u S.π t / rawHeight S t z < 3 / 2 at htr
      rw [abs_of_pos htr.1]
      exact htr.2.le
    have hNum : |Lemma01PairLowerJets.remainderDerivative 1
        (tension 1 1 S.h S.u S.π t / rawHeight S t z)
        (rawClosure S 0 t z) (rawClosure S 1 t z) (rawClosure S 2 t z)
        (rawClosure S 3 t z) (rawClosure S 4 t z)
        (rawJet S 1 t z) (rawJet S 2 t z) (rawJet S 3 t z) (rawJet S 4 t z)| ≤
        (7 / 2 : ℝ) * remainderConst U * b₁ ^ 5 := by
      have hTri := (abs_add_le
        (Lemma01PairLowerJets.remainderDerivative 1
            (tension 1 1 S.h S.u S.π t / rawHeight S t z)
            (rawClosure S 0 t z) (rawClosure S 1 t z) (rawClosure S 2 t z)
            (rawClosure S 3 t z) (rawClosure S 4 t z)
            (rawJet S 1 t z) (rawJet S 2 t z) (rawJet S 3 t z) (rawJet S 4 t z) -
          Lemma01PairLowerJets.remainderDerivative 1
            (tension 1 1 S.h S.u S.π t / rawHeight S t z)
            0 0 0 0 0 (rawJet S 1 t z) (rawJet S 2 t z) (rawJet S 3 t z) (rawJet S 4 t z))
        (Lemma01PairLowerJets.remainderDerivative 1
            (tension 1 1 S.h S.u S.π t / rawHeight S t z)
            0 0 0 0 0 (rawJet S 1 t z) (rawJet S 2 t z) (rawJet S 3 t z) (rawJet S 4 t z))).trans
        (add_le_add hRemB.2 hRemB.1)
      have hSum : remainderConst U * 1 * b₁ ^ 5 +
          remainderConst U * (1 + |tension 1 1 S.h S.u S.π t / rawHeight S t z|) * b₁ ^ 5 ≤
          (7 / 2 : ℝ) * remainderConst U * b₁ ^ 5 := by
        have hCB5 : 0 ≤ remainderConst U * b₁ ^ 5 :=
          mul_nonneg (remainderConst_spec U).1 (pow_nonneg hb₁Pos.le 5)
        nlinarith only [hCB5, hθB]
      simpa only [sub_add_cancel] using hTri.trans hSum
    have hH4 : (1 / 2 : ℝ) * H₁ ^ 4 ≤ rawHeight S t z ^ 4 := by
      have h1 := pow_le_pow_left₀ (by positivity) (hH_ge_099 z hz) 4
      rw [mul_pow] at h1
      have hH4p := pow_nonneg hH₁pos.le 4
      linarith only [h1, hH4p, show (0.99 : ℝ) ^ 4 = 0.96059601 by norm_num]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (rawHeight_pos S htIcc z) 4)]
    have hC := (remainderConst_spec U).1
    calc
      _ ≤ ((7 / 2 : ℝ) * remainderConst U * b₁ ^ 5) / ((1 / 2 : ℝ) * H₁ ^ 4) :=
        div_le_div₀ (by positivity) hNum (by positivity) hH4
      _ = 7 * remainderConst U * b₁ ^ 5 / H₁ ^ 4 := by ring
  have hP_diff : H₁ * |P₁ / H₁ - P₂ / H₂| ≤ 7 * remainderConst U * b₁ ^ 5 * d := by
    have hMVT := (convex_uIcc (𝕜 := ℝ) u v).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hP_deriv z hz).hasDerivWithinAt) hP_deriv_bound left_mem_uIcc right_mem_uIcc
    simp only [Real.norm_eq_abs] at hMVT
    rw [huv, abs_sub_comm] at hMVT
    calc
      H₁ * |P₁ / H₁ - P₂ / H₂|
        ≤ H₁ * (7 * remainderConst U * b₁ ^ 5 / H₁ ^ 4 * dist x y) :=
          mul_le_mul_of_nonneg_left hMVT hH₁pos.le
      _ = 7 * remainderConst U * b₁ ^ 5 * d := by
        dsimp only [d]
        field_simp [hH₁pos.ne']
  have hHDiff : |H₁ - H₂| ≤ 3 * uniformBoundU U * H₁ * b₁ * d := by
    have hDeriv : ∀ z ∈ uIcc u v, HasDerivWithinAt (rawHeight S t) (rawJet S 1 t z / rawHeight S t z ^ 2) (uIcc u v) z :=
      fun z _ => (hasDerivAt_rawHeight S htIcc z).hasDerivWithinAt
    have hBd : ∀ z ∈ uIcc u v, ‖rawJet S 1 t z / rawHeight S t z ^ 2‖ ≤ 3 * uniformBoundU U * b₁ / H₁ ^ 2 := by
      intro z hz
      have h1 := haJetArc z hz 1 (by decide)
      have hU1 : U 1 ≤ uniformBoundU U := le_uniformBoundU U (by decide) (by decide)
      have hBzNonneg : 0 ≤ S.ε * rawHeight S t z ^ omega :=
        mul_nonneg S.hε.le (Real.rpow_nonneg (rawHeight_pos S htIcc z).le _)
      have hH2 : (1 / 2 : ℝ) * H₁ ^ 2 ≤ rawHeight S t z ^ 2 := by
        have hh := pow_le_pow_left₀ (by positivity) (hH_ge_099 z hz) 2
        rw [mul_pow] at hh
        nlinarith only [hh, sq_nonneg H₁, show (0.99 : ℝ) ^ 2 = 0.9801 by norm_num]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (rawHeight_pos S htIcc z) 2)]
      calc
        |rawJet S 1 t z| / rawHeight S t z ^ 2
          ≤ (U 1 * (1.01 * b₁) ^ 1) / ((1 / 2 : ℝ) * H₁ ^ 2) :=
            div_le_div₀ (mul_nonneg (hU 1 (by decide)) (pow_nonneg (by positivity) 1)) (h1.trans (by
              rw [pow_one, pow_one]
              exact mul_le_mul_of_nonneg_left (hRatioBz z hz) (hU 1 (by decide))))
              (by positivity) hH2
        _ ≤ (uniformBoundU U * (1.01 * b₁)) / ((1 / 2 : ℝ) * H₁ ^ 2) := by
          rw [pow_one]
          gcongr
        _ ≤ 3 * uniformBoundU U * b₁ / H₁ ^ 2 := by
          have hbU : 0 ≤ uniformBoundU U * b₁ := mul_nonneg hU_nonneg hb₁Pos.le
          have hDen2 : 0 < H₁ ^ 2 := pow_pos hH₁pos 2
          rw [div_le_div_iff₀ (by positivity) hDen2]
          nlinarith only [hbU, hDen2]
    have hMVT := (convex_uIcc (𝕜 := ℝ) u v).norm_image_sub_le_of_norm_hasDerivWithin_le
      hDeriv hBd left_mem_uIcc right_mem_uIcc
    simp only [Real.norm_eq_abs] at hMVT
    rw [huv, abs_sub_comm] at hMVT
    calc
      |H₁ - H₂| ≤ 3 * uniformBoundU U * b₁ / H₁ ^ 2 * dist x y := hMVT
      _ = 3 * uniformBoundU U * H₁ * b₁ * d := by
        dsimp only [d]
        field_simp [hH₁pos.ne']
  have hOneSub : |1 - H₁ / H₂| ≤ 4 * uniformBoundU U * b₁ * d := by
    have hEq : 1 - H₁ / H₂ = (H₂ - H₁) / H₂ := by field_simp [hH₂ne]
    have hH2_lo : (0.99 : ℝ) * H₁ ≤ H₂ := hH_ge_099 v right_mem_uIcc
    rw [hEq, abs_div, abs_of_pos hH₂pos, abs_sub_comm]
    calc
      |H₁ - H₂| / H₂ ≤ (3 * uniformBoundU U * H₁ * b₁ * d) / (0.99 * H₁) :=
        div_le_div₀ (by positivity) hHDiff (by positivity) hH2_lo
      _ ≤ 4 * uniformBoundU U * b₁ * d := by
        have hBd : 0 ≤ uniformBoundU U * b₁ * d := by positivity
        have hEq2 : (3 * uniformBoundU U * H₁ * b₁ * d) / (0.99 * H₁) =
            (3 / 0.99) * (uniformBoundU U * b₁ * d) := by field_simp [hH₁ne]
        rw [hEq2]
        nlinarith only [hBd]
  have hSymmRatio : |H₁ / H₂ - H₂ / H₁| ≤ 7 * uniformBoundU U * b₁ * d := by
    have hH2_hi : H₂ ≤ 1.01 * H₁ := hH_le_101 v right_mem_uIcc
    have hH2_lo : (0.99 : ℝ) * H₁ ≤ H₂ := hH_ge_099 v right_mem_uIcc
    have hEq : H₁ / H₂ - H₂ / H₁ = (H₁ - H₂) * (H₁ + H₂) / (H₁ * H₂) := by
      field_simp [hH₁ne, hH₂ne]
      ring
    rw [hEq, abs_div, abs_mul, abs_mul, abs_of_pos hH₁pos, abs_of_pos hH₂pos,
      abs_of_pos (add_pos hH₁pos hH₂pos)]
    have hProd : |H₁ - H₂| * (H₁ + H₂) ≤ (3 * uniformBoundU U * H₁ * b₁ * d) * (2.01 * H₁) :=
      mul_le_mul hHDiff (by linarith only [hH2_hi]) (add_pos hH₁pos hH₂pos).le (by positivity)
    have hDen : 0.99 * H₁ ^ 2 ≤ H₁ * H₂ := by nlinarith only [hH₁pos, hH2_lo]
    calc
      |H₁ - H₂| * (H₁ + H₂) / (H₁ * H₂)
        ≤ (3 * uniformBoundU U * H₁ * b₁ * d * (2.01 * H₁)) / (0.99 * H₁ ^ 2) :=
          div_le_div₀ (by positivity) hProd (by positivity) hDen
      _ = (6.03 / 0.99) * (uniformBoundU U * b₁ * d) := by field_simp [hH₁ne]; norm_num
      _ ≤ 7 * uniformBoundU U * b₁ * d := by
        have hBd : 0 ≤ uniformBoundU U * b₁ * d := by positivity
        nlinarith only [hBd]
  have heDiff : |e₁₀ - e₂₀| ≤ b₁ * d := by
    have hDeriv : ∀ z ∈ uIcc u v,
        HasDerivWithinAt (rawClosure S 0 t) (rawClosure S 1 t z / rawHeight S t z ^ 3) (uIcc u v) z :=
      fun z _ => (hasDerivAt_rawClosure S htIcc (i := 0) (by decide) z).hasDerivWithinAt
    have hBd : ∀ z ∈ uIcc u v, ‖rawClosure S 1 t z / rawHeight S t z ^ 3‖ ≤ b₁ / H₁ ^ 3 := by
      intro z hz
      have hC1 := hCloArc z hz 1 (by decide)
      have hH3 : (1 / 2 : ℝ) * H₁ ^ 3 ≤ rawHeight S t z ^ 3 := by
        have hh := pow_le_pow_left₀ (by positivity) (hH_ge_099 z hz) 3
        rw [mul_pow] at hh
        nlinarith only [hh, pow_nonneg hH₁pos.le 3, show (0.99 : ℝ) ^ 3 = 0.970299 by norm_num]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (rawHeight_pos S htIcc z) 3)]
      calc
        |rawClosure S 1 t z| / rawHeight S t z ^ 3
          ≤ ((1 / 2 : ℝ) * b₁ ^ 1) / ((1 / 2 : ℝ) * H₁ ^ 3) :=
            div_le_div₀ (by positivity) hC1 (by positivity) hH3
        _ = b₁ / H₁ ^ 3 := by rw [pow_one]; ring
    have hMVT := (convex_uIcc (𝕜 := ℝ) u v).norm_image_sub_le_of_norm_hasDerivWithin_le
      hDeriv hBd left_mem_uIcc right_mem_uIcc
    simp only [Real.norm_eq_abs] at hMVT
    rw [huv, abs_sub_comm] at hMVT
    refine hMVT.trans_eq ?_
    dsimp only [d]
    ring
  have hcDiff : |a₂Raw σ * ((11 - 10 * (Q₀ * (S.m t / H₁)) + 11 * e₁₀) -
      H₁ / H₂ * (11 - 10 * θ₂₀ + 11 * e₂₀))| ≤
      2 * uniformBoundU U * (193 * uniformBoundU U + 11) * b₁ ^ 5 * d := by
    have hT_eq : Q₀ * (S.m t / H₁) = θ₂₀ * (H₂ / H₁) := by
      simp only [Q₀, θ₂₀]
      field_simp [hmPos.ne', hH₁pos.ne', hH₂pos.ne']
    have hCeq : (11 - 10 * (Q₀ * (S.m t / H₁)) + 11 * e₁₀) -
        H₁ / H₂ * (11 - 10 * θ₂₀ + 11 * e₂₀) =
        11 * (1 - H₁ / H₂) + 10 * θ₂₀ * (H₁ / H₂ - H₂ / H₁) +
          11 * ((e₁₀ - e₂₀) + (1 - H₁ / H₂) * e₂₀) := by
      rw [hT_eq]
      ring
    have hθ₂Abs : |θ₂₀| ≤ 3 / 2 := by
      rw [abs_of_nonneg hθ₂Mem.1]
      exact hθ₂Mem.2
    have he₂1 : |e₂₀| ≤ 1 := he₂Bd.trans (by norm_num)
    have hCabs : |(11 - 10 * (Q₀ * (S.m t / H₁)) + 11 * e₁₀) -
        H₁ / H₂ * (11 - 10 * θ₂₀ + 11 * e₂₀)| ≤ (193 * uniformBoundU U + 11) * b₁ * d := by
      rw [hCeq]
      have hUge : 1 ≤ uniformBoundU U := one_le_uniformBoundU U
      have hBdNonneg : 0 ≤ b₁ * d := mul_nonneg hb₁Pos.le hdPos'.le
      have t1 : |11 * (1 - H₁ / H₂)| ≤ 44 * uniformBoundU U * b₁ * d := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 11)]
        linarith only [hOneSub]
      have t2 : |10 * θ₂₀ * (H₁ / H₂ - H₂ / H₁)| ≤ 105 * uniformBoundU U * b₁ * d := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
        calc
          10 * |θ₂₀| * |H₁ / H₂ - H₂ / H₁|
            ≤ 10 * (3 / 2) * (7 * uniformBoundU U * b₁ * d) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hθ₂Abs (by norm_num)) hSymmRatio
                (abs_nonneg _) (by norm_num)
          _ = 105 * uniformBoundU U * b₁ * d := by ring
      have t3 : |11 * ((e₁₀ - e₂₀) + (1 - H₁ / H₂) * e₂₀)| ≤
          (44 * uniformBoundU U + 11) * b₁ * d := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 11)]
        have h12 : |(1 - H₁ / H₂) * e₂₀| ≤ 4 * uniformBoundU U * b₁ * d := by
          rw [abs_mul]
          calc
            |1 - H₁ / H₂| * |e₂₀| ≤ (4 * uniformBoundU U * b₁ * d) * 1 :=
              mul_le_mul hOneSub he₂1 (abs_nonneg _) (by positivity)
            _ = _ := mul_one _
        have hSum := (abs_add_le _ _).trans (add_le_add heDiff h12)
        linarith only [hSum]
      calc
        |11 * (1 - H₁ / H₂) + 10 * θ₂₀ * (H₁ / H₂ - H₂ / H₁) +
            11 * ((e₁₀ - e₂₀) + (1 - H₁ / H₂) * e₂₀)|
          ≤ |11 * (1 - H₁ / H₂)| + |10 * θ₂₀ * (H₁ / H₂ - H₂ / H₁)| +
              |11 * ((e₁₀ - e₂₀) + (1 - H₁ / H₂) * e₂₀)| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ _ := by linarith only [t1, t2, t3]
    have ha₂Bd : |a₂Raw σ| ≤ 2 * uniformBoundU U * b₁ ^ 4 := by
      have ha4 := haJetArc v right_mem_uIcc 4 (by decide)
      have hU4 : U 4 ≤ uniformBoundU U := le_uniformBoundU U (by decide) (by decide)
      have hB2Nonneg : 0 ≤ S.ε * H₂ ^ omega :=
        mul_nonneg S.hε.le (Real.rpow_nonneg hH₂pos.le _)
      have hPow : (S.ε * H₂ ^ omega) ^ 4 ≤ (1.01 * b₁) ^ 4 :=
        pow_le_pow_left₀ hB2Nonneg (hRatioBz v right_mem_uIcc) 4
      have h101 : (1.01 : ℝ) ^ (4 : ℕ) ≤ 2 := by norm_num
      have ha4Eq : a₂Raw σ = rawJet S 4 t v := by simp only [a₂Raw, σ, show 6 * (t / 6) = t by ring]
      rw [ha4Eq]
      calc
        |rawJet S 4 t v| ≤ U 4 * (1.01 * b₁) ^ 4 :=
          ha4.trans (mul_le_mul_of_nonneg_left hPow (hU 4 (by decide)))
        _ ≤ uniformBoundU U * ((1.01 : ℝ) ^ 4 * b₁ ^ 4) := by rw [mul_pow]; gcongr
        _ ≤ uniformBoundU U * (2 * b₁ ^ 4) := by gcongr
        _ = 2 * uniformBoundU U * b₁ ^ 4 := by ring
    rw [abs_mul]
    calc
      |a₂Raw σ| * _
        ≤ (2 * uniformBoundU U * b₁ ^ 4) * ((193 * uniformBoundU U + 11) * b₁ * d) :=
          mul_le_mul ha₂Bd hCabs (abs_nonneg _) (by positivity)
      _ = 2 * uniformBoundU U * (193 * uniformBoundU U + 11) * b₁ ^ 5 * d := by ring
  let low := |H₁ * (P₁ / H₁ - P₂ / H₂) + a₂Raw σ *
      ((11 - 10 * (Q₀ * (S.m t / H₁)) + 11 * e₁₀) - H₁ / H₂ * (11 - 10 * θ₂₀ + 11 * e₂₀))|
  let high := H₁ * |E₁ / H₁ - E₂ / H₂|
  have hLowBd : low / N ≤ lowLevelBound U := by
    have hP_diff' : |H₁ * (P₁ / H₁ - P₂ / H₂)| ≤ 7 * remainderConst U * b₁ ^ 5 * d := by
      rwa [abs_mul, abs_of_pos hH₁pos]
    have hLowNum : low ≤ (7 * remainderConst U + 2 * uniformBoundU U * (193 * uniformBoundU U + 11)) *
        b₁ ^ 5 * d := by
      have hTri := (abs_add_le _ _).trans (add_le_add hP_diff' hcDiff)
      exact hTri.trans_eq (by ring)
    have hCrem : 0 ≤ 7 * remainderConst U + 2 * uniformBoundU U * (193 * uniformBoundU U + 11) := by
      have := (remainderConst_spec U).1
      positivity
    have hRatio := Lemma01PairArcBounds.lowerJetDifference_ratio_le
      (C := 7 * remainderConst U + 2 * uniformBoundU U * (193 * uniformBoundU U + 11))
      hb₁Pos hdPos' alpha_mem_Ioo.2 hCrem
      (by simpa only [b₁, d, omega, hEqH₁] using hArc)
      (by simpa only [kappa_eq] using hNlo')
    have hNpos : 0 ≤ N := by
      have h1 : 0 < b₁ ^ kappa * d ^ alpha / 2 :=
        half_pos (mul_pos (Real.rpow_pos_of_pos hb₁Pos kappa) (Real.rpow_pos_of_pos hdPos' alpha))
      exact (h1.trans_le hNlo').le
    refine (div_le_div_of_nonneg_right hLowNum hNpos).trans ?_
    simpa only [lowLevelBound, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hRatio
  have hHighBd : high / N ≤ 10 * (C.Ce * C.Cσ ^ kappa) / d ^ alpha := by
    have hHr : H₁ / H₂ ≤ 2 := by
      have hH2_lo : (0.99 : ℝ) * H₁ ≤ H₂ := hH_ge_099 v right_mem_uIcc
      rw [div_le_iff₀ hH₂pos]
      linarith only [hH₁pos, hH2_lo]
    have hb₂ : (S.ε * H₂ ^ omega) ^ kappa ≤ 2 * b₁ ^ kappa := by
      have hB2Nonneg : 0 ≤ S.ε * H₂ ^ omega := mul_nonneg S.hε.le (Real.rpow_nonneg hH₂pos.le _)
      have h1 := Real.rpow_le_rpow hB2Nonneg (hRatioBz v right_mem_uIcc)
        (by linarith only [kappa_eq, alpha_mem_Ioo.1])
      rw [Real.mul_rpow (by norm_num) hb₁Pos.le] at h1
      have h101 : (1.01 : ℝ) ^ kappa ≤ 2 := by
        rw [kappa_eq, show alpha = 1 / 2 by rfl]
        calc
          (1.01 : ℝ) ^ (4 + (1 / 2 : ℝ))
            ≤ (1.01 : ℝ) ^ (5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = (1.01 : ℝ) ^ (5 : ℕ) := Real.rpow_natCast _ 5
          _ ≤ 2 := by norm_num
      exact h1.trans (mul_le_mul_of_nonneg_right h101 (Real.rpow_nonneg hb₁Pos.le _))
    have hE_bd (z : ℝ) (hz : z ∈ uIcc u v) :
        |rawClosure S 4 t z| ≤ (C.Ce * C.Cσ ^ kappa) * (S.ε * rawHeight S t z ^ omega) ^ kappa := by
      have hC4 := S.closure_jets t htIcc z 4 (by decide)
      change |rawClosure S 4 t z| ≤
          C.Ce * envelope (C.Cσ * S.ε) omega (rawHeight S t z) ^ min (2 + ((4 : ℕ) : ℝ)) kappa at hC4
      have hPowEq : min (2 + ((4 : ℕ) : ℝ)) kappa = kappa := by
        rw [Nat.cast_ofNat]
        exact min_eq_right (by linarith only [kappa_lt_five])
      rw [hPowEq] at hC4
      have hwLe := envelope_le_scale (mul_nonneg (by linarith only [C.one_le_Cσ]) S.hε.le)
        (rawHeight_pos S htIcc z)
      have hwNonneg : 0 ≤ envelope (C.Cσ * S.ε) omega (rawHeight S t z) := by
        unfold envelope
        exact mul_nonneg (mul_nonneg (by linarith only [C.one_le_Cσ]) S.hε.le)
          (Real.rpow_nonneg (le_min zero_le_one (rawHeight_pos S htIcc z).le) _)
      have hPow := Real.rpow_le_rpow hwNonneg
        (by linarith only [hwLe] : envelope (C.Cσ * S.ε) omega (rawHeight S t z) ≤
          C.Cσ * (S.ε * rawHeight S t z ^ omega))
        (by linarith only [kappa_eq, alpha_mem_Ioo.1])
      rw [Real.mul_rpow (by linarith only [C.one_le_Cσ])
        (mul_nonneg S.hε.le (Real.rpow_nonneg (rawHeight_pos S htIcc z).le _))] at hPow
      exact hC4.trans ((mul_le_mul_of_nonneg_left hPow C.Ce_nonneg).trans_eq (by ring))
    have hHigh0 := Lemma01PairArcBounds.closureDifference_le_of_scaledSeparation
      hH₁pos hH₂pos hb₁Pos hdPos'
      (mul_nonneg C.Ce_nonneg (Real.rpow_nonneg (by linarith only [C.one_le_Cσ]) _))
      hHr hb₂ (hE_bd u left_mem_uIcc) (hE_bd v right_mem_uIcc) hNlo'
    simpa only [high, E₁, E₂] using hHigh0
  have hSep := Lemma01FirstContactSeparation.separation_mem_Icc_at_contact
    hb₁Pos hdPos' alpha_mem_Ioo.1 alpha_mem_Ioo.2 hA_pos
    (mul_nonneg C.Ce_nonneg (Real.rpow_nonneg (by linarith only [C.one_le_Cσ]) _))
    (contactLevel_pos hKinit U)
    (by
      have hMin : S.m t ≤ H₁ := S.m_min t htIcc u
      have hNonneg : -32 * (1 - S.m t / H₁) ≤ 0 := by
        have : S.m t / H₁ ≤ 1 := (div_le_one hH₁pos).mpr hMin
        linarith
      exact Real.exp_le_one_iff.mpr hNonneg)
    (by simpa only [kappa_eq] using hNlo')
    (by simpa only [A_const, b₁, d, kappa_eq] using hJetDiff)
    (by
      have hC := hContact'
      rw [← hu, ← hv] at hC
      simp only [Lemma01PairQuotient.pairModulus, Lemma01PairQuotient.firstLabelWeight,
        heightOnCircle_coe S htIcc u, heightOnCircle_coe S htIcc v,
        jetOnCircle_coe S 4 htIcc u, jetOnCircle_coe S 4 htIcc v] at hC
      rw [hu, hv] at hC
      simpa only [H₁, H₂, N] using hC)
    (by rw [hmExtAt] at hRate; simpa only [low, high, N, H₁, H₂, meanExponent, omega] using hRate)
    hLowBd hHighBd
    (by
      unfold contactLevel
      have : lowLevelBound U + 1 < lowLevelBound U + 2 := by linarith
      exact lt_of_lt_of_le this ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨u, v, hu, hv, huv, hDistPos, hH₁pos, hH₂pos, hRatioReal, ?_, hSep⟩
  simpa only [hEqH₁, H₁, omega] using hArc

end SeparationBounds

section RescaledClockAndLimits

private noncomputable def dmin (Kinit : ℝ) (U : ℕ → ℝ) (C : Constants) : ℝ :=
  (contactLevel Kinit U /
    (2 * (256 * (3 * U 1 * U 4 + (C.C₅ * C.Cσ) ^ kappa)))) ^ (1 / (1 - alpha))

private noncomputable def dmax (C : Constants) : ℝ :=
  (10 * (C.Ce * C.Cσ ^ kappa) + 1) ^ (1 / alpha)

private theorem dmin_pos {Kinit : ℝ} (hKinit : 0 ≤ Kinit) {U : ℕ → ℝ}
    (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j) (C : Constants) : 0 < dmin Kinit U C := by
  have hL : 0 < contactLevel Kinit U := contactLevel_pos hKinit U
  have hU₅ : 0 < (C.C₅ * C.Cσ) ^ kappa :=
    Real.rpow_pos_of_pos (mul_pos (by linarith only [C.one_le_C₅]) (by linarith only [C.one_le_Cσ])) _
  have h14 : 0 ≤ 3 * U 1 * U 4 :=
    mul_nonneg (mul_nonneg (by norm_num) (hU 1 (by decide))) (hU 4 (by decide))
  have hDen : 0 < 2 * (256 * (3 * U 1 * U 4 + (C.C₅ * C.Cσ) ^ kappa)) := by
    linarith only [h14, hU₅]
  exact Real.rpow_pos_of_pos (div_pos hL hDen) _

private theorem dmax_pos (C : Constants) : 0 < dmax C := by
  have hC : 0 ≤ C.Ce * C.Cσ ^ kappa :=
    mul_nonneg C.Ce_nonneg (Real.rpow_nonneg (by linarith only [C.one_le_Cσ]) _)
  exact Real.rpow_pos_of_pos (by linarith only [hC]) _

private noncomputable def itemPairModulus {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    {S : Setting Kinit U C} (hP : Fact (0 < volumePeriod S.h 0))
    (m : ℝ) (h0 : AddCircle (volumePeriod S.h 0) → ℝ)
    (a4 : AddCircle (volumePeriod S.h 0) → ℝ)
    (x y : AddCircle (volumePeriod S.h 0)) : ℝ :=
  letI := hP
  Lemma01PairQuotient.pairModulus S.ε kappa meanExponent alpha m h0 a4 x y

private structure ContactItem (Kinit : ℝ) (U : ℕ → ℝ) (C : Constants) where
  S : Setting Kinit U C
  hPFact : Fact (0 < volumePeriod S.h 0)
  hCeSmall : C.Ce * (1 + C.Cσ) ^ kappa * (S.ε * max 1 C.Hout ^ omega) ^ (1 / 2 : ℝ) ≤ 1 / 4
  hScaleSmall : C.Cσ * S.ε * max 1 C.Hout ^ omega ≤ 1
  tStar : ℝ
  htStar : tStar ∈ Ioc 0 S.tEnd
  xStar : AddCircle (volumePeriod S.h 0)
  yStar : AddCircle (volumePeriod S.h 0)
  hContact :
    itemPairModulus hPFact (S.m tStar)
      (heightOnCircle S.hRed tStar) (jetOnCircle S.hRed 4 tStar) xStar yStar = contactLevel Kinit U
  hBefore :
    ∀ τ ∈ Icc 0 tStar, ∀ z w : AddCircle (volumePeriod S.h 0),
      itemPairModulus hPFact (S.m τ)
        (heightOnCircle S.hRed τ) (jetOnCircle S.hRed 4 τ) z w ≤ contactLevel Kinit U

private theorem contact_separation_of_item {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j) (X : ContactItem Kinit U C) :
    ∃ u v : ℝ,
      (u : AddCircle (volumePeriod X.S.h 0)) = X.xStar ∧
      (v : AddCircle (volumePeriod X.S.h 0)) = X.yStar ∧
      |v - u| = dist X.xStar X.yStar ∧
      0 < dist X.xStar X.yStar ∧
      0 < rawHeight X.S X.tStar u ∧
      0 < rawHeight X.S X.tStar v ∧
      (∀ z ∈ uIcc u v, |rawHeight X.S X.tStar z / rawHeight X.S X.tStar u - 1| ≤ 0.01) ∧
      (let b₁ := X.S.ε * rawHeight X.S X.tStar u ^ omega
       let d := dist X.xStar X.yStar / rawHeight X.S X.tStar u ^ 3
       b₁ * d ≤ 2 * shortArcWidth U ∧
       d ∈ Icc (dmin Kinit U C) (dmax C)) :=
  @contact_separation_bounds Kinit U C hKinit hU X.S X.hPFact X.hCeSmall X.hScaleSmall
    X.tStar X.htStar X.xStar X.yStar X.hContact X.hBefore

private noncomputable def uStar {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j) (X : ContactItem Kinit U C) : ℝ :=
  (contact_separation_of_item hKinit hU X).choose

private noncomputable def vStar {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j) (X : ContactItem Kinit U C) : ℝ :=
  (contact_separation_of_item hKinit hU X).choose_spec.choose

private theorem contact_separation_spec {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j) (X : ContactItem Kinit U C) :
    let u := uStar hKinit hU X
    let v := vStar hKinit hU X
    (u : AddCircle (volumePeriod X.S.h 0)) = X.xStar ∧
    (v : AddCircle (volumePeriod X.S.h 0)) = X.yStar ∧
    |v - u| = dist X.xStar X.yStar ∧
    0 < dist X.xStar X.yStar ∧
    0 < rawHeight X.S X.tStar u ∧
    0 < rawHeight X.S X.tStar v ∧
    (∀ z ∈ uIcc u v, |rawHeight X.S X.tStar z / rawHeight X.S X.tStar u - 1| ≤ 0.01) ∧
    (let b₁ := X.S.ε * rawHeight X.S X.tStar u ^ omega
     let d := dist X.xStar X.yStar / rawHeight X.S X.tStar u ^ 3
     b₁ * d ≤ 2 * shortArcWidth U ∧
     d ∈ Icc (dmin Kinit U C) (dmax C)) :=
  (contact_separation_of_item hKinit hU X).choose_spec.choose_spec

private noncomputable def Hstar {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j) (X : ContactItem Kinit U C) : ℝ :=
  rawHeight X.S X.tStar (uStar hKinit hU X)

private noncomputable def bStar {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j) (X : ContactItem Kinit U C) : ℝ :=
  X.S.ε * Hstar hKinit hU X ^ omega

private noncomputable def dSigned {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j) (X : ContactItem Kinit U C) : ℝ :=
  (vStar hKinit hU X - uStar hKinit hU X) / Hstar hKinit hU X ^ 3

private theorem Hstar_pos {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j) (X : ContactItem Kinit U C) :
    0 < Hstar hKinit hU X :=
  (contact_separation_spec hKinit hU X).2.2.2.2.1

private theorem bStar_pos {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j) (X : ContactItem Kinit U C) :
    0 < bStar hKinit hU X :=
  mul_pos X.S.hε (Real.rpow_pos_of_pos (Hstar_pos hKinit hU X) _)

private theorem bStar_le_scale {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j) (X : ContactItem Kinit U C) :
    bStar hKinit hU X ≤ X.S.ε * max 1 C.Hout ^ omega := by
  have hHt : Hstar hKinit hU X ≤ max 1 C.Hout :=
    (X.S.height_upper X.tStar (Ioc_subset_Icc_self X.htStar) (uStar hKinit hU X)).trans (le_max_right _ _)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Hstar_pos hKinit hU X).le hHt omega_mem_Ioo.1.le) X.S.hε.le

private theorem bStar_le_one {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j) (X : ContactItem Kinit U C) :
    bStar hKinit hU X ≤ 1 := by
  have h1 := bStar_le_scale hKinit hU X
  have h2 : X.S.ε * max 1 C.Hout ^ omega ≤ C.Cσ * X.S.ε * max 1 C.Hout ^ omega := by
    have hNonneg : 0 ≤ X.S.ε * max 1 C.Hout ^ omega :=
      mul_nonneg X.S.hε.le (Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
    calc
      X.S.ε * max 1 C.Hout ^ omega
        ≤ C.Cσ * (X.S.ε * max 1 C.Hout ^ omega) := le_mul_of_one_le_left hNonneg C.one_le_Cσ
      _ = C.Cσ * X.S.ε * max 1 C.Hout ^ omega := by ring
  exact h1.trans (h2.trans X.hScaleSmall)

private theorem dSigned_abs_mem {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j) (X : ContactItem Kinit U C) :
    |dSigned hKinit hU X| ∈ Icc (dmin Kinit U C) (dmax C) := by
  have hs := contact_separation_spec hKinit hU X
  have hHpos := Hstar_pos hKinit hU X
  have hEq : |dSigned hKinit hU X| = dist X.xStar X.yStar / Hstar hKinit hU X ^ 3 := by
    rw [dSigned, abs_div, abs_of_pos (pow_pos hHpos 3), hs.2.2.1]
  rw [hEq]
  exact hs.2.2.2.2.2.2.2.2

private theorem dSigned_ne_zero {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j) (X : ContactItem Kinit U C) :
    dSigned hKinit hU X ≠ 0 := by
  intro h0
  have hMem := dSigned_abs_mem hKinit hU X
  rw [h0, abs_zero] at hMem
  exact (dmin_pos hKinit hU C).not_ge hMem.1

private theorem continuous_comp_timeSpace {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) {α : Type*} [TopologicalSpace α]
    {f : Icc 0 S.tEnd × ℝ → ℝ} (hf : Continuous f)
    {g₁ g₂ : α → ℝ} (hg₁ : Continuous g₁) (hg₁Mem : ∀ a, g₁ a ∈ Icc 0 S.tEnd)
    (hg₂ : Continuous g₂) : Continuous (fun a => f (⟨g₁ a, hg₁Mem a⟩, g₂ a)) :=
  hf.comp ((hg₁.subtype_mk hg₁Mem).prodMk hg₂)

private theorem hasDerivWithinAt_comp_scale6 {a b T : ℝ} {f f' : ℝ → ℝ}
    (ha : 0 ≤ a) (hb : 6 * b ≤ T)
    (hf : ∀ τ ∈ Icc 0 T, HasDerivWithinAt f (f' τ) (Icc 0 T) τ)
    (u : ℝ) (hu : u ∈ Icc a b) :
    HasDerivWithinAt (fun v => f (6 * v)) (6 * f' (6 * u)) (Icc a b) u := by
  have hMap : MapsTo (fun v : ℝ => 6 * v) (Icc a b) (Icc 0 T) := fun v hv =>
    ⟨by linarith only [ha, hv.1], by linarith only [hb, hv.2]⟩
  have hScal : HasDerivWithinAt (fun v : ℝ => 6 * v) 6 (Icc a b) u :=
    (((hasDerivAt_const u (6 : ℝ)).mul (hasDerivAt_id' u)).congr_deriv (by ring)).hasDerivWithinAt
  have hComp := HasDerivWithinAt.comp u (hf (6 * u) (hMap hu)) hScal hMap
  exact hComp.congr_deriv (by ring)

private noncomputable def TPhys {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (X : ContactItem Kinit U C) : ℝ := X.tStar / 6

private theorem TPhys_pos {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (X : ContactItem Kinit U C) : 0 < TPhys X :=
  div_pos X.htStar.1 (by norm_num)

private noncomputable def H6 {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (τ : ℝ) : ℝ :=
  rawHeight X.S (6 * τ) (uStar hKinit hU X)

private noncomputable def m6 {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (X : ContactItem Kinit U C) (τ : ℝ) : ℝ :=
  X.S.m (6 * τ)

private theorem exists_clockIso {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j) (X : ContactItem Kinit U C) :
    ∃ e : ℝ ≃o ℝ,
      e (TPhys X) = 0 ∧
      (∀ τ ∈ Icc 0 (TPhys X), e τ = ∫ u in TPhys X..τ, (H6 hKinit hU X u)⁻¹) ∧
      (∀ τ ∈ Icc 0 (TPhys X), HasDerivAt e (H6 hKinit hU X τ)⁻¹ τ) ∧
      (∀ u ∈ Icc (e 0) 0, HasDerivAt e.symm (H6 hKinit hU X (e.symm u)) u) := by
  have hMap : ∀ τ ∈ Icc 0 (TPhys X), 6 * τ ∈ Icc 0 X.S.tEnd := fun τ hτ =>
    ⟨by linarith only [hτ.1], by linarith only [hτ.2, X.htStar.2, show 6 * TPhys X = X.tStar by simp only [TPhys]; ring]⟩
  have hCont : ContinuousOn (H6 hKinit hU X) (Icc 0 (TPhys X)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_comp_timeSpace X.S (jointSpatialJets_rawHeight X.S).continuous
      (continuous_const.mul continuous_subtype_val) (fun τ => hMap τ.1 τ.2) continuous_const
  have hPos : ∀ τ ∈ Icc 0 (TPhys X), 0 < H6 hKinit hU X τ :=
    fun τ hτ => rawHeight_pos X.S (hMap τ hτ) (uStar hKinit hU X)
  exact Lemma01PairClockConstruction.exists_firstLabelClock_orderIso (TPhys_pos X) hCont hPos

private noncomputable def clockIso {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j) (X : ContactItem Kinit U C) :
    ℝ ≃o ℝ :=
  (exists_clockIso hKinit hU X).choose

private theorem clockIso_spec {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j) (X : ContactItem Kinit U C) :
    let e := clockIso hKinit hU X
    e (TPhys X) = 0 ∧
    (∀ τ ∈ Icc 0 (TPhys X), e τ = ∫ u in TPhys X..τ, (H6 hKinit hU X u)⁻¹) ∧
    (∀ τ ∈ Icc 0 (TPhys X), HasDerivAt e (H6 hKinit hU X τ)⁻¹ τ) ∧
    (∀ u ∈ Icc (e 0) 0, HasDerivAt e.symm (H6 hKinit hU X (e.symm u)) u) :=
  (exists_clockIso hKinit hU X).choose_spec

private noncomputable def pastTime {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (T₀ : ℝ) : ℝ :=
  max (clockIso hKinit hU X 0) (-T₀)

private theorem pastTime_spec {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    pastTime hKinit hU X T₀ ∈ Ico (-T₀) 0 ∧
    clockIso hKinit hU X 0 ≤ pastTime hKinit hU X T₀ ∧
    ((clockIso hKinit hU X).symm (pastTime hKinit hU X T₀) = 0 ∨ pastTime hKinit hU X T₀ = -T₀) :=
  Lemma01PairClockConstruction.firstLabelHistory_time_cases (TPhys_pos X) hT₀
    (clockIso_spec hKinit hU X).1

private noncomputable def rawPhysTime {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (u : ℝ) : ℝ :=
  6 * (clockIso hKinit hU X).symm u

private noncomputable def physTime {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (T₀ t : ℝ) : ℝ :=
  rawPhysTime hKinit hU X (Lemma01PairCompactness.historyTime (pastTime hKinit hU X T₀) t)

private theorem clockIso_symm_mem_Icc {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀)
    {u : ℝ} (hu : u ∈ Icc (pastTime hKinit hU X T₀) 0) :
    (clockIso hKinit hU X).symm u ∈ Icc 0 (TPhys X) := by
  have heEnd : clockIso hKinit hU X (TPhys X) = 0 := (clockIso_spec hKinit hU X).1
  have hePast : clockIso hKinit hU X 0 ≤ pastTime hKinit hU X T₀ := (pastTime_spec hKinit hU X hT₀).2.1
  refine ⟨(clockIso hKinit hU X).le_iff_le.mp ?_, (clockIso hKinit hU X).le_iff_le.mp ?_⟩
  · rw [OrderIso.apply_symm_apply]
    exact hePast.trans hu.1
  · rw [OrderIso.apply_symm_apply, heEnd]
    exact hu.2

private theorem rawPhysTime_mem_Icc {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀)
    {u : ℝ} (hu : u ∈ Icc (pastTime hKinit hU X T₀) 0) :
    rawPhysTime hKinit hU X u ∈ Icc 0 X.tStar := by
  have h := clockIso_symm_mem_Icc hKinit hU X hT₀ hu
  refine ⟨by dsimp only [rawPhysTime]; linarith only [h.1],
    by dsimp only [rawPhysTime]; linarith only [h.2, show 6 * TPhys X = X.tStar by simp only [TPhys]; ring]⟩

private theorem physTime_mem_Icc {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) (t : ℝ) :
    physTime hKinit hU X T₀ t ∈ Icc 0 X.tStar :=
  rawPhysTime_mem_Icc hKinit hU X hT₀
    (Lemma01PairCompactness.historyTime_mem (pastTime_spec hKinit hU X hT₀).1.2.le)

private theorem physTime_mem_tEnd {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) (t : ℝ) :
    physTime hKinit hU X T₀ t ∈ Icc 0 X.S.tEnd :=
  ⟨(physTime_mem_Icc hKinit hU X hT₀ t).1, (physTime_mem_Icc hKinit hU X hT₀ t).2.trans X.htStar.2⟩

private theorem rawPhysTime_zero {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j) (X : ContactItem Kinit U C) :
    rawPhysTime hKinit hU X 0 = X.tStar := by
  have hEnd : clockIso hKinit hU X (TPhys X) = 0 := (clockIso_spec hKinit hU X).1
  have hSymm : (clockIso hKinit hU X).symm 0 = TPhys X := by
    rw [← hEnd, OrderIso.symm_apply_apply]
  rw [rawPhysTime, hSymm, TPhys]
  ring

private theorem physTime_zero {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    physTime hKinit hU X T₀ 0 = X.tStar := by
  have h0Mem : (0 : ℝ) ∈ Icc (pastTime hKinit hU X T₀) 0 :=
    ⟨(pastTime_spec hKinit hU X hT₀).1.2.le, le_rfl⟩
  rw [physTime, Lemma01PairCompactness.historyTime_eq_on h0Mem]
  exact rawPhysTime_zero hKinit hU X

private theorem physTime_continuous {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (T₀ : ℝ) :
    Continuous (physTime hKinit hU X T₀) :=
  continuous_const.mul ((clockIso hKinit hU X).symm.continuous.comp
    (Lemma01PairCompactness.lipschitzWith_historyTime _).continuous)

private noncomputable def rescaledLabel {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (y : ℝ) : ℝ :=
  uStar hKinit hU X + Hstar hKinit hU X ^ 3 * y

private theorem rescaledLabel_hasDerivAt {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (y : ℝ) :
    HasDerivAt (rescaledLabel hKinit hU X) (Hstar hKinit hU X ^ 3) y :=
  (((hasDerivAt_const y (Hstar hKinit hU X ^ 3)).mul (hasDerivAt_id' y)).const_add
    (uStar hKinit hU X)).congr_deriv (by ring)

private noncomputable def rawH1Clock {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (u : ℝ) : ℝ :=
  H6 hKinit hU X ((clockIso hKinit hU X).symm u)

private noncomputable def rawMClock {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (u : ℝ) : ℝ :=
  m6 X ((clockIso hKinit hU X).symm u)

private noncomputable def rawG1Clock {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (u : ℝ) : ℝ :=
  1 - tension 1 1 X.S.h X.S.u X.S.π (rawPhysTime hKinit hU X u) / rawH1Clock hKinit hU X u +
    rawClosure X.S 0 (rawPhysTime hKinit hU X u) (uStar hKinit hU X)

private noncomputable def rawChiClock {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (u : ℝ) : ℝ :=
  tension 1 1 X.S.h X.S.u X.S.π (rawPhysTime hKinit hU X u) / rawMClock hKinit hU X u - 1 -
    rawErrorRatio X.S (rawPhysTime hKinit hU X u) (X.S.center (rawPhysTime hKinit hU X u))

private noncomputable def histH {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (T₀ t y : ℝ) : ℝ :=
  rawHeight X.S (physTime hKinit hU X T₀ t) (rescaledLabel hKinit hU X y)

private noncomputable def histH1 {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (T₀ t : ℝ) : ℝ :=
  rawH1Clock hKinit hU X (Lemma01PairCompactness.historyTime (pastTime hKinit hU X T₀) t)

private noncomputable def histM {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (T₀ t : ℝ) : ℝ :=
  rawMClock hKinit hU X (Lemma01PairCompactness.historyTime (pastTime hKinit hU X T₀) t)

private noncomputable def histRho {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (T₀ t y : ℝ) : ℝ :=
  (Hstar hKinit hU X / histH hKinit hU X T₀ t y) ^ 3

private noncomputable def histJet {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (T₀ : ℝ) (j : ℕ) (t y : ℝ) : ℝ :=
  rawJet X.S j (physTime hKinit hU X T₀ t) (rescaledLabel hKinit hU X y)

private noncomputable def rawHistF {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (u y : ℝ) : ℝ :=
  (rawJet X.S 4 (rawPhysTime hKinit hU X u) (rescaledLabel hKinit hU X y) -
    rawJet X.S 4 (rawPhysTime hKinit hU X u) (uStar hKinit hU X)) / bStar hKinit hU X ^ kappa

private noncomputable def histF {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (T₀ t y : ℝ) : ℝ :=
  (histJet hKinit hU X T₀ 4 t y - histJet hKinit hU X T₀ 4 t 0) / bStar hKinit hU X ^ kappa

private noncomputable def histF1 {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (T₀ t y : ℝ) : ℝ :=
  histRho hKinit hU X T₀ t y *
    Lemma01PairHistoryJets.rawFirst (fun j => histJet hKinit hU X T₀ j t) y / bStar hKinit hU X ^ kappa

private noncomputable def histF2 {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (T₀ t y : ℝ) : ℝ :=
  histRho hKinit hU X T₀ t y ^ 2 *
    Lemma01PairHistoryJets.rawSecond (fun j => histJet hKinit hU X T₀ j t) y / bStar hKinit hU X ^ kappa

private noncomputable def histF3 {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (T₀ t y : ℝ) : ℝ :=
  histRho hKinit hU X T₀ t y ^ 3 *
    Lemma01PairHistoryJets.rawThird (fun j => histJet hKinit hU X T₀ j t) y / bStar hKinit hU X ^ kappa

private noncomputable def histPrefactor {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (T₀ t : ℝ) : ℝ :=
  Lemma01PairHistoryScale.historyPrefactor
    (histM hKinit hU X T₀ t / histH1 hKinit hU X T₀ t)
    ((histH1 hKinit hU X T₀ t / Hstar hKinit hU X) ^ 3)
    (dSigned hKinit hU X) meanExponent alpha

private noncomputable def histV {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (T₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  histPrefactor hKinit hU X T₀ p.1 *
    (histF hKinit hU X T₀ p.1 p.2 - histF hKinit hU X T₀ p.1 (p.2 + dSigned hKinit hU X))

private theorem histF_eq_rawHistF {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (T₀ t y : ℝ) :
    histF hKinit hU X T₀ t y =
      rawHistF hKinit hU X (Lemma01PairCompactness.historyTime (pastTime hKinit hU X T₀) t) y := by
  simp only [histF, rawHistF, histJet, physTime, rescaledLabel, mul_zero, add_zero]

private theorem hasDerivWithinAt_rawH1Clock {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀)
    {u : ℝ} (hu : u ∈ Icc (pastTime hKinit hU X T₀) 0) :
    HasDerivWithinAt (rawH1Clock hKinit hU X)
      (rawH1Clock hKinit hU X u * rawG1Clock hKinit hU X u) (Icc (pastTime hKinit hU X T₀) 0) u := by
  have heSpec := clockIso_spec hKinit hU X
  have haSpec := pastTime_spec hKinit hU X hT₀
  have hT6 : 6 * TPhys X ≤ X.S.tEnd := by
    rw [TPhys]
    linarith only [X.htStar.2]
  have hH6D : ∀ τ ∈ Icc 0 (TPhys X),
      HasDerivWithinAt (H6 hKinit hU X)
        (1 - tension 1 1 X.S.h X.S.u X.S.π (6 * τ) / H6 hKinit hU X τ +
          rawClosure X.S 0 (6 * τ) (uStar hKinit hU X)) (Icc 0 (TPhys X)) τ := by
    intro τ hτ
    have h6Mem : 6 * τ ∈ Icc 0 X.S.tEnd := ⟨by linarith only [hτ.1], by linarith only [hτ.2, hT6]⟩
    have hD := hasDerivWithinAt_comp_scale6 le_rfl hT6
      (fun s hs => X.S.hRed.radiusLaw (uStar hKinit hU X) s hs) τ hτ
    refine hD.congr_deriv ?_
    have hPos := rawHeight_pos X.S h6Mem (uStar hKinit hU X)
    simp only [H6, rawClosure, Function.iterate_zero, id_eq, rawErrorRatio, rawHeight, labelHeight]
    field_simp [hPos.ne']
    ring
  have hComp := Lemma01PairClockConstruction.hasDerivWithinAt_comp_firstLabelClock
    heSpec.1 haSpec.2.1 heSpec.2.2.2 hH6D u hu
  refine hComp.congr_deriv ?_
  dsimp only [rawH1Clock, rawG1Clock, rawPhysTime]
  ring

private theorem hasDerivWithinAt_rawMClock {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀)
    {u : ℝ} (hu : u ∈ Icc (pastTime hKinit hU X T₀) 0) :
    HasDerivWithinAt (rawMClock hKinit hU X)
      (-(rawH1Clock hKinit hU X u * rawChiClock hKinit hU X u))
      (Icc (pastTime hKinit hU X T₀) 0) u := by
  have heSpec := clockIso_spec hKinit hU X
  have haSpec := pastTime_spec hKinit hU X hT₀
  have hT6 : 6 * TPhys X ≤ X.S.tEnd := by
    rw [TPhys]
    linarith only [X.htStar.2]
  have hm6D : ∀ τ ∈ Icc 0 (TPhys X),
      HasDerivWithinAt (m6 X)
        (-(tension 1 1 X.S.h X.S.u X.S.π (6 * τ) / m6 X τ - 1 -
          rawErrorRatio X.S (6 * τ) (X.S.center (6 * τ)))) (Icc 0 (TPhys X)) τ := by
    intro τ hτ
    have h6Mem : 6 * τ ∈ Icc 0 X.S.tEnd := ⟨by linarith only [hτ.1], by linarith only [hτ.2, hT6]⟩
    have hmPos : 0 < m6 X τ := by
      dsimp only [m6]
      rw [X.S.m_eq (6 * τ) h6Mem]
      exact rawHeight_pos X.S h6Mem (X.S.center (6 * τ))
    have hD := hasDerivWithinAt_comp_scale6 le_rfl hT6 (fun s hs => X.S.m_deriv s hs) τ hτ
    refine hD.congr_deriv ?_
    simp only [m6, rawErrorRatio, rawHeight, labelHeight, X.S.m_eq (6 * τ) h6Mem]
    have hmNe : liftCircle X.S.L (X.S.h (6 * τ)) (X.S.Z (X.S.center (6 * τ)) (6 * τ)) ≠ 0 := by
      simpa only [m6, X.S.m_eq (6 * τ) h6Mem] using hmPos.ne'
    field_simp [hmNe]
    ring
  have hComp := Lemma01PairClockConstruction.hasDerivWithinAt_comp_firstLabelClock
    heSpec.1 haSpec.2.1 heSpec.2.2.2 hm6D u hu
  refine hComp.congr_deriv ?_
  dsimp only [rawH1Clock, rawChiClock, rawMClock, rawPhysTime]
  ring

private theorem rawG1Clock_abs_le {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀)
    {u : ℝ} (hu : u ∈ Icc (pastTime hKinit hU X T₀) 0) :
    |rawG1Clock hKinit hU X u| ≤ 3 := by
  have hMem : rawPhysTime hKinit hU X u ∈ Icc 0 X.S.tEnd :=
    ⟨(rawPhysTime_mem_Icc hKinit hU X hT₀ hu).1,
     (rawPhysTime_mem_Icc hKinit hU X hT₀ hu).2.trans X.htStar.2⟩
  have hθ := X.S.tension_ratio (rawPhysTime hKinit hU X u) hMem (uStar hKinit hU X)
  have he := X.S.error_small (rawPhysTime hKinit hU X u) hMem (uStar hKinit hU X)
  change 0 < tension 1 1 X.S.h X.S.u X.S.π (rawPhysTime hKinit hU X u) / rawH1Clock hKinit hU X u ∧
    tension 1 1 X.S.h X.S.u X.S.π (rawPhysTime hKinit hU X u) / rawH1Clock hKinit hU X u < 3 / 2 at hθ
  change |rawClosure X.S 0 (rawPhysTime hKinit hU X u) (uStar hKinit hU X)| ≤ 1 / 400 at he
  have ⟨he1, he2⟩ := abs_le.mp he
  exact abs_le.mpr ⟨by dsimp only [rawG1Clock]; linarith, by dsimp only [rawG1Clock]; linarith⟩

private theorem rawChiClock_bounds {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀)
    {u : ℝ} (hu : u ∈ Icc (pastTime hKinit hU X T₀) 0) :
    (4105 : ℝ) / 10000 ≤ rawChiClock hKinit hU X u ∧ |rawChiClock hKinit hU X u| ≤ 3 := by
  have hMem : rawPhysTime hKinit hU X u ∈ Icc 0 X.S.tEnd :=
    ⟨(rawPhysTime_mem_Icc hKinit hU X hT₀ hu).1,
     (rawPhysTime_mem_Icc hKinit hU X hT₀ hu).2.trans X.htStar.2⟩
  have hmt := X.S.min_tension_ratio (rawPhysTime hKinit hU X u) hMem
  have he := X.S.error_small (rawPhysTime hKinit hU X u) hMem (X.S.center (rawPhysTime hKinit hU X u))
  have hLogPos : 0 ≤ DropFormation.Manuscript.S08.TerminalMass.logarithmicTime X.S.m
      (rawPhysTime hKinit hU X u) := by
    unfold DropFormation.Manuscript.S08.TerminalMass.logarithmicTime
    apply intervalIntegral.integral_nonneg hMem.1
    intro τ hτ
    have hτPos : 0 < X.S.m τ := by
      rw [X.S.m_eq τ ⟨hτ.1, hτ.2.trans hMem.2⟩]
      exact rawHeight_pos X.S ⟨hτ.1, hτ.2.trans hMem.2⟩ (X.S.center τ)
    positivity
  have hDec := X.S.tension_decay (rawPhysTime hKinit hU X u) hMem
  have hChi := Lemma01Damping.chi_add_p_lower_of_bootstrap qInf
    ((tension 1 1 X.S.h X.S.u X.S.π (rawPhysTime hKinit hU X u) -
      sectionError 1 1 X.S.h X.S.u X.S.π (X.S.Z (X.S.center (rawPhysTime hKinit hU X u))
        (rawPhysTime hKinit hU X u)) (rawPhysTime hKinit hU X u)) /
      X.S.m (rawPhysTime hKinit hU X u) - qInf)
    C.ηp C.μ (DropFormation.Manuscript.S08.TerminalMass.logarithmicTime X.S.m (rawPhysTime hKinit hU X u))
    qInf_lower C.ηp_pos.le C.ηp_le C.μ_pos.le C.μ_le hLogPos (by simpa only [neg_mul] using hDec)
  have hChiEq : rawChiClock hKinit hU X u = qInf - 1 +
      ((tension 1 1 X.S.h X.S.u X.S.π (rawPhysTime hKinit hU X u) -
        sectionError 1 1 X.S.h X.S.u X.S.π (X.S.Z (X.S.center (rawPhysTime hKinit hU X u))
          (rawPhysTime hKinit hU X u)) (rawPhysTime hKinit hU X u)) /
        X.S.m (rawPhysTime hKinit hU X u) - qInf) := by
    have hmEq := X.S.m_eq (rawPhysTime hKinit hU X u) hMem
    dsimp only [rawChiClock, rawMClock, m6, rawErrorRatio, rawHeight, labelHeight, rawPhysTime] at hmEq ⊢
    rw [hmEq]
    ring
  have hAbs : |rawChiClock hKinit hU X u| ≤ 3 := by
    have he' : |rawErrorRatio X.S (rawPhysTime hKinit hU X u)
        (X.S.center (rawPhysTime hKinit hU X u))| ≤ 1 / 400 := by
      simpa only [rawErrorRatio, rawHeight, labelHeight, X.S.m_eq (rawPhysTime hKinit hU X u) hMem] using he
    have ⟨he1, he2⟩ := abs_le.mp he'
    change rawChiClock hKinit hU X u = _ at hChiEq
    have hDef : rawChiClock hKinit hU X u =
        tension 1 1 X.S.h X.S.u X.S.π (rawPhysTime hKinit hU X u) /
          X.S.m (rawPhysTime hKinit hU X u) - 1 -
          rawErrorRatio X.S (rawPhysTime hKinit hU X u) (X.S.center (rawPhysTime hKinit hU X u)) := rfl
    rw [hDef]
    exact abs_le.mpr ⟨by linarith only [hmt.1, he2], by linarith only [hmt.2, he1]⟩
  exact ⟨hChiEq ▸ hChi, hAbs⟩

private theorem rCube_mem_Icc {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) (t : ℝ) :
    (histH1 hKinit hU X T₀ t / Hstar hKinit hU X) ^ 3 ∈
      Icc (Real.exp (-(9 * T₀))) (Real.exp (9 * T₀)) := by
  let a := pastTime hKinit hU X T₀
  have ha := pastTime_spec hKinit hU X hT₀
  have hTnonneg : 0 ≤ -a := neg_nonneg.mpr ha.1.2.le
  have hHpos : ∀ u ∈ Icc (-(-a)) 0, 0 < rawH1Clock hKinit hU X u := by
    intro u hu
    rw [neg_neg] at hu
    have hMem : rawPhysTime hKinit hU X u ∈ Icc 0 X.S.tEnd :=
      ⟨(rawPhysTime_mem_Icc hKinit hU X hT₀ hu).1,
       (rawPhysTime_mem_Icc hKinit hU X hT₀ hu).2.trans X.htStar.2⟩
    exact rawHeight_pos X.S hMem (uStar hKinit hU X)
  have hEnd : rawH1Clock hKinit hU X 0 = Hstar hKinit hU X := by
    simp only [rawH1Clock, H6]
    have h0 := rawPhysTime_zero hKinit hU X
    dsimp only [rawPhysTime] at h0
    rw [h0, Hstar]
  have hBound := Lemma01PairClock.radius_bounds_in_firstLabelClock (T := -a)
    (A := 3) hTnonneg (by norm_num) hHpos hEnd
    (fun u hu => by
      rw [neg_neg] at hu ⊢
      exact hasDerivWithinAt_rawH1Clock hKinit hU X hT₀ hu)
    (fun u hu => by
      rw [neg_neg] at hu
      exact rawG1Clock_abs_le hKinit hU X hT₀ hu)
    (Lemma01PairCompactness.historyTime a t)
    (by
      rw [neg_neg]
      exact Lemma01PairCompactness.historyTime_mem ha.1.2.le)
  have hLen : 3 * 3 * (-a) ≤ 9 * T₀ := by linarith only [ha.1.1]
  exact ⟨(Real.exp_le_exp.mpr (neg_le_neg hLen)).trans hBound.1,
    hBound.2.trans (Real.exp_le_exp.mpr hLen)⟩

private theorem H1Ratio_mem_Icc {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) (t : ℝ) :
    histH1 hKinit hU X T₀ t / Hstar hKinit hU X ∈
      Icc (Real.exp (-(3 * T₀))) (Real.exp (3 * T₀)) := by
  have hCube := rCube_mem_Icc hKinit hU X hT₀ t
  have hH1Pos : 0 < histH1 hKinit hU X T₀ t := by
    exact rawHeight_pos X.S (physTime_mem_tEnd hKinit hU X hT₀ t) (uStar hKinit hU X)
  have hPos : 0 < histH1 hKinit hU X T₀ t / Hstar hKinit hU X :=
    div_pos hH1Pos (Hstar_pos hKinit hU X)
  have hLoPow : Real.exp (-(3 * T₀)) ^ (3 : ℕ) = Real.exp (-(9 * T₀)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hHiPow : Real.exp (3 * T₀) ^ (3 : ℕ) = Real.exp (9 * T₀) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  exact ⟨(pow_le_pow_iff_left₀ (Real.exp_pos _).le hPos.le (by norm_num)).mp (hLoPow ▸ hCube.1),
    (pow_le_pow_iff_left₀ hPos.le (Real.exp_pos _).le (by norm_num)).mp (hHiPow ▸ hCube.2)⟩

private theorem mRatio_mem_Icc {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) (t : ℝ) :
    histM hKinit hU X T₀ t / histH1 hKinit hU X T₀ t ∈ Icc (0 : ℝ) 1 := by
  have htMem := physTime_mem_tEnd hKinit hU X hT₀ t
  have hM : histM hKinit hU X T₀ t = X.S.m (physTime hKinit hU X T₀ t) := rfl
  have hH1 : histH1 hKinit hU X T₀ t = rawHeight X.S (physTime hKinit hU X T₀ t) (uStar hKinit hU X) := rfl
  rw [hM, hH1]
  have hmPos : 0 ≤ X.S.m (physTime hKinit hU X T₀ t) := by
    rw [X.S.m_eq _ htMem]
    exact (rawHeight_pos X.S htMem (X.S.center (physTime hKinit hU X T₀ t))).le
  have hH1Pos : 0 < rawHeight X.S (physTime hKinit hU X T₀ t) (uStar hKinit hU X) :=
    rawHeight_pos X.S htMem (uStar hKinit hU X)
  exact ⟨div_nonneg hmPos hH1Pos.le,
    (div_le_one hH1Pos).mpr (X.S.m_min (physTime hKinit hU X T₀ t) htMem (uStar hKinit hU X))⟩

private theorem heightPower_diff_le {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) (t y : ℝ) :
    |(histH hKinit hU X T₀ t y / Hstar hKinit hU X) ^ Lemma01Statement.delta -
        (histH1 hKinit hU X T₀ t / Hstar hKinit hU X) ^ Lemma01Statement.delta| ≤
      (Lemma01Statement.delta * C.Cσ) * bStar hKinit hU X * |y| := by
  let τ := physTime hKinit hU X T₀ t
  have hτ : τ ∈ Icc 0 X.S.tEnd := physTime_mem_tEnd hKinit hU X hT₀ t
  have hD : ∀ s, HasDerivAt (fun v => rawHeight X.S τ v ^ Lemma01Statement.delta)
      (Lemma01Statement.delta * rawHeight X.S τ s ^ (Lemma01Statement.delta - 1) *
        (rawJet X.S 1 τ s / rawHeight X.S τ s ^ 2)) s := by
    intro s
    exact ((hasDerivAt_rawHeight X.S hτ s).rpow_const
      (Or.inl (rawHeight_pos X.S hτ s).ne')).congr_deriv (by ring)
  have hRate : ∀ s,
      |Lemma01Statement.delta * rawHeight X.S τ s ^ (Lemma01Statement.delta - 1) *
          (rawJet X.S 1 τ s / rawHeight X.S τ s ^ 2)| ≤
        Lemma01Statement.delta * C.Cσ * X.S.ε := by
    intro s
    have hHs := rawHeight_pos X.S hτ s
    have ha1 := X.S.envelope_jets τ hτ (X.S.Z s τ) 1 (by decide)
    rw [← rawJet_eq_jet, pow_one] at ha1
    have hw := envelope_le_scale (mul_nonneg (by linarith only [C.one_le_Cσ]) X.S.hε.le) hHs
    have ha1' : |rawJet X.S 1 τ s| ≤ C.Cσ * X.S.ε * rawHeight X.S τ s ^ omega := ha1.trans hw
    have hδ0 : 0 ≤ Lemma01Statement.delta := by linarith only [delta_mem_Icc.1]
    have hEq : Lemma01Statement.delta * rawHeight X.S τ s ^ (Lemma01Statement.delta - 1) *
          (rawJet X.S 1 τ s / rawHeight X.S τ s ^ 2) =
        Lemma01Statement.delta * rawJet X.S 1 τ s / rawHeight X.S τ s ^ omega := by
      have hSub : rawHeight X.S τ s ^ (Lemma01Statement.delta - 1) / rawHeight X.S τ s ^ 2 =
          (rawHeight X.S τ s ^ omega)⁻¹ := by
        rw [← Real.rpow_natCast (rawHeight X.S τ s) 2, ← Real.rpow_sub hHs,
          ← Real.rpow_neg hHs.le]
        congr 1
        simp only [omega]
        ring
      calc
        Lemma01Statement.delta * rawHeight X.S τ s ^ (Lemma01Statement.delta - 1) *
            (rawJet X.S 1 τ s / rawHeight X.S τ s ^ 2)
          = Lemma01Statement.delta * rawJet X.S 1 τ s *
              (rawHeight X.S τ s ^ (Lemma01Statement.delta - 1) / rawHeight X.S τ s ^ 2) := by ring
        _ = Lemma01Statement.delta * rawJet X.S 1 τ s / rawHeight X.S τ s ^ omega := by
            rw [hSub, div_eq_mul_inv]
    rw [hEq, abs_div, abs_mul, abs_of_nonneg hδ0, abs_of_pos (Real.rpow_pos_of_pos hHs omega)]
    calc
      Lemma01Statement.delta * |rawJet X.S 1 τ s| / rawHeight X.S τ s ^ omega
        ≤ Lemma01Statement.delta * (C.Cσ * X.S.ε * rawHeight X.S τ s ^ omega) /
            rawHeight X.S τ s ^ omega :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha1' hδ0)
            (Real.rpow_pos_of_pos hHs omega).le
      _ = Lemma01Statement.delta * C.Cσ * X.S.ε := by
        field_simp [(Real.rpow_pos_of_pos hHs omega).ne']
  have hPow := Lemma01PairHeightLimit.normalized_height_power_sub_le
    (Hstar_pos hKinit hU X) (fun s => rawHeight_pos X.S hτ s) hD hRate
    (s₁ := uStar hKinit hU X) (y := y)
  simpa only [τ, histH, histH1, rawH1Clock, H6, rawPhysTime, physTime, rescaledLabel,
    bStar, omega, mul_assoc] using hPow

private noncomputable def heightPolyConst (T₀ : ℝ) (C : Constants) : ℝ :=
  max (Real.exp (3 * T₀ * Lemma01Statement.delta)) (Lemma01Statement.delta * C.Cσ)

private theorem one_le_heightPolyConst {T₀ : ℝ} (hT₀ : 0 < T₀) (C : Constants) :
    1 ≤ heightPolyConst T₀ C :=
  le_trans (Real.one_le_exp (by
    have := delta_mem_Icc.1
    exact mul_nonneg (mul_nonneg (by norm_num) hT₀.le) (by linarith only [this]))) (le_max_left _ _)

private theorem histH_poly_bound {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) (t y : ℝ) :
    (histH hKinit hU X T₀ t y / Hstar hKinit hU X) ^ Lemma01Statement.delta ≤
      heightPolyConst T₀ C * (1 + bStar hKinit hU X * |y|) := by
  have hDiff := heightPower_diff_le hKinit hU X hT₀ t y
  have hH1 : (histH1 hKinit hU X T₀ t / Hstar hKinit hU X) ^ Lemma01Statement.delta ≤
      Real.exp (3 * T₀ * Lemma01Statement.delta) := by
    have hRat := (H1Ratio_mem_Icc hKinit hU X hT₀ t).2
    have hPos : 0 ≤ histH1 hKinit hU X T₀ t / Hstar hKinit hU X :=
      div_nonneg (rawHeight_pos X.S (physTime_mem_tEnd hKinit hU X hT₀ t) _).le
        (Hstar_pos hKinit hU X).le
    have hPow := Real.rpow_le_rpow hPos hRat (by linarith only [delta_mem_Icc.1])
    rw [← Real.exp_mul] at hPow
    exact hPow
  have hUpper : (histH hKinit hU X T₀ t y / Hstar hKinit hU X) ^ Lemma01Statement.delta ≤
      (histH1 hKinit hU X T₀ t / Hstar hKinit hU X) ^ Lemma01Statement.delta +
        (Lemma01Statement.delta * C.Cσ) * bStar hKinit hU X * |y| := by
    linarith only [(abs_le.mp hDiff).2]
  have hBy : 0 ≤ bStar hKinit hU X * |y| := mul_nonneg (bStar_pos hKinit hU X).le (abs_nonneg y)
  calc
    (histH hKinit hU X T₀ t y / Hstar hKinit hU X) ^ Lemma01Statement.delta
      ≤ Real.exp (3 * T₀ * Lemma01Statement.delta) +
          (Lemma01Statement.delta * C.Cσ) * (bStar hKinit hU X * |y|) := by
        linarith only [hUpper, hH1]
    _ ≤ heightPolyConst T₀ C * 1 + heightPolyConst T₀ C * (bStar hKinit hU X * |y|) := by
        rw [mul_one]
        exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _) hBy)
    _ = heightPolyConst T₀ C * (1 + bStar hKinit hU X * |y|) := by ring

private noncomputable def heightRelConst (T₀ : ℝ) (C : Constants) : ℝ :=
  Lemma01Statement.delta * C.Cσ / Real.exp (-(3 * T₀ * Lemma01Statement.delta))

private theorem heightRelConst_pos (T₀ : ℝ) (C : Constants) : 0 < heightRelConst T₀ C :=
  div_pos (mul_pos (by linarith only [delta_mem_Icc.1]) (by linarith only [C.one_le_Cσ])) (Real.exp_pos _)

private theorem histH_rel_le {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) (t y : ℝ) :
    |histH hKinit hU X T₀ t y / histH1 hKinit hU X T₀ t - 1| ≤
      heightRelConst T₀ C * bStar hKinit hU X * |y| := by
  have htMem := physTime_mem_tEnd hKinit hU X hT₀ t
  have hHpos : 0 < histH hKinit hU X T₀ t y := rawHeight_pos X.S htMem (rescaledLabel hKinit hU X y)
  have hH1pos : 0 < histH1 hKinit hU X T₀ t := rawHeight_pos X.S htMem (uStar hKinit hU X)
  have hLo : Real.exp (-(3 * T₀ * Lemma01Statement.delta)) ≤
      (histH1 hKinit hU X T₀ t / Hstar hKinit hU X) ^ Lemma01Statement.delta := by
    have hRat := (H1Ratio_mem_Icc hKinit hU X hT₀ t).1
    have hPow := Real.rpow_le_rpow (Real.exp_pos _).le hRat (by linarith only [delta_mem_Icc.1])
    rw [← Real.exp_mul] at hPow
    simpa only [neg_mul] using hPow
  have hRel := Lemma01PairHeightLimit.relative_height_le_of_normalized_powers
    hHpos hH1pos (Hstar_pos hKinit hU X) delta_mem_Icc.1 (Real.exp_pos _) hLo
    (heightPower_diff_le hKinit hU X hT₀ t y)
  refine hRel.trans_eq ?_
  dsimp only [heightRelConst]
  ring

private theorem histH_tail_ratio_bounds {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) {R : ℝ} (_hR : 0 ≤ R)
    (hSmall : heightRelConst T₀ C * bStar hKinit hU X * R ≤ 1 / 2)
    (t : ℝ) {y : ℝ} (hy : |y| ≤ R) :
    (1 / 2 : ℝ) * Real.exp (-(3 * T₀)) ≤ histH hKinit hU X T₀ t y / Hstar hKinit hU X ∧
      histH hKinit hU X T₀ t y / Hstar hKinit hU X ≤ (3 / 2 : ℝ) * Real.exp (3 * T₀) ∧
      |histH1 hKinit hU X T₀ t / histH hKinit hU X T₀ t y - 1| ≤
        2 * heightRelConst T₀ C * bStar hKinit hU X * |y| := by
  have hRel0 := histH_rel_le hKinit hU X hT₀ t y
  have hRelHalf : |histH hKinit hU X T₀ t y / histH1 hKinit hU X T₀ t - 1| ≤ 1 / 2 :=
    hRel0.trans ((mul_le_mul_of_nonneg_left hy
      (mul_nonneg (heightRelConst_pos T₀ C).le (bStar_pos hKinit hU X).le)).trans hSmall)
  have ⟨hLo, hHi⟩ := abs_le.mp hRelHalf
  have hH1 := H1Ratio_mem_Icc hKinit hU X hT₀ t
  have hH1pos : 0 < histH1 hKinit hU X T₀ t :=
    rawHeight_pos X.S (physTime_mem_tEnd hKinit hU X hT₀ t) (uStar hKinit hU X)
  have hHpos : 0 < histH hKinit hU X T₀ t y :=
    rawHeight_pos X.S (physTime_mem_tEnd hKinit hU X hT₀ t) (rescaledLabel hKinit hU X y)
  have hHalf : (1 / 2 : ℝ) ≤ histH hKinit hU X T₀ t y / histH1 hKinit hU X T₀ t := by linarith
  have hThreeHalf : histH hKinit hU X T₀ t y / histH1 hKinit hU X T₀ t ≤ (3 / 2 : ℝ) := by linarith
  have hEq : histH hKinit hU X T₀ t y / Hstar hKinit hU X =
      (histH hKinit hU X T₀ t y / histH1 hKinit hU X T₀ t) * (histH1 hKinit hU X T₀ t / Hstar hKinit hU X) := by
    field_simp [hH1pos.ne']
  have hLowBd : (1 / 2 : ℝ) * Real.exp (-(3 * T₀)) ≤ histH hKinit hU X T₀ t y / Hstar hKinit hU X := by
    rw [hEq]
    exact mul_le_mul hHalf hH1.1 (Real.exp_pos _).le (div_nonneg hHpos.le hH1pos.le)
  have hHighBd : histH hKinit hU X T₀ t y / Hstar hKinit hU X ≤ (3 / 2 : ℝ) * Real.exp (3 * T₀) := by
    rw [hEq]
    exact mul_le_mul hThreeHalf hH1.2
      (div_nonneg hH1pos.le (Hstar_pos hKinit hU X).le) (by norm_num)
  have hInv : |histH1 hKinit hU X T₀ t / histH hKinit hU X T₀ t y - 1| ≤
      2 * heightRelConst T₀ C * bStar hKinit hU X * |y| := by
    have hEq2 : histH1 hKinit hU X T₀ t / histH hKinit hU X T₀ t y - 1 =
        (1 - histH hKinit hU X T₀ t y / histH1 hKinit hU X T₀ t) /
          (histH hKinit hU X T₀ t y / histH1 hKinit hU X T₀ t) := by
      field_simp [hH1pos.ne', hHpos.ne']
    rw [hEq2, abs_div, abs_sub_comm 1, abs_of_pos (div_pos hHpos hH1pos)]
    calc
      |histH hKinit hU X T₀ t y / histH1 hKinit hU X T₀ t - 1| /
          (histH hKinit hU X T₀ t y / histH1 hKinit hU X T₀ t)
        ≤ (heightRelConst T₀ C * bStar hKinit hU X * |y|) / (1 / 2 : ℝ) :=
          div_le_div₀ (mul_nonneg (mul_nonneg (heightRelConst_pos T₀ C).le (bStar_pos hKinit hU X).le)
            (abs_nonneg _)) hRel0 (by norm_num) hHalf
      _ = 2 * heightRelConst T₀ C * bStar hKinit hU X * |y| := by ring
  exact ⟨hLowBd, hHighBd, hInv⟩

private theorem histF_hasDerivAt {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) (t y : ℝ) :
    HasDerivAt (histF hKinit hU X T₀ t) (histF1 hKinit hU X T₀ t y) y ∧
    HasDerivAt (histF1 hKinit hU X T₀ t) (histF2 hKinit hU X T₀ t y) y ∧
    HasDerivAt (histF2 hKinit hU X T₀ t) (histF3 hKinit hU X T₀ t y) y := by
  have hτ : physTime hKinit hU X T₀ t ∈ Icc 0 X.S.tEnd := physTime_mem_tEnd hKinit hU X hT₀ t
  have hPos : ∀ z, 0 < histH hKinit hU X T₀ t z :=
    fun z => rawHeight_pos X.S hτ (rescaledLabel hKinit hU X z)
  have hHcomp : HasDerivAt (histH hKinit hU X T₀ t)
      (Hstar hKinit hU X ^ 3 * histJet hKinit hU X T₀ 1 t y / histH hKinit hU X T₀ t y ^ 2) y := by
    have hD := (hasDerivAt_rawHeight X.S hτ (rescaledLabel hKinit hU X y)).comp y
      (rescaledLabel_hasDerivAt hKinit hU X y)
    refine hD.congr_deriv ?_
    simp only [histJet, histH]
    ring
  have hRhoD : HasDerivAt (histRho hKinit hU X T₀ t)
      (-3 * histRho hKinit hU X T₀ t y ^ 2 * histJet hKinit hU X T₀ 1 t y) y :=
    Lemma01PairHistoryJets.hasDerivAt_radiusRatio (hPos y) hHcomp
  have haD : ∀ j : ℕ, 1 ≤ j → j ≤ 6 →
      HasDerivAt (fun z => histJet hKinit hU X T₀ j t z)
        (histRho hKinit hU X T₀ t y *
          (((j : ℝ) - 1) * histJet hKinit hU X T₀ 1 t y * histJet hKinit hU X T₀ j t y +
            histJet hKinit hU X T₀ (j + 1) t y)) y := by
    intro j hj₁ hj₆
    have hD := (hasDerivAt_rawJet X.S hτ hj₁ (by omega) (rescaledLabel hKinit hU X y)).comp y
      (rescaledLabel_hasDerivAt hKinit hU X y)
    refine hD.congr_deriv ?_
    simp only [histJet, histRho, histH]
    rw [div_pow]
    ring
  have hRes := Lemma01PairHistoryJets.centeredFourth_spatial_derivatives
    (a := fun j z => histJet hKinit hU X T₀ j t z)
    (ρ := histRho hKinit hU X T₀ t) (b := bStar hKinit hU X) (κ := kappa) hRhoD haD
  dsimp only [histF, histF1, histF2, histF3]
  exact hRes

private theorem histJet_continuous {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) {j : ℕ} (hj : j ≤ 10) :
    Continuous (fun p : ℝ × ℝ => histJet hKinit hU X T₀ j p.1 p.2) :=
  continuous_comp_timeSpace X.S (jointSpatialJets_rawJet X.S hj).continuous
    ((physTime_continuous hKinit hU X T₀).comp continuous_fst)
    (fun p => physTime_mem_tEnd hKinit hU X hT₀ p.1)
    (continuous_const.add (continuous_const.mul continuous_snd))

private theorem histH_continuous {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    Continuous (fun p : ℝ × ℝ => histH hKinit hU X T₀ p.1 p.2) :=
  continuous_comp_timeSpace X.S (jointSpatialJets_rawHeight X.S).continuous
    ((physTime_continuous hKinit hU X T₀).comp continuous_fst)
    (fun p => physTime_mem_tEnd hKinit hU X hT₀ p.1)
    (continuous_const.add (continuous_const.mul continuous_snd))

private theorem histRho_continuous {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    Continuous (fun p : ℝ × ℝ => histRho hKinit hU X T₀ p.1 p.2) :=
  (continuous_const.div (histH_continuous hKinit hU X hT₀)
    (fun p => (rawHeight_pos X.S (physTime_mem_tEnd hKinit hU X hT₀ p.1) _).ne')).pow 3

private theorem histF_continuous {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    Continuous (fun p : ℝ × ℝ => histF hKinit hU X T₀ p.1 p.2) :=
  ((histJet_continuous hKinit hU X hT₀ (by decide)).sub
    ((histJet_continuous hKinit hU X hT₀ (by decide)).comp
      (continuous_fst.prodMk continuous_const))).div_const _

private theorem histF1_continuous {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    Continuous (fun p : ℝ × ℝ => histF1 hKinit hU X T₀ p.1 p.2) := by
  have h1 := histJet_continuous hKinit hU X hT₀ (j := 1) (by decide)
  have h4 := histJet_continuous hKinit hU X hT₀ (j := 4) (by decide)
  have h5 := histJet_continuous hKinit hU X hT₀ (j := 5) (by decide)
  have hFirst : Continuous (fun p : ℝ × ℝ =>
      Lemma01PairHistoryJets.rawFirst (fun j => histJet hKinit hU X T₀ j p.1) p.2) := by
    simp only [Lemma01PairHistoryJets.rawFirst]
    exact (((continuous_const.mul h1).mul h4).add h5)
  exact ((histRho_continuous hKinit hU X hT₀).mul hFirst).div_const _

private theorem histF2_continuous {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    Continuous (fun p : ℝ × ℝ => histF2 hKinit hU X T₀ p.1 p.2) := by
  have h1 := histJet_continuous hKinit hU X hT₀ (j := 1) (by decide)
  have h2 := histJet_continuous hKinit hU X hT₀ (j := 2) (by decide)
  have h4 := histJet_continuous hKinit hU X hT₀ (j := 4) (by decide)
  have h5 := histJet_continuous hKinit hU X hT₀ (j := 5) (by decide)
  have h6 := histJet_continuous hKinit hU X hT₀ (j := 6) (by decide)
  have hSecond : Continuous (fun p : ℝ × ℝ =>
      Lemma01PairHistoryJets.rawSecond (fun j => histJet hKinit hU X T₀ j p.1) p.2) := by
    simp only [Lemma01PairHistoryJets.rawSecond]
    exact ((((continuous_const.mul h2).mul h4).add ((continuous_const.mul h1).mul h5)).add h6)
  exact (((histRho_continuous hKinit hU X hT₀).pow 2).mul hSecond).div_const _

private theorem histF3_continuous {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    Continuous (fun p : ℝ × ℝ => histF3 hKinit hU X T₀ p.1 p.2) := by
  have h1 := histJet_continuous hKinit hU X hT₀ (j := 1) (by decide)
  have h2 := histJet_continuous hKinit hU X hT₀ (j := 2) (by decide)
  have h3 := histJet_continuous hKinit hU X hT₀ (j := 3) (by decide)
  have h4 := histJet_continuous hKinit hU X hT₀ (j := 4) (by decide)
  have h5 := histJet_continuous hKinit hU X hT₀ (j := 5) (by decide)
  have h6 := histJet_continuous hKinit hU X hT₀ (j := 6) (by decide)
  have h7 := histJet_continuous hKinit hU X hT₀ (j := 7) (by decide)
  have hThird : Continuous (fun p : ℝ × ℝ =>
      Lemma01PairHistoryJets.rawThird (fun j => histJet hKinit hU X T₀ j p.1) p.2) := by
    simp only [Lemma01PairHistoryJets.rawThird]
    exact (((((((continuous_const.mul h3).mul h4).sub
      (((continuous_const.mul h1).mul h2).mul h4)).add ((continuous_const.mul h2).mul h5)).sub
      ((continuous_const.mul (h1.pow 2)).mul h5)).add ((continuous_const.mul h1).mul h6)).add h7)
  exact (((histRho_continuous hKinit hU X hT₀).pow 3).mul hThird).div_const _

private theorem exists_all_of_finite_and_tail {P : ℕ → ℝ → Prop}
    (hEach : ∀ n, ∃ M : ℝ, 0 ≤ M ∧ P n M)
    (hMono : ∀ n M M', M ≤ M' → P n M → P n M')
    {N : ℕ} {B : ℝ} (hB : 0 ≤ B) (hTail : ∀ n, N ≤ n → P n B) :
    ∃ B' : ℝ, 0 ≤ B' ∧ ∀ n, P n B' := by
  have hFin : ∀ k : ℕ, ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ n < k, P n Mf := by
    intro k
    induction k with
    | zero => exact ⟨0, le_rfl, fun _ hn => by omega⟩
    | succ k ih =>
      obtain ⟨Mk, hMk0, hMk⟩ := ih
      obtain ⟨Mn, hMn0, hMn⟩ := hEach k
      refine ⟨max Mk Mn, le_max_of_le_left hMk0, fun n hn => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
      · exact hMono n Mk _ (le_max_left _ _) (hMk n hlt)
      · exact hMono n Mn _ (le_max_right _ _) hMn
  obtain ⟨Mf, hMf0, hMf⟩ := hFin N
  refine ⟨max B Mf, le_max_of_le_left hB, fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact hMono n B _ (le_max_left _ _) (hTail n hn)
  · exact hMono n Mf _ (le_max_right _ _) (hMf n (lt_of_not_ge hn))

private theorem boundedOnBoxes_of_tail {f : ℕ → ℝ → ℝ → ℝ}
    (hCont : ∀ n, Continuous (fun p : ℝ × ℝ => f n p.1 p.2))
    (hTail : ∀ R : ℝ, 0 < R →
      ∃ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ n, N ≤ n → ∀ t x : ℝ, |t| ≤ R → |x| ≤ R → |f n t x| ≤ B) :
    Lemma01PairJetCompactness.BoundedOnBoxes f := by
  intro R hR
  obtain ⟨N, B, hB, hTailBd⟩ := hTail R hR
  let K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  refine exists_all_of_finite_and_tail (P := fun n M => ∀ t x : ℝ, |t| ≤ R → |x| ≤ R → |f n t x| ≤ M)
    (fun n => by
      obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (hCont n).continuousOn
      refine ⟨max M₀ 0, le_max_right _ _, fun t x ht hx => ?_⟩
      have hp : (t, x) ∈ K := ⟨abs_le.mp ht, abs_le.mp hx⟩
      simpa only [Real.norm_eq_abs] using (hM₀ (t, x) hp).trans (le_max_left _ _))
    (fun _ _ _ hMM h t x ht hx => (h t x ht hx).trans hMM) hB hTailBd

private theorem graded_jet_eff {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (X : ContactItem Kinit U C) {t : ℝ} (ht : t ∈ Icc 0 X.S.tEnd) (z : ℝ)
    {j : ℕ} (hj₁ : 1 ≤ j) (hj₇ : j ≤ 7) :
    let bEff := C.Cσ * X.S.ε * rawHeight X.S t z ^ omega
    0 < bEff ∧ bEff ≤ 1 ∧
      |rawJet X.S j t z| ≤ C.C₅ ^ 5 * bEff ^ min (j : ℝ) kappa := by
  intro bEff
  have hHpos : 0 < rawHeight X.S t z := rawHeight_pos X.S ht z
  have hCσPos : 0 < C.Cσ := by linarith only [C.one_le_Cσ]
  have hbEffPos : 0 < bEff := mul_pos (mul_pos hCσPos X.S.hε) (Real.rpow_pos_of_pos hHpos omega)
  have hbEffLe1 : bEff ≤ 1 := by
    have hHzMax : rawHeight X.S t z ≤ max 1 C.Hout := (X.S.height_upper t ht z).trans (le_max_right _ _)
    have hPow := Real.rpow_le_rpow hHpos.le hHzMax omega_mem_Ioo.1.le
    calc
      bEff ≤ C.Cσ * X.S.ε * max 1 C.Hout ^ omega :=
        mul_le_mul_of_nonneg_left hPow (mul_nonneg hCσPos.le X.S.hε.le)
      _ ≤ 1 := X.hScaleSmall
  have hGr := X.S.graded_jets t ht (X.S.Z z t) j ⟨hj₁, hj₇⟩
  rw [← rawJet_eq_jet] at hGr
  change |rawJet X.S j t z| ≤
      (C.C₅ * envelope (C.Cσ * X.S.ε) omega (rawHeight X.S t z)) ^ min (j : ℝ) kappa at hGr
  have hw := envelope_le_scale (mul_nonneg hCσPos.le X.S.hε.le) hHpos
  have hwNonneg : 0 ≤ envelope (C.Cσ * X.S.ε) omega (rawHeight X.S t z) := by
    unfold envelope
    exact mul_nonneg (mul_nonneg hCσPos.le X.S.hε.le)
      (Real.rpow_nonneg (le_min zero_le_one hHpos.le) _)
  have hMinNonneg : 0 ≤ min (j : ℝ) kappa :=
    le_min (Nat.cast_nonneg _) (by linarith only [kappa_eq, alpha_mem_Ioo.1])
  have hMinLe5 : min (j : ℝ) kappa ≤ 5 := min_le_of_right_le kappa_lt_five.le
  have hProd : C.C₅ * envelope (C.Cσ * X.S.ε) omega (rawHeight X.S t z) ≤ C.C₅ * bEff :=
    mul_le_mul_of_nonneg_left (by linarith only [hw]) (by linarith only [C.one_le_C₅])
  have hPow1 := Real.rpow_le_rpow (mul_nonneg (by linarith only [C.one_le_C₅]) hwNonneg) hProd hMinNonneg
  rw [Real.mul_rpow (by linarith only [C.one_le_C₅]) hbEffPos.le] at hPow1
  have hC5 : C.C₅ ^ min (j : ℝ) kappa ≤ C.C₅ ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le C.one_le_C₅ hMinLe5
  exact ⟨hbEffPos, hbEffLe1, hGr.trans (hPow1.trans (mul_le_mul_of_nonneg_right hC5
    (Real.rpow_nonneg hbEffPos.le _)))⟩

private theorem histF_tail_bounds {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    {X : ℕ → ContactItem Kinit U C} (hε : Tendsto (fun n => (X n).S.ε) atTop (𝓝 0))
    {T₀ : ℝ} (hT₀ : 0 < T₀) :
    Lemma01PairJetCompactness.BoundedOnBoxes (fun n t y => histF1 hKinit hU (X n) T₀ t y) ∧
    Lemma01PairJetCompactness.BoundedOnBoxes (fun n t y => histF2 hKinit hU (X n) T₀ t y) ∧
    Lemma01PairJetCompactness.BoundedOnBoxes (fun n t y => histF3 hKinit hU (X n) T₀ t y) ∧
    Lemma01PairJetCompactness.BoundedOnBoxes (fun n t y => histF hKinit hU (X n) T₀ t y) := by
  have hbTend : Tendsto (fun n => bStar hKinit hU (X n)) atTop (𝓝 0) := by
    have hTop : Tendsto (fun n => (X n).S.ε * max 1 C.Hout ^ omega) atTop (𝓝 0) := by
      simpa only [zero_mul] using hε.mul_const (max 1 C.Hout ^ omega)
    exact squeeze_zero (fun n => (bStar_pos hKinit hU (X n)).le)
      (fun n => bStar_le_scale hKinit hU (X n)) hTop
  have hTailN : ∀ R : ℝ, 0 < R →
      ∃ N : ℕ, ∀ n, N ≤ n → heightRelConst T₀ C * bStar hKinit hU (X n) * R ≤ 1 / 2 := by
    intro R hR
    have hProd : Tendsto (fun n => heightRelConst T₀ C * bStar hKinit hU (X n) * R) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using ((hbTend.const_mul (heightRelConst T₀ C)).mul_const R)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hProd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    exact ⟨N, fun n hn => (hN n hn).le⟩
  let cR := (1 / 2 : ℝ) * Real.exp (-(3 * T₀))
  let CR := (3 / 2 : ℝ) * Real.exp (3 * T₀)
  have hcRPos : 0 < cR := by positivity
  have hUeff : 1 ≤ C.C₅ ^ (5 : ℕ) := one_le_pow₀ C.one_le_C₅
  let K1 := (3 * (C.C₅ ^ (5 : ℕ)) * (C.C₅ ^ (5 : ℕ)) + C.C₅ ^ (5 : ℕ)) *
    (1 / cR) ^ 3 * C.Cσ ^ kappa * CR ^ (omega * kappa)
  let K2 := 28 * (C.C₅ ^ (5 : ℕ)) ^ 3 * (1 / cR) ^ 6 * C.Cσ ^ kappa * CR ^ (omega * kappa)
  let K3 := 28 * (C.C₅ ^ (5 : ℕ)) ^ 3 * (1 / cR) ^ 9 * C.Cσ ^ kappa * CR ^ (omega * kappa)
  have hPoint (R : ℝ) (hR : 0 < R) : ∃ N : ℕ,
      (∀ n, N ≤ n → ∀ t y : ℝ, |t| ≤ R → |y| ≤ R →
        |histF1 hKinit hU (X n) T₀ t y| ≤ K1 ∧
        |histF2 hKinit hU (X n) T₀ t y| ≤ K2 ∧
        |histF3 hKinit hU (X n) T₀ t y| ≤ K3) := by
    obtain ⟨N, hN⟩ := hTailN R hR
    refine ⟨N, fun n hn t y _ hy => ?_⟩
    have hRatio := histH_tail_ratio_bounds hKinit hU (X n) hT₀ hR.le (hN n hn) t hy
    have hTau := physTime_mem_tEnd hKinit hU (X n) hT₀ t
    let hZ := rescaledLabel hKinit hU (X n) y
    have hHpos : 0 < histH hKinit hU (X n) T₀ t y := rawHeight_pos (X n).S hTau hZ
    have hStarPos : 0 < Hstar hKinit hU (X n) := Hstar_pos hKinit hU (X n)
    have hbPos : 0 < bStar hKinit hU (X n) := bStar_pos hKinit hU (X n)
    have hGr (j : ℕ) (hj₁ : 1 ≤ j) (hj₇ : j ≤ 7) := graded_jet_eff (X n) hTau hZ hj₁ hj₇
    let bEff := C.Cσ * (X n).S.ε * histH hKinit hU (X n) T₀ t y ^ omega
    have hbEffPos : 0 < bEff := (hGr 1 (by decide) (by decide)).1
    have hbEffLe1 : bEff ≤ 1 := (hGr 1 (by decide) (by decide)).2.1
    have ha1 : |histJet hKinit hU (X n) T₀ 1 t y| ≤ C.C₅ ^ (5 : ℕ) * bEff := by
      have h := (hGr 1 (by decide) (by decide)).2.2
      rwa [show min ((1 : ℕ) : ℝ) kappa = 1 by
        rw [Nat.cast_one]
        exact min_eq_left (by linarith only [kappa_eq, alpha_mem_Ioo.1]), Real.rpow_one] at h
    have ha4 : |histJet hKinit hU (X n) T₀ 4 t y| ≤ C.C₅ ^ (5 : ℕ) * bEff ^ 4 := by
      have h := (hGr 4 (by decide) (by decide)).2.2
      rwa [show min ((4 : ℕ) : ℝ) kappa = ((4 : ℕ) : ℝ) by
        rw [Nat.cast_ofNat]
        exact min_eq_left (by linarith only [kappa_eq, alpha_mem_Ioo.1]), Real.rpow_natCast] at h
    have ha5 : |histJet hKinit hU (X n) T₀ 5 t y| ≤ C.C₅ ^ (5 : ℕ) * bEff ^ kappa := by
      have h := (hGr 5 (by decide) (by decide)).2.2
      rwa [show min ((5 : ℕ) : ℝ) kappa = kappa by
        rw [Nat.cast_ofNat]
        exact min_eq_right kappa_lt_five.le] at h
    have hFirst := Lemma01PairHistoryJets.abs_rawFirst_le
      (a := fun j z => histJet hKinit hU (X n) T₀ j t z) (y := y)
      (b := bEff) (κ := kappa) (U₁ := C.C₅ ^ 5) (U₄ := C.C₅ ^ 5) (U₅ := C.C₅ ^ 5)
      hbEffPos hbEffLe1 kappa_lt_five.le (by positivity) (by positivity) ha1 ha4 ha5
    have hSecThird := Lemma01PairHistoryJetBounds.abs_rawSecond_rawThird_le
      (a := fun j z => histJet hKinit hU (X n) T₀ j t z) (y := y)
      (b := bEff) (κ := kappa) (U := C.C₅ ^ 5)
      hbEffPos hbEffLe1 (by linarith only [kappa_eq, alpha_mem_Ioo.1]) kappa_lt_five.le hUeff
      (fun j hj₁ hj₇ => (hGr j hj₁ hj₇).2.2)
    have hRhoAbs : |histRho hKinit hU (X n) T₀ t y| ≤ (1 / cR) ^ 3 := by
      have hRhoPos : 0 < histRho hKinit hU (X n) T₀ t y :=
        pow_pos (div_pos hStarPos hHpos) 3
      rw [abs_of_pos hRhoPos, histRho]
      have hInv : Hstar hKinit hU (X n) / histH hKinit hU (X n) T₀ t y ≤ 1 / cR := by
        rw [one_div, ← inv_div]
        exact inv_anti₀ hcRPos hRatio.1
      exact pow_le_pow_left₀ (div_nonneg hStarPos.le hHpos.le) hInv 3
    have hbPowRatio : bEff ^ kappa / bStar hKinit hU (X n) ^ kappa ≤ C.Cσ ^ kappa * CR ^ (omega * kappa) := by
      have hbEq : bEff = C.Cσ * (histH hKinit hU (X n) T₀ t y / Hstar hKinit hU (X n)) ^ omega *
          bStar hKinit hU (X n) := by
        dsimp only [bEff, bStar]
        rw [Real.div_rpow hHpos.le hStarPos.le]
        field_simp [(Real.rpow_pos_of_pos hStarPos omega).ne']
      have hCσH : 0 ≤ C.Cσ * (histH hKinit hU (X n) T₀ t y / Hstar hKinit hU (X n)) ^ omega :=
        mul_nonneg (by linarith only [C.one_le_Cσ])
          (Real.rpow_nonneg (div_nonneg hHpos.le hStarPos.le) _)
      rw [hbEq, Real.mul_rpow hCσH hbPos.le,
        mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hbPos kappa).ne',
        Real.mul_rpow (by linarith only [C.one_le_Cσ])
          (Real.rpow_nonneg (div_nonneg hHpos.le hStarPos.le) _),
        ← Real.rpow_mul (div_nonneg hHpos.le hStarPos.le)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_nonneg hHpos.le hStarPos.le) hRatio.2.1
          (mul_nonneg omega_mem_Ioo.1.le (by linarith only [kappa_eq, alpha_mem_Ioo.1])))
        (Real.rpow_nonneg (by linarith only [C.one_le_Cσ]) _)
    have hbDenPos : 0 < bStar hKinit hU (X n) ^ kappa := Real.rpow_pos_of_pos hbPos _
    have hF1 : |histF1 hKinit hU (X n) T₀ t y| ≤ K1 := by
      rw [histF1, abs_div, abs_of_pos hbDenPos, abs_mul]
      calc
        |histRho hKinit hU (X n) T₀ t y| *
            |Lemma01PairHistoryJets.rawFirst (fun j => histJet hKinit hU (X n) T₀ j t) y| /
            bStar hKinit hU (X n) ^ kappa
          ≤ (1 / cR) ^ 3 * ((3 * (C.C₅ ^ (5 : ℕ)) * (C.C₅ ^ (5 : ℕ)) + C.C₅ ^ (5 : ℕ)) * bEff ^ kappa) /
              bStar hKinit hU (X n) ^ kappa :=
            div_le_div_of_nonneg_right (mul_le_mul hRhoAbs hFirst (abs_nonneg _) (by positivity)) hbDenPos.le
        _ = (3 * (C.C₅ ^ (5 : ℕ)) * (C.C₅ ^ (5 : ℕ)) + C.C₅ ^ (5 : ℕ)) * (1 / cR) ^ 3 *
              (bEff ^ kappa / bStar hKinit hU (X n) ^ kappa) := by ring
        _ ≤ K1 := by
            dsimp only [K1]
            have hPre : 0 ≤ (3 * (C.C₅ ^ (5 : ℕ)) * (C.C₅ ^ (5 : ℕ)) + C.C₅ ^ (5 : ℕ)) * (1 / cR) ^ 3 := by
              positivity
            exact (mul_le_mul_of_nonneg_left hbPowRatio hPre).trans_eq (by ring)
    have hF2 : |histF2 hKinit hU (X n) T₀ t y| ≤ K2 := by
      rw [histF2, abs_div, abs_of_pos hbDenPos, abs_mul, abs_pow]
      have hRho2 : |histRho hKinit hU (X n) T₀ t y| ^ 2 ≤ (1 / cR) ^ 6 := by
        simpa only [← pow_mul] using pow_le_pow_left₀ (abs_nonneg _) hRhoAbs 2
      calc
        |histRho hKinit hU (X n) T₀ t y| ^ 2 *
            |Lemma01PairHistoryJets.rawSecond (fun j => histJet hKinit hU (X n) T₀ j t) y| /
            bStar hKinit hU (X n) ^ kappa
          ≤ (1 / cR) ^ 6 * (28 * (C.C₅ ^ (5 : ℕ)) ^ 3 * bEff ^ kappa) / bStar hKinit hU (X n) ^ kappa :=
            div_le_div_of_nonneg_right (mul_le_mul hRho2 hSecThird.1 (abs_nonneg _) (by positivity)) hbDenPos.le
        _ = 28 * (C.C₅ ^ (5 : ℕ)) ^ 3 * (1 / cR) ^ 6 * (bEff ^ kappa / bStar hKinit hU (X n) ^ kappa) := by ring
        _ ≤ K2 := by
            dsimp only [K2]
            have hPre : 0 ≤ 28 * (C.C₅ ^ (5 : ℕ)) ^ 3 * (1 / cR) ^ 6 := by positivity
            exact (mul_le_mul_of_nonneg_left hbPowRatio hPre).trans_eq (by ring)
    have hF3 : |histF3 hKinit hU (X n) T₀ t y| ≤ K3 := by
      rw [histF3, abs_div, abs_of_pos hbDenPos, abs_mul, abs_pow]
      have hRho3 : |histRho hKinit hU (X n) T₀ t y| ^ 3 ≤ (1 / cR) ^ 9 := by
        simpa only [← pow_mul] using pow_le_pow_left₀ (abs_nonneg _) hRhoAbs 3
      calc
        |histRho hKinit hU (X n) T₀ t y| ^ 3 *
            |Lemma01PairHistoryJets.rawThird (fun j => histJet hKinit hU (X n) T₀ j t) y| /
            bStar hKinit hU (X n) ^ kappa
          ≤ (1 / cR) ^ 9 * (28 * (C.C₅ ^ (5 : ℕ)) ^ 3 * bEff ^ kappa) / bStar hKinit hU (X n) ^ kappa :=
            div_le_div_of_nonneg_right (mul_le_mul hRho3 hSecThird.2 (abs_nonneg _) (by positivity)) hbDenPos.le
        _ = 28 * (C.C₅ ^ (5 : ℕ)) ^ 3 * (1 / cR) ^ 9 * (bEff ^ kappa / bStar hKinit hU (X n) ^ kappa) := by ring
        _ ≤ K3 := by
            dsimp only [K3]
            have hPre : 0 ≤ 28 * (C.C₅ ^ (5 : ℕ)) ^ 3 * (1 / cR) ^ 9 := by positivity
            exact (mul_le_mul_of_nonneg_left hbPowRatio hPre).trans_eq (by ring)
    exact ⟨hF1, hF2, hF3⟩
  have hB1 : Lemma01PairJetCompactness.BoundedOnBoxes (fun n t y => histF1 hKinit hU (X n) T₀ t y) :=
    boundedOnBoxes_of_tail (fun n => histF1_continuous hKinit hU (X n) hT₀) fun R hR => by
      obtain ⟨N, hN⟩ := hPoint R hR
      exact ⟨N, max K1 0, le_max_right _ _, fun n hn t y ht hy =>
        (hN n hn t y ht hy).1.trans (le_max_left _ _)⟩
  have hB2 : Lemma01PairJetCompactness.BoundedOnBoxes (fun n t y => histF2 hKinit hU (X n) T₀ t y) :=
    boundedOnBoxes_of_tail (fun n => histF2_continuous hKinit hU (X n) hT₀) fun R hR => by
      obtain ⟨N, hN⟩ := hPoint R hR
      exact ⟨N, max K2 0, le_max_right _ _, fun n hn t y ht hy =>
        (hN n hn t y ht hy).2.1.trans (le_max_left _ _)⟩
  have hB3 : Lemma01PairJetCompactness.BoundedOnBoxes (fun n t y => histF3 hKinit hU (X n) T₀ t y) :=
    boundedOnBoxes_of_tail (fun n => histF3_continuous hKinit hU (X n) hT₀) fun R hR => by
      obtain ⟨N, hN⟩ := hPoint R hR
      exact ⟨N, max K3 0, le_max_right _ _, fun n hn t y ht hy =>
        (hN n hn t y ht hy).2.2.trans (le_max_left _ _)⟩
  have hB0 : Lemma01PairJetCompactness.BoundedOnBoxes (fun n t y => histF hKinit hU (X n) T₀ t y) := by
    intro R hR
    obtain ⟨B₁, hB₁, hBd₁⟩ := hB1 R hR
    refine ⟨R * B₁, mul_nonneg hR.le hB₁, fun n t y ht hy => ?_⟩
    have hDeriv : ∀ z ∈ uIcc (0 : ℝ) y,
        HasDerivWithinAt (histF hKinit hU (X n) T₀ t) (histF1 hKinit hU (X n) T₀ t z) (uIcc 0 y) z :=
      fun z _ => (histF_hasDerivAt hKinit hU (X n) hT₀ t z).1.hasDerivWithinAt
    have hZbd : ∀ z ∈ uIcc (0 : ℝ) y, ‖histF1 hKinit hU (X n) T₀ t z‖ ≤ B₁ := by
      intro z hz
      rw [Real.norm_eq_abs]
      have hZabs : |z| ≤ R := by
        rcases le_total 0 y with h0y | hy0
        · rw [uIcc_of_le h0y] at hz
          rw [abs_of_nonneg hz.1]
          exact hz.2.trans (by rwa [abs_of_nonneg h0y] at hy)
        · rw [uIcc_of_ge hy0] at hz
          rw [abs_of_nonpos hz.2]
          exact (neg_le_neg hz.1).trans (by rwa [abs_of_nonpos hy0] at hy)
      exact hBd₁ n t z ht hZabs
    have hMVT := (convex_uIcc (𝕜 := ℝ) 0 y).norm_image_sub_le_of_norm_hasDerivWithin_le
      hDeriv hZbd left_mem_uIcc right_mem_uIcc
    have hZero : histF hKinit hU (X n) T₀ t 0 = 0 := by
      simp only [histF, histJet, rescaledLabel, mul_zero, add_zero, sub_self, zero_div]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hZero, sub_zero, sub_zero] at hMVT
    exact hMVT.trans (mul_le_mul_of_nonneg_left hy hB₁ |>.trans_eq (mul_comm _ _))
  exact ⟨hB1, hB2, hB3, hB0⟩

private noncomputable def histRateF {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (T₀ u y : ℝ) : ℝ :=
  let τ := physTime hKinit hU X T₀ u
  let H₁ := histH1 hKinit hU X T₀ u
  let Hy := histH hKinit hU X T₀ u y
  let θ₀ := tension 1 1 X.S.h X.S.u X.S.π τ / H₁
  let θy := tension 1 1 X.S.h X.S.u X.S.π τ / Hy
  let e0 := rawClosure X.S 0 τ (uStar hKinit hU X)
  let ey := rawClosure X.S 0 τ (rescaledLabel hKinit hU X y)
  let Py := Lemma01Material.remainder θy
    ey (rawClosure X.S 1 τ (rescaledLabel hKinit hU X y))
    (rawClosure X.S 2 τ (rescaledLabel hKinit hU X y))
    (rawClosure X.S 3 τ (rescaledLabel hKinit hU X y))
    (histJet hKinit hU X T₀ 1 u y) (histJet hKinit hU X T₀ 2 u y) (histJet hKinit hU X T₀ 3 u y)
  let P0 := Lemma01Material.remainder θ₀
    e0 (rawClosure X.S 1 τ (uStar hKinit hU X))
    (rawClosure X.S 2 τ (uStar hKinit hU X))
    (rawClosure X.S 3 τ (uStar hKinit hU X))
    (histJet hKinit hU X T₀ 1 u 0) (histJet hKinit hU X T₀ 2 u 0) (histJet hKinit hU X T₀ 3 u 0)
  let Ey := rawClosure X.S 4 τ (rescaledLabel hKinit hU X y)
  let E0 := rawClosure X.S 4 τ (uStar hKinit hU X)
  let ay := histJet hKinit hU X T₀ 4 u y
  let a0 := histJet hKinit hU X T₀ 4 u 0
  ((H₁ / Hy) * ((11 - 10 * θy + 11 * ey) * ay + Py + Ey) -
    ((11 - 10 * θ₀ + 11 * e0) * a0 + P0 + E0)) / bStar hKinit hU X ^ kappa

private theorem histRateF_continuous {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    Continuous (fun p : ℝ × ℝ => histRateF hKinit hU X T₀ p.1 p.2) := by
  have hTcont : Continuous (fun p : ℝ × ℝ => tension 1 1 X.S.h X.S.u X.S.π (physTime hKinit hU X T₀ p.1)) :=
    (continuousOn_iff_continuous_domRestrict.mp X.S.hTensionCont).comp
      (((physTime_continuous hKinit hU X T₀).comp continuous_fst).subtype_mk
        (fun p => physTime_mem_tEnd hKinit hU X hT₀ p.1))
  have hH₁c : Continuous (fun p : ℝ × ℝ => histH1 hKinit hU X T₀ p.1) := by
    have hComp := (histH_continuous hKinit hU X hT₀).comp
      (Continuous.prodMk continuous_fst continuous_const : Continuous fun p : ℝ × ℝ => (p.1, (0 : ℝ)))
    rw [Function.comp_def] at hComp
    simpa only [histH1, rawH1Clock, H6, histH, rescaledLabel, mul_zero, add_zero, physTime, rawPhysTime]
      using hComp
  have hHyc : Continuous (fun p : ℝ × ℝ => histH hKinit hU X T₀ p.1 p.2) :=
    histH_continuous hKinit hU X hT₀
  have hH₁ne (p : ℝ × ℝ) : histH1 hKinit hU X T₀ p.1 ≠ 0 :=
    (rawHeight_pos X.S (physTime_mem_tEnd hKinit hU X hT₀ p.1) (uStar hKinit hU X)).ne'
  have hHyne (p : ℝ × ℝ) : histH hKinit hU X T₀ p.1 p.2 ≠ 0 :=
    (rawHeight_pos X.S (physTime_mem_tEnd hKinit hU X hT₀ p.1) (rescaledLabel hKinit hU X p.2)).ne'
  have hθ₀c := hTcont.div hH₁c hH₁ne
  have hθyc := hTcont.div hHyc hHyne
  have hEc (i : ℕ) (hi : i ≤ 4) : Continuous (fun p : ℝ × ℝ =>
      rawClosure X.S i (physTime hKinit hU X T₀ p.1) (rescaledLabel hKinit hU X p.2)) :=
    continuous_comp_timeSpace X.S (α := ℝ × ℝ) (jointSpatialJets_rawClosure X.S (by omega)).continuous
      ((physTime_continuous hKinit hU X T₀).comp continuous_fst)
      (fun p => physTime_mem_tEnd hKinit hU X hT₀ p.1)
      (continuous_const.add (continuous_const.mul continuous_snd))
  have hE0c (i : ℕ) (hi : i ≤ 4) : Continuous (fun p : ℝ × ℝ =>
      rawClosure X.S i (physTime hKinit hU X T₀ p.1) (uStar hKinit hU X)) := by
    have hComp := (hEc i hi).comp
      (Continuous.prodMk continuous_fst continuous_const : Continuous fun p : ℝ × ℝ => (p.1, (0 : ℝ)))
    rw [Function.comp_def] at hComp
    simpa only [rescaledLabel, mul_zero, add_zero] using hComp
  have hJc (j : ℕ) (hj : j ≤ 4) : Continuous (fun p : ℝ × ℝ =>
      histJet hKinit hU X T₀ j p.1 p.2) :=
    histJet_continuous hKinit hU X hT₀ (by omega)
  have hJ0c (j : ℕ) (hj : j ≤ 4) : Continuous (fun p : ℝ × ℝ =>
      histJet hKinit hU X T₀ j p.1 0) :=
    (hJc j hj).comp
      (Continuous.prodMk continuous_fst continuous_const : Continuous fun p : ℝ × ℝ => (p.1, (0 : ℝ)))
  unfold histRateF
  have hPyCont : Continuous (fun p : ℝ × ℝ =>
      Lemma01Material.remainder
        (tension 1 1 X.S.h X.S.u X.S.π (physTime hKinit hU X T₀ p.1) / histH hKinit hU X T₀ p.1 p.2)
        (rawClosure X.S 0 (physTime hKinit hU X T₀ p.1) (rescaledLabel hKinit hU X p.2))
        (rawClosure X.S 1 (physTime hKinit hU X T₀ p.1) (rescaledLabel hKinit hU X p.2))
        (rawClosure X.S 2 (physTime hKinit hU X T₀ p.1) (rescaledLabel hKinit hU X p.2))
        (rawClosure X.S 3 (physTime hKinit hU X T₀ p.1) (rescaledLabel hKinit hU X p.2))
        (histJet hKinit hU X T₀ 1 p.1 p.2) (histJet hKinit hU X T₀ 2 p.1 p.2)
        (histJet hKinit hU X T₀ 3 p.1 p.2)) := by
    have he0 := hEc 0 (by decide)
    have he1 := hEc 1 (by decide)
    have he2 := hEc 2 (by decide)
    have he3 := hEc 3 (by decide)
    have hj1 := hJc 1 (by decide)
    have hj2 := hJc 2 (by decide)
    have hj3 := hJc 3 (by decide)
    clear hEc hJc hE0c hJ0c
    simp only [Lemma01Material.remainder]
    fun_prop
  have hP0Cont : Continuous (fun p : ℝ × ℝ =>
      Lemma01Material.remainder
        (tension 1 1 X.S.h X.S.u X.S.π (physTime hKinit hU X T₀ p.1) / histH1 hKinit hU X T₀ p.1)
        (rawClosure X.S 0 (physTime hKinit hU X T₀ p.1) (uStar hKinit hU X))
        (rawClosure X.S 1 (physTime hKinit hU X T₀ p.1) (uStar hKinit hU X))
        (rawClosure X.S 2 (physTime hKinit hU X T₀ p.1) (uStar hKinit hU X))
        (rawClosure X.S 3 (physTime hKinit hU X T₀ p.1) (uStar hKinit hU X))
        (histJet hKinit hU X T₀ 1 p.1 0) (histJet hKinit hU X T₀ 2 p.1 0)
        (histJet hKinit hU X T₀ 3 p.1 0)) := by
    have he00 := hE0c 0 (by decide)
    have he01 := hE0c 1 (by decide)
    have he02 := hE0c 2 (by decide)
    have he03 := hE0c 3 (by decide)
    have hj01 := hJ0c 1 (by decide)
    have hj02 := hJ0c 2 (by decide)
    have hj03 := hJ0c 3 (by decide)
    clear hEc hJc hE0c hJ0c
    simp only [Lemma01Material.remainder]
    fun_prop
  exact ((((hH₁c.div hHyc hHyne).mul
    ((((((continuous_const.sub (continuous_const.mul hθyc)).add
      (continuous_const.mul (hEc 0 (by decide)))).mul (hJc 4 (by decide))).add hPyCont).add
      (hEc 4 (by decide))))).sub
    (((((continuous_const.sub (continuous_const.mul hθ₀c)).add
      (continuous_const.mul (hE0c 0 (by decide)))).mul (hJ0c 4 (by decide))).add hP0Cont).add
      (hE0c 4 (by decide))))).div_const _

private theorem rawHistF_hasDerivWithinAt {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀)
    {u y : ℝ} (hu : u ∈ Icc (pastTime hKinit hU X T₀) 0) :
    HasDerivWithinAt (fun v => rawHistF hKinit hU X v y)
      (histRateF hKinit hU X T₀ u y) (Icc (pastTime hKinit hU X T₀) 0) u := by
  have heSpec := clockIso_spec hKinit hU X
  have haSpec := pastTime_spec hKinit hU X hT₀
  have hT6 : 6 * TPhys X ≤ X.S.tEnd := by rw [TPhys]; linarith only [X.htStar.2]
  have hJetComp (z : ℝ) : HasDerivWithinAt
      (fun v => rawJet X.S 4 (rawPhysTime hKinit hU X v) z)
      (rawH1Clock hKinit hU X u *
        (6 * rawMaterialRate X.S 4 (rawPhysTime hKinit hU X u) z))
      (Icc (pastTime hKinit hU X T₀) 0) u := by
    have h6D : ∀ τ ∈ Icc 0 (TPhys X),
        HasDerivWithinAt (fun s => rawJet X.S 4 (6 * s) z)
          (6 * rawMaterialRate X.S 4 (6 * τ) z) (Icc 0 (TPhys X)) τ :=
      fun τ hτ => hasDerivWithinAt_comp_scale6 le_rfl hT6
        (fun s hs => hasDerivWithinAt_rawJet_material X.S (j := 4) (by decide) le_rfl s hs z) τ hτ
    have hC := Lemma01PairClockConstruction.hasDerivWithinAt_comp_firstLabelClock
      heSpec.1 haSpec.2.1 heSpec.2.2.2 h6D u hu
    refine hC.congr_deriv ?_
    dsimp only [rawH1Clock, H6, rawPhysTime]
    ring
  have hSub := ((hJetComp (rescaledLabel hKinit hU X y)).sub (hJetComp (uStar hKinit hU X))).div_const
    (bStar hKinit hU X ^ kappa)
  refine hSub.congr_deriv ?_
  have hHt : Lemma01PairCompactness.historyTime (pastTime hKinit hU X T₀) u = u :=
    Lemma01PairCompactness.historyTime_eq_on hu
  have htMem : rawPhysTime hKinit hU X u ∈ Icc 0 X.S.tEnd :=
    ⟨(rawPhysTime_mem_Icc hKinit hU X hT₀ hu).1,
     (rawPhysTime_mem_Icc hKinit hU X hT₀ hu).2.trans X.htStar.2⟩
  have hH₁ne : rawHeight X.S (rawPhysTime hKinit hU X u) (uStar hKinit hU X) ≠ 0 :=
    (rawHeight_pos X.S htMem (uStar hKinit hU X)).ne'
  have hAlg (a b c d e : ℝ) (ha : a ≠ 0) :
      (a * (6 * (b / (6 * c))) - a * (6 * (d / (6 * a)))) / e = (a / c * b - d) / e := by
    field_simp [ha]
  dsimp only [histRateF, histH1, histH, histJet, rawH1Clock, H6, physTime]
  rw [hHt]
  dsimp only [rawPhysTime] at hH₁ne ⊢
  simp only [rescaledLabel, mul_zero, add_zero, rawMaterialRate, Lemma01ExteriorMaterial.materialJet,
    rawClosure, Function.iterate_zero, id_eq]
  exact hAlg _ _ _ _ _ hH₁ne

private theorem histF_timeEquicontinuous {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    {X : ℕ → ContactItem Kinit U C} (hε : Tendsto (fun n => (X n).S.ε) atTop (𝓝 0))
    {T₀ : ℝ} (hT₀ : 0 < T₀)
    (hB0 : Lemma01PairJetCompactness.BoundedOnBoxes (fun n t y => histF hKinit hU (X n) T₀ t y)) :
    Lemma01PairJetCompactness.TimeEquicontinuousOnBoxes
      (fun n t y => histF hKinit hU (X n) T₀ t y) := by
  have hEq : (fun n t y => histF hKinit hU (X n) T₀ t y) =
      fun n t y => rawHistF hKinit hU (X n)
        (Lemma01PairCompactness.historyTime (pastTime hKinit hU (X n) T₀) t) y := by
    funext n t y
    exact histF_eq_rawHistF hKinit hU (X n) T₀ t y
  rw [hEq]
  refine Lemma01PairJetCompactness.timeEquicontinuousOnBoxes_of_historyDeriv
    (a := fun n => pastTime hKinit hU (X n) T₀)
    (f := fun n u y => rawHistF hKinit hU (X n) u y)
    (f' := fun n u y => histRateF hKinit hU (X n) T₀ u y)
    (fun n => (pastTime_spec hKinit hU (X n) hT₀).1.2.le)
    (fun n u y hu => rawHistF_hasDerivWithinAt hKinit hU (X n) hT₀ hu) ?_
  intro R hR
  obtain ⟨B₀, hB₀_nonneg, hB₀⟩ := hB0 (max R T₀) (lt_max_of_lt_left hR)
  have hbTend : Tendsto (fun n => bStar hKinit hU (X n)) atTop (𝓝 0) := by
    have hTop : Tendsto (fun n => (X n).S.ε * max 1 C.Hout ^ omega) atTop (𝓝 0) := by
      simpa only [zero_mul] using hε.mul_const (max 1 C.Hout ^ omega)
    exact squeeze_zero (fun n => (bStar_pos hKinit hU (X n)).le)
      (fun n => bStar_le_scale hKinit hU (X n)) hTop
  have hProd : Tendsto (fun n => heightRelConst T₀ C * bStar hKinit hU (X n) * R) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using ((hbTend.const_mul (heightRelConst T₀ C)).mul_const R)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hProd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let cR := (1 / 2 : ℝ) * Real.exp (-(3 * T₀))
  let CR := (3 / 2 : ℝ) * Real.exp (3 * T₀)
  have hcRPos : 0 < cR := by positivity
  have hCR_ge1 : 1 ≤ CR := by
    have : 1 ≤ Real.exp (3 * T₀) := Real.one_le_exp (by linarith)
    dsimp only [CR]
    linarith
  let scaleC := C.Cσ * CR ^ omega
  have hScaleC_ge1 : 1 ≤ scaleC :=
    one_le_mul_of_one_le_of_one_le C.one_le_Cσ (Real.one_le_rpow hCR_ge1 omega_mem_Ioo.1.le)
  let UR := max 1 (C.C₅ ^ (5 : ℕ) * scaleC ^ (4 : ℕ))
  let ER := max 1 (C.Ce * scaleC ^ (4 : ℕ))
  have hUR_ge1 : 1 ≤ UR := le_max_left _ _
  have hER_ge1 : 1 ≤ ER := le_max_left _ _
  let remC := (Lemma01PairLowerJets.exists_remainderDerivative_bounds (U := UR) hUR_ge1).choose
  have hRemSpec := (Lemma01PairLowerJets.exists_remainderDerivative_bounds (U := UR) hUR_ge1).choose_spec
  let A_tail :=
    54 * B₀ +
    ((54 * heightRelConst T₀ C * R + 15 * 2 * heightRelConst T₀ C * R +
      11 * (C.Ce * C.Cσ * CR ^ omega / cR ^ 3 * R)) *
      U 4 * Real.exp (3 * T₀) ^ (4 * omega)) +
    (remC * ((5 / 2 : ℝ) + ER) * Real.exp (3 * T₀) * R / cR ^ 4) +
    3 * C.Ce * scaleC ^ kappa
  have hA_nonneg : 0 ≤ A_tail := by
    have := hRemSpec.1
    have := hU 4 (by decide)
    have := heightRelConst_pos T₀ C
    have := C.Ce_nonneg
    have := C.one_le_Cσ
    have := hcRPos
    have := hScaleC_ge1
    positivity
  refine exists_all_of_finite_and_tail (N := N)
    (P := fun n M => ∀ u y : ℝ, u ∈ Icc (pastTime hKinit hU (X n) T₀) 0 → |y| ≤ R →
      |histRateF hKinit hU (X n) T₀ u y| ≤ M)
    (fun n => by
      let Kn := Icc (pastTime hKinit hU (X n) T₀) 0 ×ˢ Icc (-R) R
      have hKn : IsCompact Kn := isCompact_Icc.prod isCompact_Icc
      obtain ⟨M₀, hM₀⟩ := hKn.exists_bound_of_continuousOn
        (histRateF_continuous hKinit hU (X n) hT₀).continuousOn
      refine ⟨max M₀ 0, le_max_right _ _, fun u y hu hy => ?_⟩
      simpa only [Real.norm_eq_abs] using (hM₀ (u, y) ⟨hu, abs_le.mp hy⟩).trans (le_max_left _ _))
    (fun _ _ _ hMM h u y hu hy => (h u y hu hy).trans hMM)
    hA_nonneg
    (fun n hn u y hu hy => ?_)
  have huAbs : |u| ≤ max R T₀ := by
    have ha := pastTime_spec hKinit hU (X n) hT₀
    have hu1 : -T₀ ≤ u := ha.1.1.trans hu.1
    have hu2 : u ≤ 0 := hu.2
    exact (abs_le.mpr ⟨hu1, by linarith⟩).trans (le_max_right _ _)
  have hTau : physTime hKinit hU (X n) T₀ u ∈ Icc 0 (X n).S.tEnd :=
    physTime_mem_tEnd hKinit hU (X n) hT₀ u
  have hbPos : 0 < bStar hKinit hU (X n) := bStar_pos hKinit hU (X n)
  have hbLe1 : bStar hKinit hU (X n) ≤ 1 := bStar_le_one hKinit hU (X n)
  have hbKpos : 0 < bStar hKinit hU (X n) ^ kappa := Real.rpow_pos_of_pos hbPos kappa
  have hStarPos : 0 < Hstar hKinit hU (X n) := Hstar_pos hKinit hU (X n)
  let τ := physTime hKinit hU (X n) T₀ u
  let H₁ := histH1 hKinit hU (X n) T₀ u
  let Hy := histH hKinit hU (X n) T₀ u y
  have hH₁pos : 0 < H₁ := rawHeight_pos (X n).S hTau (uStar hKinit hU (X n))
  have hHypos : 0 < Hy := rawHeight_pos (X n).S hTau (rescaledLabel hKinit hU (X n) y)
  have hArcBox : ∀ z ∈ uIcc (uStar hKinit hU (X n)) (rescaledLabel hKinit hU (X n) y),
      ∃ y' : ℝ, |y'| ≤ R ∧ z = rescaledLabel hKinit hU (X n) y' := by
    intro z hz
    refine ⟨(z - uStar hKinit hU (X n)) / Hstar hKinit hU (X n) ^ 3, ?_, ?_⟩
    · have hDiff : |z - uStar hKinit hU (X n)| ≤ |rescaledLabel hKinit hU (X n) y - uStar hKinit hU (X n)| := by
        rcases le_total (uStar hKinit hU (X n)) (rescaledLabel hKinit hU (X n) y) with h | h
        · rw [uIcc_of_le h] at hz
          rw [abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_nonneg (sub_nonneg.mpr h)]
          linarith only [hz.2]
        · rw [uIcc_of_ge h] at hz
          rw [abs_of_nonpos (sub_nonpos.mpr hz.2), abs_of_nonpos (sub_nonpos.mpr h)]
          linarith only [hz.1]
      have hEqL : |rescaledLabel hKinit hU (X n) y - uStar hKinit hU (X n)| =
          Hstar hKinit hU (X n) ^ 3 * |y| := by
        rw [rescaledLabel, add_sub_cancel_left, abs_mul, abs_of_pos (pow_pos hStarPos 3)]
      rw [abs_div, abs_of_pos (pow_pos hStarPos 3)]
      calc
        |z - uStar hKinit hU (X n)| / Hstar hKinit hU (X n) ^ 3
          ≤ (Hstar hKinit hU (X n) ^ 3 * |y|) / Hstar hKinit hU (X n) ^ 3 :=
            div_le_div_of_nonneg_right (hDiff.trans_eq hEqL) (pow_pos hStarPos 3).le
        _ = |y| := by field_simp [(pow_pos hStarPos 3).ne']
        _ ≤ R := hy
    · dsimp only [rescaledLabel]
      field_simp [(pow_pos hStarPos 3).ne']
      ring
  have hRatY := histH_tail_ratio_bounds hKinit hU (X n) hT₀ hR.le (hN n hn).le u hy
  have hH₁overHy : H₁ / Hy ≤ 2 := by
    have hAbs : |H₁ / Hy - 1| ≤ 2 * heightRelConst T₀ C * bStar hKinit hU (X n) * |y| := hRatY.2.2
    have hLe1 : |H₁ / Hy - 1| ≤ 1 := hAbs.trans (by
      calc
        2 * heightRelConst T₀ C * bStar hKinit hU (X n) * |y|
          ≤ 2 * heightRelConst T₀ C * bStar hKinit hU (X n) * R :=
            mul_le_mul_of_nonneg_left hy
              (mul_nonneg (mul_nonneg (by norm_num) (heightRelConst_pos T₀ C).le) hbPos.le)
        _ = 2 * (heightRelConst T₀ C * bStar hKinit hU (X n) * R) := by ring
        _ ≤ 2 * (1 / 2) := by linarith only [(hN n hn).le]
        _ = 1 := by norm_num)
    linarith only [(abs_le.mp hLe1).2]
  have hH₁HyNonneg : 0 ≤ H₁ / Hy := div_nonneg hH₁pos.le hHypos.le
  let θ₀ := tension 1 1 (X n).S.h (X n).S.u (X n).S.π τ / H₁
  let θy := tension 1 1 (X n).S.h (X n).S.u (X n).S.π τ / Hy
  let e0 := rawClosure (X n).S 0 τ (uStar hKinit hU (X n))
  let ey := rawClosure (X n).S 0 τ (rescaledLabel hKinit hU (X n) y)
  have hθ₀B : |θ₀| ≤ 3 / 2 := by
    have h := (X n).S.tension_ratio τ hTau (uStar hKinit hU (X n))
    change 0 < θ₀ ∧ θ₀ < 3 / 2 at h
    rw [abs_of_pos h.1]; exact h.2.le
  have hθyB : |θy| ≤ 3 / 2 := by
    have h := (X n).S.tension_ratio τ hTau (rescaledLabel hKinit hU (X n) y)
    change 0 < θy ∧ θy < 3 / 2 at h
    rw [abs_of_pos h.1]; exact h.2.le
  have he0B : |e0| ≤ 1 / 400 := by
    simpa only [e0, rawClosure, Function.iterate_zero, id_eq, rawErrorRatio, rawHeight, labelHeight] using
      (X n).S.error_small τ hTau (uStar hKinit hU (X n))
  have heyB : |ey| ≤ 1 / 400 := by
    simpa only [ey, rawClosure, Function.iterate_zero, id_eq, rawErrorRatio, rawHeight, labelHeight] using
      (X n).S.error_small τ hTau (rescaledLabel hKinit hU (X n) y)
  have hcyB : |11 - 10 * θy + 11 * ey| ≤ 27 := by
    have hθ := abs_le.mp hθyB
    have he := abs_le.mp heyB
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hzBounds : ∀ z ∈ uIcc (uStar hKinit hU (X n)) (rescaledLabel hKinit hU (X n) y),
      cR * Hstar hKinit hU (X n) ≤ rawHeight (X n).S τ z ∧
      rawHeight (X n).S τ z ≤ CR * Hstar hKinit hU (X n) ∧
      C.Cσ * (X n).S.ε * rawHeight (X n).S τ z ^ omega ≤ scaleC * bStar hKinit hU (X n) ∧
      (∀ j ∈ Icc (1 : ℕ) 4, |rawJet (X n).S j τ z| ≤ UR * bStar hKinit hU (X n) ^ j) ∧
      (∀ i ≤ 4, |rawClosure (X n).S i τ z| ≤ ER * bStar hKinit hU (X n) ^ i) := by
    intro z hz
    obtain ⟨y', hy', rfl⟩ := hArcBox z hz
    have hRz := histH_tail_ratio_bounds hKinit hU (X n) hT₀ hR.le (hN n hn).le u hy'
    have hHlo : cR * Hstar hKinit hU (X n) ≤ rawHeight (X n).S τ (rescaledLabel hKinit hU (X n) y') :=
      (le_div_iff₀ hStarPos).mp hRz.1
    have hHhi : rawHeight (X n).S τ (rescaledLabel hKinit hU (X n) y') ≤ CR * Hstar hKinit hU (X n) :=
      (div_le_iff₀ hStarPos).mp hRz.2.1
    have hbEffBd : C.Cσ * (X n).S.ε * rawHeight (X n).S τ (rescaledLabel hKinit hU (X n) y') ^ omega ≤
        scaleC * bStar hKinit hU (X n) := by
      have hHzPos := rawHeight_pos (X n).S hTau (rescaledLabel hKinit hU (X n) y')
      have hPow := Real.rpow_le_rpow hHzPos.le hHhi omega_mem_Ioo.1.le
      rw [Real.mul_rpow (by positivity) hStarPos.le] at hPow
      calc
        C.Cσ * (X n).S.ε * rawHeight (X n).S τ (rescaledLabel hKinit hU (X n) y') ^ omega
          ≤ C.Cσ * (X n).S.ε * (CR ^ omega * Hstar hKinit hU (X n) ^ omega) :=
            mul_le_mul_of_nonneg_left hPow (mul_nonneg (by linarith only [C.one_le_Cσ]) (X n).S.hε.le)
        _ = scaleC * bStar hKinit hU (X n) := by dsimp only [scaleC, bStar]; ring
    have hJ : ∀ j ∈ Icc (1 : ℕ) 4,
        |rawJet (X n).S j τ (rescaledLabel hKinit hU (X n) y')| ≤ UR * bStar hKinit hU (X n) ^ j := by
      intro j hj
      have hGr := graded_jet_eff (X n) hTau (rescaledLabel hKinit hU (X n) y') hj.1 (hj.2.trans (by decide))
      have hMinJ : min (j : ℝ) kappa = (j : ℝ) := by
        apply min_eq_left
        have : (j : ℝ) ≤ 4 := by exact_mod_cast hj.2
        linarith only [this, kappa_eq, alpha_mem_Ioo.1]
      have hbEffPos := hGr.1
      have h1 := hGr.2.2
      rw [hMinJ, Real.rpow_natCast] at h1
      have hPow := pow_le_pow_left₀ hbEffPos.le hbEffBd j
      have hScalePow : scaleC ^ j ≤ scaleC ^ (4 : ℕ) := pow_le_pow_right₀ hScaleC_ge1 hj.2
      calc
        |rawJet (X n).S j τ (rescaledLabel hKinit hU (X n) y')|
          ≤ C.C₅ ^ (5 : ℕ) * (scaleC ^ j * bStar hKinit hU (X n) ^ j) :=
            h1.trans (mul_le_mul_of_nonneg_left (hPow.trans_eq (mul_pow _ _ _))
              (pow_nonneg (by linarith only [C.one_le_C₅]) 5))
        _ ≤ C.C₅ ^ (5 : ℕ) * (scaleC ^ (4 : ℕ) * bStar hKinit hU (X n) ^ j) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hScalePow (pow_nonneg hbPos.le j))
              (pow_nonneg (by linarith only [C.one_le_C₅]) 5)
        _ = (C.C₅ ^ (5 : ℕ) * scaleC ^ (4 : ℕ)) * bStar hKinit hU (X n) ^ j := by ring
        _ ≤ UR * bStar hKinit hU (X n) ^ j :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hbPos.le j)
    have hE : ∀ i ≤ 4, |rawClosure (X n).S i τ (rescaledLabel hKinit hU (X n) y')| ≤
        ER * bStar hKinit hU (X n) ^ i := by
      intro i hi
      have hClo := (X n).S.closure_jets τ hTau (rescaledLabel hKinit hU (X n) y') i hi
      change |rawClosure (X n).S i τ (rescaledLabel hKinit hU (X n) y')| ≤
          C.Ce * envelope (C.Cσ * (X n).S.ε) omega
            (rawHeight (X n).S τ (rescaledLabel hKinit hU (X n) y')) ^ min (2 + (i : ℝ)) kappa at hClo
      have hGr1 := graded_jet_eff (X n) hTau (rescaledLabel hKinit hU (X n) y') (j := 1) (by decide) (by decide)
      let bEff := C.Cσ * (X n).S.ε * rawHeight (X n).S τ (rescaledLabel hKinit hU (X n) y') ^ omega
      have hbEffPos : 0 < bEff := hGr1.1
      have hbEffLe1 : bEff ≤ 1 := hGr1.2.1
      have hHzPos := rawHeight_pos (X n).S hTau (rescaledLabel hKinit hU (X n) y')
      have hw := envelope_le_scale (mul_nonneg (by linarith only [C.one_le_Cσ]) (X n).S.hε.le) hHzPos
      have hwNonneg : 0 ≤ envelope (C.Cσ * (X n).S.ε) omega
          (rawHeight (X n).S τ (rescaledLabel hKinit hU (X n) y')) := by
        unfold envelope
        exact mul_nonneg (mul_nonneg (by linarith only [C.one_le_Cσ]) (X n).S.hε.le)
          (Real.rpow_nonneg (le_min zero_le_one hHzPos.le) _)
      have hiLeMin : (i : ℝ) ≤ min (2 + (i : ℝ)) kappa := by
        apply le_min (by linarith)
        have : (i : ℝ) ≤ 4 := by exact_mod_cast hi
        linarith only [this, kappa_eq, alpha_mem_Ioo.1]
      have hPow1 := Real.rpow_le_rpow hwNonneg
        (show envelope (C.Cσ * (X n).S.ε) omega
            (rawHeight (X n).S τ (rescaledLabel hKinit hU (X n) y')) ≤ bEff from
          by simpa only [bEff] using hw)
        ((Nat.cast_nonneg i).trans hiLeMin)
      have hPow2 := Real.rpow_le_rpow_of_exponent_ge' hbEffPos.le hbEffLe1 (Nat.cast_nonneg i) hiLeMin
      rw [Real.rpow_natCast] at hPow2
      have hPow3 := (pow_le_pow_left₀ hbEffPos.le hbEffBd i).trans_eq (mul_pow scaleC (bStar hKinit hU (X n)) i)
      have hScalePow : scaleC ^ i ≤ scaleC ^ (4 : ℕ) := pow_le_pow_right₀ hScaleC_ge1 hi
      calc
        |rawClosure (X n).S i τ (rescaledLabel hKinit hU (X n) y')|
          ≤ C.Ce * bEff ^ min (2 + (i : ℝ)) kappa :=
            hClo.trans (mul_le_mul_of_nonneg_left hPow1 C.Ce_nonneg)
        _ ≤ C.Ce * bEff ^ i := mul_le_mul_of_nonneg_left hPow2 C.Ce_nonneg
        _ ≤ C.Ce * (scaleC ^ i * bStar hKinit hU (X n) ^ i) :=
            mul_le_mul_of_nonneg_left hPow3 C.Ce_nonneg
        _ ≤ C.Ce * (scaleC ^ (4 : ℕ) * bStar hKinit hU (X n) ^ i) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hScalePow (pow_nonneg hbPos.le i)) C.Ce_nonneg
        _ = (C.Ce * scaleC ^ (4 : ℕ)) * bStar hKinit hU (X n) ^ i := by ring
        _ ≤ ER * bStar hKinit hU (X n) ^ i :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hbPos.le i)
    exact ⟨hHlo, hHhi, hbEffBd, hJ, hE⟩
  -- Term 1
  have hTerm1 : |H₁ / Hy * (11 - 10 * θy + 11 * ey) *
      (histJet hKinit hU (X n) T₀ 4 u y - histJet hKinit hU (X n) T₀ 4 u 0) /
      bStar hKinit hU (X n) ^ kappa| ≤ 54 * B₀ := by
    have hFbd : |histF hKinit hU (X n) T₀ u y| ≤ B₀ := hB₀ n u y huAbs (hy.trans (le_max_left _ _))
    have hEq1 : H₁ / Hy * (11 - 10 * θy + 11 * ey) *
        (histJet hKinit hU (X n) T₀ 4 u y - histJet hKinit hU (X n) T₀ 4 u 0) /
        bStar hKinit hU (X n) ^ kappa =
        (H₁ / Hy) * (11 - 10 * θy + 11 * ey) * histF hKinit hU (X n) T₀ u y := by
      dsimp only [histF, histJet, rescaledLabel, mul_zero, add_zero]
      ring
    rw [hEq1, abs_mul, abs_mul, abs_of_nonneg hH₁HyNonneg]
    calc
      H₁ / Hy * |11 - 10 * θy + 11 * ey| * |histF hKinit hU (X n) T₀ u y|
        ≤ 2 * 27 * B₀ := by gcongr
      _ = 54 * B₀ := by ring
  -- Term 2
  have heDiff : |ey - e0| ≤ (C.Ce * C.Cσ * CR ^ omega / cR ^ 3 * R) * bStar hKinit hU (X n) := by
    have hDeriv : ∀ z ∈ uIcc (uStar hKinit hU (X n)) (rescaledLabel hKinit hU (X n) y),
        HasDerivWithinAt (rawClosure (X n).S 0 τ)
          (rawClosure (X n).S 1 τ z / rawHeight (X n).S τ z ^ 3)
          (uIcc (uStar hKinit hU (X n)) (rescaledLabel hKinit hU (X n) y)) z :=
      fun z _ => (hasDerivAt_rawClosure (X n).S hTau (i := 0) (by decide) z).hasDerivWithinAt
    have hBd : ∀ z ∈ uIcc (uStar hKinit hU (X n)) (rescaledLabel hKinit hU (X n) y),
        ‖rawClosure (X n).S 1 τ z / rawHeight (X n).S τ z ^ 3‖ ≤
          C.Ce * scaleC * bStar hKinit hU (X n) / (cR * Hstar hKinit hU (X n)) ^ 3 := by
      intro z hz
      have hZ := hzBounds z hz
      have hHzPos := rawHeight_pos (X n).S hTau z
      have hClo1 := (X n).S.closure_jets τ hTau z 1 (by decide)
      change |rawClosure (X n).S 1 τ z| ≤
          C.Ce * envelope (C.Cσ * (X n).S.ε) omega (rawHeight (X n).S τ z) ^ min (2 + ((1 : ℕ) : ℝ)) kappa at hClo1
      have hGr1 := graded_jet_eff (X n) hTau z (j := 1) (by decide) (by decide)
      have hw := envelope_le_scale (mul_nonneg (by linarith only [C.one_le_Cσ]) (X n).S.hε.le) hHzPos
      have hwNonneg : 0 ≤ envelope (C.Cσ * (X n).S.ε) omega (rawHeight (X n).S τ z) := by
        unfold envelope
        exact mul_nonneg (mul_nonneg (by linarith only [C.one_le_Cσ]) (X n).S.hε.le)
          (Real.rpow_nonneg (le_min zero_le_one hHzPos.le) _)
      let bEff1 := C.Cσ * (X n).S.ε * rawHeight (X n).S τ z ^ omega
      have hPow1 := Real.rpow_le_rpow hwNonneg
        (show envelope (C.Cσ * (X n).S.ε) omega (rawHeight (X n).S τ z) ≤ bEff1 from
          by simpa only [bEff1] using hw)
        (show (0 : ℝ) ≤ min (2 + ((1 : ℕ) : ℝ)) kappa from
          le_min (by norm_num) (by linarith only [kappa_eq, alpha_mem_Ioo.1]))
      have hPow2 := Real.rpow_le_rpow_of_exponent_ge' hGr1.1.le hGr1.2.1 (by norm_num : (0 : ℝ) ≤ 1)
        (show (1 : ℝ) ≤ min (2 + ((1 : ℕ) : ℝ)) kappa from
          le_min (by norm_num) (by linarith only [kappa_eq, alpha_mem_Ioo.1]))
      rw [Real.rpow_one] at hPow2
      have hC1 : |rawClosure (X n).S 1 τ z| ≤ C.Ce * (scaleC * bStar hKinit hU (X n)) :=
        hClo1.trans ((mul_le_mul_of_nonneg_left (hPow1.trans hPow2) C.Ce_nonneg).trans
          (mul_le_mul_of_nonneg_left hZ.2.2.1 C.Ce_nonneg))
      have hH3 : (cR * Hstar hKinit hU (X n)) ^ 3 ≤ rawHeight (X n).S τ z ^ 3 :=
        pow_le_pow_left₀ (mul_nonneg hcRPos.le hStarPos.le) hZ.1 3
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hHzPos 3)]
      have hC1Pos : 0 ≤ C.Ce * (scaleC * bStar hKinit hU (X n)) :=
        mul_nonneg C.Ce_nonneg (mul_nonneg (by linarith only [hScaleC_ge1]) hbPos.le)
      calc
        |rawClosure (X n).S 1 τ z| / rawHeight (X n).S τ z ^ 3
          ≤ (C.Ce * (scaleC * bStar hKinit hU (X n))) / (cR * Hstar hKinit hU (X n)) ^ 3 :=
            div_le_div₀ hC1Pos hC1 (pow_pos (mul_pos hcRPos hStarPos) 3) hH3
        _ = C.Ce * scaleC * bStar hKinit hU (X n) / (cR * Hstar hKinit hU (X n)) ^ 3 := by ring
    have hMVT := (convex_uIcc (𝕜 := ℝ) (uStar hKinit hU (X n)) (rescaledLabel hKinit hU (X n) y)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hDeriv hBd left_mem_uIcc right_mem_uIcc
    have hDist : ‖rescaledLabel hKinit hU (X n) y - uStar hKinit hU (X n)‖ = Hstar hKinit hU (X n) ^ 3 * |y| := by
      rw [Real.norm_eq_abs, rescaledLabel, add_sub_cancel_left, abs_mul, abs_of_pos (pow_pos hStarPos 3)]
    rw [Real.norm_eq_abs, hDist] at hMVT
    refine hMVT.trans ?_
    have hEqScale : C.Ce * scaleC = C.Ce * C.Cσ * CR ^ omega := by dsimp only [scaleC]; ring
    rw [hEqScale]
    have hCoeffPos : 0 ≤ C.Ce * C.Cσ * CR ^ omega / cR ^ 3 :=
      div_nonneg
        (mul_nonneg (mul_nonneg C.Ce_nonneg (by linarith only [C.one_le_Cσ]))
          (Real.rpow_nonneg (by linarith only [hCR_ge1]) _))
        (pow_pos hcRPos 3).le
    calc
      C.Ce * C.Cσ * CR ^ omega * bStar hKinit hU (X n) / (cR * Hstar hKinit hU (X n)) ^ 3 *
          (Hstar hKinit hU (X n) ^ 3 * |y|)
        = C.Ce * C.Cσ * CR ^ omega / cR ^ 3 * |y| * bStar hKinit hU (X n) := by
          rw [mul_pow]
          field_simp [hcRPos.ne', (pow_pos hStarPos 3).ne']
      _ ≤ (C.Ce * C.Cσ * CR ^ omega / cR ^ 3 * R) * bStar hKinit hU (X n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hCoeffPos) hbPos.le
  have hCoeffDiff : |((H₁ / Hy) * (11 - 10 * θy + 11 * ey) - (11 - 10 * θ₀ + 11 * e0))| ≤
      (54 * heightRelConst T₀ C * R + 15 * 2 * heightRelConst T₀ C * R +
        11 * (C.Ce * C.Cσ * CR ^ omega / cR ^ 3 * R)) * bStar hKinit hU (X n) := by
    have hθRel : θy = θ₀ * (H₁ / Hy) := by
      dsimp only [θy, θ₀]
      field_simp [hH₁pos.ne', hHypos.ne']
    have hAlg : (H₁ / Hy) * (11 - 10 * θy + 11 * ey) - (11 - 10 * θ₀ + 11 * e0) =
        (H₁ / Hy - 1) * (11 - 10 * θy + 11 * ey) + 10 * θ₀ * (1 - H₁ / Hy) + 11 * (ey - e0) := by
      rw [hθRel]; ring
    have hH1y : |H₁ / Hy - 1| ≤ 2 * heightRelConst T₀ C * bStar hKinit hU (X n) * R :=
      hRatY.2.2.trans (mul_le_mul_of_nonneg_left hy
        (mul_nonneg (mul_nonneg (by norm_num) (heightRelConst_pos T₀ C).le) hbPos.le))
    have ht1 : |(H₁ / Hy - 1) * (11 - 10 * θy + 11 * ey)| ≤
        54 * heightRelConst T₀ C * R * bStar hKinit hU (X n) := by
      rw [abs_mul]
      exact (mul_le_mul hH1y hcyB (abs_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (heightRelConst_pos T₀ C).le) hbPos.le) hR.le)).trans_eq
        (by ring)
    have ht2 : |10 * θ₀ * (1 - H₁ / Hy)| ≤ 15 * 2 * heightRelConst T₀ C * R * bStar hKinit hU (X n) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10), abs_sub_comm 1]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hθ₀B (by norm_num)) hH1y (abs_nonneg _)
        (by norm_num)).trans_eq (by ring)
    have ht3 : |11 * (ey - e0)| ≤ 11 * (C.Ce * C.Cσ * CR ^ omega / cR ^ 3 * R) * bStar hKinit hU (X n) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 11)]
      exact (mul_le_mul_of_nonneg_left heDiff (by norm_num)).trans_eq (by ring)
    rw [hAlg]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (by linarith only [ht1, ht2, ht3])
  have ha0B : |histJet hKinit hU (X n) T₀ 4 u 0| ≤
      U 4 * Real.exp (3 * T₀) ^ (4 * omega) * bStar hKinit hU (X n) ^ 4 := by
    have hP := (X n).S.pointwise_jets τ hTau (uStar hKinit hU (X n) : AddCircle (volumePeriod (X n).S.h 0))
      4 (by decide)
    rw [jetOnCircle_coe (X n).S 4 hTau (uStar hKinit hU (X n)),
      heightOnCircle_coe (X n).S hTau (uStar hKinit hU (X n))] at hP
    change |rawJet (X n).S 4 τ (uStar hKinit hU (X n))| ≤ U 4 * ((X n).S.ε * H₁ ^ omega) ^ 4 at hP
    have hRat := (H1Ratio_mem_Icc hKinit hU (X n) hT₀ u).2
    have hH1_le : H₁ ≤ Real.exp (3 * T₀) * Hstar hKinit hU (X n) := (div_le_iff₀ hStarPos).mp hRat
    have hPow := Real.rpow_le_rpow hH₁pos.le hH1_le omega_mem_Ioo.1.le
    rw [Real.mul_rpow (Real.exp_pos _).le hStarPos.le] at hPow
    have hProd : (X n).S.ε * H₁ ^ omega ≤ Real.exp (3 * T₀) ^ omega * bStar hKinit hU (X n) := by
      calc
        (X n).S.ε * H₁ ^ omega ≤ (X n).S.ε * (Real.exp (3 * T₀) ^ omega * Hstar hKinit hU (X n) ^ omega) :=
          mul_le_mul_of_nonneg_left hPow (X n).S.hε.le
        _ = Real.exp (3 * T₀) ^ omega * bStar hKinit hU (X n) := by dsimp only [bStar]; ring
    have hPow4 : ((X n).S.ε * H₁ ^ omega) ^ 4 ≤
        Real.exp (3 * T₀) ^ (omega * 4) * bStar hKinit hU (X n) ^ 4 :=
      (pow_le_pow_left₀ (mul_nonneg (X n).S.hε.le (Real.rpow_nonneg hH₁pos.le _)) hProd 4).trans_eq
        (by rw [mul_pow, ← Real.rpow_natCast (Real.exp (3 * T₀) ^ omega) 4,
          ← Real.rpow_mul (Real.exp_pos _).le, Nat.cast_ofNat])
    have hJetEq : histJet hKinit hU (X n) T₀ 4 u 0 = rawJet (X n).S 4 τ (uStar hKinit hU (X n)) := by
      simp only [histJet, rescaledLabel, mul_zero, add_zero, τ]
    rw [hJetEq]
    calc
      |rawJet (X n).S 4 τ (uStar hKinit hU (X n))|
        ≤ U 4 * (Real.exp (3 * T₀) ^ (omega * 4) * bStar hKinit hU (X n) ^ 4) :=
          hP.trans (mul_le_mul_of_nonneg_left hPow4 (hU 4 (by decide)))
      _ = U 4 * Real.exp (3 * T₀) ^ (4 * omega) * bStar hKinit hU (X n) ^ 4 := by
          rw [mul_comm omega 4]; ring
  have hb5k : bStar hKinit hU (X n) ^ (5 - kappa) ≤ 1 :=
    Real.rpow_le_one hbPos.le hbLe1 (by linarith only [kappa_lt_five])
  have hTerm2 : |((H₁ / Hy) * (11 - 10 * θy + 11 * ey) - (11 - 10 * θ₀ + 11 * e0)) *
      histJet hKinit hU (X n) T₀ 4 u 0 / bStar hKinit hU (X n) ^ kappa| ≤
      (54 * heightRelConst T₀ C * R + 15 * 2 * heightRelConst T₀ C * R +
        11 * (C.Ce * C.Cσ * CR ^ omega / cR ^ 3 * R)) *
        U 4 * Real.exp (3 * T₀) ^ (4 * omega) := by
    rw [abs_div, abs_of_pos hbKpos, abs_mul]
    calc
      |((H₁ / Hy) * (11 - 10 * θy + 11 * ey) - (11 - 10 * θ₀ + 11 * e0))| *
          |histJet hKinit hU (X n) T₀ 4 u 0| / bStar hKinit hU (X n) ^ kappa
        ≤ ((54 * heightRelConst T₀ C * R + 15 * 2 * heightRelConst T₀ C * R +
            11 * (C.Ce * C.Cσ * CR ^ omega / cR ^ 3 * R)) * bStar hKinit hU (X n)) *
            (U 4 * Real.exp (3 * T₀) ^ (4 * omega) * bStar hKinit hU (X n) ^ 4) /
            bStar hKinit hU (X n) ^ kappa := by
          refine div_le_div_of_nonneg_right
            (mul_le_mul hCoeffDiff ha0B (abs_nonneg _) (by
              have := heightRelConst_pos T₀ C
              have := C.Ce_nonneg
              have := C.one_le_Cσ
              have := hcRPos
              have := hR
              positivity)) hbKpos.le
      _ = ((54 * heightRelConst T₀ C * R + 15 * 2 * heightRelConst T₀ C * R +
            11 * (C.Ce * C.Cσ * CR ^ omega / cR ^ 3 * R)) *
            U 4 * Real.exp (3 * T₀) ^ (4 * omega)) * bStar hKinit hU (X n) ^ (5 - kappa) := by
          rw [Real.rpow_sub hbPos, show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
          ring
      _ ≤ _ := mul_le_of_le_one_right (by
            have := heightRelConst_pos T₀ C
            have := hU 4 (by decide)
            have := C.Ce_nonneg
            have := C.one_le_Cσ
            have := hcRPos
            have := hR
            positivity) hb5k
  -- Term 3
  let P (z : ℝ) : ℝ := Lemma01Material.remainder
    (tension 1 1 (X n).S.h (X n).S.u (X n).S.π τ / rawHeight (X n).S τ z)
    (rawClosure (X n).S 0 τ z) (rawClosure (X n).S 1 τ z)
    (rawClosure (X n).S 2 τ z) (rawClosure (X n).S 3 τ z)
    (rawJet (X n).S 1 τ z) (rawJet (X n).S 2 τ z) (rawJet (X n).S 3 τ z)
  have hPDeriv : ∀ z ∈ uIcc (uStar hKinit hU (X n)) (rescaledLabel hKinit hU (X n) y),
      HasDerivAt (fun w => P w / rawHeight (X n).S τ w)
        (Lemma01PairLowerJets.remainderDerivative 1
          (tension 1 1 (X n).S.h (X n).S.u (X n).S.π τ / rawHeight (X n).S τ z)
          (rawClosure (X n).S 0 τ z) (rawClosure (X n).S 1 τ z) (rawClosure (X n).S 2 τ z)
          (rawClosure (X n).S 3 τ z) (rawClosure (X n).S 4 τ z)
          (rawJet (X n).S 1 τ z) (rawJet (X n).S 2 τ z) (rawJet (X n).S 3 τ z)
          (rawJet (X n).S 4 τ z) / rawHeight (X n).S τ z ^ 4) z := by
    intro z _
    exact Lemma01PairLowerJets.hasDerivAt_remainder_div_height (rawHeight_pos (X n).S hTau z)
      (hasDerivAt_rawHeight (X n).S hTau z) (hasDerivAt_theta (X n).S hTau z)
      (hasDerivAt_rawClosure (X n).S hTau (i := 0) (by decide) z)
      (hasDerivAt_rawClosure (X n).S hTau (i := 1) (by decide) z)
      (hasDerivAt_rawClosure (X n).S hTau (i := 2) (by decide) z)
      (hasDerivAt_rawClosure (X n).S hTau (i := 3) (by decide) z)
      (by simpa only [Nat.cast_one, sub_self, zero_mul, zero_add] using
        hasDerivAt_rawJet (X n).S hTau (j := 1) (by decide) (by decide) z)
      (by simpa only [show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, one_mul] using
        hasDerivAt_rawJet (X n).S hTau (j := 2) (by decide) (by decide) z)
      (by simpa only [show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num] using
        hasDerivAt_rawJet (X n).S hTau (j := 3) (by decide) (by decide) z)
  have hPDerivBd : ∀ z ∈ uIcc (uStar hKinit hU (X n)) (rescaledLabel hKinit hU (X n) y),
      ‖Lemma01PairLowerJets.remainderDerivative 1
        (tension 1 1 (X n).S.h (X n).S.u (X n).S.π τ / rawHeight (X n).S τ z)
        (rawClosure (X n).S 0 τ z) (rawClosure (X n).S 1 τ z) (rawClosure (X n).S 2 τ z)
        (rawClosure (X n).S 3 τ z) (rawClosure (X n).S 4 τ z)
        (rawJet (X n).S 1 τ z) (rawJet (X n).S 2 τ z) (rawJet (X n).S 3 τ z)
        (rawJet (X n).S 4 τ z) / rawHeight (X n).S τ z ^ 4‖ ≤
        remC * ((5 / 2 : ℝ) + ER) * bStar hKinit hU (X n) ^ 5 / (cR * Hstar hKinit hU (X n)) ^ 4 := by
    intro z hz
    have hZ := hzBounds z hz
    have hHzPos := rawHeight_pos (X n).S hTau z
    have hθB : |tension 1 1 (X n).S.h (X n).S.u (X n).S.π τ / rawHeight (X n).S τ z| ≤ 3 / 2 := by
      have htr := (X n).S.tension_ratio τ hTau z
      change 0 < tension 1 1 (X n).S.h (X n).S.u (X n).S.π τ / rawHeight (X n).S τ z ∧
          tension 1 1 (X n).S.h (X n).S.u (X n).S.π τ / rawHeight (X n).S τ z < 3 / 2 at htr
      rw [abs_of_pos htr.1]; exact htr.2.le
    have hRemAll : ∀ {b r θ e e₁ e₂ e₃ e₄ a₁ a₂ a₃ a₄ E : ℝ},
        0 < b → |r| ≤ 1 → 0 ≤ E →
        |a₁| ≤ UR * b → |a₂| ≤ UR * b ^ 2 → |a₃| ≤ UR * b ^ 3 → |a₄| ≤ UR * b ^ 4 →
        |e| ≤ E → |e₁| ≤ E * b → |e₂| ≤ E * b ^ 2 → |e₃| ≤ E * b ^ 3 → |e₄| ≤ E * b ^ 4 →
        |Lemma01PairLowerJets.remainderDerivative r θ 0 0 0 0 0 a₁ a₂ a₃ a₄| ≤
          remC * (1 + |θ|) * b ^ 5 ∧
        |Lemma01PairLowerJets.remainderDerivative r θ e e₁ e₂ e₃ e₄ a₁ a₂ a₃ a₄ -
          Lemma01PairLowerJets.remainderDerivative r θ 0 0 0 0 0 a₁ a₂ a₃ a₄| ≤
          remC * E * b ^ 5 := hRemSpec.2
    have hJ (j : ℕ) (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) :
        |rawJet (X n).S j τ z| ≤ UR * bStar hKinit hU (X n) ^ j := hZ.2.2.2.1 j ⟨hj₁, hj₄⟩
    have hE (i : ℕ) (hi : i ≤ 4) :
        |rawClosure (X n).S i τ z| ≤ ER * bStar hKinit hU (X n) ^ i := hZ.2.2.2.2 i hi
    have hRemB := hRemAll
      (b := bStar hKinit hU (X n)) (r := 1)
      (θ := tension 1 1 (X n).S.h (X n).S.u (X n).S.π τ / rawHeight (X n).S τ z)
      (e := rawClosure (X n).S 0 τ z) (e₁ := rawClosure (X n).S 1 τ z)
      (e₂ := rawClosure (X n).S 2 τ z) (e₃ := rawClosure (X n).S 3 τ z)
      (e₄ := rawClosure (X n).S 4 τ z)
      (a₁ := rawJet (X n).S 1 τ z) (a₂ := rawJet (X n).S 2 τ z)
      (a₃ := rawJet (X n).S 3 τ z) (a₄ := rawJet (X n).S 4 τ z)
      (E := ER)
      hbPos (by norm_num) (by linarith only [hER_ge1])
      (by simpa only [pow_one] using hJ 1 (by decide) (by decide))
      (hJ 2 (by decide) (by decide))
      (hJ 3 (by decide) (by decide))
      (hJ 4 (by decide) (by decide))
      (by simpa only [pow_zero, mul_one] using hE 0 (by decide))
      (by simpa only [pow_one] using hE 1 (by decide))
      (hE 2 (by decide))
      (hE 3 (by decide))
      (hE 4 (by decide))
    have hNum : |Lemma01PairLowerJets.remainderDerivative 1
        (tension 1 1 (X n).S.h (X n).S.u (X n).S.π τ / rawHeight (X n).S τ z)
        (rawClosure (X n).S 0 τ z) (rawClosure (X n).S 1 τ z) (rawClosure (X n).S 2 τ z)
        (rawClosure (X n).S 3 τ z) (rawClosure (X n).S 4 τ z)
        (rawJet (X n).S 1 τ z) (rawJet (X n).S 2 τ z) (rawJet (X n).S 3 τ z)
        (rawJet (X n).S 4 τ z)| ≤ remC * ((5 / 2 : ℝ) + ER) * bStar hKinit hU (X n) ^ 5 := by
      have hTri := (abs_add_le
        (Lemma01PairLowerJets.remainderDerivative 1
            (tension 1 1 (X n).S.h (X n).S.u (X n).S.π τ / rawHeight (X n).S τ z)
            (rawClosure (X n).S 0 τ z) (rawClosure (X n).S 1 τ z) (rawClosure (X n).S 2 τ z)
            (rawClosure (X n).S 3 τ z) (rawClosure (X n).S 4 τ z)
            (rawJet (X n).S 1 τ z) (rawJet (X n).S 2 τ z) (rawJet (X n).S 3 τ z)
            (rawJet (X n).S 4 τ z) -
          Lemma01PairLowerJets.remainderDerivative 1
            (tension 1 1 (X n).S.h (X n).S.u (X n).S.π τ / rawHeight (X n).S τ z)
            0 0 0 0 0 (rawJet (X n).S 1 τ z) (rawJet (X n).S 2 τ z) (rawJet (X n).S 3 τ z)
            (rawJet (X n).S 4 τ z))
        (Lemma01PairLowerJets.remainderDerivative 1
            (tension 1 1 (X n).S.h (X n).S.u (X n).S.π τ / rawHeight (X n).S τ z)
            0 0 0 0 0 (rawJet (X n).S 1 τ z) (rawJet (X n).S 2 τ z) (rawJet (X n).S 3 τ z)
            (rawJet (X n).S 4 τ z))).trans (add_le_add hRemB.2 hRemB.1)
      have hProd : 0 ≤ remC * bStar hKinit hU (X n) ^ 5 :=
        mul_nonneg hRemSpec.1 (pow_nonneg hbPos.le 5)
      rw [sub_add_cancel] at hTri
      refine hTri.trans ?_
      calc
        remC * ER * bStar hKinit hU (X n) ^ 5 +
            remC * (1 + |tension 1 1 (X n).S.h (X n).S.u (X n).S.π τ / rawHeight (X n).S τ z|) *
              bStar hKinit hU (X n) ^ 5
          = (remC * bStar hKinit hU (X n) ^ 5) *
              (ER + (1 + |tension 1 1 (X n).S.h (X n).S.u (X n).S.π τ / rawHeight (X n).S τ z|)) := by ring
        _ ≤ (remC * bStar hKinit hU (X n) ^ 5) * (ER + (1 + 3 / 2)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hθB]) hProd
        _ = remC * ((5 / 2 : ℝ) + ER) * bStar hKinit hU (X n) ^ 5 := by ring
    have hH4 : (cR * Hstar hKinit hU (X n)) ^ 4 ≤ rawHeight (X n).S τ z ^ 4 :=
      pow_le_pow_left₀ (mul_nonneg hcRPos.le hStarPos.le) hZ.1 4
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hHzPos 4)]
    exact div_le_div₀
      (mul_nonneg (mul_nonneg hRemSpec.1 (by linarith only [hER_ge1])) (pow_nonneg hbPos.le 5))
      hNum (pow_pos (mul_pos hcRPos hStarPos) 4) hH4
  have hMVTP := (convex_uIcc (𝕜 := ℝ) (uStar hKinit hU (X n)) (rescaledLabel hKinit hU (X n) y)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hPDeriv z hz).hasDerivWithinAt) hPDerivBd left_mem_uIcc right_mem_uIcc
  have hDistP : ‖rescaledLabel hKinit hU (X n) y - uStar hKinit hU (X n)‖ = Hstar hKinit hU (X n) ^ 3 * |y| := by
    rw [Real.norm_eq_abs, rescaledLabel, add_sub_cancel_left, abs_mul, abs_of_pos (pow_pos hStarPos 3)]
  rw [Real.norm_eq_abs, hDistP] at hMVTP
  have hTerm3 : |(H₁ / Hy * P (rescaledLabel hKinit hU (X n) y) - P (uStar hKinit hU (X n))) /
      bStar hKinit hU (X n) ^ kappa| ≤
      remC * ((5 / 2 : ℝ) + ER) * Real.exp (3 * T₀) * R / cR ^ 4 := by
    have hEqP : H₁ / Hy * P (rescaledLabel hKinit hU (X n) y) - P (uStar hKinit hU (X n)) =
        H₁ * (P (rescaledLabel hKinit hU (X n) y) / Hy - P (uStar hKinit hU (X n)) / H₁) := by
      field_simp [hH₁pos.ne', hHypos.ne']
    have hH1Le : H₁ ≤ Real.exp (3 * T₀) * Hstar hKinit hU (X n) :=
      (div_le_iff₀ hStarPos).mp (H1Ratio_mem_Icc hKinit hU (X n) hT₀ u).2
    have hRemNonneg : 0 ≤ remC * ((5 / 2 : ℝ) + ER) * Real.exp (3 * T₀) :=
      mul_nonneg (mul_nonneg hRemSpec.1 (by linarith only [hER_ge1])) (Real.exp_pos _).le
    have hPd : H₁ * |P (rescaledLabel hKinit hU (X n) y) / Hy - P (uStar hKinit hU (X n)) / H₁| ≤
        (remC * ((5 / 2 : ℝ) + ER) * Real.exp (3 * T₀) * R / cR ^ 4) * bStar hKinit hU (X n) ^ 5 := by
      calc
        H₁ * |P (rescaledLabel hKinit hU (X n) y) / Hy - P (uStar hKinit hU (X n)) / H₁|
          ≤ (Real.exp (3 * T₀) * Hstar hKinit hU (X n)) *
              (remC * ((5 / 2 : ℝ) + ER) * bStar hKinit hU (X n) ^ 5 /
                (cR * Hstar hKinit hU (X n)) ^ 4 * (Hstar hKinit hU (X n) ^ 3 * |y|)) :=
            mul_le_mul hH1Le hMVTP (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hStarPos.le)
        _ = (remC * ((5 / 2 : ℝ) + ER) * Real.exp (3 * T₀) * |y| / cR ^ 4) *
              bStar hKinit hU (X n) ^ 5 := by
            rw [mul_pow]
            field_simp [hcRPos.ne', hStarPos.ne']
        _ ≤ (remC * ((5 / 2 : ℝ) + ER) * Real.exp (3 * T₀) * R / cR ^ 4) *
              bStar hKinit hU (X n) ^ 5 := by
            gcongr
    rw [abs_div, abs_of_pos hbKpos, hEqP, abs_mul, abs_of_pos hH₁pos]
    calc
      H₁ * |P (rescaledLabel hKinit hU (X n) y) / Hy - P (uStar hKinit hU (X n)) / H₁| /
          bStar hKinit hU (X n) ^ kappa
        ≤ ((remC * ((5 / 2 : ℝ) + ER) * Real.exp (3 * T₀) * R / cR ^ 4) *
            bStar hKinit hU (X n) ^ 5) / bStar hKinit hU (X n) ^ kappa :=
          div_le_div_of_nonneg_right hPd hbKpos.le
      _ = (remC * ((5 / 2 : ℝ) + ER) * Real.exp (3 * T₀) * R / cR ^ 4) *
            bStar hKinit hU (X n) ^ (5 - kappa) := by
          rw [Real.rpow_sub hbPos, show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
          ring
      _ ≤ _ := mul_le_of_le_one_right (by have := hRemSpec.1; positivity) hb5k
  -- Term 4
  have hEbd (z : ℝ) (hz : z ∈ uIcc (uStar hKinit hU (X n)) (rescaledLabel hKinit hU (X n) y)) :
      |rawClosure (X n).S 4 τ z| ≤ C.Ce * scaleC ^ kappa * bStar hKinit hU (X n) ^ kappa := by
    have hZ := hzBounds z hz
    have hHzPos := rawHeight_pos (X n).S hTau z
    have hClo := (X n).S.closure_jets τ hTau z 4 (by decide)
    change |rawClosure (X n).S 4 τ z| ≤
        C.Ce * envelope (C.Cσ * (X n).S.ε) omega (rawHeight (X n).S τ z) ^ min (2 + ((4 : ℕ) : ℝ)) kappa at hClo
    have hPowEq : min (2 + ((4 : ℕ) : ℝ)) kappa = kappa := by
      rw [Nat.cast_ofNat]
      exact min_eq_right (by linarith only [kappa_lt_five])
    rw [hPowEq] at hClo
    have hw := envelope_le_scale (mul_nonneg (by linarith only [C.one_le_Cσ]) (X n).S.hε.le) hHzPos
    have hwNonneg : 0 ≤ envelope (C.Cσ * (X n).S.ε) omega (rawHeight (X n).S τ z) := by
      unfold envelope
      exact mul_nonneg (mul_nonneg (by linarith only [C.one_le_Cσ]) (X n).S.hε.le)
        (Real.rpow_nonneg (le_min zero_le_one hHzPos.le) _)
    have hκ0 : 0 ≤ kappa := by linarith only [kappa_eq, alpha_mem_Ioo.1]
    have hPow := Real.rpow_le_rpow hwNonneg ((by linarith only [hw] : _ ≤ _).trans hZ.2.2.1) hκ0
    rw [Real.mul_rpow (by linarith only [hScaleC_ge1]) hbPos.le] at hPow
    exact hClo.trans ((mul_le_mul_of_nonneg_left hPow C.Ce_nonneg).trans_eq (by ring))
  have hTerm4 : |(H₁ / Hy * rawClosure (X n).S 4 τ (rescaledLabel hKinit hU (X n) y) -
      rawClosure (X n).S 4 τ (uStar hKinit hU (X n))) / bStar hKinit hU (X n) ^ kappa| ≤
      3 * C.Ce * scaleC ^ kappa := by
    have hEy := hEbd (rescaledLabel hKinit hU (X n) y) right_mem_uIcc
    have hE0 := hEbd (uStar hKinit hU (X n)) left_mem_uIcc
    have hTri : |H₁ / Hy * rawClosure (X n).S 4 τ (rescaledLabel hKinit hU (X n) y) -
        rawClosure (X n).S 4 τ (uStar hKinit hU (X n))| ≤
        (3 * C.Ce * scaleC ^ kappa) * bStar hKinit hU (X n) ^ kappa := by
      have h2Ey : |H₁ / Hy * rawClosure (X n).S 4 τ (rescaledLabel hKinit hU (X n) y)| ≤
          2 * (C.Ce * scaleC ^ kappa * bStar hKinit hU (X n) ^ kappa) := by
        rw [abs_mul, abs_of_nonneg hH₁HyNonneg]
        exact mul_le_mul hH₁overHy hEy (abs_nonneg _) (by norm_num)
      exact ((abs_sub _ _).trans (add_le_add h2Ey hE0)).trans_eq (by ring)
    rw [abs_div, abs_of_pos hbKpos]
    exact (div_le_div_of_nonneg_right hTri hbKpos.le).trans_eq
      (mul_div_cancel_right₀ _ hbKpos.ne')
  have hSplit : histRateF hKinit hU (X n) T₀ u y =
      (H₁ / Hy * (11 - 10 * θy + 11 * ey) *
        (histJet hKinit hU (X n) T₀ 4 u y - histJet hKinit hU (X n) T₀ 4 u 0) / bStar hKinit hU (X n) ^ kappa) +
      (((H₁ / Hy) * (11 - 10 * θy + 11 * ey) - (11 - 10 * θ₀ + 11 * e0)) *
        histJet hKinit hU (X n) T₀ 4 u 0 / bStar hKinit hU (X n) ^ kappa) +
      ((H₁ / Hy * P (rescaledLabel hKinit hU (X n) y) - P (uStar hKinit hU (X n))) / bStar hKinit hU (X n) ^ kappa) +
      ((H₁ / Hy * rawClosure (X n).S 4 τ (rescaledLabel hKinit hU (X n) y) -
        rawClosure (X n).S 4 τ (uStar hKinit hU (X n))) / bStar hKinit hU (X n) ^ kappa) := by
    let Ay := (11 - 10 * θy + 11 * ey) * histJet hKinit hU (X n) T₀ 4 u y +
      P (rescaledLabel hKinit hU (X n) y) + rawClosure (X n).S 4 τ (rescaledLabel hKinit hU (X n) y)
    let A0 := (11 - 10 * θ₀ + 11 * e0) * histJet hKinit hU (X n) T₀ 4 u 0 +
      P (uStar hKinit hU (X n)) + rawClosure (X n).S 4 τ (uStar hKinit hU (X n))
    have hEqLHS : histRateF hKinit hU (X n) T₀ u y = (H₁ / Hy * Ay - A0) / bStar hKinit hU (X n) ^ kappa := by
      dsimp only [Ay, A0, histRateF, P, τ, H₁, Hy, θ₀, θy, e0, ey]
      simp only [histJet, rescaledLabel, mul_zero, add_zero, histH1, rawH1Clock, H6, histH,
        physTime, rawPhysTime]
    rw [hEqLHS]
    dsimp only [Ay, A0]
    ring
  rw [hSplit]
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans ?_
  dsimp only [A_tail]
  linarith only [hTerm1, hTerm2, hTerm3, hTerm4]

private theorem initialTrace_bound_of_item {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (x : ℝ) :
    ∃ A : ℝ, ∀ X : ContactItem Kinit U C,
      (clockIso hKinit hU X).symm (pastTime hKinit hU X T₀) = 0 →
      |histV hKinit hU X T₀ (pastTime hKinit hU X T₀, x)| ≤
        A * bStar hKinit hU X ^ (5 - kappa) := by
  have h5ωPos : 0 ≤ 5 * omega - 3 := by
    have hδ := delta_bounds.2
    have : 0.825 < omega := by unfold omega; linarith only [hδ]
    linarith only [this]
  have hPoly := one_le_heightPolyConst hT₀ C
  have hExpPos : 0 < Real.exp (-(9 * T₀)) ^ (meanExponent / 3) * dmin Kinit U C ^ alpha :=
    mul_pos (Real.rpow_pos_of_pos (Real.exp_pos _) _)
      (Real.rpow_pos_of_pos (dmin_pos hKinit hU C) _)
  let Pbd := 1 / (Real.exp (-(9 * T₀)) ^ (meanExponent / 3) * dmin Kinit U C ^ alpha)
  let HratioCap := (heightPolyConst T₀ C * (1 + (|x| + dmax C))) ^ ((5 * omega - 3) / Lemma01Statement.delta)
  let Kbd := (3 * U 1 * U 4 + C.BdInit) * HratioCap
  refine ⟨Pbd * Kbd * dmax C, fun X hZero => ?_⟩
  have ha := pastTime_spec hKinit hU X hT₀
  have hPhys0 : physTime hKinit hU X T₀ (pastTime hKinit hU X T₀) = 0 := by
    simp only [physTime, Lemma01PairCompactness.historyTime_eq_on ⟨le_rfl, ha.1.2.le⟩,
      rawPhysTime, hZero, mul_zero]
  have h0Mem : (0 : ℝ) ∈ Icc 0 X.S.tEnd := left_mem_Icc.mpr X.S.htEnd
  have hStarPos := Hstar_pos hKinit hU X
  have hbPos := bStar_pos hKinit hU X
  let A_fn (y : ℝ) : ℝ := rawJet X.S 4 0 (rescaledLabel hKinit hU X y)
  let A'_fn (y : ℝ) : ℝ :=
    (Hstar hKinit hU X / rawHeight X.S 0 (rescaledLabel hKinit hU X y)) ^ 3 *
      Lemma01PairHistoryJets.rawFirst (fun j z => rawJet X.S j 0 (rescaledLabel hKinit hU X z)) y
  have hDeriv : ∀ y ∈ uIcc x (x + dSigned hKinit hU X), HasDerivAt A_fn (A'_fn y) y := by
    intro y _
    have hD := (hasDerivAt_rawJet X.S h0Mem (j := 4) (by decide) (by decide)
      (rescaledLabel hKinit hU X y)).comp y (rescaledLabel_hasDerivAt hKinit hU X y)
    refine hD.congr_deriv ?_
    simp only [A'_fn, Lemma01PairHistoryJets.rawFirst, show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num]
    rw [div_pow]
    ring
  have hFifth : ∀ y ∈ uIcc x (x + dSigned hKinit hU X), |A'_fn y| ≤ Kbd * bStar hKinit hU X ^ (5 : ℝ) := by
    intro y hy
    have hYabs : |y| ≤ |x| + dmax C := by
      have hdAbs : |dSigned hKinit hU X| ≤ dmax C := (dSigned_abs_mem hKinit hU X).2
      have hdm : 0 ≤ dmax C := le_trans (abs_nonneg _) hdAbs
      rcases le_total x (x + dSigned hKinit hU X) with h | h
      · rw [uIcc_of_le h] at hy
        exact (abs_le.mpr ⟨by linarith only [neg_le_abs x, hdm, hy.1],
          by linarith only [le_abs_self x, (abs_le.mp hdAbs).2, hy.2]⟩)
      · rw [uIcc_of_ge h] at hy
        exact (abs_le.mpr ⟨by linarith only [neg_le_abs x, (abs_le.mp hdAbs).1, hy.1],
          by linarith only [le_abs_self x, hdm, hy.2]⟩)
    have hHyPos : 0 < rawHeight X.S 0 (rescaledLabel hKinit hU X y) :=
      rawHeight_pos X.S h0Mem (rescaledLabel hKinit hU X y)
    have ha1 : |rawJet X.S 1 0 (rescaledLabel hKinit hU X y)| ≤
        U 1 * (X.S.ε * rawHeight X.S 0 (rescaledLabel hKinit hU X y) ^ omega) := by
      have h := X.S.pointwise_jets 0 h0Mem (rescaledLabel hKinit hU X y : AddCircle (volumePeriod X.S.h 0)) 1 (by decide)
      rwa [jetOnCircle_coe X.S 1 h0Mem, heightOnCircle_coe X.S h0Mem, pow_one] at h
    have ha4 : |rawJet X.S 4 0 (rescaledLabel hKinit hU X y)| ≤
        U 4 * (X.S.ε * rawHeight X.S 0 (rescaledLabel hKinit hU X y) ^ omega) ^ 4 := by
      have h := X.S.pointwise_jets 0 h0Mem (rescaledLabel hKinit hU X y : AddCircle (volumePeriod X.S.h 0)) 4 (by decide)
      rwa [jetOnCircle_coe X.S 4 h0Mem, heightOnCircle_coe X.S h0Mem] at h
    have ha5 : |rawJet X.S 5 0 (rescaledLabel hKinit hU X y)| ≤
        C.BdInit * (X.S.ε * rawHeight X.S 0 (rescaledLabel hKinit hU X y) ^ omega) ^ 5 := by
      have h := X.S.initial_fifth_jet (X.S.Z (rescaledLabel hKinit hU X y) 0)
      rw [← rawJet_eq_jet] at h
      have hw := envelope_le_scale X.S.hε.le hHyPos
      have hwNonneg : 0 ≤ envelope X.S.ε omega (rawHeight X.S 0 (rescaledLabel hKinit hU X y)) := by
        unfold envelope
        exact mul_nonneg X.S.hε.le (Real.rpow_nonneg (le_min zero_le_one hHyPos.le) _)
      exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hwNonneg hw 5) C.BdInit_nonneg)
    have hFirst5 : |Lemma01PairHistoryJets.rawFirst (fun j z => rawJet X.S j 0 (rescaledLabel hKinit hU X z)) y| ≤
        (3 * U 1 * U 4 + C.BdInit) * (X.S.ε * rawHeight X.S 0 (rescaledLabel hKinit hU X y) ^ omega) ^ 5 := by
      simp only [Lemma01PairHistoryJets.rawFirst]
      have h14 : |3 * rawJet X.S 1 0 (rescaledLabel hKinit hU X y) *
          rawJet X.S 4 0 (rescaledLabel hKinit hU X y)| ≤
          (3 * U 1 * U 4) * (X.S.ε * rawHeight X.S 0 (rescaledLabel hKinit hU X y) ^ omega) ^ 5 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
        calc
          3 * |rawJet X.S 1 0 (rescaledLabel hKinit hU X y)| *
              |rawJet X.S 4 0 (rescaledLabel hKinit hU X y)|
            ≤ 3 * (U 1 * (X.S.ε * rawHeight X.S 0 (rescaledLabel hKinit hU X y) ^ omega)) *
                (U 4 * (X.S.ε * rawHeight X.S 0 (rescaledLabel hKinit hU X y) ^ omega) ^ 4) :=
                mul_le_mul (mul_le_mul_of_nonneg_left ha1 (by norm_num)) ha4 (abs_nonneg _)
                  (mul_nonneg (by norm_num) (mul_nonneg (hU 1 (by decide))
                    (mul_nonneg X.S.hε.le (Real.rpow_nonneg hHyPos.le _))))
          _ = _ := by ring
      exact (abs_add_le _ _).trans ((add_le_add h14 ha5).trans_eq (by ring))
    have hHpoly : rawHeight X.S 0 (rescaledLabel hKinit hU X y) / Hstar hKinit hU X ≤
        (heightPolyConst T₀ C * (1 + (|x| + dmax C))) ^ (1 / Lemma01Statement.delta) := by
      have hPow := histH_poly_bound hKinit hU X hT₀ (pastTime hKinit hU X T₀) y
      rw [histH, hPhys0] at hPow
      have hb1 : bStar hKinit hU X * |y| ≤ |x| + dmax C := by
        calc
          bStar hKinit hU X * |y| ≤ 1 * (|x| + dmax C) :=
            mul_le_mul (bStar_le_one hKinit hU X) hYabs (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      have hδPos : 0 < Lemma01Statement.delta := by linarith only [delta_mem_Icc.1]
      have hPow2 := Real.rpow_le_rpow
        (Real.rpow_nonneg (div_nonneg hHyPos.le hStarPos.le) Lemma01Statement.delta)
        (hPow.trans (show heightPolyConst T₀ C * (1 + bStar hKinit hU X * |y|) ≤
            heightPolyConst T₀ C * (1 + (|x| + dmax C)) from
          mul_le_mul_of_nonneg_left (by linarith only [hb1]) (by linarith only [hPoly])))
        (inv_pos.mpr hδPos).le
      rw [← Real.rpow_mul (div_nonneg hHyPos.le hStarPos.le), mul_inv_cancel₀ hδPos.ne',
        Real.rpow_one, ← one_div] at hPow2
      exact hPow2
    have hBaseNonneg : 0 ≤ heightPolyConst T₀ C * (1 + (|x| + dmax C)) :=
      mul_nonneg (by linarith only [hPoly])
        (add_nonneg zero_le_one (add_nonneg (abs_nonneg x)
          (le_trans (abs_nonneg _) (dSigned_abs_mem hKinit hU X).2)))
    have hRpow : (rawHeight X.S 0 (rescaledLabel hKinit hU X y) / Hstar hKinit hU X) ^ (5 * omega - 3) ≤ HratioCap := by
      have h1 := Real.rpow_le_rpow (div_nonneg hHyPos.le hStarPos.le) hHpoly h5ωPos
      rw [← Real.rpow_mul hBaseNonneg, one_div_mul_eq_div] at h1
      exact h1
    have hScaleEq : (Hstar hKinit hU X / rawHeight X.S 0 (rescaledLabel hKinit hU X y)) ^ 3 *
        (X.S.ε * rawHeight X.S 0 (rescaledLabel hKinit hU X y) ^ omega) ^ 5 =
        (rawHeight X.S 0 (rescaledLabel hKinit hU X y) / Hstar hKinit hU X) ^ (5 * omega - 3) *
          bStar hKinit hU X ^ (5 : ℝ) := by
      have hRatPos : 0 < rawHeight X.S 0 (rescaledLabel hKinit hU X y) / Hstar hKinit hU X :=
        div_pos hHyPos hStarPos
      rw [mul_pow, ← Real.rpow_natCast (rawHeight X.S 0 (rescaledLabel hKinit hU X y) ^ omega) 5,
        ← Real.rpow_mul hHyPos.le, bStar,
        Real.mul_rpow X.S.hε.le (Real.rpow_nonneg hStarPos.le _),
        ← Real.rpow_mul hStarPos.le,
        Real.rpow_sub hRatPos, Real.div_rpow hHyPos.le hStarPos.le,
        Real.div_rpow hHyPos.le hStarPos.le]
      simp only [Nat.cast_ofNat, Real.rpow_ofNat, mul_comm omega 5]
      field_simp [hHyPos.ne', hStarPos.ne',
        (Real.rpow_pos_of_pos hHyPos (5 * omega)).ne',
        (Real.rpow_pos_of_pos hStarPos (5 * omega)).ne']
    rw [abs_mul, abs_of_pos (pow_pos (div_pos hStarPos hHyPos) 3)]
    calc
      (Hstar hKinit hU X / rawHeight X.S 0 (rescaledLabel hKinit hU X y)) ^ 3 *
          |Lemma01PairHistoryJets.rawFirst (fun j z => rawJet X.S j 0 (rescaledLabel hKinit hU X z)) y|
        ≤ (Hstar hKinit hU X / rawHeight X.S 0 (rescaledLabel hKinit hU X y)) ^ 3 *
            ((3 * U 1 * U 4 + C.BdInit) * (X.S.ε * rawHeight X.S 0 (rescaledLabel hKinit hU X y) ^ omega) ^ 5) :=
          mul_le_mul_of_nonneg_left hFirst5 (pow_nonneg (div_nonneg hStarPos.le hHyPos.le) 3)
      _ = (3 * U 1 * U 4 + C.BdInit) *
            ((rawHeight X.S 0 (rescaledLabel hKinit hU X y) / Hstar hKinit hU X) ^ (5 * omega - 3) *
              bStar hKinit hU X ^ (5 : ℝ)) := by rw [← hScaleEq]; ring
      _ ≤ (3 * U 1 * U 4 + C.BdInit) * (HratioCap * bStar hKinit hU X ^ (5 : ℝ)) := by
          gcongr
          have := hU 1 (by decide)
          have := hU 4 (by decide)
          have := C.BdInit_nonneg
          positivity
      _ = Kbd * bStar hKinit hU X ^ (5 : ℝ) := by ring
  have hPref := Lemma01PairHistoryScale.historyPrefactor_bounds
    (mRatio_mem_Icc hKinit hU X hT₀ (pastTime hKinit hU X T₀))
    (Real.exp_pos _) (rCube_mem_Icc hKinit hU X hT₀ (pastTime hKinit hU X T₀))
    (dmin_pos hKinit hU C) (dSigned_abs_mem hKinit hU X)
    (zero_le_one.trans meanExponent_mem_Ioo.1.le) alpha_mem_Ioo.1.le
  have hPrefAbs : |histPrefactor hKinit hU X T₀ (pastTime hKinit hU X T₀)| ≤ Pbd := by
    have h0 : 0 ≤ histPrefactor hKinit hU X T₀ (pastTime hKinit hU X T₀) := by
      unfold histPrefactor Lemma01PairHistoryScale.historyPrefactor
      exact div_nonneg
        (mul_nonneg (Real.exp_pos _).le
          (Real.rpow_nonneg
            (pow_nonneg (div_nonneg (rawHeight_pos X.S (physTime_mem_tEnd hKinit hU X hT₀ _) _).le hStarPos.le) 3) _))
        (Real.rpow_nonneg (abs_nonneg _) _)
    rw [abs_of_nonneg h0]
    exact hPref.2
  have hBase0 : 0 ≤ heightPolyConst T₀ C * (1 + (|x| + dmax C)) :=
    mul_nonneg (by linarith only [hPoly])
      (add_nonneg zero_le_one (add_nonneg (abs_nonneg x)
        (le_trans (abs_nonneg _) (dSigned_abs_mem hKinit hU X).2)))
  have hBound := Lemma01PairHistoryCases.initial_pair_bound_of_rescaled_derivative
    (A := A_fn) (A' := A'_fn) (W := histPrefactor hKinit hU X T₀ (pastTime hKinit hU X T₀))
    (b := bStar hKinit hU X) (κ := kappa) (y := x) (d := dSigned hKinit hU X)
    (P := Pbd) (K := Kbd) (B := dmax C)
    hbPos (div_nonneg zero_le_one hExpPos.le)
    (mul_nonneg (by have := hU 1 (by decide); have := hU 4 (by decide); have := C.BdInit_nonneg; positivity)
      (Real.rpow_nonneg hBase0 _))
    hPrefAbs (dSigned_abs_mem hKinit hU X).2 hDeriv hFifth
  have hEqV : histV hKinit hU X T₀ (pastTime hKinit hU X T₀, x) =
      histPrefactor hKinit hU X T₀ (pastTime hKinit hU X T₀) *
        (Lemma01PairNormalizedEquation.centeredFourth (fun _ => A_fn) (bStar hKinit hU X) kappa 0 x -
         Lemma01PairNormalizedEquation.centeredFourth (fun _ => A_fn) (bStar hKinit hU X) kappa 0
           (x + dSigned hKinit hU X)) := by
    simp only [histV, histF, histJet, physTime, Lemma01PairCompactness.historyTime_eq_on ⟨le_rfl, ha.1.2.le⟩,
      rawPhysTime, hZero, mul_zero, Lemma01PairNormalizedEquation.centeredFourth, A_fn,
      rescaledLabel, mul_zero, add_zero]
  rw [hEqV]
  exact hBound

private theorem tendstoLocallyUniformly_comp_subseq {α : Type*} [TopologicalSpace α]
    [LocallyCompactSpace α]
    {f : ℕ → α → ℝ} {g : α → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hf : TendstoLocallyUniformly f g atTop) :
    TendstoLocallyUniformly (fun n => f (φ n)) g atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at hf ⊢
  intro K hK
  have hU := hf K hK
  rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
  exact fun ε hε => hφ.tendsto_atTop.eventually (hU ε hε)

private theorem histV_abs_eq_pairModulus {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) [Fact (0 < volumePeriod X.S.h 0)]
    {T₀ : ℝ} (hT₀ : 0 < T₀) (p : ℝ × ℝ) :
    |histV hKinit hU X T₀ p| =
      itemPairModulus X.hPFact (histM hKinit hU X T₀ p.1)
        (heightOnCircle X.S.hRed (physTime hKinit hU X T₀ p.1))
        (jetOnCircle X.S.hRed 4 (physTime hKinit hU X T₀ p.1))
        ((rescaledLabel hKinit hU X p.2 : AddCircle (volumePeriod X.S.h 0)))
        ((rescaledLabel hKinit hU X (p.2 + dSigned hKinit hU X) : AddCircle (volumePeriod X.S.h 0))) *
      ((Lemma01PairQuotient.firstLabelWeight (histM hKinit hU X T₀ p.1) (histH1 hKinit hU X T₀ p.1) /
        Lemma01PairQuotient.firstLabelWeight (histM hKinit hU X T₀ p.1) (histH hKinit hU X T₀ p.1 p.2)) *
      (((histH hKinit hU X T₀ p.1 p.2 +
          histH hKinit hU X T₀ p.1 (p.2 + dSigned hKinit hU X)) / 2) /
        histH1 hKinit hU X T₀ p.1) ^ meanExponent) := by
  let htMem := physTime_mem_tEnd hKinit hU X hT₀ p.1
  let P := volumePeriod X.S.h 0
  let xpt : AddCircle P := (rescaledLabel hKinit hU X p.2 : AddCircle P)
  let ypt : AddCircle P := (rescaledLabel hKinit hU X (p.2 + dSigned hKinit hU X) : AddCircle P)
  have hDist : dist xpt ypt = Hstar hKinit hU X ^ 3 * |dSigned hKinit hU X| := by
    have hs := contact_separation_spec hKinit hU X
    let s : AddCircle P := ((Hstar hKinit hU X ^ 3 * p.2 : ℝ) : AddCircle P)
    have hx : xpt = X.xStar + s := by
      dsimp only [xpt, rescaledLabel, s]
      rw [QuotientAddGroup.mk_add, hs.1]
    have hy : ypt = X.yStar + s := by
      have hL : rescaledLabel hKinit hU X (p.2 + dSigned hKinit hU X) =
          vStar hKinit hU X + Hstar hKinit hU X ^ 3 * p.2 := by
        dsimp only [rescaledLabel, dSigned]
        field_simp [(Hstar_pos hKinit hU X).ne']
        ring
      dsimp only [ypt, s]
      rw [hL, QuotientAddGroup.mk_add, hs.2.1]
    rw [hx, hy, dist_add_right]
    rw [dSigned, abs_div, abs_of_pos (pow_pos (Hstar_pos hKinit hU X) 3), hs.2.2.1]
    field_simp [(Hstar_pos hKinit hU X).ne']
  have hxyNe : xpt ≠ ypt := by
    rw [← dist_pos, hDist]
    exact mul_pos (pow_pos (Hstar_pos hKinit hU X) 3)
      (abs_pos.mpr (dSigned_ne_zero hKinit hU X))
  have hH1pos : 0 < histH1 hKinit hU X T₀ p.1 :=
    rawHeight_pos X.S htMem (uStar hKinit hU X)
  have hHxpos : 0 < heightOnCircle X.S.hRed (physTime hKinit hU X T₀ p.1) xpt := by
    dsimp only [xpt]; rw [heightOnCircle_coe X.S htMem]; exact rawHeight_pos X.S htMem _
  have hHypos : 0 < heightOnCircle X.S.hRed (physTime hKinit hU X T₀ p.1) ypt := by
    dsimp only [ypt]; rw [heightOnCircle_coe X.S htMem]; exact rawHeight_pos X.S htMem _
  have hFirstEq := @Lemma01PairHistoryScale.firstHeightPrefactor_eq_historyPrefactor
    X.S.ε Lemma01Statement.delta alpha (Hstar hKinit hU X)
    (histH1 hKinit hU X T₀ p.1) (histM hKinit hU X T₀ p.1) (dSigned hKinit hU X)
    X.S.hε (Hstar_pos hKinit hU X) hH1pos (dSigned_ne_zero hKinit hU X)
  dsimp only at hFirstEq
  rw [← kappa_eq, show (3 - Lemma01Statement.delta : ℝ) = omega by rfl,
    show 4 * omega - Lemma01Statement.delta * alpha = meanExponent by simp only [meanExponent, omega, alpha]; ring] at hFirstEq
  have hNorm := Lemma01PairHistoryScale.normalizedPair_abs_eq_pairModulus
    (H := heightOnCircle X.S.hRed (physTime hKinit hU X T₀ p.1))
    (a := jetOnCircle X.S.hRed 4 (physTime hKinit hU X T₀ p.1))
    (x := xpt) (y := ypt) (κ := kappa) (q := meanExponent) (α := alpha)
    (m := histM hKinit hU X T₀ p.1) (H₁ := histH1 hKinit hU X T₀ p.1)
    X.S.hε (bStar_pos hKinit hU X) hH1pos hHxpos hHypos hxyNe
  have hVeq : histV hKinit hU X T₀ p =
      Lemma01PairNormalizedEquation.firstHeightPrefactor X.S.ε kappa meanExponent alpha
        (dist xpt ypt) (bStar hKinit hU X) (histM hKinit hU X T₀ p.1) (histH1 hKinit hU X T₀ p.1) *
        ((jetOnCircle X.S.hRed 4 (physTime hKinit hU X T₀ p.1) xpt -
          jetOnCircle X.S.hRed 4 (physTime hKinit hU X T₀ p.1) ypt) / bStar hKinit hU X ^ kappa) := by
    dsimp only [histV, histPrefactor, histF, histJet, xpt, ypt, bStar]
    rw [jetOnCircle_coe X.S 4 htMem, jetOnCircle_coe X.S 4 htMem, hDist, ← hFirstEq]
    ring
  rw [hVeq, hNorm]
  dsimp only [itemPairModulus, xpt, ypt, histH]
  rw [heightOnCircle_coe X.S htMem, heightOnCircle_coe X.S htMem, mul_assoc]

private structure FirstContactLimitPackage (Kinit : ℝ) (U : ℕ → ℝ) (C : Constants) (T₀ : ℝ)
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j) where
  Y : ℕ → ContactItem Kinit U C
  hEps : Tendsto (fun n => (Y n).S.ε) atTop (𝓝 0)
  s₀ : ℝ
  hs₀ : s₀ ∈ Icc (-T₀) 0
  D : ℝ
  hD_abs : |D| ∈ Icc (dmin Kinit U C) (dmax C)
  hD_ne : D ≠ 0
  hPastTend : Tendsto (fun n => pastTime hKinit hU (Y n) T₀) atTop (𝓝 s₀)
  hDTend : Tendsto (fun n => dSigned hKinit hU (Y n)) atTop (𝓝 D)
  hbTend : Tendsto (fun n => bStar hKinit hU (Y n)) atTop (𝓝 0)
  rLimit : ℝ → ℝ
  mLimit : ℝ → ℝ
  hrCont : Continuous rLimit
  hmCont : Continuous mLimit
  hrRange : ∀ t, rLimit t ∈ Icc (Real.exp (-(9 * T₀))) (Real.exp (9 * T₀))
  hmRange : ∀ t, mLimit t ∈ Icc (0 : ℝ) 1
  hrTend : TendstoLocallyUniformly
    (fun n t => (histH1 hKinit hU (Y n) T₀ t / Hstar hKinit hU (Y n)) ^ 3) rLimit atTop
  hmTend : TendstoLocallyUniformly
    (fun n t => histM hKinit hU (Y n) T₀ t / histH1 hKinit hU (Y n) T₀ t) mLimit atTop
  F : ℝ × ℝ → ℝ
  F₁ : ℝ × ℝ → ℝ
  F₂ : ℝ × ℝ → ℝ
  hFCont : Continuous F
  hF₁Cont : Continuous F₁
  hF₂Cont : Continuous F₂
  hFTend : TendstoLocallyUniformly (fun n (p : ℝ × ℝ) => histF hKinit hU (Y n) T₀ p.1 p.2) F atTop
  hF₁Tend : TendstoLocallyUniformly (fun n (p : ℝ × ℝ) => histF1 hKinit hU (Y n) T₀ p.1 p.2) F₁ atTop
  hF₂Tend : TendstoLocallyUniformly (fun n (p : ℝ × ℝ) => histF2 hKinit hU (Y n) T₀ p.1 p.2) F₂ atTop
  hF_deriv : ∀ t x, HasDerivAt (fun y => F (t, y)) (F₁ (t, x)) x
  hF₁_deriv : ∀ t x, HasDerivAt (fun y => F₁ (t, y)) (F₂ (t, x)) x
  hF_zero : ∀ t, F (t, 0) = 0
  W : ℝ → ℝ
  hW_def : W = fun t => Lemma01PairHistoryScale.historyPrefactor (mLimit t) (rLimit t) D meanExponent alpha
  hWCont : Continuous W
  hWTend : TendstoLocallyUniformly (fun n t => histPrefactor hKinit hU (Y n) T₀ t) W atTop
  v : ℝ × ℝ → ℝ
  hv_def : v = fun p => W p.1 * (F p - F (p.1, p.2 + D))
  hvCont : Continuous v
  hvTend : TendstoLocallyUniformly (fun n => histV hKinit hU (Y n) T₀) v atTop
  hvBound : ∀ t ∈ Icc s₀ 0, ∀ x, |v (t, x)| ≤ contactLevel Kinit U
  hvContact : |v (0, 0)| = contactLevel Kinit U
  hvPastCases : (∀ x, v (s₀, x) = 0) ∨ s₀ = -T₀

private theorem histRatio_tendsto_one {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    {Y : ℕ → ContactItem Kinit U C} (hbTend : Tendsto (fun n => bStar hKinit hU (Y n)) atTop (𝓝 0))
    {T₀ : ℝ} (hT₀ : 0 < T₀) (p : ℝ × ℝ) :
    Tendsto (fun n =>
      (Lemma01PairQuotient.firstLabelWeight (histM hKinit hU (Y n) T₀ p.1) (histH1 hKinit hU (Y n) T₀ p.1) /
        Lemma01PairQuotient.firstLabelWeight (histM hKinit hU (Y n) T₀ p.1) (histH hKinit hU (Y n) T₀ p.1 p.2)) *
      (((histH hKinit hU (Y n) T₀ p.1 p.2 +
          histH hKinit hU (Y n) T₀ p.1 (p.2 + dSigned hKinit hU (Y n))) / 2) /
        histH1 hKinit hU (Y n) T₀ p.1) ^ meanExponent)
      atTop (𝓝 1) := by
  have hH_rel (z : ℕ → ℝ) (hzB : ∃ M : ℝ, ∀ n, |z n| ≤ M) :
      Tendsto (fun n => histH hKinit hU (Y n) T₀ p.1 (z n) / histH1 hKinit hU (Y n) T₀ p.1) atTop (𝓝 1) := by
    obtain ⟨M, hM⟩ := hzB
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hTop : Tendsto (fun n => heightRelConst T₀ C * bStar hKinit hU (Y n) * M) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (hbTend.const_mul (heightRelConst T₀ C)).mul_const M
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hTop
    rw [Real.norm_eq_abs]
    exact (histH_rel_le hKinit hU (Y n) hT₀ p.1 (z n)).trans
      (mul_le_mul_of_nonneg_left (hM n) (mul_nonneg (heightRelConst_pos T₀ C).le (bStar_pos hKinit hU (Y n)).le))
  have hRx := hH_rel (fun _ => p.2) ⟨|p.2|, fun _ => le_rfl⟩
  have hRy := hH_rel (fun n => p.2 + dSigned hKinit hU (Y n))
    ⟨|p.2| + dmax C, fun n => (abs_add_le _ _).trans (add_le_add le_rfl (dSigned_abs_mem hKinit hU (Y n)).2)⟩
  let invRx (n : ℕ) := histH1 hKinit hU (Y n) T₀ p.1 / histH hKinit hU (Y n) T₀ p.1 p.2
  have hInvRx : Tendsto invRx atTop (𝓝 1) := by
    have h := hRx.inv₀ one_ne_zero
    simpa only [inv_div, inv_one] using h
  have hWlim : Tendsto (fun n =>
      Lemma01PairQuotient.firstLabelWeight (histM hKinit hU (Y n) T₀ p.1) (histH1 hKinit hU (Y n) T₀ p.1) /
        Lemma01PairQuotient.firstLabelWeight (histM hKinit hU (Y n) T₀ p.1) (histH hKinit hU (Y n) T₀ p.1 p.2))
      atTop (𝓝 1) := by
    have hExpEq : ∀ n,
        Lemma01PairQuotient.firstLabelWeight (histM hKinit hU (Y n) T₀ p.1) (histH1 hKinit hU (Y n) T₀ p.1) /
          Lemma01PairQuotient.firstLabelWeight (histM hKinit hU (Y n) T₀ p.1) (histH hKinit hU (Y n) T₀ p.1 p.2) =
        Real.exp (32 * (histM hKinit hU (Y n) T₀ p.1 / histH1 hKinit hU (Y n) T₀ p.1) *
          (1 - invRx n)) := by
      intro n
      have htMem := physTime_mem_tEnd hKinit hU (Y n) hT₀ p.1
      have hH1ne : histH1 hKinit hU (Y n) T₀ p.1 ≠ 0 :=
        (rawHeight_pos (Y n).S htMem (uStar hKinit hU (Y n))).ne'
      have hHxne : histH hKinit hU (Y n) T₀ p.1 p.2 ≠ 0 :=
        (rawHeight_pos (Y n).S htMem (rescaledLabel hKinit hU (Y n) p.2)).ne'
      simp only [Lemma01PairQuotient.firstLabelWeight, ← Real.exp_sub, invRx]
      congr 1
      field_simp [hH1ne, hHxne]
      ring
    simp_rw [hExpEq]
    have hArg : Tendsto (fun n =>
        32 * (histM hKinit hU (Y n) T₀ p.1 / histH1 hKinit hU (Y n) T₀ p.1) *
          (1 - invRx n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hTop : Tendsto (fun n => 32 * |1 - invRx n|) atTop (𝓝 0) := by
        have hSub : Tendsto (fun n => 1 - invRx n) atTop (𝓝 0) := by
          simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hInvRx
        simpa only [abs_zero, mul_zero] using hSub.abs.const_mul 32
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hTop
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 32)]
      have hmR := mRatio_mem_Icc hKinit hU (Y n) hT₀ p.1
      rw [abs_of_nonneg hmR.1]
      exact mul_le_mul_of_nonneg_right (by linarith only [hmR.2]) (abs_nonneg _)
    simpa only [Function.comp_def, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp hArg
  have hMeanLim : Tendsto (fun n =>
      (((histH hKinit hU (Y n) T₀ p.1 p.2 +
          histH hKinit hU (Y n) T₀ p.1 (p.2 + dSigned hKinit hU (Y n))) / 2) /
        histH1 hKinit hU (Y n) T₀ p.1) ^ meanExponent) atTop (𝓝 1) := by
    have hBase : Tendsto (fun n =>
        ((histH hKinit hU (Y n) T₀ p.1 p.2 +
            histH hKinit hU (Y n) T₀ p.1 (p.2 + dSigned hKinit hU (Y n))) / 2) /
          histH1 hKinit hU (Y n) T₀ p.1) atTop (𝓝 1) := by
      have hEq : ∀ n, ((histH hKinit hU (Y n) T₀ p.1 p.2 +
          histH hKinit hU (Y n) T₀ p.1 (p.2 + dSigned hKinit hU (Y n))) / 2) /
            histH1 hKinit hU (Y n) T₀ p.1 =
          (histH hKinit hU (Y n) T₀ p.1 p.2 / histH1 hKinit hU (Y n) T₀ p.1 +
            histH hKinit hU (Y n) T₀ p.1 (p.2 + dSigned hKinit hU (Y n)) / histH1 hKinit hU (Y n) T₀ p.1) / 2 := by
        intro n; ring
      simp_rw [hEq]
      simpa only [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] using (hRx.add hRy).div_const 2
    simpa only [Real.one_rpow] using hBase.rpow_const (Or.inl one_ne_zero)
  simpa only [mul_one] using hWlim.mul hMeanLim

private theorem terminalContact_itemPairModulus {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (Y : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    itemPairModulus Y.hPFact (histM hKinit hU Y T₀ 0)
      (heightOnCircle Y.S.hRed (physTime hKinit hU Y T₀ 0))
      (jetOnCircle Y.S.hRed 4 (physTime hKinit hU Y T₀ 0))
      ((rescaledLabel hKinit hU Y 0 : AddCircle (volumePeriod Y.S.h 0)))
      ((rescaledLabel hKinit hU Y (0 + dSigned hKinit hU Y) : AddCircle (volumePeriod Y.S.h 0))) =
      contactLevel Kinit U := by
  have h0 := physTime_zero hKinit hU Y hT₀
  have hs := contact_separation_spec hKinit hU Y
  have hx : ((rescaledLabel hKinit hU Y 0 : ℝ) : AddCircle (volumePeriod Y.S.h 0)) = Y.xStar := by
    simp only [rescaledLabel, mul_zero, add_zero, hs.1]
  have hy : ((rescaledLabel hKinit hU Y (0 + dSigned hKinit hU Y) : ℝ) : AddCircle (volumePeriod Y.S.h 0)) =
      Y.yStar := by
    have hL : rescaledLabel hKinit hU Y (0 + dSigned hKinit hU Y) = vStar hKinit hU Y := by
      dsimp only [rescaledLabel, dSigned]
      field_simp [(Hstar_pos hKinit hU Y).ne']
      ring
    rw [hL, hs.2.1]
  have hmEq : histM hKinit hU Y T₀ 0 = Y.S.m Y.tStar := by
    change Y.S.m (physTime hKinit hU Y T₀ 0) = _
    rw [h0]
  rw [h0, hx, hy, hmEq, Y.hContact]

private structure FirstContactClockData (Kinit : ℝ) (U : ℕ → ℝ) (C : Constants) (T₀ : ℝ)
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j) where
  Y : ℕ → ContactItem Kinit U C
  hEps : Tendsto (fun n => (Y n).S.ε) atTop (𝓝 0)
  s₀ : ℝ
  hs₀ : s₀ ∈ Icc (-T₀) 0
  D : ℝ
  hD_abs : |D| ∈ Icc (dmin Kinit U C) (dmax C)
  hD_ne : D ≠ 0
  hPastTend : Tendsto (fun n => pastTime hKinit hU (Y n) T₀) atTop (𝓝 s₀)
  hDTend : Tendsto (fun n => dSigned hKinit hU (Y n)) atTop (𝓝 D)
  rLimit : ℝ → ℝ
  mLimit : ℝ → ℝ
  hrCont : Continuous rLimit
  hmCont : Continuous mLimit
  hrRange : ∀ t, rLimit t ∈ Icc (Real.exp (-(9 * T₀))) (Real.exp (9 * T₀))
  hmRange : ∀ t, mLimit t ∈ Icc (0 : ℝ) 1
  hrTend : TendstoLocallyUniformly
    (fun n t => (histH1 hKinit hU (Y n) T₀ t / Hstar hKinit hU (Y n)) ^ 3) rLimit atTop
  hmTend : TendstoLocallyUniformly
    (fun n t => histM hKinit hU (Y n) T₀ t / histH1 hKinit hU (Y n) T₀ t) mLimit atTop
  hPastKind :
    (∀ n, (clockIso hKinit hU (Y n)).symm (pastTime hKinit hU (Y n) T₀) = 0) ∨
      (∀ n, pastTime hKinit hU (Y n) T₀ = -T₀)

private theorem exists_firstContact_clock_data {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    {X : ℕ → ContactItem Kinit U C} (hε : Tendsto (fun n => (X n).S.ε) atTop (𝓝 0))
    {T₀ : ℝ} (hT₀ : 0 < T₀) :
    Nonempty (FirstContactClockData Kinit U C T₀ hKinit hU) := by
  let reachesInitial (n : ℕ) : Prop :=
    (clockIso hKinit hU (X n)).symm (pastTime hKinit hU (X n) T₀) = 0
  obtain ⟨φ₁, hφ₁, hKind₁⟩ := Lemma01PairHistoryCases.exists_history_kind_subseq
    (a := fun n => pastTime hKinit hU (X n) T₀) (T₀ := T₀) (reachesInitial := reachesInitial)
    (fun n => (pastTime_spec hKinit hU (X n) hT₀).2.2)
  obtain ⟨φ₂, hφ₂, s₀, D, hs₀, hD_ne, hs₀Tend, hDTend⟩ :=
    Lemma01PairHistory.exists_history_and_separation_subseq (dmin_pos hKinit hU C)
      (fun n => Ico_subset_Icc_self (pastTime_spec hKinit hU (X (φ₁ n)) hT₀).1)
      (fun n => dSigned_abs_mem hKinit hU (X (φ₁ n)))
  obtain ⟨φ₃, hφ₃, rLimit, mLimit, hrCont, hmCont, hrTend₃, hmTend₃, hrRange, hmRange⟩ :=
    Lemma01PairClockCompactness.exists_firstLabelClock_limits
      (a := fun n => pastTime hKinit hU (X (φ₁ (φ₂ n))) T₀)
      (Hstar := fun n => Hstar hKinit hU (X (φ₁ (φ₂ n))))
      (H := fun n u => rawH1Clock hKinit hU (X (φ₁ (φ₂ n))) u)
      (m := fun n u => rawMClock hKinit hU (X (φ₁ (φ₂ n))) u)
      (G := fun n u => rawG1Clock hKinit hU (X (φ₁ (φ₂ n))) u)
      (χp := fun n u => rawChiClock hKinit hU (X (φ₁ (φ₂ n))) u)
      (T₀ := T₀) (A := 3) (B := 3)
      (fun n => Ico_subset_Icc_self (pastTime_spec hKinit hU (X (φ₁ (φ₂ n))) hT₀).1)
      (by norm_num)
      (fun n u hu => rawHeight_pos (X (φ₁ (φ₂ n))).S
        ⟨(rawPhysTime_mem_Icc hKinit hU (X (φ₁ (φ₂ n))) hT₀ hu).1,
         (rawPhysTime_mem_Icc hKinit hU (X (φ₁ (φ₂ n))) hT₀ hu).2.trans (X (φ₁ (φ₂ n))).htStar.2⟩
        (uStar hKinit hU (X (φ₁ (φ₂ n)))))
      (fun n => by
        dsimp only [rawH1Clock, H6]
        have h0 := rawPhysTime_zero hKinit hU (X (φ₁ (φ₂ n)))
        dsimp only [rawPhysTime] at h0
        rw [h0, Hstar])
      (fun n u hu => by
        have hMem : rawPhysTime hKinit hU (X (φ₁ (φ₂ n))) u ∈ Icc 0 (X (φ₁ (φ₂ n))).S.tEnd :=
          ⟨(rawPhysTime_mem_Icc hKinit hU (X (φ₁ (φ₂ n))) hT₀ hu).1,
           (rawPhysTime_mem_Icc hKinit hU (X (φ₁ (φ₂ n))) hT₀ hu).2.trans (X (φ₁ (φ₂ n))).htStar.2⟩
        have hm0 : 0 ≤ rawMClock hKinit hU (X (φ₁ (φ₂ n))) u := by
          change 0 ≤ (X (φ₁ (φ₂ n))).S.m (rawPhysTime hKinit hU (X (φ₁ (φ₂ n))) u)
          rw [(X (φ₁ (φ₂ n))).S.m_eq _ hMem]
          exact (rawHeight_pos (X (φ₁ (φ₂ n))).S hMem _).le
        exact ⟨hm0, (X (φ₁ (φ₂ n))).S.m_min (rawPhysTime hKinit hU (X (φ₁ (φ₂ n))) u) hMem
          (uStar hKinit hU (X (φ₁ (φ₂ n))))⟩)
      (fun n u hu => rawG1Clock_abs_le hKinit hU (X (φ₁ (φ₂ n))) hT₀ hu)
      (fun n u hu => (rawChiClock_bounds hKinit hU (X (φ₁ (φ₂ n))) hT₀ hu).2)
      (fun n u hu => hasDerivWithinAt_rawH1Clock hKinit hU (X (φ₁ (φ₂ n))) hT₀ hu)
      (fun n u hu => hasDerivWithinAt_rawMClock hKinit hU (X (φ₁ (φ₂ n))) hT₀ hu)
  let X₃ (n : ℕ) := X (φ₁ (φ₂ (φ₃ n)))
  have hPastTend₃ : Tendsto (fun n => pastTime hKinit hU (X₃ n) T₀) atTop (𝓝 s₀) :=
    hs₀Tend.comp hφ₃.tendsto_atTop
  have hDTend₃ : Tendsto (fun n => dSigned hKinit hU (X₃ n)) atTop (𝓝 D) :=
    hDTend.comp hφ₃.tendsto_atTop
  have hD_abs : |D| ∈ Icc (dmin Kinit U C) (dmax C) :=
    isClosed_Icc.mem_of_tendsto hDTend₃.abs (Eventually.of_forall fun n => dSigned_abs_mem hKinit hU (X₃ n))
  refine ⟨{
    Y := X₃
    hEps := hε.comp (hφ₁.tendsto_atTop.comp (hφ₂.tendsto_atTop.comp hφ₃.tendsto_atTop))
    s₀ := s₀
    hs₀ := hs₀
    D := D
    hD_abs := hD_abs
    hD_ne := hD_ne
    hPastTend := hPastTend₃
    hDTend := hDTend₃
    rLimit := rLimit
    mLimit := mLimit
    hrCont := hrCont
    hmCont := hmCont
    hrRange := by simpa only [show 3 * (3 : ℝ) * T₀ = 9 * T₀ by ring] using hrRange
    hmRange := hmRange
    hrTend := by simpa only [histH1] using hrTend₃
    hmTend := by simpa only [histM, histH1] using hmTend₃
    hPastKind := by
      rcases hKind₁ with hInit | hFull
      · exact Or.inl fun n => hInit (φ₂ (φ₃ n))
      · exact Or.inr fun n => hFull (φ₂ (φ₃ n)) }⟩

private structure FirstContactJetData (Kinit : ℝ) (U : ℕ → ℝ) (C : Constants) (T₀ : ℝ)
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j) extends
    FirstContactClockData Kinit U C T₀ hKinit hU where
  hbTend : Tendsto (fun n => bStar hKinit hU (Y n)) atTop (𝓝 0)
  F : ℝ × ℝ → ℝ
  F₁ : ℝ × ℝ → ℝ
  F₂ : ℝ × ℝ → ℝ
  hFCont : Continuous F
  hF₁Cont : Continuous F₁
  hF₂Cont : Continuous F₂
  hFTend : TendstoLocallyUniformly (fun n (p : ℝ × ℝ) => histF hKinit hU (Y n) T₀ p.1 p.2) F atTop
  hF₁Tend : TendstoLocallyUniformly (fun n (p : ℝ × ℝ) => histF1 hKinit hU (Y n) T₀ p.1 p.2) F₁ atTop
  hF₂Tend : TendstoLocallyUniformly (fun n (p : ℝ × ℝ) => histF2 hKinit hU (Y n) T₀ p.1 p.2) F₂ atTop
  hF_deriv : ∀ t x, HasDerivAt (fun y => F (t, y)) (F₁ (t, x)) x
  hF₁_deriv : ∀ t x, HasDerivAt (fun y => F₁ (t, y)) (F₂ (t, x)) x
  hF_zero : ∀ t, F (t, 0) = 0

private theorem exists_firstContact_jet_data {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (D₀ : FirstContactClockData Kinit U C T₀ hKinit hU) :
    Nonempty (FirstContactJetData Kinit U C T₀ hKinit hU) := by
  have hBox := histF_tail_bounds hKinit hU D₀.hEps hT₀
  have hTime := histF_timeEquicontinuous hKinit hU D₀.hEps hT₀ hBox.2.2.2
  obtain ⟨φ₄, hφ₄, F, F₁, F₂, hFTend, hF₁Tend, hF₂Tend, hF_deriv, hF₁_deriv⟩ :=
    Lemma01PairJetCompactness.exists_spatialJetLimits
      (fun n => (histF_continuous hKinit hU (D₀.Y n) hT₀).prodMk
        ((histF1_continuous hKinit hU (D₀.Y n) hT₀).prodMk (histF2_continuous hKinit hU (D₀.Y n) hT₀)))
      hTime hBox.2.2.2 hBox.1 hBox.2.1 hBox.2.2.1
      (fun n t y => (histF_hasDerivAt hKinit hU (D₀.Y n) hT₀ t y).1)
      (fun n t y => (histF_hasDerivAt hKinit hU (D₀.Y n) hT₀ t y).2.1)
      (fun n t y => (histF_hasDerivAt hKinit hU (D₀.Y n) hT₀ t y).2.2)
  have hEpsY : Tendsto (fun n => (D₀.Y (φ₄ n)).S.ε) atTop (𝓝 0) :=
    D₀.hEps.comp hφ₄.tendsto_atTop
  have hbTendY : Tendsto (fun n => bStar hKinit hU (D₀.Y (φ₄ n))) atTop (𝓝 0) := by
    have hTop : Tendsto (fun n => (D₀.Y (φ₄ n)).S.ε * max 1 C.Hout ^ omega) atTop (𝓝 0) := by
      simpa only [zero_mul] using hEpsY.mul_const (max 1 C.Hout ^ omega)
    exact squeeze_zero (fun n => (bStar_pos hKinit hU (D₀.Y (φ₄ n))).le)
      (fun n => bStar_le_scale hKinit hU (D₀.Y (φ₄ n))) hTop
  have hFCont : Continuous F :=
    hFTend.continuous (Eventually.of_forall fun n => histF_continuous hKinit hU (D₀.Y (φ₄ n)) hT₀).frequently
  have hF₁Cont : Continuous F₁ :=
    hF₁Tend.continuous (Eventually.of_forall fun n => histF1_continuous hKinit hU (D₀.Y (φ₄ n)) hT₀).frequently
  have hF₂Cont : Continuous F₂ :=
    hF₂Tend.continuous (Eventually.of_forall fun n => histF2_continuous hKinit hU (D₀.Y (φ₄ n)) hT₀).frequently
  have hF_zero : ∀ t, F (t, 0) = 0 := by
    intro t
    have hLim := (hFTend.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ (t, 0))
    exact tendsto_nhds_unique hLim (tendsto_const_nhds.congr (fun n => by
      simp only [histF, histJet, rescaledLabel, mul_zero, add_zero, sub_self, zero_div]))
  refine ⟨{
    Y := fun n => D₀.Y (φ₄ n)
    hEps := hEpsY
    s₀ := D₀.s₀
    hs₀ := D₀.hs₀
    D := D₀.D
    hD_abs := D₀.hD_abs
    hD_ne := D₀.hD_ne
    hPastTend := D₀.hPastTend.comp hφ₄.tendsto_atTop
    hDTend := D₀.hDTend.comp hφ₄.tendsto_atTop
    rLimit := D₀.rLimit
    mLimit := D₀.mLimit
    hrCont := D₀.hrCont
    hmCont := D₀.hmCont
    hrRange := D₀.hrRange
    hmRange := D₀.hmRange
    hrTend := tendstoLocallyUniformly_comp_subseq hφ₄ D₀.hrTend
    hmTend := tendstoLocallyUniformly_comp_subseq hφ₄ D₀.hmTend
    hPastKind := by
      rcases D₀.hPastKind with hInit | hFull
      · exact Or.inl fun n => hInit (φ₄ n)
      · exact Or.inr fun n => hFull (φ₄ n)
    hbTend := hbTendY
    F := F
    F₁ := F₁
    F₂ := F₂
    hFCont := hFCont
    hF₁Cont := hF₁Cont
    hF₂Cont := hF₂Cont
    hFTend := hFTend
    hF₁Tend := hF₁Tend
    hF₂Tend := hF₂Tend
    hF_deriv := hF_deriv
    hF₁_deriv := hF₁_deriv
    hF_zero := hF_zero }⟩

private theorem exists_firstContact_limit_package {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    {X : ℕ → ContactItem Kinit U C} (hε : Tendsto (fun n => (X n).S.ε) atTop (𝓝 0))
    {T₀ : ℝ} (hT₀ : 0 < T₀) :
    Nonempty (FirstContactLimitPackage Kinit U C T₀ hKinit hU) := by
  obtain ⟨D₀⟩ := exists_firstContact_clock_data hKinit hU hε hT₀
  obtain ⟨J⟩ := exists_firstContact_jet_data hKinit hU hT₀ D₀
  let W (t : ℝ) := Lemma01PairHistoryScale.historyPrefactor (J.mLimit t) (J.rLimit t) J.D meanExponent alpha
  have hWCont : Continuous W := by
    have hNum : Continuous (fun t => Real.exp (-32 * (1 - J.mLimit t)) * J.rLimit t ^ (-meanExponent / 3)) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub J.hmCont))).mul
        (J.hrCont.rpow_const (fun t => Or.inl (lt_of_lt_of_le (Real.exp_pos _) (J.hrRange t).1).ne'))
    exact hNum.div_const _
  have hWTend : TendstoLocallyUniformly (fun n t => histPrefactor hKinit hU (J.Y n) T₀ t) W atTop :=
    Lemma01PairHistoryScale.tendstoLocallyUniformly_historyPrefactor
      (Real.exp_pos _) (dmin_pos hKinit hU C) J.hmTend J.hrTend J.hDTend
      (fun n t => mRatio_mem_Icc hKinit hU (J.Y n) hT₀ t) J.hmRange
      (fun n t => rCube_mem_Icc hKinit hU (J.Y n) hT₀ t) J.hrRange
      (fun n => dSigned_abs_mem hKinit hU (J.Y n)) J.hD_abs
  let v (p : ℝ × ℝ) := W p.1 * (J.F p - J.F (p.1, p.2 + J.D))
  have hvCont : Continuous v :=
    (hWCont.comp continuous_fst).mul
      (J.hFCont.sub (J.hFCont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))))
  have hvTend : TendstoLocallyUniformly (fun n => histV hKinit hU (J.Y n) T₀) v atTop :=
    Lemma01PairWeightedProfileLimit.tendstoLocallyUniformly_weighted_pairProfile
      hWCont J.hFCont hWTend J.hFTend J.hDTend
  have hFactor : ∀ p : ℝ × ℝ, ∃ B : ℕ → ℝ,
      Tendsto B atTop (𝓝 1) ∧
      (∀ n, 0 ≤ B n) ∧
      (∀ n, |histV hKinit hU (J.Y n) T₀ p| =
        itemPairModulus (J.Y n).hPFact (histM hKinit hU (J.Y n) T₀ p.1)
          (heightOnCircle (J.Y n).S.hRed (physTime hKinit hU (J.Y n) T₀ p.1))
          (jetOnCircle (J.Y n).S.hRed 4 (physTime hKinit hU (J.Y n) T₀ p.1))
          ((rescaledLabel hKinit hU (J.Y n) p.2 : AddCircle (volumePeriod (J.Y n).S.h 0)))
          ((rescaledLabel hKinit hU (J.Y n) (p.2 + dSigned hKinit hU (J.Y n)) : AddCircle (volumePeriod (J.Y n).S.h 0))) *
        B n) := fun p =>
    ⟨_, histRatio_tendsto_one hKinit hU J.hbTend hT₀ p,
      fun n => by
        have htMem := physTime_mem_tEnd hKinit hU (J.Y n) hT₀ p.1
        have hH1pos : 0 < histH1 hKinit hU (J.Y n) T₀ p.1 :=
          rawHeight_pos (J.Y n).S htMem (uStar hKinit hU (J.Y n))
        have hHxpos : 0 < histH hKinit hU (J.Y n) T₀ p.1 p.2 :=
          rawHeight_pos (J.Y n).S htMem (rescaledLabel hKinit hU (J.Y n) p.2)
        have hHypos : 0 < histH hKinit hU (J.Y n) T₀ p.1 (p.2 + dSigned hKinit hU (J.Y n)) :=
          rawHeight_pos (J.Y n).S htMem
            (rescaledLabel hKinit hU (J.Y n) (p.2 + dSigned hKinit hU (J.Y n)))
        dsimp only [Lemma01PairQuotient.firstLabelWeight]
        exact mul_nonneg (div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          (Real.rpow_nonneg (div_nonneg (half_pos (add_pos hHxpos hHypos)).le hH1pos.le) _),
      fun n => @histV_abs_eq_pairModulus Kinit U C hKinit hU (J.Y n) (J.Y n).hPFact T₀ hT₀ p⟩
  have hvBound : ∀ t ∈ Icc J.s₀ 0, ∀ x, |v (t, x)| ≤ contactLevel Kinit U := by
    intro t _ x
    obtain ⟨Bseq, hBTend, hB0, hVeq⟩ := hFactor (t, x)
    refine Lemma01PairHistoryScale.abs_limit_le_of_contact
      (B := fun n _ => Bseq n)
      (hvTend.tendstoLocallyUniformlyOn (s := {(t, x)}))
      (by rintro p rfl; exact hBTend)
      (by
        rintro p rfl
        exact Eventually.of_forall fun n => by
          rw [hVeq n]
          exact mul_le_mul_of_nonneg_right
            ((J.Y n).hBefore (physTime hKinit hU (J.Y n) T₀ t) (physTime_mem_Icc hKinit hU (J.Y n) hT₀ t) _ _)
            (hB0 n))
      (t, x) (mem_singleton (t, x))
  have hvContact : |v (0, 0)| = contactLevel Kinit U := by
    obtain ⟨B, hBTend, _, hVeq⟩ := hFactor (0, 0)
    refine Lemma01PairHistoryScale.abs_limit_eq_of_terminalContact
      (hvTend.tendstoLocallyUniformlyOn (s := univ)) (mem_univ (0, 0)) hBTend ?_
    refine Eventually.of_forall fun n => ?_
    rw [hVeq n, terminalContact_itemPairModulus hKinit hU (J.Y n) hT₀]
  have hvPastCases : (∀ x, v (J.s₀, x) = 0) ∨ J.s₀ = -T₀ := by
    refine Lemma01PairHistoryCases.limiting_history_cases
      J.hPastTend (fun n => (pastTime_spec hKinit hU (J.Y n) hT₀).1.2.le) J.hs₀.2
      J.hbTend kappa_lt_five hvTend hvCont ?_
    rcases J.hPastKind with hInit | hFull
    · left
      intro x
      obtain ⟨A, hA⟩ := initialTrace_bound_of_item hKinit hU hT₀ x
      exact ⟨A, fun n => hA (J.Y n) (hInit n)⟩
    · right
      exact hFull
  exact ⟨{
    Y := J.Y
    hEps := J.hEps
    s₀ := J.s₀
    hs₀ := J.hs₀
    D := J.D
    hD_abs := J.hD_abs
    hD_ne := J.hD_ne
    hPastTend := J.hPastTend
    hDTend := J.hDTend
    hbTend := J.hbTend
    rLimit := J.rLimit
    mLimit := J.mLimit
    hrCont := J.hrCont
    hmCont := J.hmCont
    hrRange := J.hrRange
    hmRange := J.hmRange
    hrTend := J.hrTend
    hmTend := J.hmTend
    F := J.F
    F₁ := J.F₁
    F₂ := J.F₂
    hFCont := J.hFCont
    hF₁Cont := J.hF₁Cont
    hF₂Cont := J.hF₂Cont
    hFTend := J.hFTend
    hF₁Tend := J.hF₁Tend
    hF₂Tend := J.hF₂Tend
    hF_deriv := J.hF_deriv
    hF₁_deriv := J.hF₁_deriv
    hF_zero := J.hF_zero
    W := W
    hW_def := rfl
    hWCont := hWCont
    hWTend := hWTend
    v := v
    hv_def := rfl
    hvCont := hvCont
    hvTend := hvTend
    hvBound := hvBound
    hvContact := hvContact
    hvPastCases := hvPastCases }⟩

end RescaledClockAndLimits

section Contradiction

private theorem omega_kappa_gt_three : 3 < omega * kappa := by
  have hHi := delta_bounds.2
  have hEq : omega * kappa = (3 - Lemma01Statement.delta) * (9 / 2) := by
    rw [kappa_eq]
    unfold omega alpha
    ring
  rw [hEq]
  linarith only [hHi]

private theorem omega_kappa_sub_three_le_delta :
    omega * kappa - 3 ≤ Lemma01Statement.delta := by
  have hLo := delta_bounds.1
  have hEq : omega * kappa - 3 = (3 - Lemma01Statement.delta) * (9 / 2) - 3 := by
    rw [kappa_eq]
    unfold omega alpha
    ring
  rw [hEq]
  linarith only [hLo]

private theorem histF_global_poly_bound {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ A₀ ≥ 0, ∀ (X : ContactItem Kinit U C) (t y : ℝ),
      |histF1 hKinit hU X T₀ t y| ≤ A₀ * (1 + |y|) ∧
      |histF hKinit hU X T₀ t y| ≤ A₀ * (1 + |y|) ^ 2 := by
  let U₅ := C.C₅ ^ (5 : ℕ)
  let A₀ := (3 * U₅ * U₅ + U₅) * C.Cσ ^ kappa * heightPolyConst T₀ C
  have hA₀ : 0 ≤ A₀ := by
    have h1 : 0 ≤ C.C₅ := by linarith only [C.one_le_C₅]
    have h2 : 0 ≤ C.Cσ := by linarith only [C.one_le_Cσ]
    have h3 : 0 ≤ heightPolyConst T₀ C := by linarith only [one_le_heightPolyConst hT₀ C]
    dsimp only [A₀, U₅]
    positivity
  refine ⟨A₀, hA₀, fun X t y => ?_⟩
  have hF1_le : ∀ z : ℝ, |histF1 hKinit hU X T₀ t z| ≤ A₀ * (1 + |z|) := by
    intro z
    have hTau : physTime hKinit hU X T₀ t ∈ Icc 0 X.S.tEnd :=
      physTime_mem_tEnd hKinit hU X hT₀ t
    let zVal := rescaledLabel hKinit hU X z
    have hHpos : 0 < histH hKinit hU X T₀ t z := by
      dsimp only [histH]; exact rawHeight_pos X.S hTau zVal
    have hStarPos : 0 < Hstar hKinit hU X := Hstar_pos hKinit hU X
    have hbPos : 0 < bStar hKinit hU X := bStar_pos hKinit hU X
    have hGr (j : ℕ) (hj₁ : 1 ≤ j) (hj₇ : j ≤ 7) := graded_jet_eff X hTau zVal hj₁ hj₇
    let bEff := C.Cσ * X.S.ε * histH hKinit hU X T₀ t z ^ omega
    have hbEffPos : 0 < bEff := by
      dsimp only [bEff, histH]; exact (hGr 1 (by decide) (by decide)).1
    have hbEffLe1 : bEff ≤ 1 := by
      dsimp only [bEff, histH]; exact (hGr 1 (by decide) (by decide)).2.1
    have ha1 : |histJet hKinit hU X T₀ 1 t z| ≤ U₅ * bEff := by
      have h := (hGr 1 (by decide) (by decide)).2.2
      rw [show min ((1 : ℕ) : ℝ) kappa = 1 by
        rw [Nat.cast_one]
        exact min_eq_left (by linarith only [kappa_eq, alpha_mem_Ioo.1]), Real.rpow_one] at h
      dsimp only [zVal, histJet, bEff, histH] at *; exact h
    have ha4 : |histJet hKinit hU X T₀ 4 t z| ≤ U₅ * bEff ^ 4 := by
      have h := (hGr 4 (by decide) (by decide)).2.2
      rw [show min ((4 : ℕ) : ℝ) kappa = ((4 : ℕ) : ℝ) by
        rw [Nat.cast_ofNat]
        exact min_eq_left (by linarith only [kappa_eq, alpha_mem_Ioo.1]), Real.rpow_natCast] at h
      dsimp only [zVal, histJet, bEff, histH] at *; exact h
    have ha5 : |histJet hKinit hU X T₀ 5 t z| ≤ U₅ * bEff ^ kappa := by
      have h := (hGr 5 (by decide) (by decide)).2.2
      rw [show min ((5 : ℕ) : ℝ) kappa = kappa by
        rw [Nat.cast_ofNat]
        exact min_eq_right kappa_lt_five.le] at h
      dsimp only [zVal, histJet, bEff, histH] at *; exact h
    have hU₅Pos : 0 ≤ U₅ := pow_nonneg (by linarith only [C.one_le_C₅]) 5
    have hFirst := Lemma01PairHistoryJets.abs_rawFirst_le
      (a := fun j w => histJet hKinit hU X T₀ j t w) (y := z)
      (b := bEff) (κ := kappa) (U₁ := U₅) (U₄ := U₅) (U₅ := U₅)
      hbEffPos hbEffLe1 kappa_lt_five.le hU₅Pos hU₅Pos ha1 ha4 ha5
    let r := histH hKinit hU X T₀ t z / Hstar hKinit hU X
    have hrPos : 0 < r := div_pos hHpos hStarPos
    have hbEq : bEff = C.Cσ * r ^ omega * bStar hKinit hU X := by
      dsimp only [bEff, r, bStar]
      rw [Real.div_rpow hHpos.le hStarPos.le]
      field_simp [(Real.rpow_pos_of_pos hStarPos omega).ne']
    have hCσr : 0 ≤ C.Cσ * r ^ omega :=
      mul_nonneg (by linarith only [C.one_le_Cσ]) (Real.rpow_nonneg hrPos.le _)
    have hbPowRatio : bEff ^ kappa / bStar hKinit hU X ^ kappa =
        C.Cσ ^ kappa * r ^ (omega * kappa) := by
      rw [hbEq, Real.mul_rpow hCσr hbPos.le,
        mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hbPos kappa).ne',
        Real.mul_rpow (by linarith only [C.one_le_Cσ]) (Real.rpow_nonneg hrPos.le _),
        ← Real.rpow_mul hrPos.le]
    have hRhoAbs : |histRho hKinit hU X T₀ t z| = r ^ (-3 : ℝ) := by
      have hRhoPos : 0 < histRho hKinit hU X T₀ t z := pow_pos (div_pos hStarPos hHpos) 3
      rw [abs_of_pos hRhoPos, histRho]
      have hInv : Hstar hKinit hU X / histH hKinit hU X T₀ t z = r⁻¹ := by
        dsimp only [r]; rw [inv_div]
      rw [hInv, inv_pow, ← Real.rpow_natCast r 3, ← Real.rpow_neg hrPos.le]
      norm_num
    have hExpComb : r ^ (-3 : ℝ) * r ^ (omega * kappa) = r ^ (omega * kappa - 3) := by
      rw [← Real.rpow_add hrPos]
      congr 1
      ring
    have hPoly : r ^ (omega * kappa - 3) ≤ heightPolyConst T₀ C * (1 + |z|) := by
      have hδPos : 0 < Lemma01Statement.delta := by linarith only [delta_mem_Icc.1]
      have hBnd := histH_poly_bound hKinit hU X hT₀ t z
      have hbLe1 : bStar hKinit hU X ≤ 1 := bStar_le_one hKinit hU X
      have hBy : bStar hKinit hU X * |z| ≤ |z| :=
        mul_le_of_le_one_left (abs_nonneg z) hbLe1
      have hP : r ^ Lemma01Statement.delta ≤ heightPolyConst T₀ C * (1 + |z|) :=
        hBnd.trans (mul_le_mul_of_nonneg_left (by linarith only [hBy])
          (by linarith only [one_le_heightPolyConst hT₀ C]))
      have hP1 : 1 ≤ heightPolyConst T₀ C * (1 + |z|) :=
        one_le_mul_of_one_le_of_one_le (one_le_heightPolyConst hT₀ C) (by linarith only [abs_nonneg z])
      have hPPos : 0 ≤ heightPolyConst T₀ C * (1 + |z|) := by linarith only [hP1]
      have hrLe : r ≤ (heightPolyConst T₀ C * (1 + |z|)) ^ (1 / Lemma01Statement.delta) := by
        have hPow := Real.rpow_le_rpow (Real.rpow_nonneg hrPos.le _) hP (one_div_nonneg.mpr hδPos.le)
        rwa [← Real.rpow_mul hrPos.le, mul_one_div_cancel hδPos.ne', Real.rpow_one] at hPow
      have hExpNonneg : 0 ≤ omega * kappa - 3 := (sub_pos.mpr omega_kappa_gt_three).le
      have hPow2 := Real.rpow_le_rpow hrPos.le hrLe hExpNonneg
      rw [← Real.rpow_mul hPPos] at hPow2
      have hExpLe1 : 1 / Lemma01Statement.delta * (omega * kappa - 3) ≤ 1 := by
        rw [one_div_mul_eq_div]
        exact div_le_one_of_le₀ omega_kappa_sub_three_le_delta hδPos.le
      have hP3 : (heightPolyConst T₀ C * (1 + |z|)) ^ (1 / Lemma01Statement.delta * (omega * kappa - 3)) ≤
          heightPolyConst T₀ C * (1 + |z|) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hP1 hExpLe1
      exact hPow2.trans hP3
    have hbDenPos : 0 < bStar hKinit hU X ^ kappa := Real.rpow_pos_of_pos hbPos _
    have hPrePos : 0 ≤ (3 * U₅ * U₅ + U₅) * C.Cσ ^ kappa :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith only [C.one_le_Cσ]) _)
    rw [histF1, abs_div, abs_of_pos hbDenPos, abs_mul, hRhoAbs]
    calc
      r ^ (-3 : ℝ) * |Lemma01PairHistoryJets.rawFirst (fun j w => histJet hKinit hU X T₀ j t w) z| /
          bStar hKinit hU X ^ kappa
        ≤ r ^ (-3 : ℝ) * ((3 * U₅ * U₅ + U₅) * bEff ^ kappa) / bStar hKinit hU X ^ kappa :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hFirst (Real.rpow_nonneg hrPos.le _))
            hbDenPos.le
      _ = (3 * U₅ * U₅ + U₅) * (r ^ (-3 : ℝ) * (bEff ^ kappa / bStar hKinit hU X ^ kappa)) := by ring
      _ = (3 * U₅ * U₅ + U₅) * C.Cσ ^ kappa * r ^ (omega * kappa - 3) := by
          rw [hbPowRatio]
          calc
            (3 * U₅ * U₅ + U₅) * (r ^ (-3 : ℝ) * (C.Cσ ^ kappa * r ^ (omega * kappa)))
              = (3 * U₅ * U₅ + U₅) * C.Cσ ^ kappa * (r ^ (-3 : ℝ) * r ^ (omega * kappa)) := by ring
            _ = (3 * U₅ * U₅ + U₅) * C.Cσ ^ kappa * r ^ (omega * kappa - 3) := by rw [hExpComb]
      _ ≤ (3 * U₅ * U₅ + U₅) * C.Cσ ^ kappa * (heightPolyConst T₀ C * (1 + |z|)) :=
          mul_le_mul_of_nonneg_left hPoly hPrePos
      _ = A₀ * (1 + |z|) := by dsimp only [A₀]; ring
  refine ⟨hF1_le y, ?_⟩
  have hF0 : histF hKinit hU X T₀ t 0 = 0 := by
    simp only [histF, histJet, rescaledLabel, mul_zero, add_zero, sub_self, zero_div]
  have hDeriv : ∀ z ∈ uIcc (0 : ℝ) y,
      HasDerivWithinAt (histF hKinit hU X T₀ t) (histF1 hKinit hU X T₀ t z) (uIcc (0 : ℝ) y) z :=
    fun z _ => (histF_hasDerivAt hKinit hU X hT₀ t z).1.hasDerivWithinAt
  have hBd : ∀ z ∈ uIcc (0 : ℝ) y, ‖histF1 hKinit hU X T₀ t z‖ ≤ A₀ * (1 + |y|) := by
    intro z hz
    have hzAbs : |z| ≤ |y| := by
      rcases le_total (0 : ℝ) y with hy | hy
      · rw [uIcc_of_le hy] at hz
        rw [abs_of_nonneg hz.1, abs_of_nonneg hy]
        exact hz.2
      · rw [uIcc_of_ge hy] at hz
        rw [abs_of_nonpos hz.2, abs_of_nonpos hy]
        linarith only [hz.1]
    rw [Real.norm_eq_abs]
    exact (hF1_le z).trans (mul_le_mul_of_nonneg_left (by linarith only [hzAbs]) hA₀)
  have hMVT := (convex_uIcc (𝕜 := ℝ) (0 : ℝ) y).norm_image_sub_le_of_norm_hasDerivWithin_le
    hDeriv hBd left_mem_uIcc right_mem_uIcc
  rw [hF0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hMVT
  calc
    |histF hKinit hU X T₀ t y| ≤ A₀ * (1 + |y|) * |y| := hMVT
    _ ≤ A₀ * (1 + |y|) * (1 + |y|) :=
      mul_le_mul_of_nonneg_left (by linarith only [abs_nonneg y])
        (mul_nonneg hA₀ (by linarith only [abs_nonneg y]))
    _ = A₀ * (1 + |y|) ^ 2 := by ring

private theorem neg_extendedCylinderPsi_temperateGrowth {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (3 / 2)) :
    Function.HasTemperateGrowth
      (fun ξ : ℝ => -(DropFormation.Manuscript.AppD.Lemma01FrequencyBounds.extendedCylinderPsi θ
        (2 * Real.pi * ξ) : ℂ)) := by
  have he : |(θ - 1) / 3| ≤ 1 := abs_le.mpr ⟨by linarith only [hθ.1], by linarith only [hθ.2]⟩
  have hCw := DropFormation.Manuscript.AppC.Lemma04OffZeroKernel.cylinderWeighted_temperate
    (R := 1) (e := (θ - 1) / 3) (K := 1) zero_le_one (by norm_num : (1 : ℝ) ∈ Icc (1 / 2) 2) he 0
  let scl : ℝ →L[ℝ] ℝ := (2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ
  have hComp : Function.HasTemperateGrowth
      (fun ξ : ℝ => DropFormation.Manuscript.AppC.Lemma04OffZeroKernel.cylinderWeighted 1 ((θ - 1) / 3) 0
        (2 * Real.pi * ξ)) := by
    change Function.HasTemperateGrowth
      (DropFormation.Manuscript.AppC.Lemma04OffZeroKernel.cylinderWeighted 1 ((θ - 1) / 3) 0 ∘ scl)
    exact hCw.comp scl.hasTemperateGrowth
  have hSub := hComp.sub (Function.HasTemperateGrowth.const
    (DropFormation.Manuscript.AppC.Lemma04OffZeroKernel.cylinderWeighted 1 ((θ - 1) / 3) 0 0))
  have hMul := (Function.HasTemperateGrowth.const (6 : ℂ)).mul hSub
  rw [show (fun ξ : ℝ => -(DropFormation.Manuscript.AppD.Lemma01FrequencyBounds.extendedCylinderPsi θ
      (2 * Real.pi * ξ) : ℂ)) =
      (fun ξ : ℝ => 6 * (DropFormation.Manuscript.AppC.Lemma04OffZeroKernel.cylinderWeighted 1 ((θ - 1) / 3) 0
        (2 * Real.pi * ξ) -
        DropFormation.Manuscript.AppC.Lemma04OffZeroKernel.cylinderWeighted 1 ((θ - 1) / 3) 0 0)) from
    funext fun ξ => (Lemma01PairKernelSymbol.cylinderWeighted_sub_zero_eq_neg_psi θ (2 * Real.pi * ξ)).symm]
  exact hMul

private noncomputable def sliceOfSetting {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) (t : ℝ) (ht : t ∈ Ioc 0 S.tEnd) :
    @AppF.Lemma03Statement.Slice S.L ⟨S.hL⟩ :=
  letI : Fact (0 < S.L) := ⟨S.hL⟩
  { h := S.h t
    v := S.u t
    p := S.π t
    smooth := (S.hSmooth t ht).of_le (by simp)
    pos := S.hPos t (Ioc_subset_Icc_self ht)
    stokes := S.hStokes t (Ioc_subset_Icc_self ht) }

private theorem sliceHypothesesOfSetting {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) (t : ℝ) (ht : t ∈ Ioc 0 S.tEnd) :
    @AppD.Lemma02Statement.SliceHypotheses S.L ⟨S.hL⟩ (sliceOfSetting S t ht)
      alpha omega kappa 1 C.C₄ C.C₅ C.Cσ S.ε (fun s => S.Z s t) := by
  let _hL : Fact (0 < S.L) := ⟨S.hL⟩
  have htIcc : t ∈ Icc 0 S.tEnd := Ioc_subset_Icc_self ht
  refine
    { smoothInf := S.hSmooth t ht
      inverseAxial := fun s => S.hRed.inverseAxial s t htIcc
      errorSmooth := ((jointSpatialJets_rawErrorRatio S).of_le (k := 4) (by decide)).slices ⟨t, htIcc⟩
      tension_ratio := fun z => ?_
      first_jet := fun z => by
        dsimp only [sliceOfSetting]
        simpa only [pow_one] using S.envelope_jets t htIcc z 1 (by decide)
      jets := fun z j hj₁ hj₄ => by
        rw [one_mul]
        exact S.envelope_jets t htIcc z j ⟨hj₁, hj₄⟩
      fourth_modulus := fun x y hxy => by
        have h := S.envelope_holder t htIcc x y hxy
        rwa [← kappa_eq]
      graded_jets := fun z j hj => S.graded_jets t htIcc z j hj }
  have hz : z = S.Z (S.A z t) t := (S.hRed.inverseLeft z t htIcc).symm
  have hTension : (sliceOfSetting S t ht).tension = tension 1 1 S.h S.u S.π t := rfl
  change 0 < (sliceOfSetting S t ht).tension / liftCircle S.L (S.h t) z ∧
    (sliceOfSetting S t ht).tension / liftCircle S.L (S.h t) z < 3 / 2
  rw [hTension, hz]
  exact S.tension_ratio t htIcc (S.A z t)

private theorem exists_contactItem_seq {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (_hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    {ε₀D : ℝ} (hε₀D : 0 < ε₀D)
    (hNo : ¬ (∃ ε₀, 0 < ε₀ ∧
      ∀ (S : Setting Kinit U C), S.ε ≤ ε₀ → conclusion S (Real.exp 32 * contactLevel Kinit U))) :
    ∃ Y : ℕ → ContactItem Kinit U C,
      (∀ n, (Y n).S.ε ≤ ε₀D) ∧ Tendsto (fun n => (Y n).S.ε) atTop (𝓝 0) := by
  let P : Setting Kinit U C → ℝ := fun S => volumePeriod S.h 0
  have hP : ∀ S : Setting Kinit U C, 0 < P S := fun S =>
    have h0 := left_mem_Icc.mpr S.htEnd
    volumePeriod_pos S.hL (S.hEulerianJets.slices ⟨0, h0⟩).continuous (S.hPos 0 h0)
  let score : (S : Setting Kinit U C) → ℝ → AddCircle (P S) × AddCircle (P S) → ℝ :=
    fun S t z =>
      @itemPairModulus Kinit U C S ⟨hP S⟩ (S.m t) (heightOnCircle S.hRed t)
        (jetOnCircle S.hRed 4 t) z.1 z.2
  have hCont : ∀ S : Setting Kinit U C,
      ContinuousOn (fun y : ℝ × (AddCircle (P S) × AddCircle (P S)) => score S y.1 y.2)
        (Icc 0 S.tEnd ×ˢ univ) := fun S =>
    @circlePairScore_continuousOn Kinit U C S ⟨hP S⟩
  have hInitial : ∀ (S : Setting Kinit U C) (z : AddCircle (P S) × AddCircle (P S)),
      score S 0 z < contactLevel Kinit U := by
    intro S z
    let _hPS : Fact (0 < P S) := ⟨hP S⟩
    have h0 := left_mem_Icc.mpr S.htEnd
    have hHpos : ∀ x : AddCircle (P S), 0 < heightOnCircle S.hRed 0 x := by
      intro x
      induction x using Quotient.inductionOn with
      | _ x =>
        rw [heightOnCircle_coe S h0 x]
        exact rawHeight_pos S h0 x
    have hmLe : ∀ x : AddCircle (P S), S.m 0 ≤ heightOnCircle S.hRed 0 x := by
      intro x
      induction x using Quotient.inductionOn with
      | _ x =>
        rw [heightOnCircle_coe S h0 x]
        exact S.m_min 0 h0 x
    have hLe : score S 0 z ≤ Kinit :=
      Lemma01ContactSequence.initial_pairModulus_le S.hε hKinit hHpos hmLe S.initial_pair_modulus z.1 z.2
    have hLt : Kinit < contactLevel Kinit U :=
      lt_of_lt_of_le (by linarith) (le_max_left _ _)
    exact lt_of_le_of_lt hLe hLt
  have hHits : ∀ ρ : ℝ, 0 < ρ →
      ∃ S : Setting Kinit U C, 0 < S.ε ∧ S.ε < ρ ∧
        ∃ t ∈ Icc 0 S.tEnd, ∃ z, contactLevel Kinit U ≤ score S t z := by
    intro ρ hρ
    have hρ2 : 0 < ρ / 2 := half_pos hρ
    have hEx : ∃ S : Setting Kinit U C, S.ε ≤ ρ / 2 ∧
        ¬ conclusion S (Real.exp 32 * contactLevel Kinit U) := by
      by_contra hAll
      push Not at hAll
      exact hNo ⟨ρ / 2, hρ2, hAll⟩
    obtain ⟨S, hSε, hNotConc⟩ := hEx
    refine ⟨S, S.hε, lt_of_le_of_lt hSε (half_lt_self hρ), ?_⟩
    by_contra hNever
    push Not at hNever
    apply hNotConc
    intro t ht x y
    let _hPS : Fact (0 < P S) := ⟨hP S⟩
    have hHpos : ∀ u : AddCircle (P S), 0 < heightOnCircle S.hRed t u := by
      intro u
      induction u using Quotient.inductionOn with
      | _ u =>
        rw [heightOnCircle_coe S ht u]
        exact rawHeight_pos S ht u
    have hmPos : 0 ≤ S.m t := by
      rw [S.m_eq t ht]
      exact (rawHeight_pos S ht (S.center t)).le
    have hScoreLe : ∀ z w : AddCircle (P S),
        Lemma01PairQuotient.pairModulus S.ε kappa meanExponent alpha (S.m t)
          (heightOnCircle S.hRed t) (jetOnCircle S.hRed 4 t) z w ≤ contactLevel Kinit U :=
      fun z w => (hNever t ht (z, w)).le
    have hInc := Lemma01FirstContactSeparation.increment_bound_of_weighted_bound
      S.hε alpha_mem_Ioo.1 hmPos hHpos hScoreLe x y
    exact hInc
  obtain ⟨Sseq, hEps, hItem⟩ := Lemma01ContactSequence.exists_firstContact_sequence hP hCont hInitial hHits
  have hCeEv : ∀ᶠ n in atTop,
      C.Ce * (1 + C.Cσ) ^ kappa * ((Sseq n).ε * max 1 C.Hout ^ omega) ^ (1 / 2 : ℝ) ≤ 1 / 4 := by
    have hArg : Tendsto (fun n => (Sseq n).ε * max 1 C.Hout ^ omega) atTop (𝓝 0) := by
      simpa only [zero_mul] using hEps.mul_const (max 1 C.Hout ^ omega)
    have hPow : Tendsto (fun n =>
        C.Ce * (1 + C.Cσ) ^ kappa * ((Sseq n).ε * max 1 C.Hout ^ omega) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have hR : Tendsto (fun n => ((Sseq n).ε * max 1 C.Hout ^ omega) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
        simpa only [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
          hArg.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))
      simpa only [mul_zero] using hR.const_mul (C.Ce * (1 + C.Cσ) ^ kappa)
    exact (hPow.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h => h.le
  have hScaleEv : ∀ᶠ n in atTop, C.Cσ * (Sseq n).ε * max 1 C.Hout ^ omega ≤ 1 := by
    have hProd : Tendsto (fun n => C.Cσ * (Sseq n).ε * max 1 C.Hout ^ omega) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (hEps.const_mul C.Cσ).mul_const (max 1 C.Hout ^ omega)
    exact (hProd.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
  have hEpsDEv : ∀ᶠ n in atTop, (Sseq n).ε ≤ ε₀D :=
    (hEps.eventually (gt_mem_nhds hε₀D)).mono fun _ h => h.le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hCeEv.and (hScaleEv.and hEpsDEv))
  let Y : ℕ → ContactItem Kinit U C := fun n =>
    let k := n + N₀
    let hSpec := (hItem k).2
    let tStar := hSpec.choose
    let htStarSpec := hSpec.choose_spec
    let zStar := htStarSpec.2.choose
    let hzSpec := htStarSpec.2.choose_spec
    { S := Sseq k
      hPFact := ⟨hP (Sseq k)⟩
      hCeSmall := (hN₀ k (Nat.le_add_left N₀ n)).1
      hScaleSmall := (hN₀ k (Nat.le_add_left N₀ n)).2.1
      tStar := tStar
      htStar := htStarSpec.1
      xStar := zStar.1
      yStar := zStar.2
      hContact := hzSpec.1
      hBefore := fun τ hτ z w => by
        rcases eq_or_lt_of_le hτ.2 with rfl | hlt
        · exact hzSpec.2.2 (z, w)
        · exact (hzSpec.2.1 τ ⟨hτ.1, hlt⟩ (z, w)).le }
  refine ⟨Y, fun n => (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).2.2, ?_⟩
  exact hEps.comp (tendsto_add_atTop_nat N₀)

private noncomputable def packageSubseq {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants} {T₀ : ℝ}
    {hKinit : 0 ≤ Kinit} {hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j}
    (J : FirstContactLimitPackage Kinit U C T₀ hKinit hU)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    FirstContactLimitPackage Kinit U C T₀ hKinit hU where
  Y := fun n => J.Y (φ n)
  hEps := J.hEps.comp hφ.tendsto_atTop
  s₀ := J.s₀
  hs₀ := J.hs₀
  D := J.D
  hD_abs := J.hD_abs
  hD_ne := J.hD_ne
  hPastTend := J.hPastTend.comp hφ.tendsto_atTop
  hDTend := J.hDTend.comp hφ.tendsto_atTop
  hbTend := J.hbTend.comp hφ.tendsto_atTop
  rLimit := J.rLimit
  mLimit := J.mLimit
  hrCont := J.hrCont
  hmCont := J.hmCont
  hrRange := J.hrRange
  hmRange := J.hmRange
  hrTend := tendstoLocallyUniformly_comp_subseq hφ J.hrTend
  hmTend := tendstoLocallyUniformly_comp_subseq hφ J.hmTend
  F := J.F
  F₁ := J.F₁
  F₂ := J.F₂
  hFCont := J.hFCont
  hF₁Cont := J.hF₁Cont
  hF₂Cont := J.hF₂Cont
  hFTend := tendstoLocallyUniformly_comp_subseq hφ J.hFTend
  hF₁Tend := tendstoLocallyUniformly_comp_subseq hφ J.hF₁Tend
  hF₂Tend := tendstoLocallyUniformly_comp_subseq hφ J.hF₂Tend
  hF_deriv := J.hF_deriv
  hF₁_deriv := J.hF₁_deriv
  hF_zero := J.hF_zero
  W := J.W
  hW_def := J.hW_def
  hWCont := J.hWCont
  hWTend := tendstoLocallyUniformly_comp_subseq hφ J.hWTend
  v := J.v
  hv_def := J.hv_def
  hvCont := J.hvCont
  hvTend := tendstoLocallyUniformly_comp_subseq hφ J.hvTend
  hvBound := J.hvBound
  hvContact := J.hvContact
  hvPastCases := J.hvPastCases

private theorem measurable_baseReaction {q : ℝ} {Q s e u : ℝ → ℝ}
    (hQ : Measurable Q) (hs : Measurable s) (he : Measurable e) (hu : Measurable u) :
    Measurable (fun t => Lemma01Damping.baseReaction q (Q t) (s t) (e t) (u t)) := by
  unfold Lemma01Damping.baseReaction Lemma01Damping.logWeightRate
  exact ((measurable_const.mul (measurable_const.add he)).sub
    ((measurable_const.mul hQ).mul hu)).add
    (measurable_const.mul ((hs.add ((measurable_const.add he).mul hu)).sub (hQ.mul (hu.pow_const 2))))

private theorem baseReaction_lower_bound {q Q s e u : ℝ}
    (hq : q ∈ Icc (1 : ℝ) 3) (hQ : Q ∈ Icc (1 : ℝ) (3 / 2))
    (hs : s ∈ Icc (0 : ℝ) 3) (he : |e| ≤ 1 / 400) (hu : u ∈ Icc (0 : ℝ) 1) :
    (-200 : ℝ) ≤ Lemma01Damping.baseReaction q Q s e u := by
  have ⟨he1, _⟩ := abs_le.mp he
  have h1e : 0 ≤ 1 + e := by linarith only [he1]
  have h11q : 0 ≤ 11 - q := by linarith only [hq.2]
  have hBase1 : 0 ≤ (11 - q) * (1 + e) := mul_nonneg h11q h1e
  have hQu : Q * u ≤ 3 / 2 := by
    calc
      Q * u ≤ (3 / 2) * 1 := mul_le_mul hQ.2 hu.2 hu.1 (by norm_num)
      _ = 3 / 2 := mul_one _
  have h10q : 0 ≤ 10 - q := by linarith only [hq.2]
  have hBase2 : (10 - q) * Q * u ≤ 9 * (3 / 2) := by
    calc
      (10 - q) * Q * u = (10 - q) * (Q * u) := by ring
      _ ≤ 9 * (3 / 2) := mul_le_mul (by linarith only [hq.1]) hQu
          (mul_nonneg (by linarith only [hQ.1]) hu.1) (by norm_num)
  have heu : (1 + e) * u ≤ 2 * 1 :=
    mul_le_mul (by linarith only [(abs_le.mp he).2]) hu.2 hu.1 (by norm_num)
  have hQu2 : 0 ≤ Q * u ^ 2 := mul_nonneg (by linarith only [hQ.1]) (sq_nonneg u)
  dsimp only [Lemma01Damping.baseReaction, Lemma01Damping.logWeightRate]
  linarith only [hBase1, hBase2, hs.2, heu, hQu2]

private structure WeakHistoryData {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants} {T₀ : ℝ}
    {hKinit : 0 ≤ Kinit} {hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j}
    (J : FirstContactLimitPackage Kinit U C T₀ hKinit hU) where
  cSeq : ℕ → ℝ → ℝ
  θ₀Seq : ℕ → ℝ → ℝ
  hcMeas : ∀ n, Measurable (cSeq n)
  hθCont : ∀ n, Continuous (θ₀Seq n)
  hcBounds : ∀ n t, cSeq n t ∈ Icc (-200 : ℝ) (-1)
  hθBounds : ∀ n t, θ₀Seq n t ∈ Icc (0 : ℝ) (3 / 2)
  cLim : ℝ → ℝ
  θLim : ℝ → ℝ
  hcLimMeas : Measurable cLim
  hθLimMeas : Measurable θLim
  hcLimBounds : ∀ t, cLim t ∈ Icc (-200 : ℝ) (-1)
  hθLimBounds : ∀ t, θLim t ∈ Icc (0 : ℝ) (3 / 2)
  hcWeak : ∀ (G : ℝ → ℂ), AEStronglyMeasurable G (volume.restrict (Ioo J.s₀ 0)) →
    (∃ M : ℝ, ∀ t, ‖G t‖ ≤ M) →
    ∀ (L : ℂ →L[ℝ] ℝ),
      Tendsto (fun n => ∫ t in Ioo J.s₀ 0, cSeq n t * L (G t)) atTop
        (𝓝 (∫ t in Ioo J.s₀ 0, cLim t * L (G t)))
  hθWeak : ∀ (G : ℝ → ℂ), AEStronglyMeasurable G (volume.restrict (Ioo J.s₀ 0)) →
    (∃ M : ℝ, ∀ t, ‖G t‖ ≤ M) →
    ∀ (L : ℂ →L[ℝ] ℝ),
      Tendsto (fun n => ∫ t in Ioo J.s₀ 0, θ₀Seq n t * L (G t)) atTop
        (𝓝 (∫ t in Ioo J.s₀ 0, θLim t * L (G t)))
  hcSeq_eq : ∀ n, ∀ t ∈ Ioo (pastTime hKinit hU (J.Y n) T₀) 0,
    let τ := physTime hKinit hU (J.Y n) T₀ t
    let H₁ := histH1 hKinit hU (J.Y n) T₀ t
    let m := histM hKinit hU (J.Y n) T₀ t
    let Q := tension 1 1 (J.Y n).S.h (J.Y n).S.u (J.Y n).S.π τ / m
    let s := rawChiClock hKinit hU (J.Y n) t
    let e₀ := rawClosure (J.Y n).S 0 τ (uStar hKinit hU (J.Y n))
    cSeq n t = Lemma01Damping.baseReaction meanExponent Q s e₀ (m / H₁)
  hθ₀Seq_eq : ∀ n t,
    θ₀Seq n t = tension 1 1 (J.Y n).S.h (J.Y n).S.u (J.Y n).S.π (physTime hKinit hU (J.Y n) T₀ t) /
      histH1 hKinit hU (J.Y n) T₀ t

private structure WeakSubseqPackage {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants} {T₀ : ℝ}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (J : FirstContactLimitPackage Kinit U C T₀ hKinit hU) where
  φ : ℕ → ℕ
  hφ : StrictMono φ
  Jsub : FirstContactLimitPackage Kinit U C T₀ hKinit hU
  hJsub : Jsub = packageSubseq J hφ
  weak : WeakHistoryData Jsub

private theorem exists_weakHistoryData {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants} {T₀ : ℝ}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (hT₀ : 0 < T₀) (J : FirstContactLimitPackage Kinit U C T₀ hKinit hU) :
    Nonempty (WeakSubseqPackage hKinit hU J) := by
  let θ₀Raw (n : ℕ) (t : ℝ) : ℝ :=
    tension 1 1 (J.Y n).S.h (J.Y n).S.u (J.Y n).S.π (physTime hKinit hU (J.Y n) T₀ t) /
      histH1 hKinit hU (J.Y n) T₀ t
  have hθ₀Cont : ∀ n, Continuous (θ₀Raw n) := fun n => by
    have hT : Continuous (fun t =>
        tension 1 1 (J.Y n).S.h (J.Y n).S.u (J.Y n).S.π (physTime hKinit hU (J.Y n) T₀ t)) :=
      (continuousOn_iff_continuous_domRestrict.mp (J.Y n).S.hTensionCont).comp
        ((physTime_continuous hKinit hU (J.Y n) T₀).subtype_mk (fun t => physTime_mem_tEnd hKinit hU (J.Y n) hT₀ t))
    have hH : Continuous (fun t => histH1 hKinit hU (J.Y n) T₀ t) := by
      have hComp := (histH_continuous hKinit hU (J.Y n) hT₀).comp
        (Continuous.prodMk continuous_id continuous_const : Continuous fun t : ℝ => (t, (0 : ℝ)))
      simpa only [Function.comp_def, histH1, rawH1Clock, H6, histH, rescaledLabel, mul_zero,
        add_zero, physTime, rawPhysTime] using hComp
    have hHne : ∀ t, histH1 hKinit hU (J.Y n) T₀ t ≠ 0 := fun t =>
      (rawHeight_pos (J.Y n).S (physTime_mem_tEnd hKinit hU (J.Y n) hT₀ t) (uStar hKinit hU (J.Y n))).ne'
    exact hT.div hH hHne
  have hθ₀B : ∀ n t, θ₀Raw n t ∈ Icc (0 : ℝ) (3 / 2) := fun n t => by
    have h := (J.Y n).S.tension_ratio (physTime hKinit hU (J.Y n) T₀ t)
      (physTime_mem_tEnd hKinit hU (J.Y n) hT₀ t) (uStar hKinit hU (J.Y n))
    change 0 < θ₀Raw n t ∧ θ₀Raw n t < 3 / 2 at h
    exact ⟨h.1.le, h.2.le⟩
  let chiMeas (n : ℕ) (t : ℝ) : ℝ :=
    -6 * deriv (J.Y n).S.m (physTime hKinit hU (J.Y n) T₀ t)
  have hChiMeas : ∀ n, Measurable (chiMeas n) := fun n =>
    measurable_const.mul ((measurable_deriv (J.Y n).S.m).comp (physTime_continuous hKinit hU (J.Y n) T₀).measurable)
  have hChiEq : ∀ n, ∀ t ∈ Ioo (pastTime hKinit hU (J.Y n) T₀) 0,
      chiMeas n t = rawChiClock hKinit hU (J.Y n) t := by
    intro n t ht
    have heSpec := clockIso_spec hKinit hU (J.Y n)
    have haSpec := pastTime_spec hKinit hU (J.Y n) hT₀
    have hEnd0 : (clockIso hKinit hU (J.Y n)) (TPhys (J.Y n)) = 0 := heSpec.1
    have hMono : StrictMono (clockIso hKinit hU (J.Y n)).symm :=
      (clockIso hKinit hU (J.Y n)).symm.strictMono
    have htIcc : t ∈ Icc (pastTime hKinit hU (J.Y n) T₀) 0 := ⟨ht.1.le, ht.2.le⟩
    have hHt : Lemma01PairCompactness.historyTime (pastTime hKinit hU (J.Y n) T₀) t = t :=
      Lemma01PairCompactness.historyTime_eq_on htIcc
    have hSymm0 : 0 < (clockIso hKinit hU (J.Y n)).symm t := by
      have hLe : 0 ≤ (clockIso hKinit hU (J.Y n)).symm (pastTime hKinit hU (J.Y n) T₀) :=
        (clockIso_symm_mem_Icc hKinit hU (J.Y n) hT₀
          (left_mem_Icc.mpr (pastTime_spec hKinit hU (J.Y n) hT₀).1.2.le)).1
      exact lt_of_le_of_lt hLe (hMono ht.1)
    have hSymmT : (clockIso hKinit hU (J.Y n)).symm t < TPhys (J.Y n) := by
      have hLt := hMono ht.2
      rwa [← hEnd0, OrderIso.symm_apply_apply] at hLt
    have hTauIoo : physTime hKinit hU (J.Y n) T₀ t ∈ Ioo 0 (J.Y n).S.tEnd := by
      change rawPhysTime hKinit hU (J.Y n)
        (Lemma01PairCompactness.historyTime (pastTime hKinit hU (J.Y n) T₀) t) ∈ _
      rw [hHt, rawPhysTime]
      have h6T : 6 * TPhys (J.Y n) = (J.Y n).tStar := by rw [TPhys]; ring
      exact ⟨by linarith only [hSymm0], by linarith only [hSymmT, h6T, (J.Y n).htStar.2]⟩
    have hDm := ((J.Y n).S.m_deriv (physTime hKinit hU (J.Y n) T₀ t)
      ⟨hTauIoo.1.le, hTauIoo.2.le⟩).hasDerivAt (Icc_mem_nhds hTauIoo.1 hTauIoo.2)
    have hDerivEq : deriv (J.Y n).S.m (physTime hKinit hU (J.Y n) T₀ t) =
        (1 - (tension 1 1 (J.Y n).S.h (J.Y n).S.u (J.Y n).S.π (physTime hKinit hU (J.Y n) T₀ t) -
          sectionError 1 1 (J.Y n).S.h (J.Y n).S.u (J.Y n).S.π
            ((J.Y n).S.Z ((J.Y n).S.center (physTime hKinit hU (J.Y n) T₀ t))
              (physTime hKinit hU (J.Y n) T₀ t))
            (physTime hKinit hU (J.Y n) T₀ t)) /
          (J.Y n).S.m (physTime hKinit hU (J.Y n) T₀ t)) / 6 := hDm.deriv
    have hmPos : 0 < (J.Y n).S.m (physTime hKinit hU (J.Y n) T₀ t) := by
      rw [(J.Y n).S.m_eq _ ⟨hTauIoo.1.le, hTauIoo.2.le⟩]
      exact rawHeight_pos (J.Y n).S ⟨hTauIoo.1.le, hTauIoo.2.le⟩ _
    dsimp only [chiMeas]
    rw [hDerivEq]
    dsimp only [rawChiClock, rawMClock, m6, rawErrorRatio, rawHeight, labelHeight, rawPhysTime, physTime]
    rw [hHt]
    have h6Mem : 6 * (clockIso hKinit hU (J.Y n)).symm t ∈ Icc 0 (J.Y n).S.tEnd := by
      dsimp only [physTime, rawPhysTime] at hTauIoo
      rw [hHt] at hTauIoo
      exact ⟨hTauIoo.1.le, hTauIoo.2.le⟩
    have hmEq := (J.Y n).S.m_eq (6 * (clockIso hKinit hU (J.Y n)).symm t) h6Mem
    rw [hmEq]
    have hmNe : liftCircle (J.Y n).S.L ((J.Y n).S.h (6 * (clockIso hKinit hU (J.Y n)).symm t))
        ((J.Y n).S.Z ((J.Y n).S.center (6 * (clockIso hKinit hU (J.Y n)).symm t))
          (6 * (clockIso hKinit hU (J.Y n)).symm t)) ≠ 0 :=
      (rawHeight_pos (J.Y n).S h6Mem
        ((J.Y n).S.center (6 * (clockIso hKinit hU (J.Y n)).symm t))).ne'
    field_simp [hmNe]
    ring
  let cRaw (n : ℕ) (t : ℝ) : ℝ :=
    if t ∈ Ioo (pastTime hKinit hU (J.Y n) T₀) 0 then
      let τ := physTime hKinit hU (J.Y n) T₀ t
      let H₁ := histH1 hKinit hU (J.Y n) T₀ t
      let m := histM hKinit hU (J.Y n) T₀ t
      let Q := tension 1 1 (J.Y n).S.h (J.Y n).S.u (J.Y n).S.π τ / m
      let s := chiMeas n t
      let e₀ := rawClosure (J.Y n).S 0 τ (uStar hKinit hU (J.Y n))
      Lemma01Damping.baseReaction meanExponent Q s e₀ (m / H₁)
    else -7 / 4
  have hcMeas : ∀ n, Measurable (cRaw n) := fun n => by
    refine Measurable.ite measurableSet_Ioo ?_ measurable_const
    have hτ := physTime_continuous hKinit hU (J.Y n) T₀ |>.measurable
    have hT : Measurable (fun t =>
        tension 1 1 (J.Y n).S.h (J.Y n).S.u (J.Y n).S.π (physTime hKinit hU (J.Y n) T₀ t)) := by
      have hC : Continuous (fun t =>
          tension 1 1 (J.Y n).S.h (J.Y n).S.u (J.Y n).S.π (physTime hKinit hU (J.Y n) T₀ t)) :=
        (continuousOn_iff_continuous_domRestrict.mp (J.Y n).S.hTensionCont).comp
          ((physTime_continuous hKinit hU (J.Y n) T₀).subtype_mk (fun t => physTime_mem_tEnd hKinit hU (J.Y n) hT₀ t))
      exact hC.measurable
    have hm : Measurable (fun t => histM hKinit hU (J.Y n) T₀ t) := by
      have hC : Continuous (fun t => histM hKinit hU (J.Y n) T₀ t) :=
        (continuousOn_iff_continuous_domRestrict.mp (fun s hs =>
          ((J.Y n).S.m_deriv s hs).continuousWithinAt)).comp
          ((physTime_continuous hKinit hU (J.Y n) T₀).subtype_mk (fun t => physTime_mem_tEnd hKinit hU (J.Y n) hT₀ t))
      exact hC.measurable
    have hH₁ : Measurable (fun t => histH1 hKinit hU (J.Y n) T₀ t) := by
      have hComp := (histH_continuous hKinit hU (J.Y n) hT₀).comp
        (Continuous.prodMk continuous_id continuous_const : Continuous fun t : ℝ => (t, (0 : ℝ)))
      have hC : Continuous (fun t => histH1 hKinit hU (J.Y n) T₀ t) := by
        simpa only [Function.comp_def, histH1, rawH1Clock, H6, histH, rescaledLabel, mul_zero,
          add_zero, physTime, rawPhysTime] using hComp
      exact hC.measurable
    have he₀ : Measurable (fun t =>
        rawClosure (J.Y n).S 0 (physTime hKinit hU (J.Y n) T₀ t) (uStar hKinit hU (J.Y n))) := by
      let fMap : ℝ → Icc (0 : ℝ) (J.Y n).S.tEnd × ℝ :=
        fun t => (⟨physTime hKinit hU (J.Y n) T₀ t, physTime_mem_tEnd hKinit hU (J.Y n) hT₀ t⟩,
          uStar hKinit hU (J.Y n))
      have hfMap : Continuous fMap :=
        ((physTime_continuous hKinit hU (J.Y n) T₀).subtype_mk
          (fun t => physTime_mem_tEnd hKinit hU (J.Y n) hT₀ t)).prodMk continuous_const
      have hJoint := (jointSpatialJets_rawClosure (J.Y n).S (i := 0) (by decide)).joint 0 (by decide)
      have hC : Continuous (fun t =>
          rawClosure (J.Y n).S 0 (physTime hKinit hU (J.Y n) T₀ t) (uStar hKinit hU (J.Y n))) := by
        simpa only [fMap, Function.comp_def, iteratedDeriv_zero] using hJoint.comp hfMap
      exact hC.measurable
    exact measurable_baseReaction (hT.div hm) (hChiMeas n) he₀ (hm.div hH₁)
  have hcB : ∀ n t, cRaw n t ∈ Icc (-200 : ℝ) (-1) := fun n t => by
    by_cases ht : t ∈ Ioo (pastTime hKinit hU (J.Y n) T₀) 0
    · dsimp only [cRaw]
      split_ifs
      rw [hChiEq n t ht]
      have htIcc : t ∈ Icc (pastTime hKinit hU (J.Y n) T₀) 0 := ⟨ht.1.le, ht.2.le⟩
      have hHt := Lemma01PairCompactness.historyTime_eq_on htIcc
      have hTau : physTime hKinit hU (J.Y n) T₀ t ∈ Icc 0 (J.Y n).S.tEnd :=
        physTime_mem_tEnd hKinit hU (J.Y n) hT₀ t
      have hq : meanExponent ∈ Icc (1 : ℝ) 3 := ⟨meanExponent_mem_Ioo.1.le, meanExponent_mem_Ioo.2.le⟩
      have hmt := (J.Y n).S.min_tension_ratio (physTime hKinit hU (J.Y n) T₀ t) hTau
      have he0 := (J.Y n).S.error_small (physTime hKinit hU (J.Y n) T₀ t) hTau (uStar hKinit hU (J.Y n))
      have hec := (J.Y n).S.error_small (physTime hKinit hU (J.Y n) T₀ t) hTau
        ((J.Y n).S.center (physTime hKinit hU (J.Y n) T₀ t))
      have hChiB := rawChiClock_bounds hKinit hU (J.Y n) hT₀ htIcc
      have hmR := mRatio_mem_Icc hKinit hU (J.Y n) hT₀ t
      have hmEq : histM hKinit hU (J.Y n) T₀ t = (J.Y n).S.m (physTime hKinit hU (J.Y n) T₀ t) := by
        dsimp only [histM, rawMClock, m6, physTime]
        rw [hHt]
        rfl
      have hChiDef : rawChiClock hKinit hU (J.Y n) t =
          tension 1 1 (J.Y n).S.h (J.Y n).S.u (J.Y n).S.π (physTime hKinit hU (J.Y n) T₀ t) /
            histM hKinit hU (J.Y n) T₀ t - 1 -
          rawErrorRatio (J.Y n).S (physTime hKinit hU (J.Y n) T₀ t)
            ((J.Y n).S.center (physTime hKinit hU (J.Y n) T₀ t)) := by
        dsimp only [rawChiClock, histM, rawMClock, m6, rawPhysTime, physTime]
        rw [hHt]
      have hQEq : tension 1 1 (J.Y n).S.h (J.Y n).S.u (J.Y n).S.π (physTime hKinit hU (J.Y n) T₀ t) /
          histM hKinit hU (J.Y n) T₀ t =
          1 + rawChiClock hKinit hU (J.Y n) t +
            rawErrorRatio (J.Y n).S (physTime hKinit hU (J.Y n) T₀ t)
              ((J.Y n).S.center (physTime hKinit hU (J.Y n) T₀ t)) := by linarith only [hChiDef]
      have hQNonneg : 0 ≤ tension 1 1 (J.Y n).S.h (J.Y n).S.u (J.Y n).S.π
          (physTime hKinit hU (J.Y n) T₀ t) / histM hKinit hU (J.Y n) T₀ t := by
        rw [hmEq]; linarith only [hmt.1]
      have he0' : |rawClosure (J.Y n).S 0 (physTime hKinit hU (J.Y n) T₀ t) (uStar hKinit hU (J.Y n))| ≤ 1 / 400 := by
        simpa only [rawClosure, Function.iterate_zero, id_eq, rawErrorRatio, rawHeight, labelHeight] using he0
      have hec' : |rawErrorRatio (J.Y n).S (physTime hKinit hU (J.Y n) T₀ t)
          ((J.Y n).S.center (physTime hKinit hU (J.Y n) T₀ t))| ≤ 1 / 400 := by
        simpa only [rawErrorRatio, rawHeight, labelHeight,
          (J.Y n).S.m_eq (physTime hKinit hU (J.Y n) T₀ t) hTau] using hec
      have hUpper := Lemma01Damping.baseReaction_damping meanExponent
        (tension 1 1 (J.Y n).S.h (J.Y n).S.u (J.Y n).S.π (physTime hKinit hU (J.Y n) T₀ t) /
          histM hKinit hU (J.Y n) T₀ t)
        (rawChiClock hKinit hU (J.Y n) t)
        (rawClosure (J.Y n).S 0 (physTime hKinit hU (J.Y n) T₀ t) (uStar hKinit hU (J.Y n)))
        (rawErrorRatio (J.Y n).S (physTime hKinit hU (J.Y n) T₀ t)
          ((J.Y n).S.center (physTime hKinit hU (J.Y n) T₀ t)))
        (histM hKinit hU (J.Y n) T₀ t / histH1 hKinit hU (J.Y n) T₀ t)
        hq hQNonneg hQEq hChiB.1 he0' hec' hmR
      have hChi_ge : 0 ≤ rawChiClock hKinit hU (J.Y n) t := by linarith only [hChiB.1]
      have hChi_le : rawChiClock hKinit hU (J.Y n) t ≤ 3 := (abs_le.mp hChiB.2).2
      have hLo : (-200 : ℝ) ≤ Lemma01Damping.baseReaction meanExponent
          (tension 1 1 (J.Y n).S.h (J.Y n).S.u (J.Y n).S.π (physTime hKinit hU (J.Y n) T₀ t) /
            histM hKinit hU (J.Y n) T₀ t)
          (rawChiClock hKinit hU (J.Y n) t)
          (rawClosure (J.Y n).S 0 (physTime hKinit hU (J.Y n) T₀ t) (uStar hKinit hU (J.Y n)))
          (histM hKinit hU (J.Y n) T₀ t / histH1 hKinit hU (J.Y n) T₀ t) := by
        rw [hmEq]
        exact baseReaction_lower_bound hq ⟨hmt.1, hmt.2.le⟩ ⟨hChi_ge, hChi_le⟩ he0' hmR
      exact ⟨hLo, by linarith only [hUpper]⟩
    · dsimp only [cRaw]
      split_ifs
      norm_num
  let μ := volume.restrict (Ioo J.s₀ 0)
  have : IsFiniteMeasure μ := by
    dsimp only [μ]
    infer_instance
  obtain ⟨φ, hφMono, C₀, Θ₀, hC₀B, hΘ₀B, hWeak⟩ :=
    Lemma01PairWeakCoefficients.exists_weakPairCoefficientLimits (μ := μ)
      (fun n => (hcMeas n).aestronglyMeasurable)
      (fun n => (hθ₀Cont n).measurable.aestronglyMeasurable)
      (fun n => Eventually.of_forall (fun t => hcB n t))
      (fun n => Eventually.of_forall (fun t => hθ₀B n t))
  let cLim (t : ℝ) : ℝ := if (C₀ t ∈ Icc (-200 : ℝ) (-1)) then C₀ t else -7 / 4
  let θLim (t : ℝ) : ℝ := if (Θ₀ t ∈ Icc (0 : ℝ) (3 / 2)) then Θ₀ t else 0
  have hcLimMeas : Measurable cLim :=
    Measurable.ite (measurableSet_Icc.preimage (MeasureTheory.Lp.stronglyMeasurable C₀).measurable)
      (MeasureTheory.Lp.stronglyMeasurable C₀).measurable measurable_const
  have hθLimMeas : Measurable θLim :=
    Measurable.ite (measurableSet_Icc.preimage (MeasureTheory.Lp.stronglyMeasurable Θ₀).measurable)
      (MeasureTheory.Lp.stronglyMeasurable Θ₀).measurable measurable_const
  have hcLimAE : (C₀ : ℝ → ℝ) =ᵐ[μ] cLim :=
    hC₀B.mono fun t ht => by
      dsimp only [cLim]
      split_ifs
      rfl
  have hθLimAE : (Θ₀ : ℝ → ℝ) =ᵐ[μ] θLim :=
    hΘ₀B.mono fun t ht => by
      dsimp only [θLim]
      split_ifs
      rfl
  have hcLimB : ∀ t, cLim t ∈ Icc (-200 : ℝ) (-1) := fun t => by
    dsimp only [cLim]; split_ifs with h
    · exact h
    · norm_num
  have hθLimB : ∀ t, θLim t ∈ Icc (0 : ℝ) (3 / 2) := fun t => by
    dsimp only [θLim]; split_ifs with h
    · exact h
    · norm_num
  refine ⟨⟨φ, hφMono, packageSubseq J hφMono, rfl, {
    cSeq := fun n => cRaw (φ n)
    θ₀Seq := fun n => θ₀Raw (φ n)
    hcMeas := fun n => hcMeas (φ n)
    hθCont := fun n => hθ₀Cont (φ n)
    hcBounds := fun n t => hcB (φ n) t
    hθBounds := fun n t => hθ₀B (φ n) t
    cLim := cLim
    θLim := θLim
    hcLimMeas := hcLimMeas
    hθLimMeas := hθLimMeas
    hcLimBounds := hcLimB
    hθLimBounds := hθLimB
    hcWeak := fun G hG ⟨M, hMG⟩ L => by
      let f : ℝ → ℝ := fun t => L (G t)
      have hfMeas : AEStronglyMeasurable f μ := L.continuous.comp_aestronglyMeasurable hG
      have hfMem : MemLp f 2 μ := MemLp.of_bound hfMeas (‖L‖ * M)
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs]
          exact (L.le_opNorm (G t)).trans (mul_le_mul_of_nonneg_left (hMG t) (norm_nonneg L)))
      let v : Lp ℝ 2 μ := hfMem.toLp f
      have hvAE : (v : ℝ → ℝ) =ᵐ[μ] f := hfMem.coeFn_toLp
      have hTend := (hWeak v).1
      have hEqN : ∀ n, (∫ t, cRaw (φ n) t * v t ∂μ) =
          ∫ t, cRaw (φ n) t * L (G t) ∂μ := fun n =>
        integral_congr_ae (hvAE.mono fun t ht => by dsimp only [f] at ht ⊢; rw [ht])
      have hEqLim : (∫ t, C₀ t * v t ∂μ) =
          ∫ t, cLim t * L (G t) ∂μ :=
        integral_congr_ae ((hcLimAE.and hvAE).mono fun t ⟨h1, h2⟩ => by
          dsimp only [f] at h2 ⊢; rw [h1, h2])
      simpa only [packageSubseq, μ, hEqN, hEqLim] using hTend
    hθWeak := fun G hG ⟨M, hMG⟩ L => by
      let f : ℝ → ℝ := fun t => L (G t)
      have hfMeas : AEStronglyMeasurable f μ := L.continuous.comp_aestronglyMeasurable hG
      have hfMem : MemLp f 2 μ := MemLp.of_bound hfMeas (‖L‖ * M)
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs]
          exact (L.le_opNorm (G t)).trans (mul_le_mul_of_nonneg_left (hMG t) (norm_nonneg L)))
      let v : Lp ℝ 2 μ := hfMem.toLp f
      have hvAE : (v : ℝ → ℝ) =ᵐ[μ] f := hfMem.coeFn_toLp
      have hTend := (hWeak v).2
      have hEqN : ∀ n, (∫ t, θ₀Raw (φ n) t * v t ∂μ) =
          ∫ t, θ₀Raw (φ n) t * L (G t) ∂μ := fun n =>
        integral_congr_ae (hvAE.mono fun t ht => by dsimp only [f] at ht ⊢; rw [ht])
      have hEqLim : (∫ t, Θ₀ t * v t ∂μ) =
          ∫ t, θLim t * L (G t) ∂μ :=
        integral_congr_ae ((hθLimAE.and hvAE).mono fun t ⟨h1, h2⟩ => by
          dsimp only [f] at h2 ⊢; rw [h1, h2])
      simpa only [packageSubseq, μ, hEqN, hEqLim] using hTend
    hcSeq_eq := fun n t ht => by
      dsimp only [cRaw, packageSubseq] at ht ⊢
      split_ifs
      rw [hChiEq (φ n) t ht]
    hθ₀Seq_eq := fun _ _ => rfl }⟩⟩

private theorem histCoeff_and_rem_decay {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    {T₀ : ℝ} (hT₀ : 0 < T₀) {R : ℝ} (hR : 0 < R) :
    ∃ C_coeff ≥ 0, ∃ C_jet ≥ 0, ∃ C_rem ≥ 0,
      ∀ (X : ContactItem Kinit U C),
        heightRelConst T₀ C * bStar hKinit hU X * R ≤ 1 / 2 →
        ∀ u y : ℝ, u ∈ Icc (pastTime hKinit hU X T₀) 0 → |y| ≤ R →
          let τ := physTime hKinit hU X T₀ u
          let H₁ := histH1 hKinit hU X T₀ u
          let Hy := histH hKinit hU X T₀ u y
          let θ₀ := tension 1 1 X.S.h X.S.u X.S.π τ / H₁
          let θy := tension 1 1 X.S.h X.S.u X.S.π τ / Hy
          let e0 := rawClosure X.S 0 τ (uStar hKinit hU X)
          let ey := rawClosure X.S 0 τ (rescaledLabel hKinit hU X y)
          let Py := Lemma01Material.remainder θy
            ey (rawClosure X.S 1 τ (rescaledLabel hKinit hU X y))
            (rawClosure X.S 2 τ (rescaledLabel hKinit hU X y))
            (rawClosure X.S 3 τ (rescaledLabel hKinit hU X y))
            (histJet hKinit hU X T₀ 1 u y) (histJet hKinit hU X T₀ 2 u y) (histJet hKinit hU X T₀ 3 u y)
          let P0 := Lemma01Material.remainder θ₀
            e0 (rawClosure X.S 1 τ (uStar hKinit hU X))
            (rawClosure X.S 2 τ (uStar hKinit hU X))
            (rawClosure X.S 3 τ (uStar hKinit hU X))
            (histJet hKinit hU X T₀ 1 u 0) (histJet hKinit hU X T₀ 2 u 0) (histJet hKinit hU X T₀ 3 u 0)
          |(H₁ / Hy) * (11 - 10 * θy + 11 * ey) - (11 - 10 * θ₀ + 11 * e0)| ≤
            C_coeff * bStar hKinit hU X ∧
          |histJet hKinit hU X T₀ 4 u y| ≤ C_jet * bStar hKinit hU X ^ 4 ∧
          |(H₁ / Hy * Py - P0) / bStar hKinit hU X ^ kappa| ≤ C_rem * bStar hKinit hU X ^ (5 - kappa) := by
  let cR := (1 / 2 : ℝ) * Real.exp (-(3 * T₀))
  let CR := (3 / 2 : ℝ) * Real.exp (3 * T₀)
  have hcRPos : 0 < cR := by positivity
  have hCR_ge1 : 1 ≤ CR := by
    have : 1 ≤ Real.exp (3 * T₀) := Real.one_le_exp (by linarith)
    dsimp only [CR]; linarith
  let scaleC := C.Cσ * CR ^ omega
  have hScaleC_ge1 : 1 ≤ scaleC :=
    one_le_mul_of_one_le_of_one_le C.one_le_Cσ (Real.one_le_rpow hCR_ge1 omega_mem_Ioo.1.le)
  let UR := max 1 (C.C₅ ^ (5 : ℕ) * scaleC ^ (4 : ℕ))
  let ER := max 1 (C.Ce * scaleC ^ (4 : ℕ))
  have hUR_ge1 : 1 ≤ UR := le_max_left _ _
  have hER_ge1 : 1 ≤ ER := le_max_left _ _
  let remC := (Lemma01PairLowerJets.exists_remainderDerivative_bounds (U := UR) hUR_ge1).choose
  have hRemSpec := (Lemma01PairLowerJets.exists_remainderDerivative_bounds (U := UR) hUR_ge1).choose_spec
  let C_coeff := 54 * heightRelConst T₀ C * R + 15 * 2 * heightRelConst T₀ C * R +
    11 * (C.Ce * C.Cσ * CR ^ omega / cR ^ 3 * R)
  let C_jet := U 4 * CR ^ (4 * omega)
  let C_rem := remC * ((5 / 2 : ℝ) + ER) * Real.exp (3 * T₀) * R / cR ^ 4
  have hC_coeff : 0 ≤ C_coeff := by
    have := heightRelConst_pos T₀ C
    have := C.Ce_nonneg
    have := C.one_le_Cσ
    positivity
  have hC_jet : 0 ≤ C_jet := by
    have := hU 4 (by decide)
    positivity
  have hC_rem : 0 ≤ C_rem := by
    have := hRemSpec.1
    positivity
  refine ⟨C_coeff, hC_coeff, C_jet, hC_jet, C_rem, hC_rem, fun X hTail u y _ hy => ?_⟩
  have hTau : physTime hKinit hU X T₀ u ∈ Icc 0 X.S.tEnd := physTime_mem_tEnd hKinit hU X hT₀ u
  have hbPos : 0 < bStar hKinit hU X := bStar_pos hKinit hU X
  have hbKpos : 0 < bStar hKinit hU X ^ kappa := Real.rpow_pos_of_pos hbPos kappa
  have hStarPos : 0 < Hstar hKinit hU X := Hstar_pos hKinit hU X
  let τ := physTime hKinit hU X T₀ u
  let H₁ := histH1 hKinit hU X T₀ u
  let Hy := histH hKinit hU X T₀ u y
  have hH₁pos : 0 < H₁ := rawHeight_pos X.S hTau (uStar hKinit hU X)
  have hHypos : 0 < Hy := rawHeight_pos X.S hTau (rescaledLabel hKinit hU X y)
  have hRatY := histH_tail_ratio_bounds hKinit hU X hT₀ hR.le hTail u hy
  have hArcBox : ∀ z ∈ uIcc (uStar hKinit hU X) (rescaledLabel hKinit hU X y),
      ∃ y' : ℝ, |y'| ≤ R ∧ z = rescaledLabel hKinit hU X y' := by
    intro z hz
    refine ⟨(z - uStar hKinit hU X) / Hstar hKinit hU X ^ 3, ?_, ?_⟩
    · have hDiff : |z - uStar hKinit hU X| ≤ |rescaledLabel hKinit hU X y - uStar hKinit hU X| := by
        rcases le_total (uStar hKinit hU X) (rescaledLabel hKinit hU X y) with h | h
        · rw [uIcc_of_le h] at hz
          rw [abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_nonneg (sub_nonneg.mpr h)]
          linarith only [hz.2]
        · rw [uIcc_of_ge h] at hz
          rw [abs_of_nonpos (sub_nonpos.mpr hz.2), abs_of_nonpos (sub_nonpos.mpr h)]
          linarith only [hz.1]
      have hEqL : |rescaledLabel hKinit hU X y - uStar hKinit hU X| = Hstar hKinit hU X ^ 3 * |y| := by
        rw [rescaledLabel, add_sub_cancel_left, abs_mul, abs_of_pos (pow_pos hStarPos 3)]
      rw [abs_div, abs_of_pos (pow_pos hStarPos 3)]
      calc
        |z - uStar hKinit hU X| / Hstar hKinit hU X ^ 3
          ≤ (Hstar hKinit hU X ^ 3 * |y|) / Hstar hKinit hU X ^ 3 :=
            div_le_div_of_nonneg_right (hDiff.trans_eq hEqL) (pow_pos hStarPos 3).le
        _ = |y| := by field_simp [(pow_pos hStarPos 3).ne']
        _ ≤ R := hy
    · dsimp only [rescaledLabel]; field_simp [(pow_pos hStarPos 3).ne']; ring
  let θ₀ := tension 1 1 X.S.h X.S.u X.S.π τ / H₁
  let θy := tension 1 1 X.S.h X.S.u X.S.π τ / Hy
  let e0 := rawClosure X.S 0 τ (uStar hKinit hU X)
  let ey := rawClosure X.S 0 τ (rescaledLabel hKinit hU X y)
  have hθ₀B : |θ₀| ≤ 3 / 2 := by
    have h := X.S.tension_ratio τ hTau (uStar hKinit hU X)
    change 0 < θ₀ ∧ θ₀ < 3 / 2 at h
    rw [abs_of_pos h.1]; exact h.2.le
  have hθyB : |θy| ≤ 3 / 2 := by
    have h := X.S.tension_ratio τ hTau (rescaledLabel hKinit hU X y)
    change 0 < θy ∧ θy < 3 / 2 at h
    rw [abs_of_pos h.1]; exact h.2.le
  have he0B : |e0| ≤ 1 / 400 := by
    simpa only [e0, rawClosure, Function.iterate_zero, id_eq, rawErrorRatio, rawHeight, labelHeight] using
      X.S.error_small τ hTau (uStar hKinit hU X)
  have heyB : |ey| ≤ 1 / 400 := by
    simpa only [ey, rawClosure, Function.iterate_zero, id_eq, rawErrorRatio, rawHeight, labelHeight] using
      X.S.error_small τ hTau (rescaledLabel hKinit hU X y)
  have hcyB : |11 - 10 * θy + 11 * ey| ≤ 27 := by
    have hθ := abs_le.mp hθyB
    have he := abs_le.mp heyB
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hzBounds : ∀ z ∈ uIcc (uStar hKinit hU X) (rescaledLabel hKinit hU X y),
      cR * Hstar hKinit hU X ≤ rawHeight X.S τ z ∧
      rawHeight X.S τ z ≤ CR * Hstar hKinit hU X ∧
      C.Cσ * X.S.ε * rawHeight X.S τ z ^ omega ≤ scaleC * bStar hKinit hU X ∧
      (∀ j ∈ Icc (1 : ℕ) 4, |rawJet X.S j τ z| ≤ UR * bStar hKinit hU X ^ j) ∧
      (∀ i ≤ 4, |rawClosure X.S i τ z| ≤ ER * bStar hKinit hU X ^ i) := by
    intro z hz
    obtain ⟨y', hy', rfl⟩ := hArcBox z hz
    have hRz := histH_tail_ratio_bounds hKinit hU X hT₀ hR.le hTail u hy'
    have hHlo : cR * Hstar hKinit hU X ≤ rawHeight X.S τ (rescaledLabel hKinit hU X y') :=
      (le_div_iff₀ hStarPos).mp hRz.1
    have hHhi : rawHeight X.S τ (rescaledLabel hKinit hU X y') ≤ CR * Hstar hKinit hU X :=
      (div_le_iff₀ hStarPos).mp hRz.2.1
    have hbEffBd : C.Cσ * X.S.ε * rawHeight X.S τ (rescaledLabel hKinit hU X y') ^ omega ≤
        scaleC * bStar hKinit hU X := by
      have hHzPos := rawHeight_pos X.S hTau (rescaledLabel hKinit hU X y')
      have hPow := Real.rpow_le_rpow hHzPos.le hHhi omega_mem_Ioo.1.le
      rw [Real.mul_rpow (by positivity) hStarPos.le] at hPow
      calc
        C.Cσ * X.S.ε * rawHeight X.S τ (rescaledLabel hKinit hU X y') ^ omega
          ≤ C.Cσ * X.S.ε * (CR ^ omega * Hstar hKinit hU X ^ omega) :=
            mul_le_mul_of_nonneg_left hPow (mul_nonneg (by linarith only [C.one_le_Cσ]) X.S.hε.le)
        _ = scaleC * bStar hKinit hU X := by dsimp only [scaleC, bStar]; ring
    have hJ : ∀ j ∈ Icc (1 : ℕ) 4,
        |rawJet X.S j τ (rescaledLabel hKinit hU X y')| ≤ UR * bStar hKinit hU X ^ j := by
      intro j hj
      have hGr := graded_jet_eff X hTau (rescaledLabel hKinit hU X y') hj.1 (hj.2.trans (by decide))
      have hMin : min (j : ℝ) kappa = j :=
        min_eq_left (by exact_mod_cast (by
          have : (j : ℝ) ≤ 4 := by exact_mod_cast hj.2
          linarith only [this, kappa_eq, alpha_mem_Ioo.1]))
      simp only [hMin, Real.rpow_natCast] at hGr
      have hPowJ := pow_le_pow_left₀ hGr.1.le hbEffBd j
      have hScalePow : scaleC ^ j ≤ scaleC ^ (4 : ℕ) :=
        pow_le_pow_right₀ hScaleC_ge1 hj.2
      have hC5_5 : 0 ≤ C.C₅ ^ (5 : ℕ) := pow_nonneg (by linarith only [C.one_le_C₅]) 5
      have hUR_le : C.C₅ ^ (5 : ℕ) * scaleC ^ j ≤ UR := by
        calc
          C.C₅ ^ (5 : ℕ) * scaleC ^ j ≤ C.C₅ ^ (5 : ℕ) * scaleC ^ (4 : ℕ) :=
            mul_le_mul_of_nonneg_left hScalePow hC5_5
          _ ≤ UR := le_max_right _ _
      exact hGr.2.2.trans ((mul_le_mul_of_nonneg_left hPowJ hC5_5).trans
        ((show C.C₅ ^ (5 : ℕ) * (scaleC * bStar hKinit hU X) ^ j =
            (C.C₅ ^ (5 : ℕ) * scaleC ^ j) * bStar hKinit hU X ^ j by rw [mul_pow]; ring).trans_le
          (mul_le_mul_of_nonneg_right hUR_le (pow_nonneg hbPos.le j))))
    have hE : ∀ i ≤ 4, |rawClosure X.S i τ (rescaledLabel hKinit hU X y')| ≤ ER * bStar hKinit hU X ^ i := by
      intro i hi
      have hClo := X.S.closure_jets τ hTau (rescaledLabel hKinit hU X y') i hi
      change |rawClosure X.S i τ (rescaledLabel hKinit hU X y')| ≤
        C.Ce * envelope (C.Cσ * X.S.ε) omega (rawHeight X.S τ (rescaledLabel hKinit hU X y')) ^
          min (2 + (i : ℝ)) kappa at hClo
      have hHzPos := rawHeight_pos X.S hTau (rescaledLabel hKinit hU X y')
      have hw := envelope_le_scale (mul_nonneg (by linarith only [C.one_le_Cσ]) X.S.hε.le) hHzPos
      have hwNonneg : 0 ≤ envelope (C.Cσ * X.S.ε) omega (rawHeight X.S τ (rescaledLabel hKinit hU X y')) := by
        unfold envelope
        exact mul_nonneg (mul_nonneg (by linarith only [C.one_le_Cσ]) X.S.hε.le)
          (Real.rpow_nonneg (le_min zero_le_one hHzPos.le) _)
      have hGr1 := graded_jet_eff X hTau (rescaledLabel hKinit hU X y') (j := 1) (by decide) (by decide)
      have hExpGe : (i : ℝ) ≤ min (2 + (i : ℝ)) kappa :=
        le_min (by linarith) (by
          have : (i : ℝ) ≤ 4 := by exact_mod_cast hi
          linarith only [this, kappa_eq, alpha_mem_Ioo.1])
      have hEnvLeEff : envelope (C.Cσ * X.S.ε) omega (rawHeight X.S τ (rescaledLabel hKinit hU X y')) ≤
          C.Cσ * X.S.ε * rawHeight X.S τ (rescaledLabel hKinit hU X y') ^ omega := hw
      have hPow1 :
          envelope (C.Cσ * X.S.ε) omega (rawHeight X.S τ (rescaledLabel hKinit hU X y')) ^
              min (2 + (i : ℝ)) kappa ≤
            (C.Cσ * X.S.ε * rawHeight X.S τ (rescaledLabel hKinit hU X y') ^ omega) ^
              min (2 + (i : ℝ)) kappa :=
        Real.rpow_le_rpow hwNonneg hEnvLeEff (le_min (by positivity)
          (by linarith only [kappa_eq, alpha_mem_Ioo.1]))
      have hPow2 :
          (C.Cσ * X.S.ε * rawHeight X.S τ (rescaledLabel hKinit hU X y') ^ omega) ^
              min (2 + (i : ℝ)) kappa ≤
            (C.Cσ * X.S.ε * rawHeight X.S τ (rescaledLabel hKinit hU X y') ^ omega) ^ i := by
        simpa only [Real.rpow_natCast] using
          Real.rpow_le_rpow_of_exponent_ge' hGr1.1.le hGr1.2.1 (Nat.cast_nonneg i) hExpGe
      have hPowI : (C.Cσ * X.S.ε * rawHeight X.S τ (rescaledLabel hKinit hU X y') ^ omega) ^ i ≤
          (scaleC * bStar hKinit hU X) ^ i :=
        pow_le_pow_left₀ hGr1.1.le hbEffBd i
      have hScaleI : scaleC ^ i ≤ scaleC ^ (4 : ℕ) := pow_le_pow_right₀ hScaleC_ge1 hi
      have hER_le : C.Ce * scaleC ^ i ≤ ER :=
        (mul_le_mul_of_nonneg_left hScaleI C.Ce_nonneg).trans (le_max_right _ _)
      exact hClo.trans ((mul_le_mul_of_nonneg_left (hPow1.trans hPow2) C.Ce_nonneg).trans
        ((mul_le_mul_of_nonneg_left hPowI C.Ce_nonneg).trans
          ((show C.Ce * (scaleC * bStar hKinit hU X) ^ i =
              (C.Ce * scaleC ^ i) * bStar hKinit hU X ^ i by rw [mul_pow]; ring).trans_le
            (mul_le_mul_of_nonneg_right hER_le (pow_nonneg hbPos.le i)))))
    exact ⟨hHlo, hHhi, hbEffBd, hJ, hE⟩
  have heDiff : |ey - e0| ≤ (C.Ce * C.Cσ * CR ^ omega / cR ^ 3 * R) * bStar hKinit hU X := by
    have hDeriv : ∀ z ∈ uIcc (uStar hKinit hU X) (rescaledLabel hKinit hU X y),
        HasDerivWithinAt (rawClosure X.S 0 τ)
          (rawClosure X.S 1 τ z / rawHeight X.S τ z ^ 3)
          (uIcc (uStar hKinit hU X) (rescaledLabel hKinit hU X y)) z :=
      fun z _ => (hasDerivAt_rawClosure X.S hTau (i := 0) (by decide) z).hasDerivWithinAt
    have hBd : ∀ z ∈ uIcc (uStar hKinit hU X) (rescaledLabel hKinit hU X y),
        ‖rawClosure X.S 1 τ z / rawHeight X.S τ z ^ 3‖ ≤
          C.Ce * C.Cσ * CR ^ omega * bStar hKinit hU X / (cR * Hstar hKinit hU X) ^ 3 := by
      intro z hz
      have hZ := hzBounds z hz
      have hHzPos := rawHeight_pos X.S hTau z
      have hClo1 := X.S.closure_jets τ hTau z 1 (by decide)
      change |rawClosure X.S 1 τ z| ≤
        C.Ce * envelope (C.Cσ * X.S.ε) omega (rawHeight X.S τ z) ^ min (2 + ((1 : ℕ) : ℝ)) kappa at hClo1
      have hGr1 := graded_jet_eff X hTau z (j := 1) (by decide) (by decide)
      have hw := envelope_le_scale (mul_nonneg (by linarith only [C.one_le_Cσ]) X.S.hε.le) hHzPos
      have hwNonneg : 0 ≤ envelope (C.Cσ * X.S.ε) omega (rawHeight X.S τ z) := by
        unfold envelope
        exact mul_nonneg (mul_nonneg (by linarith only [C.one_le_Cσ]) X.S.hε.le)
          (Real.rpow_nonneg (le_min zero_le_one hHzPos.le) _)
      let bEff1 := C.Cσ * X.S.ε * rawHeight X.S τ z ^ omega
      have hPow1 :
          envelope (C.Cσ * X.S.ε) omega (rawHeight X.S τ z) ^ min (2 + ((1 : ℕ) : ℝ)) kappa ≤
            bEff1 ^ min (2 + ((1 : ℕ) : ℝ)) kappa :=
        Real.rpow_le_rpow hwNonneg (show envelope (C.Cσ * X.S.ε) omega (rawHeight X.S τ z) ≤ bEff1 from
          by simpa only [bEff1] using hw)
          (le_min (by norm_num) (by linarith only [kappa_eq, alpha_mem_Ioo.1]))
      have hPow2 : bEff1 ^ min (2 + ((1 : ℕ) : ℝ)) kappa ≤ bEff1 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge' hGr1.1.le hGr1.2.1 (by norm_num : (0 : ℝ) ≤ 1)
            (le_min (by norm_num) (by linarith only [kappa_eq, alpha_mem_Ioo.1]))
      have hC1 : |rawClosure X.S 1 τ z| ≤ C.Ce * (scaleC * bStar hKinit hU X) :=
        hClo1.trans ((mul_le_mul_of_nonneg_left (hPow1.trans hPow2) C.Ce_nonneg).trans
          (mul_le_mul_of_nonneg_left hZ.2.2.1 C.Ce_nonneg))
      have hH3 : (cR * Hstar hKinit hU X) ^ 3 ≤ rawHeight X.S τ z ^ 3 :=
        pow_le_pow_left₀ (mul_nonneg hcRPos.le hStarPos.le) hZ.1 3
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hHzPos 3)]
      have hC1Pos : 0 ≤ C.Ce * (scaleC * bStar hKinit hU X) :=
        mul_nonneg C.Ce_nonneg (mul_nonneg (by linarith only [hScaleC_ge1]) hbPos.le)
      calc
        |rawClosure X.S 1 τ z| / rawHeight X.S τ z ^ 3
          ≤ (C.Ce * (scaleC * bStar hKinit hU X)) / (cR * Hstar hKinit hU X) ^ 3 :=
            div_le_div₀ hC1Pos hC1 (pow_pos (mul_pos hcRPos hStarPos) 3) hH3
        _ = C.Ce * C.Cσ * CR ^ omega * bStar hKinit hU X / (cR * Hstar hKinit hU X) ^ 3 := by
          dsimp only [scaleC]; ring
    have hMVT := (convex_uIcc (𝕜 := ℝ) (uStar hKinit hU X) (rescaledLabel hKinit hU X y)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hDeriv hBd left_mem_uIcc right_mem_uIcc
    have hDist : ‖rescaledLabel hKinit hU X y - uStar hKinit hU X‖ = Hstar hKinit hU X ^ 3 * |y| := by
      rw [Real.norm_eq_abs, rescaledLabel, add_sub_cancel_left, abs_mul, abs_of_pos (pow_pos hStarPos 3)]
    rw [Real.norm_eq_abs, hDist] at hMVT
    refine hMVT.trans ?_
    have hCoeffPos : 0 ≤ C.Ce * C.Cσ * CR ^ omega / cR ^ 3 := by
      have := C.Ce_nonneg; have := C.one_le_Cσ; positivity
    calc
      C.Ce * C.Cσ * CR ^ omega * bStar hKinit hU X / (cR * Hstar hKinit hU X) ^ 3 *
          (Hstar hKinit hU X ^ 3 * |y|)
        = C.Ce * C.Cσ * CR ^ omega / cR ^ 3 * |y| * bStar hKinit hU X := by
          rw [mul_pow]; field_simp [hcRPos.ne', (pow_pos hStarPos 3).ne']
      _ ≤ (C.Ce * C.Cσ * CR ^ omega / cR ^ 3 * R) * bStar hKinit hU X :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hCoeffPos) hbPos.le
  have hCoeffDiff : |(H₁ / Hy) * (11 - 10 * θy + 11 * ey) - (11 - 10 * θ₀ + 11 * e0)| ≤
      C_coeff * bStar hKinit hU X := by
    have hθRel : θy = θ₀ * (H₁ / Hy) := by
      dsimp only [θy, θ₀]; field_simp [hH₁pos.ne', hHypos.ne']
    have hAlg : (H₁ / Hy) * (11 - 10 * θy + 11 * ey) - (11 - 10 * θ₀ + 11 * e0) =
        (H₁ / Hy - 1) * (11 - 10 * θy + 11 * ey) + 10 * θ₀ * (1 - H₁ / Hy) + 11 * (ey - e0) := by
      rw [hθRel]; ring
    have hH1y : |H₁ / Hy - 1| ≤ 2 * heightRelConst T₀ C * bStar hKinit hU X * R :=
      hRatY.2.2.trans (mul_le_mul_of_nonneg_left hy
        (mul_nonneg (mul_nonneg (by norm_num) (heightRelConst_pos T₀ C).le) hbPos.le))
    have ht1 : |(H₁ / Hy - 1) * (11 - 10 * θy + 11 * ey)| ≤
        54 * heightRelConst T₀ C * R * bStar hKinit hU X := by
      rw [abs_mul]
      exact (mul_le_mul hH1y hcyB (abs_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (heightRelConst_pos T₀ C).le) hbPos.le) hR.le)).trans_eq
        (by ring)
    have ht2 : |10 * θ₀ * (1 - H₁ / Hy)| ≤ 15 * 2 * heightRelConst T₀ C * R * bStar hKinit hU X := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10), abs_sub_comm 1]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hθ₀B (by norm_num)) hH1y (abs_nonneg _)
        (by norm_num)).trans_eq (by ring)
    have ht3 : |11 * (ey - e0)| ≤ 11 * (C.Ce * C.Cσ * CR ^ omega / cR ^ 3 * R) * bStar hKinit hU X := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 11)]
      exact (mul_le_mul_of_nonneg_left heDiff (by norm_num)).trans_eq (by ring)
    rw [hAlg]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (by dsimp only [C_coeff]; linarith only [ht1, ht2, ht3])
  have hayB : |histJet hKinit hU X T₀ 4 u y| ≤ C_jet * bStar hKinit hU X ^ 4 := by
    have hP := X.S.pointwise_jets τ hTau
      (rescaledLabel hKinit hU X y : AddCircle (volumePeriod X.S.h 0)) 4 (by decide)
    rw [jetOnCircle_coe X.S 4 hTau (rescaledLabel hKinit hU X y),
      heightOnCircle_coe X.S hTau (rescaledLabel hKinit hU X y)] at hP
    change |histJet hKinit hU X T₀ 4 u y| ≤ U 4 * (X.S.ε * Hy ^ omega) ^ 4 at hP
    have hHy_le : Hy ≤ CR * Hstar hKinit hU X := (div_le_iff₀ hStarPos).mp hRatY.2.1
    have hPow := Real.rpow_le_rpow hHypos.le hHy_le omega_mem_Ioo.1.le
    rw [Real.mul_rpow (by positivity) hStarPos.le] at hPow
    have hProd : X.S.ε * Hy ^ omega ≤ CR ^ omega * bStar hKinit hU X := by
      calc
        X.S.ε * Hy ^ omega ≤ X.S.ε * (CR ^ omega * Hstar hKinit hU X ^ omega) :=
          mul_le_mul_of_nonneg_left hPow X.S.hε.le
        _ = CR ^ omega * bStar hKinit hU X := by dsimp only [bStar]; ring
    have hPow4 : (X.S.ε * Hy ^ omega) ^ 4 ≤ CR ^ (4 * omega) * bStar hKinit hU X ^ 4 :=
      (pow_le_pow_left₀ (mul_nonneg X.S.hε.le (Real.rpow_nonneg hHypos.le _)) hProd 4).trans_eq
        (by rw [mul_pow, ← Real.rpow_natCast (CR ^ omega) 4, ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm omega 4])
    exact hP.trans ((mul_le_mul_of_nonneg_left hPow4 (hU 4 (by decide))).trans_eq (by dsimp only [C_jet]; ring))
  let P (z : ℝ) : ℝ := Lemma01Material.remainder
    (tension 1 1 X.S.h X.S.u X.S.π τ / rawHeight X.S τ z)
    (rawClosure X.S 0 τ z) (rawClosure X.S 1 τ z) (rawClosure X.S 2 τ z) (rawClosure X.S 3 τ z)
    (rawJet X.S 1 τ z) (rawJet X.S 2 τ z) (rawJet X.S 3 τ z)
  have hPDeriv : ∀ z ∈ uIcc (uStar hKinit hU X) (rescaledLabel hKinit hU X y),
      HasDerivAt (fun w => P w / rawHeight X.S τ w)
        (Lemma01PairLowerJets.remainderDerivative 1
          (tension 1 1 X.S.h X.S.u X.S.π τ / rawHeight X.S τ z)
          (rawClosure X.S 0 τ z) (rawClosure X.S 1 τ z) (rawClosure X.S 2 τ z)
          (rawClosure X.S 3 τ z) (rawClosure X.S 4 τ z)
          (rawJet X.S 1 τ z) (rawJet X.S 2 τ z) (rawJet X.S 3 τ z) (rawJet X.S 4 τ z) /
          rawHeight X.S τ z ^ 4) z := by
    intro z _
    exact Lemma01PairLowerJets.hasDerivAt_remainder_div_height (rawHeight_pos X.S hTau z)
      (hasDerivAt_rawHeight X.S hTau z) (hasDerivAt_theta X.S hTau z)
      (hasDerivAt_rawClosure X.S hTau (i := 0) (by decide) z)
      (hasDerivAt_rawClosure X.S hTau (i := 1) (by decide) z)
      (hasDerivAt_rawClosure X.S hTau (i := 2) (by decide) z)
      (hasDerivAt_rawClosure X.S hTau (i := 3) (by decide) z)
      (by simpa only [Nat.cast_one, sub_self, zero_mul, zero_add] using
        hasDerivAt_rawJet X.S hTau (j := 1) (by decide) (by decide) z)
      (by simpa only [show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, one_mul] using
        hasDerivAt_rawJet X.S hTau (j := 2) (by decide) (by decide) z)
      (by simpa only [show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num] using
        hasDerivAt_rawJet X.S hTau (j := 3) (by decide) (by decide) z)
  have hPDerivBd : ∀ z ∈ uIcc (uStar hKinit hU X) (rescaledLabel hKinit hU X y),
      ‖Lemma01PairLowerJets.remainderDerivative 1
        (tension 1 1 X.S.h X.S.u X.S.π τ / rawHeight X.S τ z)
        (rawClosure X.S 0 τ z) (rawClosure X.S 1 τ z) (rawClosure X.S 2 τ z)
        (rawClosure X.S 3 τ z) (rawClosure X.S 4 τ z)
        (rawJet X.S 1 τ z) (rawJet X.S 2 τ z) (rawJet X.S 3 τ z) (rawJet X.S 4 τ z) /
        rawHeight X.S τ z ^ 4‖ ≤
        remC * ((5 / 2 : ℝ) + ER) * bStar hKinit hU X ^ 5 / (cR * Hstar hKinit hU X) ^ 4 := by
    intro z hz
    have hZ := hzBounds z hz
    have hHzPos := rawHeight_pos X.S hTau z
    have hθB : |tension 1 1 X.S.h X.S.u X.S.π τ / rawHeight X.S τ z| ≤ 3 / 2 := by
      have htr := X.S.tension_ratio τ hTau z
      change 0 < tension 1 1 X.S.h X.S.u X.S.π τ / rawHeight X.S τ z ∧
          tension 1 1 X.S.h X.S.u X.S.π τ / rawHeight X.S τ z < 3 / 2 at htr
      rw [abs_of_pos htr.1]; exact htr.2.le
    have hJ (j : ℕ) (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) :
        |rawJet X.S j τ z| ≤ UR * bStar hKinit hU X ^ j := hZ.2.2.2.1 j ⟨hj₁, hj₄⟩
    have hE (i : ℕ) (hi : i ≤ 4) :
        |rawClosure X.S i τ z| ≤ ER * bStar hKinit hU X ^ i := hZ.2.2.2.2 i hi
    have hRemAll : ∀ {b r θ e e₁ e₂ e₃ e₄ a₁ a₂ a₃ a₄ E : ℝ},
        0 < b → |r| ≤ 1 → 0 ≤ E →
        |a₁| ≤ UR * b → |a₂| ≤ UR * b ^ 2 → |a₃| ≤ UR * b ^ 3 → |a₄| ≤ UR * b ^ 4 →
        |e| ≤ E → |e₁| ≤ E * b → |e₂| ≤ E * b ^ 2 → |e₃| ≤ E * b ^ 3 → |e₄| ≤ E * b ^ 4 →
        |Lemma01PairLowerJets.remainderDerivative r θ 0 0 0 0 0 a₁ a₂ a₃ a₄| ≤
          remC * (1 + |θ|) * b ^ 5 ∧
        |Lemma01PairLowerJets.remainderDerivative r θ e e₁ e₂ e₃ e₄ a₁ a₂ a₃ a₄ -
          Lemma01PairLowerJets.remainderDerivative r θ 0 0 0 0 0 a₁ a₂ a₃ a₄| ≤
          remC * E * b ^ 5 := hRemSpec.2
    have hRemB := hRemAll
      (b := bStar hKinit hU X) (r := 1)
      (θ := tension 1 1 X.S.h X.S.u X.S.π τ / rawHeight X.S τ z)
      (e := rawClosure X.S 0 τ z) (e₁ := rawClosure X.S 1 τ z)
      (e₂ := rawClosure X.S 2 τ z) (e₃ := rawClosure X.S 3 τ z) (e₄ := rawClosure X.S 4 τ z)
      (a₁ := rawJet X.S 1 τ z) (a₂ := rawJet X.S 2 τ z)
      (a₃ := rawJet X.S 3 τ z) (a₄ := rawJet X.S 4 τ z) (E := ER)
      hbPos (by norm_num) (by linarith only [hER_ge1])
      (by simpa only [pow_one] using hJ 1 (by decide) (by decide))
      (hJ 2 (by decide) (by decide)) (hJ 3 (by decide) (by decide)) (hJ 4 (by decide) (by decide))
      (by simpa only [pow_zero, mul_one] using hE 0 (by decide))
      (by simpa only [pow_one] using hE 1 (by decide))
      (hE 2 (by decide)) (hE 3 (by decide)) (hE 4 (by decide))
    have hNum : |Lemma01PairLowerJets.remainderDerivative 1
        (tension 1 1 X.S.h X.S.u X.S.π τ / rawHeight X.S τ z)
        (rawClosure X.S 0 τ z) (rawClosure X.S 1 τ z) (rawClosure X.S 2 τ z)
        (rawClosure X.S 3 τ z) (rawClosure X.S 4 τ z)
        (rawJet X.S 1 τ z) (rawJet X.S 2 τ z) (rawJet X.S 3 τ z) (rawJet X.S 4 τ z)| ≤
        remC * ((5 / 2 : ℝ) + ER) * bStar hKinit hU X ^ 5 := by
      have hTri := (abs_add_le
        (Lemma01PairLowerJets.remainderDerivative 1
            (tension 1 1 X.S.h X.S.u X.S.π τ / rawHeight X.S τ z)
            (rawClosure X.S 0 τ z) (rawClosure X.S 1 τ z) (rawClosure X.S 2 τ z)
            (rawClosure X.S 3 τ z) (rawClosure X.S 4 τ z)
            (rawJet X.S 1 τ z) (rawJet X.S 2 τ z) (rawJet X.S 3 τ z) (rawJet X.S 4 τ z) -
          Lemma01PairLowerJets.remainderDerivative 1
            (tension 1 1 X.S.h X.S.u X.S.π τ / rawHeight X.S τ z)
            0 0 0 0 0 (rawJet X.S 1 τ z) (rawJet X.S 2 τ z) (rawJet X.S 3 τ z) (rawJet X.S 4 τ z))
        (Lemma01PairLowerJets.remainderDerivative 1
            (tension 1 1 X.S.h X.S.u X.S.π τ / rawHeight X.S τ z)
            0 0 0 0 0 (rawJet X.S 1 τ z) (rawJet X.S 2 τ z) (rawJet X.S 3 τ z) (rawJet X.S 4 τ z))).trans
        (add_le_add hRemB.2 hRemB.1)
      rw [sub_add_cancel] at hTri
      have hProd : 0 ≤ remC * bStar hKinit hU X ^ 5 := mul_nonneg hRemSpec.1 (pow_nonneg hbPos.le 5)
      refine hTri.trans ?_
      calc
        remC * ER * bStar hKinit hU X ^ 5 +
            remC * (1 + |tension 1 1 X.S.h X.S.u X.S.π τ / rawHeight X.S τ z|) * bStar hKinit hU X ^ 5
          = (remC * bStar hKinit hU X ^ 5) *
              (ER + (1 + |tension 1 1 X.S.h X.S.u X.S.π τ / rawHeight X.S τ z|)) := by ring
        _ ≤ (remC * bStar hKinit hU X ^ 5) * (ER + (1 + 3 / 2)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hθB]) hProd
        _ = remC * ((5 / 2 : ℝ) + ER) * bStar hKinit hU X ^ 5 := by ring
    have hH4 : (cR * Hstar hKinit hU X) ^ 4 ≤ rawHeight X.S τ z ^ 4 :=
      pow_le_pow_left₀ (mul_nonneg hcRPos.le hStarPos.le) hZ.1 4
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hHzPos 4)]
    exact div_le_div₀
      (mul_nonneg (mul_nonneg hRemSpec.1 (by linarith only [hER_ge1])) (pow_nonneg hbPos.le 5))
      hNum (pow_pos (mul_pos hcRPos hStarPos) 4) hH4
  have hMVTP := (convex_uIcc (𝕜 := ℝ) (uStar hKinit hU X) (rescaledLabel hKinit hU X y)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hPDeriv z hz).hasDerivWithinAt) hPDerivBd left_mem_uIcc right_mem_uIcc
  have hDistP : ‖rescaledLabel hKinit hU X y - uStar hKinit hU X‖ = Hstar hKinit hU X ^ 3 * |y| := by
    rw [Real.norm_eq_abs, rescaledLabel, add_sub_cancel_left, abs_mul, abs_of_pos (pow_pos hStarPos 3)]
  rw [Real.norm_eq_abs, hDistP] at hMVTP
  have hTerm3 : |(H₁ / Hy * P (rescaledLabel hKinit hU X y) - P (uStar hKinit hU X)) /
      bStar hKinit hU X ^ kappa| ≤ C_rem * bStar hKinit hU X ^ (5 - kappa) := by
    have hEqP : H₁ / Hy * P (rescaledLabel hKinit hU X y) - P (uStar hKinit hU X) =
        H₁ * (P (rescaledLabel hKinit hU X y) / Hy - P (uStar hKinit hU X) / H₁) := by
      field_simp [hH₁pos.ne', hHypos.ne']
    have hH1Le : H₁ ≤ Real.exp (3 * T₀) * Hstar hKinit hU X :=
      (div_le_iff₀ hStarPos).mp (H1Ratio_mem_Icc hKinit hU X hT₀ u).2
    have hRemPos : 0 ≤ remC * ((5 / 2 : ℝ) + ER) * Real.exp (3 * T₀) := by
      have := hRemSpec.1; positivity
    have hPd : H₁ * |P (rescaledLabel hKinit hU X y) / Hy - P (uStar hKinit hU X) / H₁| ≤
        C_rem * bStar hKinit hU X ^ 5 := by
      calc
        H₁ * |P (rescaledLabel hKinit hU X y) / Hy - P (uStar hKinit hU X) / H₁|
          ≤ (Real.exp (3 * T₀) * Hstar hKinit hU X) *
              (remC * ((5 / 2 : ℝ) + ER) * bStar hKinit hU X ^ 5 /
                (cR * Hstar hKinit hU X) ^ 4 * (Hstar hKinit hU X ^ 3 * |y|)) :=
            mul_le_mul hH1Le hMVTP (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le hStarPos.le)
        _ = (remC * ((5 / 2 : ℝ) + ER) * Real.exp (3 * T₀) * |y| / cR ^ 4) * bStar hKinit hU X ^ 5 := by
            rw [mul_pow]; field_simp [hcRPos.ne', hStarPos.ne']
        _ ≤ C_rem * bStar hKinit hU X ^ 5 := by
            dsimp only [C_rem]; gcongr
    rw [abs_div, abs_of_pos hbKpos, hEqP, abs_mul, abs_of_pos hH₁pos]
    calc
      H₁ * |P (rescaledLabel hKinit hU X y) / Hy - P (uStar hKinit hU X) / H₁| /
          bStar hKinit hU X ^ kappa
        ≤ (C_rem * bStar hKinit hU X ^ 5) / bStar hKinit hU X ^ kappa :=
          div_le_div_of_nonneg_right hPd hbKpos.le
      _ = C_rem * bStar hKinit hU X ^ (5 - kappa) := by
          rw [Real.rpow_sub hbPos, show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]; ring
  refine ⟨hCoeffDiff, hayB, ?_⟩
  have hH1eq : histH1 hKinit hU X T₀ u = rawHeight X.S τ (uStar hKinit hU X) := by
    dsimp only [histH1, rawH1Clock, H6, τ, physTime, rawPhysTime]
  simpa only [P, histJet, histH, rescaledLabel, mul_zero, add_zero, τ, H₁, Hy, hH1eq] using hTerm3

private theorem histV_hasDerivAt_of_mem_Ioo {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀)
    {t : ℝ} (ht : t ∈ Ioo (pastTime hKinit hU X T₀) 0) (x : ℝ) :
    let τ := physTime hKinit hU X T₀ t
    let H₁ := histH1 hKinit hU X T₀ t
    let m := histM hKinit hU X T₀ t
    let Q := tension 1 1 X.S.h X.S.u X.S.π τ / m
    let s := rawChiClock hKinit hU X t
    let e₀ := rawClosure X.S 0 τ (uStar hKinit hU X)
    let c := Lemma01Damping.baseReaction meanExponent Q s e₀ (m / H₁)
    let c₀ := 11 - 10 * (tension 1 1 X.S.h X.S.u X.S.π τ / H₁) + 11 * e₀
    HasDerivAt (fun u => histV hKinit hU X T₀ (u, x))
      (c * histV hKinit hU X T₀ (t, x) +
        (histPrefactor hKinit hU X T₀ t *
          (histRateF hKinit hU X T₀ t x - histRateF hKinit hU X T₀ t (x + dSigned hKinit hU X)) -
          c₀ * histV hKinit hU X T₀ (t, x))) t := by
  intro τ H₁ m Q s e₀ c c₀
  have hsMem : Icc (pastTime hKinit hU X T₀) 0 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have htIcc : t ∈ Icc (pastTime hKinit hU X T₀) 0 := ⟨ht.1.le, ht.2.le⟩
  have heSpec := clockIso_spec hKinit hU X
  have haSpec := pastTime_spec hKinit hU X hT₀
  have hMono : StrictMono (clockIso hKinit hU X).symm := (clockIso hKinit hU X).symm.strictMono
  have hSymm0 : 0 < (clockIso hKinit hU X).symm t := by
    have hLe : 0 ≤ (clockIso hKinit hU X).symm (pastTime hKinit hU X T₀) :=
      (clockIso_symm_mem_Icc hKinit hU X hT₀ (left_mem_Icc.mpr haSpec.1.2.le)).1
    exact lt_of_le_of_lt hLe (hMono ht.1)
  have hSymmT : (clockIso hKinit hU X).symm t < TPhys X := by
    have hLt := hMono ht.2
    rwa [← heSpec.1, OrderIso.symm_apply_apply] at hLt
  have hT6 : 6 * TPhys X ≤ X.S.tEnd := by rw [TPhys]; linarith only [X.htStar.2]
  have h6Mem : 6 * (clockIso hKinit hU X).symm t ∈ Ioo 0 X.S.tEnd :=
    ⟨by linarith only [hSymm0], by linarith only [hSymmT, hT6]⟩
  have hPhysIoo : Icc 0 X.S.tEnd ∈ 𝓝 (6 * (clockIso hKinit hU X).symm t) :=
    Icc_mem_nhds h6Mem.1 h6Mem.2
  have hHt : Lemma01PairCompactness.historyTime (pastTime hKinit hU X T₀) t = t :=
    Lemma01PairCompactness.historyTime_eq_on htIcc
  have hTauEq : τ = 6 * (clockIso hKinit hU X).symm t := by
    dsimp only [τ, physTime, rawPhysTime]; rw [hHt]
  let ell := Hstar hKinit hU X ^ 3 * |dSigned hKinit hU X|
  have hellPos : 0 < ell :=
    mul_pos (pow_pos (Hstar_pos hKinit hU X) 3) (abs_pos.mpr (dSigned_ne_zero hKinit hU X))
  let W_raw (u : ℝ) : ℝ :=
    Lemma01PairNormalizedEquation.firstHeightPrefactor X.S.ε kappa meanExponent alpha ell
      (bStar hKinit hU X) (rawMClock hKinit hU X u) (rawH1Clock hKinit hU X u)
  have hH6_deriv : HasDerivAt (H6 hKinit hU X) (1 - Q * (m / H₁) + e₀) ((clockIso hKinit hU X).symm t) := by
    have hWithin := hasDerivWithinAt_comp_scale6 le_rfl hT6
      (fun u hu => X.S.hRed.radiusLaw (uStar hKinit hU X) u hu) ((clockIso hKinit hU X).symm t)
      ⟨hSymm0.le, hSymmT.le⟩
    have hD := hWithin.hasDerivAt (Icc_mem_nhds hSymm0 hSymmT)
    rw [← hTauEq] at hD
    refine hD.congr_deriv ?_
    have hH₁pos : 0 < H₁ := rawHeight_pos X.S (physTime_mem_tEnd hKinit hU X hT₀ t) (uStar hKinit hU X)
    have hmPos : 0 < m := by
      dsimp only [m, histM, rawMClock, m6, physTime, rawPhysTime]; rw [hHt]
      rw [X.S.m_eq _ ⟨h6Mem.1.le, h6Mem.2.le⟩]
      exact rawHeight_pos X.S ⟨h6Mem.1.le, h6Mem.2.le⟩ _
    have hmH₁ : rawHeight X.S τ (uStar hKinit hU X) = H₁ := by
      dsimp only [H₁, histH1, rawH1Clock, H6, rawHeight, labelHeight, τ, physTime, rawPhysTime]
    have hQEq : Q * (m / H₁) = tension 1 1 X.S.h X.S.u X.S.π τ / H₁ := by
      dsimp only [Q]; field_simp [hmPos.ne', hH₁pos.ne']
    have he₀Eq : e₀ = sectionError 1 1 X.S.h X.S.u X.S.π (X.S.Z (uStar hKinit hU X) τ) τ / H₁ := by
      dsimp only [e₀, rawClosure, Function.iterate_zero, id_eq, rawErrorRatio, rawHeight, labelHeight,
        H₁, histH1, rawH1Clock, H6, τ, physTime, rawPhysTime]
    have hmH₁' : liftCircle X.S.L (X.S.h τ) (X.S.Z (uStar hKinit hU X) τ) = H₁ := by
      simpa only [rawHeight, labelHeight] using hmH₁
    rw [hQEq, he₀Eq, hmH₁']
    field_simp [hH₁pos.ne']
    ring
  have hm6_deriv : HasDerivAt (m6 X) (-s) ((clockIso hKinit hU X).symm t) := by
    have hWithin := hasDerivWithinAt_comp_scale6 le_rfl hT6
      (fun u hu => X.S.m_deriv u hu) ((clockIso hKinit hU X).symm t) ⟨hSymm0.le, hSymmT.le⟩
    have hD := hWithin.hasDerivAt (Icc_mem_nhds hSymm0 hSymmT)
    rw [← hTauEq] at hD
    refine hD.congr_deriv ?_
    have hmPos : 0 < m := by
      dsimp only [m, histM, rawMClock, m6, physTime, rawPhysTime]; rw [hHt]
      rw [X.S.m_eq _ ⟨h6Mem.1.le, h6Mem.2.le⟩]
      exact rawHeight_pos X.S ⟨h6Mem.1.le, h6Mem.2.le⟩ _
    have hmEq : X.S.m τ = m := by
      dsimp only [m, histM, rawMClock, m6, τ, physTime, rawPhysTime]
    have hsDef : s = tension 1 1 X.S.h X.S.u X.S.π τ / m - 1 -
        sectionError 1 1 X.S.h X.S.u X.S.π (X.S.Z (X.S.center τ) τ) τ / m := by
      dsimp only [s, rawChiClock, rawMClock, m6, rawErrorRatio, rawHeight, labelHeight, m, histM,
        τ, physTime, rawPhysTime]
      rw [hHt, X.S.m_eq _ ⟨h6Mem.1.le, h6Mem.2.le⟩]
    rw [hsDef, hmEq]
    field_simp [hmPos.ne']
    ring
  have hClockD : HasDerivAt (clockIso hKinit hU X).symm (H6 hKinit hU X ((clockIso hKinit hU X).symm t)) t :=
    heSpec.2.2.2 t ⟨haSpec.2.1.trans ht.1.le, ht.2.le⟩
  have hH₁pos' : 0 < H6 hKinit hU X ((clockIso hKinit hU X).symm t) := by
    simpa only [H6] using rawHeight_pos X.S ⟨h6Mem.1.le, h6Mem.2.le⟩ (uStar hKinit hU X)
  let rateW := Lemma01Damping.logWeightRate Q s e₀ (m / H₁) - meanExponent * (1 - Q * (m / H₁) + e₀)
  have hWraw : HasDerivAt W_raw (rateW * W_raw t) t := by
    have hF := @Lemma01PairNormalizedEquation.hasDerivAt_firstHeightPrefactor
      (clockIso hKinit hU X).symm (m6 X) (H6 hKinit hU X)
      t X.S.ε kappa meanExponent alpha ell (bStar hKinit hU X) Q s e₀
      X.S.hε hellPos hH₁pos' hClockD
      (by simpa only [neg_neg] using hm6_deriv)
      (by
        have hmEq' : m6 X ((clockIso hKinit hU X).symm t) = m := by
          dsimp only [m, histM, rawMClock, physTime]; rw [hHt]
        have hHEq' : H6 hKinit hU X ((clockIso hKinit hU X).symm t) = H₁ := by
          dsimp only [H₁, histH1, rawH1Clock, physTime]; rw [hHt]
        simpa only [hmEq', hHEq'] using hH6_deriv)
    have hEqM : m6 X ((clockIso hKinit hU X).symm t) = m := by
      dsimp only [m, histM, rawMClock, physTime]; rw [hHt]
    have hEqH : H6 hKinit hU X ((clockIso hKinit hU X).symm t) = H₁ := by
      dsimp only [H₁, histH1, rawH1Clock, physTime]; rw [hHt]
    simpa only [W_raw, rawMClock, rawH1Clock, rateW, hEqM, hEqH] using hF
  have hW_eq : ∀ u ∈ Icc (pastTime hKinit hU X T₀) 0, histPrefactor hKinit hU X T₀ u = W_raw u := by
    intro u hu
    have huHt := Lemma01PairCompactness.historyTime_eq_on hu
    have hUpos : 0 < histH1 hKinit hU X T₀ u :=
      rawHeight_pos X.S (physTime_mem_tEnd hKinit hU X hT₀ u) (uStar hKinit hU X)
    have hFirst := @Lemma01PairHistoryScale.firstHeightPrefactor_eq_historyPrefactor
      X.S.ε Lemma01Statement.delta alpha (Hstar hKinit hU X)
      (histH1 hKinit hU X T₀ u) (histM hKinit hU X T₀ u) (dSigned hKinit hU X)
      X.S.hε (Hstar_pos hKinit hU X) hUpos (dSigned_ne_zero hKinit hU X)
    dsimp only at hFirst
    rw [← kappa_eq, show (3 - Lemma01Statement.delta : ℝ) = omega by rfl,
      show 4 * omega - Lemma01Statement.delta * alpha = meanExponent by simp only [meanExponent, omega, alpha]; ring] at hFirst
    dsimp only [histH1, histM] at hFirst
    rw [huHt] at hFirst
    dsimp only [histPrefactor, W_raw, histH1, histM]
    rw [huHt]
    dsimp only [ell, bStar]
    exact hFirst.symm
  have hW : HasDerivAt (histPrefactor hKinit hU X T₀) (rateW * histPrefactor hKinit hU X T₀ t) t := by
    rw [hW_eq t htIcc]
    exact hWraw.congr_of_eventuallyEq (eventually_of_mem hsMem (fun u hu => hW_eq u hu))
  have hFD (y : ℝ) : HasDerivAt (fun u => histF hKinit hU X T₀ u y) (histRateF hKinit hU X T₀ t y) t := by
    have hWithin := rawHistF_hasDerivWithinAt hKinit hU X hT₀ (y := y) htIcc
    have hRaw := hWithin.hasDerivAt hsMem
    exact hRaw.congr_of_eventuallyEq (eventually_of_mem hsMem fun u hu => by
      dsimp only
      rw [histF_eq_rawHistF hKinit hU X T₀ u y, Lemma01PairCompactness.historyTime_eq_on hu])
  have hV := hW.mul ((hFD x).sub (hFD (x + dSigned hKinit hU X)))
  have hRateSum : rateW + c₀ = c := by
    have hQEq : Q * (m / H₁) = tension 1 1 X.S.h X.S.u X.S.π τ / H₁ := by
      have hmPos : 0 < m := by
        dsimp only [m, histM, rawMClock, m6, physTime, rawPhysTime]; rw [hHt]
        rw [X.S.m_eq _ ⟨h6Mem.1.le, h6Mem.2.le⟩]
        exact rawHeight_pos X.S ⟨h6Mem.1.le, h6Mem.2.le⟩ _
      have hH₁pos : 0 < H₁ := rawHeight_pos X.S (physTime_mem_tEnd hKinit hU X hT₀ t) (uStar hKinit hU X)
      dsimp only [Q]; field_simp [hmPos.ne', hH₁pos.ne']
    have hR := Lemma01PairNormalizedEquation.firstHeightPrefactor_reaction meanExponent Q s e₀ (m / H₁)
    dsimp only [rateW, c₀, c]
    rw [← hQEq]
    exact hR
  refine hV.congr_deriv ?_
  change rateW * histPrefactor hKinit hU X T₀ t *
      (histF hKinit hU X T₀ t x - histF hKinit hU X T₀ t (x + dSigned hKinit hU X)) +
      histPrefactor hKinit hU X T₀ t *
        (histRateF hKinit hU X T₀ t x - histRateF hKinit hU X T₀ t (x + dSigned hKinit hU X)) =
    c * histV hKinit hU X T₀ (t, x) +
      (histPrefactor hKinit hU X T₀ t *
        (histRateF hKinit hU X T₀ t x - histRateF hKinit hU X T₀ t (x + dSigned hKinit hU X)) -
        c₀ * histV hKinit hU X T₀ (t, x))
  dsimp only [histV]
  rw [← hRateSum]
  ring

private theorem adjointIdentity_of_finite_step {sLim t₁ t₂ Rx : ℝ}
    (ht₁₂ : t₁ ≤ t₂) (hIcc : Icc t₁ t₂ ⊆ Ioo sLim 0) (_hRx : 0 < Rx)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψSupp : tsupport ψ ⊆ Ioo t₁ t₂)
    {g : ℝ → ℂ} (hg : Continuous g) (hgSupp : tsupport g ⊆ Icc (-Rx) Rx)
    {V F₀ F₁ E : ℝ × ℝ → ℝ} {c θ₀ : ℝ → ℝ} {B : ℝ}
    (hV : Continuous V) (hcMeas : Measurable c) (hcB : ∀ t, |c t| ≤ B)
    (hθCont : Continuous θ₀)
    (hF₀ : ContinuousOn F₀ (Icc t₁ t₂ ×ˢ Icc (-Rx) Rx))
    (hF₁ : ContinuousOn F₁ (Icc t₁ t₂ ×ˢ Icc (-Rx) Rx))
    (hE : ContinuousOn E (Icc t₁ t₂ ×ˢ Icc (-Rx) Rx))
    (hDeriv : ∀ t ∈ Icc t₁ t₂, ∀ x ∈ Icc (-Rx) Rx,
      HasDerivAt (fun u => V (u, x))
        (c t * V (t, x) + F₀ (t, x) + θ₀ t * F₁ (t, x) + E (t, x)) t) :
    (∫ t in Ioo sLim 0, deriv ψ t • ∫ x, (V (t, x) : ℂ) * g x) =
      -((∫ t in Ioo sLim 0, c t • (ψ t • ∫ x, (V (t, x) : ℂ) * g x)) +
        (∫ t in Ioo sLim 0, ψ t • ∫ x, (F₀ (t, x) : ℂ) * g x) +
        (∫ t in Ioo sLim 0, θ₀ t • (ψ t • ∫ x, (F₁ (t, x) : ℂ) * g x)) +
        ∫ t in Ioo sLim 0, ψ t • ∫ x, (E (t, x) : ℂ) * g x) := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hψD : ∀ t, HasDerivAt ψ (deriv ψ t) t := fun t => (hψ1.differentiable one_ne_zero t).hasDerivAt
  have hψZero : ∀ t ∉ Ioo t₁ t₂, ψ t = 0 ∧ deriv ψ t = 0 := by
    intro t ht
    have htNot : t ∉ tsupport ψ := fun h => ht (hψSupp h)
    refine ⟨Function.notMem_support.mp (fun h => htNot (subset_tsupport ψ h)), ?_⟩
    have hEv : ψ =ᶠ[𝓝 t] 0 := eventually_nhds_iff.mpr
      ⟨(tsupport ψ)ᶜ, fun u hu => Function.notMem_support.mp (fun h => hu (subset_tsupport ψ h)),
        isOpen_compl_iff.mpr (isClosed_tsupport ψ), htNot⟩
    exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEv).deriv
  have hgZero : ∀ x ∉ Icc (-Rx) Rx, g x = 0 := fun x hx =>
    Function.notMem_support.mp (fun h => hx (hgSupp (subset_tsupport g h)))
  have hIBP_x : ∀ x ∈ Icc (-Rx) Rx,
      ∫ u in Ioo t₁ t₂, deriv ψ u • ((V (u, x) : ℂ) * g x) +
        ψ u • (((c u * V (u, x) + F₀ (u, x) + θ₀ u * F₁ (u, x) + E (u, x) : ℝ) : ℂ) * g x) = 0 := by
    intro x hx
    let φ (u : ℝ) : ℂ := ψ u • ((V (u, x) : ℂ) * g x)
    have hφD : ∀ u ∈ uIcc t₁ t₂, HasDerivAt φ
        (deriv ψ u • ((V (u, x) : ℂ) * g x) +
          ψ u • (((c u * V (u, x) + F₀ (u, x) + θ₀ u * F₁ (u, x) + E (u, x) : ℝ) : ℂ) * g x)) u := by
      intro u hu
      rw [uIcc_of_le ht₁₂] at hu
      have hVC : HasDerivAt (fun w => (V (w, x) : ℂ))
          ((c u * V (u, x) + F₀ (u, x) + θ₀ u * F₁ (u, x) + E (u, x) : ℝ) : ℂ) u :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (hDeriv u hu x hx)
      have hMul := hVC.mul_const (g x)
      have hSmul := (hψD u).smul hMul
      exact hSmul.congr_deriv (by simp only [Complex.real_smul]; ring)
    have hK : IsCompact (Icc t₁ t₂ ×ˢ Icc (-Rx) Rx) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨MV, hMV⟩ := hK.exists_bound_of_continuousOn hV.continuousOn
    obtain ⟨Mθ, hMθ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc t₁ t₂) hθCont.continuousOn
    obtain ⟨MF0, hMF0⟩ := hK.exists_bound_of_continuousOn hF₀
    obtain ⟨MF1, hMF1⟩ := hK.exists_bound_of_continuousOn hF₁
    obtain ⟨ME, hME⟩ := hK.exists_bound_of_continuousOn hE
    obtain ⟨Mψ, hMψ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc t₁ t₂) hψ1.continuous.continuousOn
    obtain ⟨Mdψ, hMdψ⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc t₁ t₂) (hψ1.continuous_deriv le_rfl).continuousOn
    have hIntDeriv : IntervalIntegrable (fun u =>
        deriv ψ u • ((V (u, x) : ℂ) * g x) +
          ψ u • (((c u * V (u, x) + F₀ (u, x) + θ₀ u * F₁ (u, x) + E (u, x) : ℝ) : ℂ) * g x))
        volume t₁ t₂ := by
      have hAESM : AEStronglyMeasurable (fun u =>
          deriv ψ u • ((V (u, x) : ℂ) * g x) +
            ψ u • (((c u * V (u, x) + F₀ (u, x) + θ₀ u * F₁ (u, x) + E (u, x) : ℝ) : ℂ) * g x))
          (volume.restrict (Ioc t₁ t₂)) := by
        have hV' : Continuous (fun u => V (u, x)) := hV.comp (continuous_id.prodMk continuous_const)
        have hF₀m : AEStronglyMeasurable (fun u => F₀ (u, x)) (volume.restrict (Ioc t₁ t₂)) :=
          (hF₀.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
            (fun u hu => ⟨Ioc_subset_Icc_self hu, hx⟩)).aestronglyMeasurable measurableSet_Ioc
        have hF₁m : AEStronglyMeasurable (fun u => F₁ (u, x)) (volume.restrict (Ioc t₁ t₂)) :=
          (hF₁.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
            (fun u hu => ⟨Ioc_subset_Icc_self hu, hx⟩)).aestronglyMeasurable measurableSet_Ioc
        have hEm : AEStronglyMeasurable (fun u => E (u, x)) (volume.restrict (Ioc t₁ t₂)) :=
          (hE.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
            (fun u hu => ⟨Ioc_subset_Icc_self hu, hx⟩)).aestronglyMeasurable measurableSet_Ioc
        have hRate : AEStronglyMeasurable (fun u => c u * V (u, x) + F₀ (u, x) + θ₀ u * F₁ (u, x) + E (u, x))
            (volume.restrict (Ioc t₁ t₂)) :=
          (((hcMeas.aestronglyMeasurable.mul hV'.measurable.aestronglyMeasurable).add hF₀m).add
            (hθCont.measurable.aestronglyMeasurable.mul hF₁m)).add hEm
        have hRateC : AEStronglyMeasurable (fun u =>
            (((c u * V (u, x) + F₀ (u, x) + θ₀ u * F₁ (u, x) + E (u, x) : ℝ) : ℂ) * g x))
            (volume.restrict (Ioc t₁ t₂)) :=
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hRate).mul_const (g x)
        have ht1 : AEStronglyMeasurable (fun u => deriv ψ u • ((V (u, x) : ℂ) * g x))
            (volume.restrict (Ioc t₁ t₂)) :=
          ((hψ1.continuous_deriv le_rfl).measurable.aestronglyMeasurable).smul
            ((Complex.continuous_ofReal.comp hV').mul_const (g x)).measurable.aestronglyMeasurable
        exact ht1.add ((hψ1.continuous.measurable.aestronglyMeasurable).smul hRateC)
      have hBoundIoc : ∀ᵐ u ∂volume.restrict (Ioc t₁ t₂),
          ‖deriv ψ u • ((V (u, x) : ℂ) * g x) +
            ψ u • (((c u * V (u, x) + F₀ (u, x) + θ₀ u * F₁ (u, x) + E (u, x) : ℝ) : ℂ) * g x)‖ ≤
          Mdψ * (MV * ‖g x‖) + Mψ * ((B * MV + MF0 + Mθ * MF1 + ME) * ‖g x‖) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have huIcc : u ∈ Icc t₁ t₂ := Ioc_subset_Icc_self hu
        have h1 : ‖deriv ψ u • ((V (u, x) : ℂ) * g x)‖ ≤ Mdψ * (MV * ‖g x‖) := by
          rw [norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hMdψ u huIcc)
            (mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hMV (u, x) ⟨huIcc, hx⟩) (norm_nonneg _))
            (by positivity) (by have := hMdψ u huIcc; rw [Real.norm_eq_abs] at this; exact (abs_nonneg _).trans this)
        have hRateBd : |c u * V (u, x) + F₀ (u, x) + θ₀ u * F₁ (u, x) + E (u, x)| ≤
            B * MV + MF0 + Mθ * MF1 + ME := by
          have hcv : |c u * V (u, x)| ≤ B * MV := by
            rw [abs_mul]
            exact mul_le_mul (hcB u) (by simpa only [Real.norm_eq_abs] using hMV (u, x) ⟨huIcc, hx⟩)
              (abs_nonneg _) (le_trans (abs_nonneg _) (hcB u))
          have htf : |θ₀ u * F₁ (u, x)| ≤ Mθ * MF1 := by
            rw [abs_mul]
            exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hMθ u huIcc)
              (by simpa only [Real.norm_eq_abs] using hMF1 (u, x) ⟨huIcc, hx⟩)
              (abs_nonneg _) (le_trans (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using hMθ u huIcc))
          have hf0 : |F₀ (u, x)| ≤ MF0 := by simpa only [Real.norm_eq_abs] using hMF0 (u, x) ⟨huIcc, hx⟩
          have he0 : |E (u, x)| ≤ ME := by simpa only [Real.norm_eq_abs] using hME (u, x) ⟨huIcc, hx⟩
          exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
            (add_le_add ((abs_add_le _ _).trans (add_le_add hcv hf0)) htf)) he0))
        have h2 : ‖ψ u • (((c u * V (u, x) + F₀ (u, x) + θ₀ u * F₁ (u, x) + E (u, x) : ℝ) : ℂ) * g x)‖ ≤
            Mψ * ((B * MV + MF0 + Mθ * MF1 + ME) * ‖g x‖) := by
          rw [norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hMψ u huIcc)
            (mul_le_mul_of_nonneg_right hRateBd (norm_nonneg _))
            (by positivity) (by have := hMψ u huIcc; rw [Real.norm_eq_abs] at this; exact (abs_nonneg _).trans this)
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁₂).mpr
        (Integrable.of_bound hAESM
          (Mdψ * (MV * ‖g x‖) + Mψ * ((B * MV + MF0 + Mθ * MF1 + ME) * ‖g x‖)) hBoundIoc)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hφD hIntDeriv
    have ht₁Zero : φ t₁ = 0 := by
      dsimp only [φ]
      rw [(hψZero t₁ (fun h => lt_irrefl t₁ h.1)).1, zero_smul]
    have ht₂Zero : φ t₂ = 0 := by
      dsimp only [φ]
      rw [(hψZero t₂ (fun h => lt_irrefl t₂ h.2)).1, zero_smul]
    rw [ht₁Zero, ht₂Zero, sub_zero] at hFTC
    rw [intervalIntegral.integral_of_le ht₁₂, integral_Ioc_eq_integral_Ioo] at hFTC
    exact hFTC
  -- Integrate over x ∈ Icc (-Rx) Rx and swap integrals via Fubini
  let μt := volume.restrict (Ioo t₁ t₂)
  let μx := volume.restrict (Icc (-Rx) Rx)
  have : SFinite μt := inferInstance
  have : SFinite μx := inferInstance
  have hK : IsCompact (Icc t₁ t₂ ×ˢ Icc (-Rx) Rx) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨MV, hMV⟩ := hK.exists_bound_of_continuousOn hV.continuousOn
  obtain ⟨Mθ, hMθ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc t₁ t₂) hθCont.continuousOn
  obtain ⟨MF0, hMF0⟩ := hK.exists_bound_of_continuousOn hF₀
  obtain ⟨MF1, hMF1⟩ := hK.exists_bound_of_continuousOn hF₁
  obtain ⟨ME, hME⟩ := hK.exists_bound_of_continuousOn hE
  obtain ⟨Mψ, hMψ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc t₁ t₂) hψ1.continuous.continuousOn
  obtain ⟨Mdψ, hMdψ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc t₁ t₂) (hψ1.continuous_deriv le_rfl).continuousOn
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-Rx) Rx) hg.continuousOn
  have hProdFinite : IsFiniteMeasure (μt.prod μx) := by
    have : IsFiniteMeasure μt := by dsimp only [μt]; infer_instance
    have : IsFiniteMeasure μx := by dsimp only [μx]; infer_instance
    infer_instance
  have hMeasBox : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f (Icc t₁ t₂ ×ˢ Icc (-Rx) Rx) →
      AEStronglyMeasurable f (μt.prod μx) := fun {f} hf => by
    have hSub : Ioo t₁ t₂ ×ˢ Icc (-Rx) Rx ⊆ Icc t₁ t₂ ×ˢ Icc (-Rx) Rx :=
      prod_mono Ioo_subset_Icc_self Subset.rfl
    have hf' := (hf.mono hSub).aestronglyMeasurable (μ := (volume : Measure (ℝ × ℝ)))
      (measurableSet_Ioo.prod measurableSet_Icc)
    have hμeq : μt.prod μx = (volume : Measure (ℝ × ℝ)).restrict (Ioo t₁ t₂ ×ˢ Icc (-Rx) Rx) := by
      dsimp only [μt, μx]
      exact Measure.prod_restrict (Ioo t₁ t₂) (Icc (-Rx) Rx)
    rwa [hμeq]
  have hIntProd : ∀ {a : ℝ → ℝ} {b : ℝ × ℝ → ℝ} {Ma Mb : ℝ},
      Measurable a → (∀ t ∈ Icc t₁ t₂, |a t| ≤ Ma) →
      AEStronglyMeasurable b (μt.prod μx) → (∀ p ∈ Icc t₁ t₂ ×ˢ Icc (-Rx) Rx, |b p| ≤ Mb) →
      Integrable (fun p : ℝ × ℝ => (a p.1 : ℂ) * ((b p : ℂ) * g p.2)) (μt.prod μx) := by
    intro a b Ma Mb ha hMa hb hMb
    have haM : AEStronglyMeasurable (fun p : ℝ × ℝ => (a p.1 : ℂ)) (μt.prod μx) :=
      (Complex.continuous_ofReal.measurable.comp (ha.comp measurable_fst)).aestronglyMeasurable
    have hbM : AEStronglyMeasurable (fun p : ℝ × ℝ => (b p : ℂ)) (μt.prod μx) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hb
    have hgM : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.2) (μt.prod μx) :=
      (hg.measurable.comp measurable_snd).aestronglyMeasurable
    refine Integrable.of_bound ((haM.mul (hbM.mul hgM))) (Ma * (Mb * Mg)) ?_
    have hMem : ∀ᵐ p ∂(μt.prod μx), p ∈ Ioo t₁ t₂ ×ˢ Icc (-Rx) Rx := by
      have hμeq : μt.prod μx = (volume : Measure (ℝ × ℝ)).restrict (Ioo t₁ t₂ ×ˢ Icc (-Rx) Rx) := by
        dsimp only [μt, μx]; exact Measure.prod_restrict (Ioo t₁ t₂) (Icc (-Rx) Rx)
      rw [hμeq]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)
    refine hMem.mono fun p hp => ?_
    have hp' : p ∈ Icc t₁ t₂ ×ˢ Icc (-Rx) Rx := ⟨Ioo_subset_Icc_self hp.1, hp.2⟩
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hMa p.1 hp'.1)
      (mul_le_mul (hMb p hp') (hMg p.2 hp'.2) (norm_nonneg _) (le_trans (abs_nonneg _) (hMb p hp')))
      (by positivity) (le_trans (abs_nonneg _) (hMa p.1 hp'.1))
  let T0 : ℝ × ℝ → ℂ := fun p => ((deriv ψ p.1 : ℝ) : ℂ) * ((V p : ℂ) * g p.2)
  let Tc : ℝ × ℝ → ℂ := fun p => ((c p.1 * ψ p.1 : ℝ) : ℂ) * ((V p : ℂ) * g p.2)
  let TF0 : ℝ × ℝ → ℂ := fun p => (ψ p.1 : ℂ) * ((F₀ p : ℂ) * g p.2)
  let Tθ : ℝ × ℝ → ℂ := fun p => ((θ₀ p.1 * ψ p.1 : ℝ) : ℂ) * ((F₁ p : ℂ) * g p.2)
  let TE : ℝ × ℝ → ℂ := fun p => (ψ p.1 : ℂ) * ((E p : ℂ) * g p.2)
  have hI0 : Integrable T0 (μt.prod μx) :=
    hIntProd (hψ1.continuous_deriv le_rfl).measurable
      (fun t ht => by simpa only [Real.norm_eq_abs] using hMdψ t ht)
      (hMeasBox hV.continuousOn) (fun p hp => by simpa only [Real.norm_eq_abs] using hMV p hp)
  have hIc : Integrable Tc (μt.prod μx) :=
    hIntProd (a := fun t => c t * ψ t) (Ma := B * Mψ) (hcMeas.mul hψ1.continuous.measurable)
      (fun t ht => by
        rw [abs_mul]
        exact mul_le_mul (hcB t) (by simpa only [Real.norm_eq_abs] using hMψ t ht)
          (abs_nonneg _) (le_trans (abs_nonneg _) (hcB t)))
      (hMeasBox hV.continuousOn) (fun p hp => by simpa only [Real.norm_eq_abs] using hMV p hp)
  have hIF0 : Integrable TF0 (μt.prod μx) :=
    hIntProd hψ1.continuous.measurable
      (fun t ht => by simpa only [Real.norm_eq_abs] using hMψ t ht)
      (hMeasBox hF₀) (fun p hp => by simpa only [Real.norm_eq_abs] using hMF0 p hp)
  have hIθ : Integrable Tθ (μt.prod μx) :=
    hIntProd (a := fun t => θ₀ t * ψ t) (Ma := Mθ * Mψ) (hθCont.measurable.mul hψ1.continuous.measurable)
      (fun t ht => by
        rw [abs_mul]
        exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hMθ t ht)
          (by simpa only [Real.norm_eq_abs] using hMψ t ht)
          (abs_nonneg _) (le_trans (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using hMθ t ht)))
      (hMeasBox hF₁) (fun p hp => by simpa only [Real.norm_eq_abs] using hMF1 p hp)
  have hIE : Integrable TE (μt.prod μx) :=
    hIntProd hψ1.continuous.measurable
      (fun t ht => by simpa only [Real.norm_eq_abs] using hMψ t ht)
      (hMeasBox hE) (fun p hp => by simpa only [Real.norm_eq_abs] using hME p hp)
  have hSumInt : Integrable (fun p : ℝ × ℝ => T0 p + Tc p + TF0 p + Tθ p + TE p) (μt.prod μx) :=
    (((hI0.add hIc).add hIF0).add hIθ).add hIE
  have hTotZero : ∫ x, (∫ t, (T0 (t, x) + Tc (t, x) + TF0 (t, x) + Tθ (t, x) + TE (t, x)) ∂μt) ∂μx = 0 := by
    have hAE : ∀ᵐ x ∂μx, (∫ t, (T0 (t, x) + Tc (t, x) + TF0 (t, x) + Tθ (t, x) + TE (t, x)) ∂μt) = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have hEq : (fun t => T0 (t, x) + Tc (t, x) + TF0 (t, x) + Tθ (t, x) + TE (t, x)) =
          fun u => deriv ψ u • ((V (u, x) : ℂ) * g x) +
            ψ u • (((c u * V (u, x) + F₀ (u, x) + θ₀ u * F₁ (u, x) + E (u, x) : ℝ) : ℂ) * g x) := by
        funext u
        dsimp only [T0, Tc, TF0, Tθ, TE]
        simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
        ring
      rw [hEq]
      exact hIBP_x x hx
    rw [integral_congr_ae hAE, integral_zero]
  have hSwapped : (∫ t, (∫ x, T0 (t, x) ∂μx) ∂μt) +
      (∫ t, (∫ x, Tc (t, x) ∂μx) ∂μt) +
      (∫ t, (∫ x, TF0 (t, x) ∂μx) ∂μt) +
      (∫ t, (∫ x, Tθ (t, x) ∂μx) ∂μt) +
      (∫ t, (∫ x, TE (t, x) ∂μx) ∂μt) = 0 := by
    have h1 := MeasureTheory.integral_integral_swap
      (f := fun t x => T0 (t, x) + Tc (t, x) + TF0 (t, x) + Tθ (t, x) + TE (t, x)) hSumInt
    have h5 : (∫ t, ∫ x, (T0 (t, x) + Tc (t, x) + TF0 (t, x) + Tθ (t, x) + TE (t, x)) ∂μx ∂μt) =
        (∫ t, (∫ x, T0 (t, x) ∂μx) ∂μt) +
        (∫ t, (∫ x, Tc (t, x) ∂μx) ∂μt) +
        (∫ t, (∫ x, TF0 (t, x) ∂μx) ∂μt) +
        (∫ t, (∫ x, Tθ (t, x) ∂μx) ∂μt) +
        (∫ t, (∫ x, TE (t, x) ∂μx) ∂μt) := by
      have hI0s := hI0.integral_prod_left
      have hIcs := hIc.integral_prod_left
      have hIF0s := hIF0.integral_prod_left
      have hIθs := hIθ.integral_prod_left
      have hIEs := hIE.integral_prod_left
      have hOuter : ∀ᵐ t ∂μt, (∫ x, (T0 (t, x) + Tc (t, x) + TF0 (t, x) + Tθ (t, x) + TE (t, x)) ∂μx) =
          (∫ x, T0 (t, x) ∂μx) + (∫ x, Tc (t, x) ∂μx) + (∫ x, TF0 (t, x) ∂μx) +
            (∫ x, Tθ (t, x) ∂μx) + (∫ x, TE (t, x) ∂μx) := by
        filter_upwards [Integrable.prod_right_ae hI0, Integrable.prod_right_ae hIc,
          Integrable.prod_right_ae hIF0, Integrable.prod_right_ae hIθ,
          Integrable.prod_right_ae hIE] with t ht0 htc htf0 htθ hte
        have ht01 : Integrable (fun x => T0 (t, x) + Tc (t, x)) μx := ht0.add htc
        have ht012 : Integrable (fun x => T0 (t, x) + Tc (t, x) + TF0 (t, x)) μx := ht01.add htf0
        have ht0123 : Integrable (fun x => T0 (t, x) + Tc (t, x) + TF0 (t, x) + Tθ (t, x)) μx :=
          ht012.add htθ
        rw [integral_add ht0123 hte, integral_add ht012 htθ,
          integral_add ht01 htf0, integral_add ht0 htc]
      have h12 : Integrable (fun t => (∫ x, T0 (t, x) ∂μx) + (∫ x, Tc (t, x) ∂μx)) μt :=
        hI0s.add hIcs
      have h123 : Integrable (fun t => (∫ x, T0 (t, x) ∂μx) + (∫ x, Tc (t, x) ∂μx) +
          (∫ x, TF0 (t, x) ∂μx)) μt := h12.add hIF0s
      have h1234 : Integrable (fun t => (∫ x, T0 (t, x) ∂μx) + (∫ x, Tc (t, x) ∂μx) +
          (∫ x, TF0 (t, x) ∂μx) + (∫ x, Tθ (t, x) ∂μx)) μt := h123.add hIθs
      rw [integral_congr_ae hOuter, integral_add h1234 hIEs, integral_add h123 hIθs,
        integral_add h12 hIF0s, integral_add hI0s hIcs]
    rw [← h5, h1]
    exact hTotZero
  have hExtX (H : ℝ × ℝ → ℝ) (t : ℝ) :
      (∫ x, (H (t, x) : ℂ) * g x ∂μx) = ∫ x, (H (t, x) : ℂ) * g x := by
    dsimp only [μx]
    exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hgZero x hx, mul_zero]
  have hExtT (f : ℝ → ℂ) (hf : ∀ t ∉ Ioo t₁ t₂, f t = 0) :
      (∫ t, f t ∂μt) = ∫ t in Ioo sLim 0, f t := by
    dsimp only [μt]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioo]
    congr 1
    funext t
    by_cases ht : t ∈ Ioo t₁ t₂
    · have ht' : t ∈ Ioo sLim 0 := hIcc ⟨ht.1.le, ht.2.le⟩
      simp only [Set.indicator_of_mem ht, Set.indicator_of_mem ht']
    · have hf0 : f t = 0 := hf t ht
      by_cases ht' : t ∈ Ioo sLim 0
      · simp only [Set.indicator_of_notMem ht, Set.indicator_of_mem ht', hf0]
      · simp only [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht']
  have h0Eq : (∫ t, (∫ x, T0 (t, x) ∂μx) ∂μt) =
      ∫ t in Ioo sLim 0, deriv ψ t • ∫ x, (V (t, x) : ℂ) * g x := by
    have hIn : ∀ t, (∫ x, T0 (t, x) ∂μx) = deriv ψ t • ∫ x, (V (t, x) : ℂ) * g x := fun t => by
      have hMul : (fun x => T0 (t, x)) = fun x => ((deriv ψ t : ℝ) : ℂ) * ((V (t, x) : ℂ) * g x) := rfl
      rw [hMul, integral_const_mul, ← hExtX V t, Complex.real_smul]
    simp_rw [hIn]
    exact hExtT _ fun t ht => by rw [(hψZero t ht).2, zero_smul]
  have hcEq : (∫ t, (∫ x, Tc (t, x) ∂μx) ∂μt) =
      ∫ t in Ioo sLim 0, c t • (ψ t • ∫ x, (V (t, x) : ℂ) * g x) := by
    have hIn : ∀ t, (∫ x, Tc (t, x) ∂μx) = c t • (ψ t • ∫ x, (V (t, x) : ℂ) * g x) := fun t => by
      have hMul : (fun x => Tc (t, x)) = fun x => ((c t * ψ t : ℝ) : ℂ) * ((V (t, x) : ℂ) * g x) := rfl
      rw [hMul, integral_const_mul, ← hExtX V t, Complex.real_smul, Complex.real_smul, Complex.ofReal_mul]
      ring
    simp_rw [hIn]
    exact hExtT _ fun t ht => by rw [(hψZero t ht).1, zero_smul, smul_zero]
  have hf0Eq : (∫ t, (∫ x, TF0 (t, x) ∂μx) ∂μt) =
      ∫ t in Ioo sLim 0, ψ t • ∫ x, (F₀ (t, x) : ℂ) * g x := by
    have hIn : ∀ t, (∫ x, TF0 (t, x) ∂μx) = ψ t • ∫ x, (F₀ (t, x) : ℂ) * g x := fun t => by
      have hMul : (fun x => TF0 (t, x)) = fun x => (ψ t : ℂ) * ((F₀ (t, x) : ℂ) * g x) := rfl
      rw [hMul, integral_const_mul, ← hExtX F₀ t, Complex.real_smul]
    simp_rw [hIn]
    exact hExtT _ fun t ht => by rw [(hψZero t ht).1, zero_smul]
  have hθEq : (∫ t, (∫ x, Tθ (t, x) ∂μx) ∂μt) =
      ∫ t in Ioo sLim 0, θ₀ t • (ψ t • ∫ x, (F₁ (t, x) : ℂ) * g x) := by
    have hIn : ∀ t, (∫ x, Tθ (t, x) ∂μx) = θ₀ t • (ψ t • ∫ x, (F₁ (t, x) : ℂ) * g x) := fun t => by
      have hMul : (fun x => Tθ (t, x)) = fun x => ((θ₀ t * ψ t : ℝ) : ℂ) * ((F₁ (t, x) : ℂ) * g x) := rfl
      rw [hMul, integral_const_mul, ← hExtX F₁ t, Complex.real_smul, Complex.real_smul, Complex.ofReal_mul]
      ring
    simp_rw [hIn]
    exact hExtT _ fun t ht => by rw [(hψZero t ht).1, zero_smul, smul_zero]
  have heEq : (∫ t, (∫ x, TE (t, x) ∂μx) ∂μt) =
      ∫ t in Ioo sLim 0, ψ t • ∫ x, (E (t, x) : ℂ) * g x := by
    have hIn : ∀ t, (∫ x, TE (t, x) ∂μx) = ψ t • ∫ x, (E (t, x) : ℂ) * g x := fun t => by
      have hMul : (fun x => TE (t, x)) = fun x => (ψ t : ℂ) * ((E (t, x) : ℂ) * g x) := rfl
      rw [hMul, integral_const_mul, ← hExtX E t, Complex.real_smul]
    simp_rw [hIn]
    exact hExtT _ fun t ht => by rw [(hψZero t ht).1, zero_smul]
  rw [h0Eq, hcEq, hf0Eq, hθEq, heEq] at hSwapped
  refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ hSwapped)
  ring

private theorem tendsto_integralNorm_of_tendstoUniformlyOn {sLim t₁ t₂ Rx : ℝ}
    (ht₁₂ : t₁ ≤ t₂) (hIcc : Icc t₁ t₂ ⊆ Ioo sLim 0) (hRx : 0 < Rx)
    {φ₀ : ℝ → ℝ} (hφ₀Cont : Continuous φ₀) (hφ₀Supp : ∀ t ∉ Ioo t₁ t₂, φ₀ t = 0)
    {g : ℝ → ℂ} (hg : Continuous g) (hgSupp : tsupport g ⊆ Icc (-Rx) Rx)
    {H : ℕ → ℝ × ℝ → ℝ} {HLim : ℝ × ℝ → ℝ}
    (hHCont : ∀ᶠ n in atTop, ContinuousOn (H n) (Icc t₁ t₂ ×ˢ Icc (-Rx) Rx))
    (hHLimCont : ContinuousOn HLim (Icc t₁ t₂ ×ˢ Icc (-Rx) Rx))
    (hHTend : TendstoUniformlyOn H HLim atTop (Icc t₁ t₂ ×ˢ Icc (-Rx) Rx)) :
    Tendsto (fun n => ∫ t in Ioo sLim 0,
      ‖φ₀ t • (∫ x, (H n (t, x) : ℂ) * g x) - φ₀ t • (∫ x, (HLim (t, x) : ℂ) * g x)‖)
      atTop (𝓝 0) := by
  have hgZero : ∀ x ∉ Icc (-Rx) Rx, g x = 0 := fun x hx =>
    Function.notMem_support.mp (fun h => hx (hgSupp (subset_tsupport g h)))
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc t₁ t₂) hφ₀Cont.continuousOn
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-Rx) Rx) hg.continuousOn
  have hMφ_pos : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ t₁ ⟨le_rfl, ht₁₂⟩)
  have hMg_pos : 0 ≤ Mg := (norm_nonneg _).trans (hMg 0 ⟨by linarith, hRx.le⟩)
  let Cbox : ℝ := (t₂ - t₁) * (Mφ * (Mg * (2 * Rx)))
  have hCbox : 0 ≤ Cbox := by
    have : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht₁₂
    positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := ε / (Cbox + 1)
  have hδ : 0 < δ := div_pos hε (by linarith only [hCbox])
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (((Metric.tendstoUniformlyOn_iff.mp hHTend) δ hδ).and hHCont)
  refine ⟨N, fun n hn => ?_⟩
  have hnUnif := (hN n hn).1
  have hnCont := (hN n hn).2
  have hNonneg : ∀ t, 0 ≤ ‖φ₀ t • (∫ x, (H n (t, x) : ℂ) * g x) - φ₀ t • (∫ x, (HLim (t, x) : ℂ) * g x)‖ :=
    fun _ => norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun t _ => hNonneg t)]
  have hIntFun : ∀ {F : ℝ × ℝ → ℝ}, ContinuousOn F (Icc t₁ t₂ ×ˢ Icc (-Rx) Rx) →
      ∀ t ∈ Icc t₁ t₂, Integrable (fun x => (F (t, x) : ℂ) * g x) := by
    intro F hF t ht
    have hCOn : ContinuousOn (fun x => (F (t, x) : ℂ) * g x) (Icc (-Rx) Rx) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (hF.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
          (fun x hx => ⟨ht, hx⟩))).mul (hg.continuousOn)
    have hIntOn : IntegrableOn (fun x => (F (t, x) : ℂ) * g x) (Icc (-Rx) Rx) volume :=
      hCOn.integrableOn_compact isCompact_Icc
    refine (integrableOn_iff_integrable_of_support_subset
      (s := Icc (-Rx) Rx) (fun x hx => by
        by_contra hx'
        exact hx (by dsimp only [Function.mem_support]; rw [hgZero x hx', mul_zero]))).mp hIntOn
  have hPt : ∀ t ∈ Icc t₁ t₂,
      ‖φ₀ t • (∫ x, (H n (t, x) : ℂ) * g x) - φ₀ t • (∫ x, (HLim (t, x) : ℂ) * g x)‖ ≤
        Mφ * (Mg * (2 * Rx)) * δ := by
    intro t ht
    have hI1 := hIntFun hnCont t ht
    have hI2 := hIntFun hHLimCont t ht
    rw [← smul_sub, ← integral_sub hI1 hI2, norm_smul, Real.norm_eq_abs]
    have hInNorm : ‖∫ x, ((H n (t, x) : ℂ) * g x - (HLim (t, x) : ℂ) * g x)‖ ≤ Mg * (2 * Rx) * δ := by
      have hRest : (∫ x, ((H n (t, x) : ℂ) * g x - (HLim (t, x) : ℂ) * g x)) =
          ∫ x in Icc (-Rx) Rx, ((H n (t, x) : ℂ) * g x - (HLim (t, x) : ℂ) * g x) :=
        (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [hgZero x hx, mul_zero, mul_zero, sub_self]).symm
      rw [hRest]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      have hBd : ∀ x ∈ Icc (-Rx) Rx, ‖(H n (t, x) : ℂ) * g x - (HLim (t, x) : ℂ) * g x‖ ≤ δ * Mg := by
        intro x hx
        rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have hd := hnUnif (t, x) ⟨ht, hx⟩
        rw [Real.dist_eq, abs_sub_comm] at hd
        exact mul_le_mul hd.le (hMg x hx) (norm_nonneg _) hδ.le
      refine (MeasureTheory.setIntegral_mono_on (hI1.sub hI2).norm.integrableOn
        (integrableOn_const (μ := volume) (hs := isCompact_Icc.measure_lt_top.ne))
        measurableSet_Icc hBd).trans ?_
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith only [hRx])]
      have hLen : Rx - -Rx = 2 * Rx := by ring
      rw [hLen]
      exact le_of_eq (by ring)
    exact (mul_le_mul (by simpa only [Real.norm_eq_abs] using hMφ t ht) hInNorm (norm_nonneg _) hMφ_pos).trans_eq
      (by ring)
  have hOut : ∀ t ∉ Ioo t₁ t₂,
      ‖φ₀ t • (∫ x, (H n (t, x) : ℂ) * g x) - φ₀ t • (∫ x, (HLim (t, x) : ℂ) * g x)‖ = 0 := by
    intro t ht
    rw [hφ₀Supp t ht, zero_smul, zero_smul, sub_self, norm_zero]
  have hSwapDom : (∫ t in Ioo sLim 0,
      ‖φ₀ t • (∫ x, (H n (t, x) : ℂ) * g x) - φ₀ t • (∫ x, (HLim (t, x) : ℂ) * g x)‖) =
      ∫ t in Icc t₁ t₂,
        ‖φ₀ t • (∫ x, (H n (t, x) : ℂ) * g x) - φ₀ t • (∫ x, (HLim (t, x) : ℂ) * g x)‖ := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Icc]
    congr 1
    funext t
    by_cases ht : t ∈ Ioo t₁ t₂
    · have ht1 : t ∈ Ioo sLim 0 := hIcc ⟨ht.1.le, ht.2.le⟩
      have ht2 : t ∈ Icc t₁ t₂ := ⟨ht.1.le, ht.2.le⟩
      simp only [Set.indicator_of_mem ht1, Set.indicator_of_mem ht2]
    · have h0 := hOut t ht
      by_cases ht1 : t ∈ Ioo sLim 0 <;> by_cases ht2 : t ∈ Icc t₁ t₂ <;>
        simp only [Set.indicator_of_mem, Set.indicator_of_notMem, ht1, ht2, h0, not_false_eq_true]
  rw [hSwapDom]
  have hContN : ContinuousOn (fun t =>
      ‖φ₀ t • (∫ x, (H n (t, x) : ℂ) * g x) - φ₀ t • (∫ x, (HLim (t, x) : ℂ) * g x)‖) (Icc t₁ t₂) := by
    have hPairCont {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Icc t₁ t₂ ×ˢ Icc (-Rx) Rx)) :
        ContinuousOn (fun t => ∫ x, (F (t, x) : ℂ) * g x) (Icc t₁ t₂) := by
      have hEq : (fun t => ∫ x, (F (t, x) : ℂ) * g x) =
          fun t => ∫ x in Icc (-Rx) Rx, (F (t, x) : ℂ) * g x := by
        funext t
        exact (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [hgZero x hx, mul_zero]).symm
      rw [hEq]
      obtain ⟨MF, hMF⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
      refine MeasureTheory.continuousOn_of_dominated (μ := volume.restrict (Icc (-Rx) Rx))
        (bound := fun _ => MF * Mg) ?_ ?_
        (integrableOn_const (μ := volume) (hs := isCompact_Icc.measure_lt_top.ne)) ?_
      · intro t ht
        exact ((Complex.continuous_ofReal.comp_continuousOn
          (hF.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
            (fun x hx => ⟨ht, hx⟩))).mul hg.continuousOn).aestronglyMeasurable measurableSet_Icc
      · intro t ht
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (hMF (t, x) ⟨ht, hx⟩) (hMg x hx) (norm_nonneg _)
          ((norm_nonneg _).trans (hMF (t, x) ⟨ht, hx⟩))
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact (Complex.continuous_ofReal.comp_continuousOn
          (hF.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
            (fun t ht => ⟨ht, hx⟩))).mul continuousOn_const
    exact ((hφ₀Cont.continuousOn.smul (hPairCont hnCont)).sub
      (hφ₀Cont.continuousOn.smul (hPairCont hHLimCont))).norm
  have hLeIcc := MeasureTheory.setIntegral_mono_on (hContN.integrableOn_compact isCompact_Icc)
    (integrableOn_const (μ := volume) (hs := isCompact_Icc.measure_lt_top.ne))
    measurableSet_Icc hPt
  have hConst : (∫ _ in Icc t₁ t₂, Mφ * (Mg * (2 * Rx)) * δ) = Cbox * δ := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le ht₁₂]
    dsimp only [Cbox]
    ring
  calc
    ∫ t in Icc t₁ t₂,
        ‖φ₀ t • (∫ x, (H n (t, x) : ℂ) * g x) - φ₀ t • (∫ x, (HLim (t, x) : ℂ) * g x)‖
      ≤ ∫ _ in Icc t₁ t₂, Mφ * (Mg * (2 * Rx)) * δ := hLeIcc
    _ = Cbox * δ := hConst
    _ < ε := by
        dsimp only [δ]
        have hLt1 : Cbox / (Cbox + 1) < 1 := (div_lt_one (by linarith only [hCbox])).mpr (by linarith only [hCbox])
        calc
          Cbox * (ε / (Cbox + 1)) = (Cbox / (Cbox + 1)) * ε := by ring
          _ < 1 * ε := mul_lt_mul_of_pos_right hLt1 hε
          _ = ε := one_mul ε

private theorem tendstoUniformlyOn_of_locally_compact {α E : Type*} [UniformSpace E]
    [TopologicalSpace α] {F : ℕ → α → E} {f : α → E} {K : Set α}
    (hK : IsCompact K) (h : TendstoLocallyUniformly F f atTop) :
    TendstoUniformlyOn F f atTop K :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    ((tendstoLocallyUniformlyOn_univ.mpr h).mono (subset_univ K))

private theorem histM_continuous {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    Continuous (fun t => histM hKinit hU X T₀ t) := by
  have hmCont : Continuous (fun t : Icc 0 X.S.tEnd => X.S.m t.1) :=
    continuousOn_iff_continuous_domRestrict.mp fun t ht => (X.S.m_deriv t ht).continuousWithinAt
  have hComp := hmCont.comp
    ((physTime_continuous hKinit hU X T₀).subtype_mk (fun t => physTime_mem_tEnd hKinit hU X hT₀ t))
  simpa only [Function.comp_def, histM, rawMClock, m6, physTime, rawPhysTime] using hComp

private theorem histPrefactor_continuous {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    Continuous (fun t => histPrefactor hKinit hU X T₀ t) := by
  have hH1 : Continuous (fun t => histH1 hKinit hU X T₀ t) := by
    have hComp := (histH_continuous hKinit hU X hT₀).comp
      (Continuous.prodMk continuous_id continuous_const : Continuous fun t : ℝ => (t, (0 : ℝ)))
    simpa only [Function.comp_def, histH1, rawH1Clock, H6, histH, rescaledLabel, mul_zero,
      add_zero, physTime, rawPhysTime] using hComp
  have hH1Pos : ∀ t, 0 < histH1 hKinit hU X T₀ t := fun t => by
    dsimp only [histH1, rawH1Clock, H6]
    exact rawHeight_pos X.S (physTime_mem_tEnd hKinit hU X hT₀ t) (uStar hKinit hU X)
  have hu : Continuous (fun t => histM hKinit hU X T₀ t / histH1 hKinit hU X T₀ t) :=
    (histM_continuous hKinit hU X hT₀).div hH1 (fun t => (hH1Pos t).ne')
  have hr : Continuous (fun t => (histH1 hKinit hU X T₀ t / Hstar hKinit hU X) ^ (3 : ℕ)) :=
    (hH1.div_const (Hstar hKinit hU X)).pow 3
  have hrNe : ∀ t, (histH1 hKinit hU X T₀ t / Hstar hKinit hU X) ^ (3 : ℕ) ≠ 0 := fun t =>
    pow_ne_zero 3 (div_pos (hH1Pos t) (Hstar_pos hKinit hU X)).ne'
  have hNum : Continuous (fun t =>
      Real.exp (-32 * (1 - histM hKinit hU X T₀ t / histH1 hKinit hU X T₀ t)) *
        ((histH1 hKinit hU X T₀ t / Hstar hKinit hU X) ^ (3 : ℕ)) ^ (-meanExponent / 3)) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub hu))).mul
      (hr.rpow_const (fun t => Or.inl (hrNe t)))
  simpa only [histPrefactor, Lemma01PairHistoryScale.historyPrefactor] using hNum.div_const _

private theorem histV_continuous {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    Continuous (histV hKinit hU X T₀) :=
  ((histPrefactor_continuous hKinit hU X hT₀).comp continuous_fst).mul
    ((histF_continuous hKinit hU X hT₀).sub
      ((histF_continuous hKinit hU X hT₀).comp
        (continuous_fst.prodMk (continuous_snd.add continuous_const))))

private theorem frameLabel_eq_rescaled_labelA {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) {t Z H Hst s₁ w : ℝ}
    (ht : t ∈ Icc 0 S.tEnd) (hH : H ≠ 0) :
    let x := (S.A Z t - s₁) / Hst ^ (3 : ℕ)
    Lemma01PairCoordinate.frameLabel x ((H / Hst) ^ (3 : ℕ))
        (DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm.radiusFrame (liftCircle S.L (S.h t)) Z H) w =
      (S.A (Z + H * w) t - s₁) / Hst ^ (3 : ℕ) := by
  intro x
  let G (z : ℝ) : ℝ := liftCircle S.L (S.h t) z
  let A2 (z : ℝ) : ℝ := G z ^ (2 : ℕ)
  have hh : Continuous G := (S.hEulerianJets.slices ⟨t, ht⟩).continuous
  have hA2 : Continuous A2 := hh.pow 2
  have hLabel : S.A (Z + H * w) t - S.A Z t = ∫ z in Z..Z + H * w, A2 z :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => S.hRed.labelAxial z t ht)
      (hA2.intervalIntegrable (μ := volume) Z (Z + H * w))).symm
  have hFrame : H ^ (3 : ℕ) *
      (∫ v in 0..w,
        DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm.radiusFrame G Z H v ^ (2 : ℕ)) =
      ∫ z in Z..Z + H * w, A2 z := by
    simp only [DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm.radiusFrame, div_pow,
      intervalIntegral.integral_div]
    change H ^ (3 : ℕ) * ((∫ v in 0..w, A2 (Z + H * v)) / H ^ (2 : ℕ)) = _
    calc
      H ^ (3 : ℕ) * ((∫ v in 0..w, A2 (Z + H * v)) / H ^ (2 : ℕ))
        = H * ∫ v in 0..w, A2 (Z + H * v) := by field_simp [hH]
      _ = ∫ v in 0..H * w, A2 (Z + v) := by
          simpa only [smul_eq_mul, mul_zero] using intervalIntegral.smul_integral_comp_mul_left
            (f := fun v => A2 (Z + v)) (a := (0 : ℝ)) (b := w) H
      _ = ∫ z in Z..Z + H * w, A2 z := by
          rw [intervalIntegral.integral_comp_add_left, add_zero]
  rw [Lemma01PairCoordinate.frameLabel, div_pow]
  dsimp only [x]
  rw [show S.A (Z + H * w) t - s₁ =
      (S.A Z t - s₁) + (S.A (Z + H * w) t - S.A Z t) by ring,
    hLabel, ← hFrame, add_div]
  ring

private noncomputable def boxZ {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (T₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  X.S.Z (rescaledLabel hKinit hU X p.2) (physTime hKinit hU X T₀ p.1)

private noncomputable def boxH {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (T₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  histH hKinit hU X T₀ p.1 p.2

private noncomputable def boxRho {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (T₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (boxH hKinit hU X T₀ p / Hstar hKinit hU X) ^ (3 : ℕ)

private noncomputable def boxRad {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (T₀ : ℝ) (p : ℝ × ℝ) (v : ℝ) : ℝ :=
  DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm.radiusFrame
    (liftCircle X.S.L (X.S.h (physTime hKinit hU X T₀ p.1)))
    (boxZ hKinit hU X T₀ p) (boxH hKinit hU X T₀ p) v

private noncomputable def boxTau {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (T₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (X.S.Z (rescaledLabel hKinit hU X (p.2 + dSigned hKinit hU X)) (physTime hKinit hU X T₀ p.1) -
    boxZ hKinit hU X T₀ p) / boxH hKinit hU X T₀ p

private noncomputable def boxFrame {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (T₀ : ℝ) (p : ℝ × ℝ) (v : ℝ) : ℝ :=
  Lemma01PairCoordinate.frameLabel p.2 (boxRho hKinit hU X T₀ p) (boxRad hKinit hU X T₀ p) v

private noncomputable def boxDiff {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (T₀ : ℝ) (p : ℝ × ℝ) (w : ℝ) : ℝ :=
  let g := fun v => histF hKinit hU X T₀ p.1 (boxFrame hKinit hU X T₀ p v)
  Lemma01PairFrameLimit.frameSymmetricDifference g 0 w -
    Lemma01PairFrameLimit.frameSymmetricDifference g (boxTau hKinit hU X T₀ p) w

private noncomputable def limDiff {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants} {T₀ : ℝ}
    {hKinit : 0 ≤ Kinit} {hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j}
    (J : FirstContactLimitPackage Kinit U C T₀ hKinit hU) (p : ℝ × ℝ) (w : ℝ) : ℝ :=
  let g := fun y => J.F (p.1, y)
  Lemma01PairFrameLimit.frameSymmetricDifference g p.2 (J.rLimit p.1 * w) -
    Lemma01PairFrameLimit.frameSymmetricDifference g (p.2 + J.D) (J.rLimit p.1 * w)

private theorem boxH_pos {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) (p : ℝ × ℝ) :
    0 < boxH hKinit hU X T₀ p :=
  rawHeight_pos X.S (physTime_mem_tEnd hKinit hU X hT₀ p.1) (rescaledLabel hKinit hU X p.2)

private theorem boxFrame_eq_rescaled_labelA {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) (p : ℝ × ℝ) (v : ℝ) :
    rescaledLabel hKinit hU X (boxFrame hKinit hU X T₀ p v) =
      X.S.A (boxZ hKinit hU X T₀ p + boxH hKinit hU X T₀ p * v) (physTime hKinit hU X T₀ p.1) := by
  have hTau := physTime_mem_tEnd hKinit hU X hT₀ p.1
  have hHpos := boxH_pos hKinit hU X hT₀ p
  have hEq := frameLabel_eq_rescaled_labelA X.S (t := physTime hKinit hU X T₀ p.1)
    (Z := boxZ hKinit hU X T₀ p) (H := boxH hKinit hU X T₀ p)
    (Hst := Hstar hKinit hU X) (s₁ := uStar hKinit hU X) (w := v) hTau hHpos.ne'
  have hAnchor : (X.S.A (boxZ hKinit hU X T₀ p) (physTime hKinit hU X T₀ p.1) - uStar hKinit hU X) /
      Hstar hKinit hU X ^ (3 : ℕ) = p.2 := by
    dsimp only [boxZ]
    rw [X.S.hRed.inverseRight _ _ hTau, rescaledLabel, add_sub_cancel_left]
    have hSp := (Hstar_pos hKinit hU X).ne'
    field_simp [hSp]
  have hFrameEq : boxFrame hKinit hU X T₀ p v =
      (X.S.A (boxZ hKinit hU X T₀ p + boxH hKinit hU X T₀ p * v) (physTime hKinit hU X T₀ p.1) -
        uStar hKinit hU X) / Hstar hKinit hU X ^ (3 : ℕ) := by
    dsimp only [boxFrame, boxRho, boxRad]
    rw [← hAnchor]
    exact hEq
  rw [rescaledLabel, hFrameEq]
  have hSp := (Hstar_pos hKinit hU X).ne'
  field_simp [hSp]
  ring

private theorem boxFrame_zero {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) (T₀ : ℝ) (p : ℝ × ℝ) :
    boxFrame hKinit hU X T₀ p 0 = p.2 := by
  simp only [boxFrame, Lemma01PairCoordinate.frameLabel_zero]

private theorem boxFrame_at_boxTau {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) (p : ℝ × ℝ) :
    boxFrame hKinit hU X T₀ p (boxTau hKinit hU X T₀ p) = p.2 + dSigned hKinit hU X := by
  have hTau := physTime_mem_tEnd hKinit hU X hT₀ p.1
  have hHpos := boxH_pos hKinit hU X hT₀ p
  have hEnd : boxZ hKinit hU X T₀ p + boxH hKinit hU X T₀ p * boxTau hKinit hU X T₀ p =
      X.S.Z (rescaledLabel hKinit hU X (p.2 + dSigned hKinit hU X)) (physTime hKinit hU X T₀ p.1) := by
    dsimp only [boxTau]
    field_simp [hHpos.ne']
    ring
  have hRes : rescaledLabel hKinit hU X (boxFrame hKinit hU X T₀ p (boxTau hKinit hU X T₀ p)) =
      rescaledLabel hKinit hU X (p.2 + dSigned hKinit hU X) := by
    rw [boxFrame_eq_rescaled_labelA hKinit hU X hT₀ p, hEnd, X.S.hRed.inverseRight _ _ hTau]
  dsimp only [rescaledLabel] at hRes
  have hSp : Hstar hKinit hU X ^ 3 ≠ 0 := pow_ne_zero 3 (Hstar_pos hKinit hU X).ne'
  exact mul_left_cancel₀ hSp (add_left_cancel hRes)

private theorem histJet_boxFrame {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) (j : ℕ) (p : ℝ × ℝ) (v : ℝ) :
    histJet hKinit hU X T₀ j p.1 (boxFrame hKinit hU X T₀ p v) =
      jet (liftCircle X.S.L (X.S.h (physTime hKinit hU X T₀ p.1))) j
        (boxZ hKinit hU X T₀ p + boxH hKinit hU X T₀ p * v) := by
  have hTau := physTime_mem_tEnd hKinit hU X hT₀ p.1
  dsimp only [histJet, rawJet, labelJet]
  rw [boxFrame_eq_rescaled_labelA hKinit hU X hT₀ p v, X.S.hRed.inverseLeft _ _ hTau]
  unfold scaledEulerianJet
  rfl

private theorem liftCircle_global_upper {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) {t : ℝ} (ht : t ∈ Icc 0 S.tEnd) (z : ℝ) :
    0 < liftCircle S.L (S.h t) z ∧ liftCircle S.L (S.h t) z ≤ C.Hout := by
  have hz : z = S.Z (S.A z t) t := (S.hRed.inverseLeft z t ht).symm
  refine ⟨?_, ?_⟩
  · rw [hz]; exact rawHeight_pos S ht (S.A z t)
  · rw [hz]; exact S.height_upper t ht (S.A z t)

private theorem jet1_global_envelope {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (S : Setting Kinit U C) {t : ℝ} (ht : t ∈ Icc 0 S.tEnd) (z : ℝ) :
    |jet (liftCircle S.L (S.h t)) 1 z| ≤ C.Cσ * S.ε * C.Hout ^ omega := by
  have hJet := S.envelope_jets t ht z 1 (by decide)
  rw [pow_one] at hJet
  have hU := liftCircle_global_upper S ht z
  have hMin0 : 0 ≤ min 1 (liftCircle S.L (S.h t) z) := le_min zero_le_one hU.1.le
  have hMinHi : min 1 (liftCircle S.L (S.h t) z) ≤ C.Hout := (min_le_right _ _).trans hU.2
  have hCσε : 0 ≤ C.Cσ * S.ε := mul_nonneg (by linarith only [C.one_le_Cσ]) S.hε.le
  refine hJet.trans ?_
  unfold envelope
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hMin0 hMinHi omega_mem_Ioo.1.le) hCσε

private theorem boxRad_hasDerivAt {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) (p : ℝ × ℝ) (v : ℝ) :
    HasDerivAt (boxRad hKinit hU X T₀ p)
      (jet (liftCircle X.S.L (X.S.h (physTime hKinit hU X T₀ p.1))) 1
        (boxZ hKinit hU X T₀ p + boxH hKinit hU X T₀ p * v)) v := by
  have hTau := physTime_mem_tEnd hKinit hU X hT₀ p.1
  have hHpos := boxH_pos hKinit hU X hT₀ p
  let g := liftCircle X.S.L (X.S.h (physTime hKinit hU X T₀ p.1))
  have hg : ContDiff ℝ 10 g := (X.S.hEulerianJets.slices ⟨_, hTau⟩).of_le (by decide)
  have hLin : HasDerivAt (fun w => boxZ hKinit hU X T₀ p + boxH hKinit hU X T₀ p * w)
      (boxH hKinit hU X T₀ p) v := by
    exact ((hasDerivAt_const v (boxZ hKinit hU X T₀ p)).add
      ((hasDerivAt_id' v).const_mul (boxH hKinit hU X T₀ p))).congr_deriv (by ring)
  have hgDeriv : HasDerivAt g (deriv g (boxZ hKinit hU X T₀ p + boxH hKinit hU X T₀ p * v))
      (boxZ hKinit hU X T₀ p + boxH hKinit hU X T₀ p * v) :=
    ((hg.differentiable (by norm_num) _)).hasDerivAt
  have hComp := (hgDeriv.comp v hLin).div_const (boxH hKinit hU X T₀ p)
  refine hComp.congr_deriv ?_
  have hJet1 : jet g 1 (boxZ hKinit hU X T₀ p + boxH hKinit hU X T₀ p * v) =
      deriv g (boxZ hKinit hU X T₀ p + boxH hKinit hU X T₀ p * v) := by
    simp only [jet, Nat.sub_self, pow_zero, one_mul, iteratedDeriv_one]
  rw [hJet1]
  field_simp [hHpos.ne']

private theorem boxRad_continuous {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    Continuous (fun q : (ℝ × ℝ) × ℝ => boxRad hKinit hU X T₀ q.1 q.2) := by
  have hZ : Continuous (boxZ hKinit hU X T₀) := by
    have hInv := continuous_volumeLabel_inverse X.S.hRed X.S.hPos
    exact hInv.comp (((physTime_continuous hKinit hU X T₀).comp continuous_fst).subtype_mk
      (fun p => physTime_mem_tEnd hKinit hU X hT₀ p.1) |>.prodMk
      (continuous_const.add (continuous_const.mul continuous_snd)))
  have hH : Continuous (boxH hKinit hU X T₀) := histH_continuous hKinit hU X hT₀
  have hLift : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      liftCircle X.S.L (X.S.h (physTime hKinit hU X T₀ q.1.1))
        (boxZ hKinit hU X T₀ q.1 + boxH hKinit hU X T₀ q.1 * q.2)) :=
    X.S.hEulerianJets.continuous.comp
      (((physTime_continuous hKinit hU X T₀).comp (continuous_fst.comp continuous_fst)).subtype_mk
        (fun q => physTime_mem_tEnd hKinit hU X hT₀ q.1.1) |>.prodMk
        ((hZ.comp continuous_fst).add ((hH.comp continuous_fst).mul continuous_snd)))
  exact hLift.div (hH.comp continuous_fst) (fun q => (boxH_pos hKinit hU X hT₀ q.1).ne')

private theorem boxDiff_continuous {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) (w : ℝ) :
    Continuous (fun p => boxDiff hKinit hU X T₀ p w) := by
  have hInv := continuous_volumeLabel_inverse X.S.hRed X.S.hPos
  have hTime := physTime_continuous hKinit hU X T₀
  have hTimeMem : ∀ p : ℝ × ℝ, physTime hKinit hU X T₀ p.1 ∈ Icc 0 X.S.tEnd :=
    fun p => physTime_mem_tEnd hKinit hU X hT₀ p.1
  have hZ : Continuous (boxZ hKinit hU X T₀) :=
    hInv.comp ((hTime.comp continuous_fst).subtype_mk hTimeMem |>.prodMk
      (continuous_const.add (continuous_const.mul continuous_snd)))
  have hZd : Continuous (fun p : ℝ × ℝ =>
      X.S.Z (rescaledLabel hKinit hU X (p.2 + dSigned hKinit hU X)) (physTime hKinit hU X T₀ p.1)) :=
    hInv.comp ((hTime.comp continuous_fst).subtype_mk hTimeMem |>.prodMk
      (continuous_const.add (continuous_const.mul (continuous_snd.add continuous_const))))
  have hH : Continuous (boxH hKinit hU X T₀) := histH_continuous hKinit hU X hT₀
  have hTau : Continuous (boxTau hKinit hU X T₀) :=
    (hZd.sub hZ).div hH (fun p => (boxH_pos hKinit hU X hT₀ p).ne')
  have hRho : Continuous (boxRho hKinit hU X T₀) :=
    (hH.div_const _).pow 3
  have hRad : Continuous (fun q : (ℝ × ℝ) × ℝ => boxRad hKinit hU X T₀ q.1 q.2) :=
    boxRad_continuous hKinit hU X hT₀
  have hRad2 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (s : ℝ) => boxRad hKinit hU X T₀ p s ^ (2 : ℕ)) :=
    hRad.pow 2
  have hInt : ∀ v : ℝ, Continuous (fun p : ℝ × ℝ => ∫ s in (0 : ℝ)..v, boxRad hKinit hU X T₀ p s ^ (2 : ℕ)) :=
    fun v => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hRad2 (0 : ℝ) v
  have hIntTau : Continuous (fun p : ℝ × ℝ =>
      ∫ s in (0 : ℝ)..boxTau hKinit hU X T₀ p, boxRad hKinit hU X T₀ p s ^ (2 : ℕ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun p s => boxRad hKinit hU X T₀ p s ^ (2 : ℕ)) (a₀ := (0 : ℝ)) hRad2 hTau
  have hFrameAt : ∀ v : ℝ, Continuous (fun p : ℝ × ℝ => boxFrame hKinit hU X T₀ p v) := fun v =>
    continuous_snd.add (hRho.mul (hInt v))
  have hFrameShift : ∀ v : ℝ, Continuous (fun p : ℝ × ℝ =>
      boxFrame hKinit hU X T₀ p (boxTau hKinit hU X T₀ p + v)) := fun v => by
    have hIntS : Continuous (fun p : ℝ × ℝ =>
        ∫ s in (0 : ℝ)..boxTau hKinit hU X T₀ p + v, boxRad hKinit hU X T₀ p s ^ (2 : ℕ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun p s => boxRad hKinit hU X T₀ p s ^ (2 : ℕ)) (a₀ := (0 : ℝ)) hRad2 (hTau.add continuous_const)
    exact continuous_snd.add (hRho.mul hIntS)
  have hF := histF_continuous hKinit hU X hT₀
  have hEval {c : ℝ × ℝ → ℝ} (hc : Continuous c) :
      Continuous (fun p => histF hKinit hU X T₀ p.1 (c p)) :=
    hF.comp (continuous_fst.prodMk hc)
  have g0 := hEval (hFrameAt 0)
  have gw := hEval (show Continuous (fun p => boxFrame hKinit hU X T₀ p (0 + w)) from by
    simpa only [zero_add] using hFrameAt w)
  have gmw := hEval (show Continuous (fun p => boxFrame hKinit hU X T₀ p (0 - w)) from by
    simpa only [zero_sub] using hFrameAt (-w))
  have gT := hEval (show Continuous (fun p => boxFrame hKinit hU X T₀ p (boxTau hKinit hU X T₀ p)) from by
    simpa only [add_zero] using hFrameShift 0)
  have gTw := hEval (hFrameShift w)
  have gTmw := hEval (show Continuous (fun p => boxFrame hKinit hU X T₀ p (boxTau hKinit hU X T₀ p - w)) from by
    simpa only [sub_eq_add_neg] using hFrameShift (-w))
  dsimp only [boxDiff, Lemma01PairFrameLimit.frameSymmetricDifference]
  exact ((gw.add gmw).sub ((continuous_const (y := (2 : ℝ))).mul g0)).sub
    ((gTw.add gTmw).sub ((continuous_const (y := (2 : ℝ))).mul gT))

private theorem frameConvolution_continuousOn_of_bounds {S : Set (ℝ × ℝ)} {D : ℝ × ℝ → ℝ → ℝ}
    {θ M : ℝ} {p : ℕ} (_hS : IsCompact S) (hθ : θ ∈ Icc (0 : ℝ) (3 / 2)) (hM : 0 ≤ M)
    (hDcont : ∀ w : ℝ, Continuous (fun q => D q w))
    (hDmeas : ∀ q ∈ S, Measurable (D q)) (hDzero : ∀ q ∈ S, D q 0 = 0)
    (hDnear : ∀ q ∈ S, ∀ w, |w| ≤ 1 → |D q w| ≤ M * |w| ^ (2 : ℕ))
    (hDfar : ∀ q ∈ S, ∀ w, 1 ≤ |w| → |D q w| ≤ M * (1 + |w| ^ p)) :
    ContinuousOn (fun q => Lemma01PairFrameConvolution.frameConvolution θ (D q)) S := by
  obtain ⟨β, hβ, A, hA, hKdecay⟩ := Lemma01PairKernelSymbol.angularKernel_decay
  have hK : ∀ w ≠ 0, |Lemma01PairKernelSymbol.angularKernel θ w| ≤
      A * |w|⁻¹ ^ (2 : ℕ) * Real.exp (-β * |w|) := fun w hw => by
    refine (hKdecay θ hθ w hw).trans_eq ?_
    rw [div_eq_mul_inv, inv_pow]; ring
  have hDom : Integrable (fun w : ℝ => (A * M) * ((1 + |w| ^ p) * Real.exp (-β * |w|))) :=
    Lemma01PairKernelLimit.integrable_symmetricKernelEnvelope (A * M) β p hβ
  have hIntCont : ContinuousOn
      (fun q => ∫ w, Lemma01PairKernelSymbol.angularKernel θ w * D q w) S := by
    refine MeasureTheory.continuousOn_of_dominated (μ := volume) ?_ ?_ hDom ?_
    · intro q hq
      exact ((Lemma01PairKernelWeakTest.measurable_angularKernel θ).mul
        (hDmeas q hq)).aestronglyMeasurable
    · intro q hq
      refine Eventually.of_forall fun w => ?_
      simpa only [Real.norm_eq_abs] using
        Lemma01PairKernelLimit.kernel_mul_symmetricDifference_le hA hM
          (hDzero q hq) hK (hDnear q hq) (hDfar q hq) w
    · refine Eventually.of_forall fun w => ?_
      exact (continuous_const.mul (hDcont w)).continuousOn
  exact continuousOn_const.mul hIntCont

private theorem boxDiff_uniform_bounds {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants} {T₀ : ℝ}
    {hKinit : 0 ≤ Kinit} {hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j} (hT₀ : 0 < T₀)
    (J : FirstContactLimitPackage Kinit U C T₀ hKinit hU)
    {t₁ t₂ Rx : ℝ} (ht₁₂ : t₁ ≤ t₂) (hRx : 0 < Rx) :
    ∃ M ≥ (0 : ℝ), ∃ N₀ : ℕ,
      (∀ n, N₀ ≤ n →
        heightRelConst T₀ C * bStar hKinit hU (J.Y n) * (Rx + dmax C + 1) ≤ 1 / 2 ∧
        C.Cσ * (J.Y n).S.ε * C.Hout ^ omega ≤ 1 ∧
        ∀ p ∈ Icc t₁ t₂ ×ˢ Icc (-Rx) Rx,
          |boxRho hKinit hU (J.Y n) T₀ p| ≤ ((3 / 2 : ℝ) * Real.exp (3 * T₀)) ^ (3 : ℕ) ∧
          |boxTau hKinit hU (J.Y n) T₀ p| ≤ dmax C / ((1 / 2 : ℝ) * Real.exp (-(3 * T₀))) ^ (3 : ℕ) ∧
          (∀ v : ℝ, |boxRad hKinit hU (J.Y n) T₀ p v| ≤ 1 + |v|) ∧
          Measurable (boxDiff hKinit hU (J.Y n) T₀ p) ∧
          boxDiff hKinit hU (J.Y n) T₀ p 0 = 0 ∧
          (∀ w, |w| ≤ 1 → |boxDiff hKinit hU (J.Y n) T₀ p w| ≤ M * |w| ^ (2 : ℕ)) ∧
          (∀ w, 1 ≤ |w| → |boxDiff hKinit hU (J.Y n) T₀ p w| ≤ M * (1 + |w| ^ (6 : ℕ)))) ∧
      (∀ p ∈ Icc t₁ t₂ ×ˢ Icc (-Rx) Rx,
        Measurable (limDiff J p) ∧
        limDiff J p 0 = 0 ∧
        (∀ w, |w| ≤ 1 → |limDiff J p w| ≤ M * |w| ^ (2 : ℕ)) ∧
        (∀ w, 1 ≤ |w| → |limDiff J p w| ≤ M * (1 + |w| ^ (6 : ℕ)))) ∧
      (∀ w : ℝ, TendstoUniformlyOn (fun n p => boxDiff hKinit hU (J.Y n) T₀ p w)
        (fun p => limDiff J p w) atTop (Icc t₁ t₂ ×ˢ Icc (-Rx) Rx)) := by
  let cR := (1 / 2 : ℝ) * Real.exp (-(3 * T₀))
  let CR := (3 / 2 : ℝ) * Real.exp (3 * T₀)
  have hcR : 0 < cR := by dsimp only [cR]; positivity
  have hCR : 0 < CR := by dsimp only [CR]; positivity
  let Bτ := dmax C / cR ^ (3 : ℕ)
  have hBτ : 0 ≤ Bτ := div_nonneg (dmax_pos C).le (pow_nonneg hcR.le 3)
  let Rbox := Rx + CR ^ (3 : ℕ) * (2 + Bτ) ^ (3 : ℕ) + 1
  have hRbox : 0 < Rbox := by positivity
  let Kbig := Icc t₁ t₂ ×ˢ Icc (-Rbox) Rbox
  have hKbig : IsCompact Kbig := isCompact_Icc.prod isCompact_Icc
  have hF₁Bound : ∃ MF1 ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ q ∈ Kbig,
      |histF1 hKinit hU (J.Y n) T₀ q.1 q.2| ≤ MF1 := by
    obtain ⟨B1, hB1⟩ := hKbig.exists_bound_of_continuousOn J.hF₁Cont.continuousOn
    have hB1' : 0 ≤ B1 := (norm_nonneg _).trans (hB1 (t₁, 0) ⟨⟨le_rfl, ht₁₂⟩, ⟨by linarith only [hRbox], hRbox.le⟩⟩)
    refine ⟨B1 + 1, by linarith only [hB1'], ?_⟩
    have hUnif := tendstoUniformlyOn_of_locally_compact hKbig J.hF₁Tend
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hUnif) 1 zero_lt_one] with n hn q hq
    have h1 := hn q hq
    rw [Real.dist_eq, abs_sub_comm] at h1
    have h2 : |J.F₁ q| ≤ B1 := by simpa only [Real.norm_eq_abs] using hB1 q hq
    have hTri := abs_add_le (histF1 hKinit hU (J.Y n) T₀ q.1 q.2 - J.F₁ q) (J.F₁ q)
    rw [sub_add_cancel] at hTri
    linarith only [hTri, h1, h2]
  have hF₂Bound : ∃ MF2 ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ q ∈ Kbig,
      |histF2 hKinit hU (J.Y n) T₀ q.1 q.2| ≤ MF2 := by
    obtain ⟨B2, hB2⟩ := hKbig.exists_bound_of_continuousOn J.hF₂Cont.continuousOn
    have hB2' : 0 ≤ B2 := (norm_nonneg _).trans (hB2 (t₁, 0) ⟨⟨le_rfl, ht₁₂⟩, ⟨by linarith only [hRbox], hRbox.le⟩⟩)
    refine ⟨B2 + 1, by linarith only [hB2'], ?_⟩
    have hUnif := tendstoUniformlyOn_of_locally_compact hKbig J.hF₂Tend
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hUnif) 1 zero_lt_one] with n hn q hq
    have h1 := hn q hq
    rw [Real.dist_eq, abs_sub_comm] at h1
    have h2 : |J.F₂ q| ≤ B2 := by simpa only [Real.norm_eq_abs] using hB2 q hq
    have ⟨hl, hr⟩ := abs_le.mp h1.le
    have ⟨fl, fr⟩ := abs_le.mp h2
    exact abs_le.mpr ⟨by linarith only [hl, fl], by linarith only [hr, fr]⟩
  obtain ⟨MF1, hMF1, hEvF1⟩ := hF₁Bound
  obtain ⟨MF2, hMF2, hEvF2⟩ := hF₂Bound
  obtain ⟨A₀, hA₀, hGlobPoly⟩ := histF_global_poly_bound hKinit hU hT₀
  let M_quad := MF2 * (CR ^ (3 : ℕ) * (2 + Bτ) ^ (2 : ℕ)) ^ (2 : ℕ) +
    MF1 * (2 * CR ^ (3 : ℕ) * (2 + Bτ) * 1)
  let M_poly := 4 * (A₀ * (1 + Rx + CR ^ (3 : ℕ)) ^ (2 : ℕ) * (1 + Bτ) ^ (6 : ℕ)) * (64 : ℝ)
  let M := max (4 * M_quad) (2 * M_poly)
  have hM_quad : 0 ≤ M_quad := by positivity
  have hM_poly : 0 ≤ M_poly := by positivity
  have hM : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hTail : ∀ᶠ n in atTop, heightRelConst T₀ C * bStar hKinit hU (J.Y n) * (Rx + dmax C + 1) ≤ 1 / 2 := by
    have hLim : Tendsto (fun n => heightRelConst T₀ C * bStar hKinit hU (J.Y n) * (Rx + dmax C + 1))
        atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (J.hbTend.const_mul (heightRelConst T₀ C)).mul_const _
    exact (hLim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => h.le
  have hEpsSmall : ∀ᶠ n in atTop, C.Cσ * (J.Y n).S.ε * C.Hout ^ omega ≤ 1 := by
    have hLim : Tendsto (fun n => C.Cσ * (J.Y n).S.ε * C.Hout ^ omega) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using ((J.hEps.const_mul C.Cσ).mul_const (C.Hout ^ omega))
    exact (hLim.eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hTail.and (hEpsSmall.and (hEvF1.and hEvF2)))
  have hEvGood : ∀ n, N₀ ≤ n →
      heightRelConst T₀ C * bStar hKinit hU (J.Y n) * (Rx + dmax C + 1) ≤ 1 / 2 ∧
      C.Cσ * (J.Y n).S.ε * C.Hout ^ omega ≤ 1 ∧
      ∀ p ∈ Icc t₁ t₂ ×ˢ Icc (-Rx) Rx,
        |boxRho hKinit hU (J.Y n) T₀ p| ≤ CR ^ (3 : ℕ) ∧
        |boxTau hKinit hU (J.Y n) T₀ p| ≤ Bτ ∧
        (∀ v : ℝ, |boxRad hKinit hU (J.Y n) T₀ p v| ≤ 1 + |v|) ∧
        Measurable (boxDiff hKinit hU (J.Y n) T₀ p) ∧
        boxDiff hKinit hU (J.Y n) T₀ p 0 = 0 ∧
        (∀ w, |w| ≤ 1 → |boxDiff hKinit hU (J.Y n) T₀ p w| ≤ M * |w| ^ (2 : ℕ)) ∧
        (∀ w, 1 ≤ |w| → |boxDiff hKinit hU (J.Y n) T₀ p w| ≤ M * (1 + |w| ^ (6 : ℕ))) := by
    intro n hn
    rcases hN₀ n hn with ⟨hTailN, hEpsN, hF1N, hF2N⟩
    refine ⟨hTailN, hEpsN, fun p hp => ?_⟩
    have hTailX : heightRelConst T₀ C * bStar hKinit hU (J.Y n) * Rx ≤ 1 / 2 := by
      have h1 : 0 ≤ heightRelConst T₀ C * bStar hKinit hU (J.Y n) :=
        mul_nonneg (heightRelConst_pos T₀ C).le (bStar_pos hKinit hU (J.Y n)).le
      have h2 : Rx ≤ Rx + dmax C + 1 := by linarith only [(dmax_pos C).le]
      exact (mul_le_mul_of_nonneg_left h2 h1).trans hTailN
    have hRatP := histH_tail_ratio_bounds hKinit hU (J.Y n) hT₀ hRx.le hTailX p.1 (abs_le.mpr hp.2)
    have hRhoPos : 0 < boxRho hKinit hU (J.Y n) T₀ p := by
      dsimp only [boxRho]
      exact pow_pos (div_pos (boxH_pos hKinit hU (J.Y n) hT₀ p) (Hstar_pos hKinit hU (J.Y n))) 3
    have hRhoBd : |boxRho hKinit hU (J.Y n) T₀ p| ≤ CR ^ (3 : ℕ) := by
      rw [abs_of_pos hRhoPos]
      exact pow_le_pow_left₀ (div_nonneg (boxH_pos hKinit hU (J.Y n) hT₀ p).le
        (Hstar_pos hKinit hU (J.Y n)).le) hRatP.2.1 3
    have hTauPhys := physTime_mem_tEnd hKinit hU (J.Y n) hT₀ p.1
    have hPosArc : ∀ v ∈ uIcc (rescaledLabel hKinit hU (J.Y n) p.2)
        (rescaledLabel hKinit hU (J.Y n) p.2 + Hstar hKinit hU (J.Y n) ^ (3 : ℕ) * dSigned hKinit hU (J.Y n)),
        cR * Hstar hKinit hU (J.Y n) ≤ liftCircle (J.Y n).S.L ((J.Y n).S.h (physTime hKinit hU (J.Y n) T₀ p.1)) ((J.Y n).S.Z v (physTime hKinit hU (J.Y n) T₀ p.1)) := by
      intro v hv
      have hsPos := Hstar_pos hKinit hU (J.Y n)
      let y' := (v - uStar hKinit hU (J.Y n)) / Hstar hKinit hU (J.Y n) ^ (3 : ℕ)
      have hvEq : v = rescaledLabel hKinit hU (J.Y n) y' := by
        dsimp only [y', rescaledLabel]; field_simp [hsPos.ne']; ring
      have hVsub : |y' - p.2| ≤ |dSigned hKinit hU (J.Y n)| := by
        have hEnd : rescaledLabel hKinit hU (J.Y n) p.2 +
            Hstar hKinit hU (J.Y n) ^ (3 : ℕ) * dSigned hKinit hU (J.Y n) =
            rescaledLabel hKinit hU (J.Y n) (p.2 + dSigned hKinit hU (J.Y n)) := by
          dsimp only [rescaledLabel]; ring
        have hDiff : |v - rescaledLabel hKinit hU (J.Y n) p.2| ≤
            |Hstar hKinit hU (J.Y n) ^ (3 : ℕ) * dSigned hKinit hU (J.Y n)| := by
          rcases le_total 0 (Hstar hKinit hU (J.Y n) ^ (3 : ℕ) * dSigned hKinit hU (J.Y n)) with h | h
          · rw [uIcc_of_le (by linarith only [h])] at hv
            rw [abs_of_nonneg (sub_nonneg.mpr hv.1), abs_of_nonneg h]; linarith only [hv.2]
          · rw [uIcc_of_ge (by linarith only [h])] at hv
            rw [abs_of_nonpos (sub_nonpos.mpr hv.2), abs_of_nonpos h]; linarith only [hv.1]
        have hEq1 : v - rescaledLabel hKinit hU (J.Y n) p.2 = Hstar hKinit hU (J.Y n) ^ (3 : ℕ) * (y' - p.2) := by
          rw [hvEq]; dsimp only [rescaledLabel]; ring
        rw [hEq1, abs_mul, abs_mul, abs_of_pos (pow_pos hsPos 3)] at hDiff
        exact le_of_mul_le_mul_left hDiff (pow_pos hsPos 3)
      have hy'Bd : |y'| ≤ Rx + dmax C + 1 := by
        have hpx : |p.2| ≤ Rx := abs_le.mpr hp.2
        have hdM : |dSigned hKinit hU (J.Y n)| ≤ dmax C := (dSigned_abs_mem hKinit hU (J.Y n)).2
        have hTri := abs_add_le p.2 (y' - p.2)
        rw [show p.2 + (y' - p.2) = y' by ring] at hTri
        linarith only [hTri, hpx, hVsub, hdM]
      have hRwNonneg : 0 ≤ Rx + dmax C + 1 := by have := (dmax_pos C).le; positivity
      have hRatV := histH_tail_ratio_bounds hKinit hU (J.Y n) hT₀ hRwNonneg hTailN p.1 hy'Bd
      rw [hvEq]
      exact (le_div_iff₀ hsPos).mp hRatV.1
    have hTauBd : |boxTau hKinit hU (J.Y n) T₀ p| ≤ Bτ := by
      have hAbs := Lemma01PairPhysicalShift.abs_secondFrameCoordinate_le hcR (Hstar_pos hKinit hU (J.Y n))
        hPosArc (fun v _ => (J.Y n).S.hRed.inverseAxial v _ hTauPhys)
      have hEnd : rescaledLabel hKinit hU (J.Y n) p.2 + Hstar hKinit hU (J.Y n) ^ (3 : ℕ) * dSigned hKinit hU (J.Y n) =
          rescaledLabel hKinit hU (J.Y n) (p.2 + dSigned hKinit hU (J.Y n)) := by
        dsimp only [rescaledLabel]; ring
      rw [hEnd] at hAbs
      change |boxTau hKinit hU (J.Y n) T₀ p| ≤ _ at hAbs
      exact hAbs.trans (div_le_div_of_nonneg_right (dSigned_abs_mem hKinit hU (J.Y n)).2 (pow_nonneg hcR.le 3))
    have hRad0 : boxRad hKinit hU (J.Y n) T₀ p 0 = 1 := by
      have hHpos := boxH_pos hKinit hU (J.Y n) hT₀ p
      dsimp only [boxRad, DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm.radiusFrame, boxZ, boxH, histH, rawHeight, labelHeight] at hHpos ⊢
      rw [mul_zero, add_zero]
      exact div_self hHpos.ne'
    have hRadSlope : ∀ v, |jet (liftCircle (J.Y n).S.L ((J.Y n).S.h (physTime hKinit hU (J.Y n) T₀ p.1))) 1
        (boxZ hKinit hU (J.Y n) T₀ p + boxH hKinit hU (J.Y n) T₀ p * v)| ≤ 1 := fun v =>
      (jet1_global_envelope (J.Y n).S hTauPhys _).trans hEpsN
    have hRadHeight : ∀ v, |boxRad hKinit hU (J.Y n) T₀ p v| ≤ 1 + |v| :=
      Lemma01PairCoordinate.frameHeight_le_of_slope hRad0
        (boxRad_hasDerivAt hKinit hU (J.Y n) hT₀ p) hRadSlope
    have hMeasD : Measurable (boxDiff hKinit hU (J.Y n) T₀ p) := by
      have hFrameCont : Continuous (boxFrame hKinit hU (J.Y n) T₀ p) :=
        continuous_iff_continuousAt.mpr fun v =>
          (Lemma01PairCoordinate.hasDerivAt_frameLabel (by
            have := boxRad_hasDerivAt hKinit hU (J.Y n) hT₀ p
            exact continuous_iff_continuousAt.mpr fun u => (this u).continuousAt) (w := v)).continuousAt
      have hFtCont : Continuous (fun y => histF hKinit hU (J.Y n) T₀ p.1 y) :=
        (histF_continuous hKinit hU (J.Y n) hT₀).comp (continuous_const.prodMk continuous_id)
      have hComp : Continuous (fun w => histF hKinit hU (J.Y n) T₀ p.1 (boxFrame hKinit hU (J.Y n) T₀ p w)) :=
        hFtCont.comp hFrameCont
      have hContD : Continuous (boxDiff hKinit hU (J.Y n) T₀ p) := by
        unfold boxDiff Lemma01PairFrameLimit.frameSymmetricDifference
        fun_prop
      exact hContD.measurable
    have hZeroD : boxDiff hKinit hU (J.Y n) T₀ p 0 = 0 := by
      simp only [boxDiff, Lemma01PairFrameLimit.frameSymmetricDifference, add_zero, sub_zero]
      ring
    have hNearD : ∀ w, |w| ≤ 1 → |boxDiff hKinit hU (J.Y n) T₀ p w| ≤ M * |w| ^ (2 : ℕ) := by
      intro w hw
      have hRadCont : Continuous (boxRad hKinit hU (J.Y n) T₀ p) :=
        continuous_iff_continuousAt.mpr fun v => (boxRad_hasDerivAt hKinit hU (J.Y n) hT₀ p v).continuousAt
      have hQuad : ∀ τ₀ : ℝ, |τ₀| ≤ Bτ →
          |Lemma01PairFrameLimit.frameSymmetricDifference
              (fun v => histF hKinit hU (J.Y n) T₀ p.1 (boxFrame hKinit hU (J.Y n) T₀ p v)) τ₀ w| ≤
            2 * M_quad * w ^ (2 : ℕ) := by
        intro τ₀ hτ₀
        refine Lemma01PairFrameLimit.frame_symmetricDifference_quadratic_at hRadCont
          (fun v _ => boxRad_hasDerivAt hKinit hU (J.Y n) hT₀ p v)
          (fun s => (histF_hasDerivAt hKinit hU (J.Y n) hT₀ p.1 s).1)
          (fun s => (histF_hasDerivAt hKinit hU (J.Y n) hT₀ p.1 s).2.1) ?_
        intro v hv
        have hvBd : |v| ≤ Bτ + 1 := by
          have ⟨hlo, hhi⟩ := hv
          have ⟨tl, th⟩ := abs_le.mp hτ₀
          exact abs_le.mpr ⟨by linarith only [hlo, tl, hw], by linarith only [hhi, th, hw]⟩
        have hv1 : 1 + |v| ≤ 2 + Bτ := by linarith only [hvBd]
        have hYdisp := Lemma01PairCoordinate.frameLabel_displacement_le
          (x := p.2) (ρ := boxRho hKinit hU (J.Y n) T₀ p) (w := v)
          (h := boxRad hKinit hU (J.Y n) T₀ p) (fun u _ => hRadHeight u)
        have hYbd : |boxFrame hKinit hU (J.Y n) T₀ p v| ≤ Rbox := by
          have h1 : |boxFrame hKinit hU (J.Y n) T₀ p v - p.2| ≤ CR ^ (3 : ℕ) * (2 + Bτ) ^ (3 : ℕ) :=
            hYdisp.trans (mul_le_mul hRhoBd (pow_le_pow_left₀ (by positivity) hv1 3) (by positivity) (by positivity))
          have hpx : |p.2| ≤ Rx := abs_le.mpr hp.2
          have hTri := abs_add_le p.2 (boxFrame hKinit hU (J.Y n) T₀ p v - p.2)
          rw [show p.2 + (boxFrame hKinit hU (J.Y n) T₀ p v - p.2) = boxFrame hKinit hU (J.Y n) T₀ p v by ring] at hTri
          linarith only [hTri, h1, hpx]
        have hMemBig : (p.1, boxFrame hKinit hU (J.Y n) T₀ p v) ∈ Kbig :=
          ⟨hp.1, abs_le.mp hYbd⟩
        have hF1q := hF1N _ hMemBig
        have hF2q := hF2N _ hMemBig
        have hrRadV : |boxRad hKinit hU (J.Y n) T₀ p v| ≤ 2 + Bτ := (hRadHeight v).trans hv1
        have hTerm1 : |histF2 hKinit hU (J.Y n) T₀ p.1 (boxFrame hKinit hU (J.Y n) T₀ p v) *
            (boxRho hKinit hU (J.Y n) T₀ p * boxRad hKinit hU (J.Y n) T₀ p v ^ (2 : ℕ)) ^ (2 : ℕ)| ≤
            MF2 * (CR ^ (3 : ℕ) * (2 + Bτ) ^ (2 : ℕ)) ^ (2 : ℕ) := by
          rw [abs_mul, abs_pow, abs_mul, abs_pow]
          have hIn : |boxRho hKinit hU (J.Y n) T₀ p| * |boxRad hKinit hU (J.Y n) T₀ p v| ^ (2 : ℕ) ≤
              CR ^ (3 : ℕ) * (2 + Bτ) ^ (2 : ℕ) :=
            mul_le_mul hRhoBd (pow_le_pow_left₀ (abs_nonneg _) hrRadV 2) (by positivity) (by positivity)
          exact mul_le_mul hF2q (pow_le_pow_left₀ (by positivity) hIn 2) (by positivity) hMF2
        have hTerm2 : |histF1 hKinit hU (J.Y n) T₀ p.1 (boxFrame hKinit hU (J.Y n) T₀ p v) *
            (2 * boxRho hKinit hU (J.Y n) T₀ p * boxRad hKinit hU (J.Y n) T₀ p v *
              jet (liftCircle (J.Y n).S.L ((J.Y n).S.h (physTime hKinit hU (J.Y n) T₀ p.1))) 1
                (boxZ hKinit hU (J.Y n) T₀ p + boxH hKinit hU (J.Y n) T₀ p * v))| ≤
            MF1 * (2 * CR ^ (3 : ℕ) * (2 + Bτ) * 1) := by
          rw [abs_mul]
          have hFac : |2 * boxRho hKinit hU (J.Y n) T₀ p * boxRad hKinit hU (J.Y n) T₀ p v *
              jet (liftCircle (J.Y n).S.L ((J.Y n).S.h (physTime hKinit hU (J.Y n) T₀ p.1))) 1
                (boxZ hKinit hU (J.Y n) T₀ p + boxH hKinit hU (J.Y n) T₀ p * v)| ≤
              2 * CR ^ (3 : ℕ) * (2 + Bτ) * 1 := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hRhoBd (by norm_num))
              hrRadV (abs_nonneg _) (by positivity)) (hRadSlope v) (abs_nonneg _) (by positivity)
          exact mul_le_mul hF1q hFac (abs_nonneg _) hMF1
        exact (abs_add_le _ _).trans (add_le_add hTerm1 hTerm2)
      have hQ0 := hQuad 0 (by simpa only [abs_zero] using hBτ)
      have hQT := hQuad (boxTau hKinit hU (J.Y n) T₀ p) hTauBd
      dsimp only [boxDiff]
      calc
        |Lemma01PairFrameLimit.frameSymmetricDifference _ 0 w -
            Lemma01PairFrameLimit.frameSymmetricDifference _ (boxTau hKinit hU (J.Y n) T₀ p) w|
          ≤ |Lemma01PairFrameLimit.frameSymmetricDifference _ 0 w| +
              |Lemma01PairFrameLimit.frameSymmetricDifference _ (boxTau hKinit hU (J.Y n) T₀ p) w| :=
            abs_sub _ _
        _ ≤ 2 * M_quad * w ^ (2 : ℕ) + 2 * M_quad * w ^ (2 : ℕ) := add_le_add hQ0 hQT
        _ = (4 * M_quad) * |w| ^ (2 : ℕ) := by rw [sq_abs]; ring
        _ ≤ M * |w| ^ (2 : ℕ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have hFarD : ∀ w, 1 ≤ |w| → |boxDiff hKinit hU (J.Y n) T₀ p w| ≤ M * (1 + |w| ^ (6 : ℕ)) := by
      intro w hw
      have hPolyAt : ∀ τ₀ : ℝ, |τ₀| ≤ Bτ →
          |Lemma01PairFrameLimit.frameSymmetricDifference
              (fun v => histF hKinit hU (J.Y n) T₀ p.1 (boxFrame hKinit hU (J.Y n) T₀ p v)) τ₀ w| ≤
            M_poly * (1 + |w| ^ (6 : ℕ)) := by
        intro τ₀ hτ₀
        have hRaw : |Lemma01PairFrameLimit.frameSymmetricDifference
            (fun v => histF hKinit hU (J.Y n) T₀ p.1 (boxFrame hKinit hU (J.Y n) T₀ p v)) τ₀ w| ≤
            4 * (A₀ * (1 + |p.2| + |boxRho hKinit hU (J.Y n) T₀ p|) ^ (2 : ℕ) * (1 + Bτ) ^ (3 * 2)) *
              (1 + |w|) ^ (3 * 2) :=
          Lemma01PairFrameLimit.frame_symmetricDifference_polynomial_at
            (f := histF hKinit hU (J.Y n) T₀ p.1) (h := boxRad hKinit hU (J.Y n) T₀ p)
            (x := p.2) (ρ := boxRho hKinit hU (J.Y n) T₀ p) (τ := τ₀) (B := Bτ) (w := w) (p := 2)
            hA₀ hτ₀ hRadHeight (fun s => (hGlobPoly (J.Y n) p.1 s).2)
        have hBase : 1 + |p.2| + |boxRho hKinit hU (J.Y n) T₀ p| ≤ 1 + Rx + CR ^ (3 : ℕ) :=
          add_le_add (add_le_add le_rfl (abs_le.mpr hp.2)) hRhoBd
        have hPow1 : (1 + |p.2| + |boxRho hKinit hU (J.Y n) T₀ p|) ^ (2 : ℕ) ≤ (1 + Rx + CR ^ (3 : ℕ)) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (by positivity) hBase 2
        have hW : (1 + |w|) ^ (6 : ℕ) ≤ 64 * (1 + |w| ^ (6 : ℕ)) := by
          have h1w : 1 + |w| ≤ 2 * |w| := by linarith only [hw]
          have hP : (1 + |w|) ^ (6 : ℕ) ≤ 64 * |w| ^ (6 : ℕ) :=
            (pow_le_pow_left₀ (by positivity) h1w 6).trans_eq (by rw [mul_pow]; norm_num)
          linarith only [hP]
        have hStep : 4 * (A₀ * (1 + |p.2| + |boxRho hKinit hU (J.Y n) T₀ p|) ^ (2 : ℕ) * (1 + Bτ) ^ (3 * 2)) *
            (1 + |w|) ^ (3 * 2) ≤
            4 * (A₀ * (1 + Rx + CR ^ (3 : ℕ)) ^ (2 : ℕ) * (1 + Bτ) ^ (6 : ℕ)) * (64 * (1 + |w| ^ (6 : ℕ))) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hPow1 hA₀) (by positivity)) (by norm_num))
            hW (by positivity) (by positivity)
        exact (hRaw.trans hStep).trans_eq (by dsimp only [M_poly]; ring)
      have hP0 := hPolyAt 0 (by simpa only [abs_zero] using hBτ)
      have hPT := hPolyAt (boxTau hKinit hU (J.Y n) T₀ p) hTauBd
      dsimp only [boxDiff]
      calc
        |Lemma01PairFrameLimit.frameSymmetricDifference _ 0 w -
            Lemma01PairFrameLimit.frameSymmetricDifference _ (boxTau hKinit hU (J.Y n) T₀ p) w|
          ≤ |Lemma01PairFrameLimit.frameSymmetricDifference _ 0 w| +
              |Lemma01PairFrameLimit.frameSymmetricDifference _ (boxTau hKinit hU (J.Y n) T₀ p) w| :=
            abs_sub _ _
        _ ≤ M_poly * (1 + |w| ^ (6 : ℕ)) + M_poly * (1 + |w| ^ (6 : ℕ)) := add_le_add hP0 hPT
        _ = (2 * M_poly) * (1 + |w| ^ (6 : ℕ)) := by ring
        _ ≤ M * (1 + |w| ^ (6 : ℕ)) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    exact ⟨hRhoBd, hTauBd, hRadHeight, hMeasD, hZeroD, hNearD, hFarD⟩
  -- Pass bounds pointwise from `boxDiff` to `limDiff` via `tendstoUniformlyOn_framePairDifference`
  have hKbox : IsCompact (Icc t₁ t₂ ×ˢ Icc (-Rx) Rx) := isCompact_Icc.prod isCompact_Icc
  have hFrameUnif : ∀ R : ℝ, 0 < R → TendstoUniformlyOn
      (fun n (q : (ℝ × ℝ) × ℝ) => boxFrame hKinit hU (J.Y n) T₀ q.1 q.2)
      (fun q => q.1.2 + J.rLimit q.1.1 * q.2) atTop ((Icc t₁ t₂ ×ˢ Icc (-Rx) Rx) ×ˢ Icc (-R) R) := by
    intro R hR
    refine Lemma01PairPhysicalShift.tendstoUniformlyOn_frameRectangle
      (x := fun p : ℝ × ℝ => p.2) (r := fun p : ℝ × ℝ => J.rLimit p.1)
      (ρ := fun n (p : ℝ × ℝ) => boxRho hKinit hU (J.Y n) T₀ p)
      (h := fun n (p : ℝ × ℝ) => boxRad hKinit hU (J.Y n) T₀ p)
      (M := CR ^ (3 : ℕ)) (B := fun n => (2 + R) * R * (C.Cσ * (J.Y n).S.ε * C.Hout ^ omega))
      (by positivity) hR.le (fun n q _ => continuous_iff_continuousAt.mpr fun v =>
        (boxRad_hasDerivAt hKinit hU (J.Y n) hT₀ q v).continuousAt) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop N₀] with n hn q hq
      exact (hEvGood n hn).2.2 q hq |>.1
    · filter_upwards [eventually_ge_atTop N₀] with n hn q hq v hv
      have hTauPhys := physTime_mem_tEnd hKinit hU (J.Y n) hT₀ q.1
      have hHv := (hEvGood n hn).2.2 q hq |>.2.2.1 v
      have hvR : |v| ≤ R := abs_le.mpr hv
      have hLip : |boxRad hKinit hU (J.Y n) T₀ q v - 1| ≤
          (C.Cσ * (J.Y n).S.ε * C.Hout ^ omega) * |v| := by
        have h0 : boxRad hKinit hU (J.Y n) T₀ q 0 = 1 := by
          have hHpos := boxH_pos hKinit hU (J.Y n) hT₀ q
          dsimp only [boxRad, DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm.radiusFrame,
            boxZ, boxH, histH, rawHeight, labelHeight] at hHpos ⊢
          rw [mul_zero, add_zero]
          exact div_self hHpos.ne'
        have hL := (convex_univ : Convex ℝ univ).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u _ => (boxRad_hasDerivAt hKinit hU (J.Y n) hT₀ q u).hasDerivWithinAt)
          (fun u _ => by
            rw [Real.norm_eq_abs]
            exact jet1_global_envelope (J.Y n).S hTauPhys _)
          (mem_univ (0 : ℝ)) (mem_univ v)
        simpa only [Real.norm_eq_abs, h0, sub_zero] using hL
      have hSub1 : |boxRad hKinit hU (J.Y n) T₀ q v - 1| ≤
          R * (C.Cσ * (J.Y n).S.ε * C.Hout ^ omega) := by
        calc
          _ ≤ (C.Cσ * (J.Y n).S.ε * C.Hout ^ omega) * |v| := hLip
          _ ≤ (C.Cσ * (J.Y n).S.ε * C.Hout ^ omega) * R :=
              mul_le_mul_of_nonneg_left hvR (by
                have := C.one_le_Cσ; have := (J.Y n).S.hε; have := C.Hout_pos; positivity)
          _ = R * (C.Cσ * (J.Y n).S.ε * C.Hout ^ omega) := by ring
      have hAdd1 : |boxRad hKinit hU (J.Y n) T₀ q v + 1| ≤ 2 + R := by
        have hTri := abs_add_le (boxRad hKinit hU (J.Y n) T₀ q v) 1
        rw [abs_one] at hTri
        linarith only [hTri, hHv, hvR]
      rw [show boxRad hKinit hU (J.Y n) T₀ q v ^ (2 : ℕ) - 1 =
          (boxRad hKinit hU (J.Y n) T₀ q v + 1) * (boxRad hKinit hU (J.Y n) T₀ q v - 1) by ring,
        abs_mul]
      exact (mul_le_mul hAdd1 hSub1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    · have hLim : Tendsto (fun n => (2 + R) * R * (C.Cσ * (J.Y n).S.ε * C.Hout ^ omega))
          atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul] using ((J.hEps.const_mul C.Cσ).mul_const (C.Hout ^ omega)).const_mul ((2 + R) * R)
      exact hLim
    · have hR1 : TendstoUniformlyOn (fun n (q : ℝ × ℝ) =>
          (histH1 hKinit hU (J.Y n) T₀ q.1 / Hstar hKinit hU (J.Y n)) ^ (3 : ℕ))
          (fun q => J.rLimit q.1) atTop (Icc t₁ t₂ ×ˢ Icc (-Rx) Rx) := by
        have hT := tendstoUniformlyOn_of_locally_compact (isCompact_Icc (a := t₁) (b := t₂)) J.hrTend
        rw [Metric.tendstoUniformlyOn_iff] at hT ⊢
        intro ε hε
        filter_upwards [hT ε hε] with n hn q hq
        exact hn q.1 hq.1
      have hRelBox : TendstoUniformlyOn (fun n (q : ℝ × ℝ) =>
          (boxH hKinit hU (J.Y n) T₀ q / histH1 hKinit hU (J.Y n) T₀ q.1) ^ (3 : ℕ))
          (fun _ => 1) atTop (Icc t₁ t₂ ×ˢ Icc (-Rx) Rx) := by
        have hBase : TendstoUniformlyOn (fun n (q : ℝ × ℝ) =>
            boxH hKinit hU (J.Y n) T₀ q / histH1 hKinit hU (J.Y n) T₀ q.1)
            (fun _ => 1) atTop (Icc t₁ t₂ ×ˢ Icc (-Rx) Rx) := by
          rw [Metric.tendstoUniformlyOn_iff]
          intro ε hε
          have hLim : Tendsto (fun n => heightRelConst T₀ C * bStar hKinit hU (J.Y n) * Rx) atTop (𝓝 0) := by
            simpa only [mul_zero, zero_mul] using (J.hbTend.const_mul (heightRelConst T₀ C)).mul_const Rx
          filter_upwards [hLim.eventually (gt_mem_nhds hε)] with n hn q hq
          rw [Real.dist_eq, abs_sub_comm]
          exact (histH_rel_le hKinit hU (J.Y n) hT₀ q.1 q.2).trans_lt
            ((mul_le_mul_of_nonneg_left (abs_le.mpr hq.2)
              (mul_nonneg (heightRelConst_pos T₀ C).le (bStar_pos hKinit hU (J.Y n)).le)).trans_lt hn)
        have hPowCont : UniformContinuousOn (fun x : ℝ => x ^ (3 : ℕ)) (Icc (0 : ℝ) 2) :=
          isCompact_Icc.uniformContinuousOn_of_continuous (continuous_pow 3).continuousOn
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuousOn_iff.mp hPowCont ε hε
        have hSmall : ∀ᶠ n in atTop, ∀ q ∈ Icc t₁ t₂ ×ˢ Icc (-Rx) Rx,
            |boxH hKinit hU (J.Y n) T₀ q / histH1 hKinit hU (J.Y n) T₀ q.1 - 1| < min δ (1 / 2) := by
          filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hBase) (min δ (1 / 2)) (lt_min hδ (by norm_num))]
            with n hn q hq
          simpa only [Real.dist_eq, abs_sub_comm] using hn q hq
        filter_upwards [hSmall] with n hn q hq
        have hD := hn q hq
        have hIn : boxH hKinit hU (J.Y n) T₀ q / histH1 hKinit hU (J.Y n) T₀ q.1 ∈ Icc (0 : ℝ) 2 := by
          have ⟨hlo, hhi⟩ := abs_le.mp (hD.le.trans (min_le_right _ _))
          exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
        simpa only [one_pow, dist_comm] using
          hUC _ (⟨by norm_num, by norm_num⟩ : (1 : ℝ) ∈ Icc 0 2) _ hIn
            (by rw [Real.dist_eq, abs_sub_comm]; exact hD.trans_le (min_le_left _ _))
      -- Combine `(H₁ / Hstar)^3 → rLimit` and `(H_x / H₁)^3 → 1`
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      let Mr := Real.exp (9 * T₀) + 1
      have hMr : 0 < Mr := by dsimp only [Mr]; positivity
      have hη : 0 < min (ε / (2 * Mr)) (min (ε / 4) 1) := by positivity
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hR1) (min (ε / 4) 1) (lt_min (by positivity) one_pos),
        (Metric.tendstoUniformlyOn_iff.mp hRelBox) (min (ε / (2 * Mr)) (min (ε / 4) 1)) hη]
        with n hn1 hn2 q hq
      have h1 : |(histH1 hKinit hU (J.Y n) T₀ q.1 / Hstar hKinit hU (J.Y n)) ^ (3 : ℕ) - J.rLimit q.1| <
          min (ε / 4) 1 := by
        simpa only [Real.dist_eq, abs_sub_comm] using hn1 q hq
      have h2 : |(boxH hKinit hU (J.Y n) T₀ q / histH1 hKinit hU (J.Y n) T₀ q.1) ^ (3 : ℕ) - 1| <
          min (ε / (2 * Mr)) (min (ε / 4) 1) := by
        simpa only [Real.dist_eq, abs_sub_comm] using hn2 q hq
      have hEqProd : boxRho hKinit hU (J.Y n) T₀ q =
          (histH1 hKinit hU (J.Y n) T₀ q.1 / Hstar hKinit hU (J.Y n)) ^ (3 : ℕ) *
            (boxH hKinit hU (J.Y n) T₀ q / histH1 hKinit hU (J.Y n) T₀ q.1) ^ (3 : ℕ) := by
        have hH1ne : histH1 hKinit hU (J.Y n) T₀ q.1 ≠ 0 :=
          (rawHeight_pos (J.Y n).S (physTime_mem_tEnd hKinit hU (J.Y n) hT₀ q.1)
            (uStar hKinit hU (J.Y n))).ne'
        have hSne := (Hstar_pos hKinit hU (J.Y n)).ne'
        dsimp only [boxRho, boxH]
        rw [div_pow, div_pow, div_pow]
        field_simp [hH1ne, hSne]
      have hrBd : |(histH1 hKinit hU (J.Y n) T₀ q.1 / Hstar hKinit hU (J.Y n)) ^ (3 : ℕ)| ≤ Mr := by
        have hLimB := (J.hrRange q.1).2
        have hLim0 := (J.hrRange q.1).1
        have hTri := abs_add_le (J.rLimit q.1)
          ((histH1 hKinit hU (J.Y n) T₀ q.1 / Hstar hKinit hU (J.Y n)) ^ (3 : ℕ) - J.rLimit q.1)
        rw [add_sub_cancel, abs_of_pos ((Real.exp_pos _).trans_le hLim0)] at hTri
        linarith only [hTri, hLimB, h1.trans_le (min_le_right _ _)]
      rw [dist_comm, Real.dist_eq, hEqProd,
        show (histH1 hKinit hU (J.Y n) T₀ q.1 / Hstar hKinit hU (J.Y n)) ^ (3 : ℕ) *
              (boxH hKinit hU (J.Y n) T₀ q / histH1 hKinit hU (J.Y n) T₀ q.1) ^ (3 : ℕ) - J.rLimit q.1 =
            (histH1 hKinit hU (J.Y n) T₀ q.1 / Hstar hKinit hU (J.Y n)) ^ (3 : ℕ) *
              ((boxH hKinit hU (J.Y n) T₀ q / histH1 hKinit hU (J.Y n) T₀ q.1) ^ (3 : ℕ) - 1) +
            ((histH1 hKinit hU (J.Y n) T₀ q.1 / Hstar hKinit hU (J.Y n)) ^ (3 : ℕ) - J.rLimit q.1) by ring]
      have hTermA : |(histH1 hKinit hU (J.Y n) T₀ q.1 / Hstar hKinit hU (J.Y n)) ^ (3 : ℕ) *
          ((boxH hKinit hU (J.Y n) T₀ q / histH1 hKinit hU (J.Y n) T₀ q.1) ^ (3 : ℕ) - 1)| < ε / 2 := by
        rw [abs_mul]
        calc
          _ ≤ Mr * |(boxH hKinit hU (J.Y n) T₀ q / histH1 hKinit hU (J.Y n) T₀ q.1) ^ (3 : ℕ) - 1| :=
              mul_le_mul_of_nonneg_right hrBd (abs_nonneg _)
          _ < Mr * (ε / (2 * Mr)) :=
              mul_lt_mul_of_pos_left (h2.trans_le (min_le_left _ _)) hMr
          _ = ε / 2 := by field_simp [hMr.ne']
      have hTermB : |(histH1 hKinit hU (J.Y n) T₀ q.1 / Hstar hKinit hU (J.Y n)) ^ (3 : ℕ) - J.rLimit q.1| < ε / 4 :=
        h1.trans_le (min_le_left _ _)
      exact (abs_add_le _ _).trans_lt (by linarith only [hTermA, hTermB, hε])
  have hDiffUnif : ∀ w : ℝ, TendstoUniformlyOn (fun n p => boxDiff hKinit hU (J.Y n) T₀ p w)
      (fun p => limDiff J p w) atTop (Icc t₁ t₂ ×ˢ Icc (-Rx) Rx) := by
    intro w
    have hDTendShift : Tendsto (fun k => dSigned hKinit hU (J.Y (k + N₀))) atTop (𝓝 J.D) :=
      J.hDTend.comp (tendsto_add_atTop_nat N₀)
    have hFTendShift : TendstoLocallyUniformly
        (fun k (p : ℝ × ℝ) => histF hKinit hU (J.Y (k + N₀)) T₀ p.1 p.2) J.F atTop := by
      rw [Metric.tendstoLocallyUniformly_iff]
      intro ε hε p
      obtain ⟨t, ht, hEv⟩ := (Metric.tendstoLocallyUniformly_iff.mp J.hFTend) ε hε p
      obtain ⟨N, hN⟩ := eventually_atTop.mp hEv
      exact ⟨t, ht, eventually_atTop.mpr ⟨N, fun k hk q hq => hN (k + N₀) (by omega) q hq⟩⟩
    have hFrameShift : ∀ R : ℝ, 0 < R → TendstoUniformlyOn
        (fun k (q : (ℝ × ℝ) × ℝ) => boxFrame hKinit hU (J.Y (k + N₀)) T₀ q.1 q.2)
        (fun q => q.1.2 + J.rLimit q.1.1 * q.2) atTop ((Icc t₁ t₂ ×ˢ Icc (-Rx) Rx) ×ˢ Icc (-R) R) := by
      intro R hR
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp (hFrameUnif R hR)) ε hε)
      exact eventually_atTop.mpr ⟨N, fun k hk q hq => hN (k + N₀) (by omega) q hq⟩
    have hCore := Lemma01PairFrameLimit.tendstoUniformlyOn_framePairDifference
      (Y := fun k p v => boxFrame hKinit hU (J.Y (k + N₀)) T₀ p v)
      (radius := fun p => J.rLimit p.1)
      (τ := fun k p => boxTau hKinit hU (J.Y (k + N₀)) T₀ p)
      (d := fun k => dSigned hKinit hU (J.Y (k + N₀))) (D := J.D) (B := Bτ)
      (F := fun k p => histF hKinit hU (J.Y (k + N₀)) T₀ p.1 p.2) (f := J.F)
      hKbox (J.hrCont.comp continuous_fst).continuousOn J.hFCont hFTendShift hBτ
      (fun k p hp => (hEvGood (k + N₀) (by omega)).2.2 p hp |>.2.1)
      (fun k p _ => boxFrame_zero hKinit hU (J.Y (k + N₀)) T₀ p)
      (fun k p _ => boxFrame_at_boxTau hKinit hU (J.Y (k + N₀)) hT₀ p)
      hDTendShift hFrameShift w
    rw [Metric.tendstoUniformlyOn_iff] at hCore ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hCore ε hε)
    refine eventually_atTop.mpr ⟨N₀ + N, fun n hn p hp => ?_⟩
    have hk := hN (n - N₀) (by omega) p hp
    rwa [show n - N₀ + N₀ = n by omega] at hk
  have hLimBounds : ∀ p ∈ Icc t₁ t₂ ×ˢ Icc (-Rx) Rx,
      Measurable (limDiff J p) ∧
      limDiff J p 0 = 0 ∧
      (∀ w, |w| ≤ 1 → |limDiff J p w| ≤ M * |w| ^ (2 : ℕ)) ∧
      (∀ w, 1 ≤ |w| → |limDiff J p w| ≤ M * (1 + |w| ^ (6 : ℕ))) := by
    intro p hp
    have hMeasLim : Measurable (limDiff J p) := by
      have hFp : Continuous (fun y : ℝ => J.F (p.1, y)) :=
        J.hFCont.comp (continuous_const.prodMk continuous_id)
      have hContLim : Continuous (limDiff J p) := by
        unfold limDiff Lemma01PairFrameLimit.frameSymmetricDifference
        fun_prop
      exact hContLim.measurable
    have hZeroLim : limDiff J p 0 = 0 := by
      simp only [limDiff, Lemma01PairFrameLimit.frameSymmetricDifference, mul_zero, add_zero, sub_zero]
      ring
    have hPtConv (w : ℝ) : Tendsto (fun n => boxDiff hKinit hU (J.Y n) T₀ p w) atTop (𝓝 (limDiff J p w)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp (hDiffUnif w)) ε hε)
      exact ⟨N, fun n hn => by rw [dist_comm]; exact hN n hn p hp⟩
    refine ⟨hMeasLim, hZeroLim, fun w hw => ?_, fun w hw => ?_⟩
    · refine le_of_tendsto (hPtConv w).abs ?_
      filter_upwards [eventually_ge_atTop N₀] with n hn
      exact (hEvGood n hn).2.2 p hp |>.2.2.2.2.2.1 w hw
    · refine le_of_tendsto (hPtConv w).abs ?_
      filter_upwards [eventually_ge_atTop N₀] with n hn
      exact (hEvGood n hn).2.2 p hp |>.2.2.2.2.2.2 w hw
  exact ⟨M, hM, N₀, hEvGood, hLimBounds, hDiffUnif⟩

private theorem pairFrozen_D2_eq_frameConvolution {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀)
    {p : ℝ × ℝ}
    (hRadCont : Continuous (boxRad hKinit hU X T₀ p))
    (hRadHeight : ∀ v, |boxRad hKinit hU X T₀ p v| ≤ 1 + |v|)
    (hTauBd : |boxTau hKinit hU X T₀ p| ≤ dmax C / ((1 / 2 : ℝ) * Real.exp (-(3 * T₀))) ^ (3 : ℕ))
    (a₄ : LineHolderProfile 2 alpha) (Pa₄ : LineHolderProfile 1 alpha)
    (ha₄ : a₄.onReal = fun w =>
      jet (liftCircle X.S.L (X.S.h (physTime hKinit hU X T₀ p.1))) 4
        (boxZ hKinit hU X T₀ p + boxH hKinit hU X T₀ p * w))
    (hSym : Lp.toTemperedDistribution
        (DropFormation.Manuscript.AppC.Lemma04HolderInput.realProfileLInf
          Pa₄.contDiff.continuous Pa₄.abs_apply_le) =
      DropFormation.Manuscript.AppC.Lemma04DyadicMultiplier.lineMultiplier
        (fun ξ : ℝ => -(DropFormation.Manuscript.AppD.Lemma01FrequencyBounds.extendedCylinderPsi
          (tension 1 1 X.S.h X.S.u X.S.π (physTime hKinit hU X T₀ p.1) / boxH hKinit hU X T₀ p)
          (2 * Real.pi * ξ) : ℂ))
        (Lp.toTemperedDistribution
          (DropFormation.Manuscript.AppC.Lemma04HolderInput.realProfileLInf
            a₄.contDiff.continuous a₄.abs_apply_le))) :
    (Pa₄.onReal 0 - Pa₄.onReal (boxTau hKinit hU X T₀ p)) / bStar hKinit hU X ^ kappa =
      Lemma01PairFrameConvolution.frameConvolution
        (tension 1 1 X.S.h X.S.u X.S.π (physTime hKinit hU X T₀ p.1) / boxH hKinit hU X T₀ p)
        (boxDiff hKinit hU X T₀ p) := by
  have hTauPhys := physTime_mem_tEnd hKinit hU X hT₀ p.1
  let θx := tension 1 1 X.S.h X.S.u X.S.π (physTime hKinit hU X T₀ p.1) / boxH hKinit hU X T₀ p
  have hθx : θx ∈ Icc (0 : ℝ) (3 / 2) := by
    have hr := X.S.tension_ratio (physTime hKinit hU X T₀ p.1) hTauPhys (rescaledLabel hKinit hU X p.2)
    change 0 < θx ∧ θx < 3 / 2 at hr
    exact ⟨hr.1.le, hr.2.le⟩
  let f : ℝ → ℂ := fun w => (a₄.onReal w : ℂ)
  let F : ℝ → ℂ := fun w => (Pa₄.onReal w : ℂ)
  have ha₁ : ContDiff ℝ 1 (deriv a₄.onReal) := a₄.contDiff.deriv'
  have hf₁ : ∀ w : ℝ, HasDerivAt f (((deriv a₄.onReal w : ℝ) : ℂ)) w := fun w =>
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt w
      ((a₄.contDiff.differentiable (by norm_num) w).hasDerivAt)
  have hf₂ : ∀ w : ℝ, HasDerivAt (fun x : ℝ => ((deriv a₄.onReal x : ℝ) : ℂ))
      (((deriv (deriv a₄.onReal) w : ℝ) : ℂ)) w := fun w =>
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt w
      ((ha₁.differentiable one_ne_zero w).hasDerivAt)
  have hf₂c : Continuous (fun w : ℝ => ((deriv (deriv a₄.onReal) w : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((show ContDiff ℝ 0 (deriv (deriv a₄.onReal)) from ha₁.deriv').continuous)
  have hfB : ∀ w : ℝ, ‖f w‖ ≤ ‖a₄‖ := fun w => by
    dsimp only [f]; rw [Complex.norm_real, Real.norm_eq_abs]; exact a₄.abs_apply_le w
  have hfM : ∀ w : ℝ, ‖((deriv (deriv a₄.onReal) w : ℝ) : ℂ)‖ ≤ ‖a₄‖ := fun w => by
    rw [Complex.norm_real, Real.norm_eq_abs,
      show deriv (deriv a₄.onReal) w = iteratedDeriv 2 a₄.onReal w by rw [iteratedDeriv_succ', iteratedDeriv_one]]
    exact a₄.abs_iteratedDeriv_le (by norm_num) w
  have hF_eq : F = Lemma01PairKernelWeakTest.frozenConvolution θx 1 f :=
    Lemma01PairFrozenAgreement.eq_frozenConvolution_of_distribution (B := ‖a₄‖) (M := ‖a₄‖)
      hθx (norm_nonneg a₄) (norm_nonneg a₄) hf₁ hf₂ hf₂c hfB hfM
      (Complex.continuous_ofReal.comp Pa₄.contDiff.continuous)
      (DropFormation.Manuscript.AppC.Lemma04HolderInput.realProfileLInf_ae
        a₄.contDiff.continuous a₄.abs_apply_le).symm
      (DropFormation.Manuscript.AppC.Lemma04HolderInput.realProfileLInf_ae
        Pa₄.contDiff.continuous Pa₄.abs_apply_le).symm
      (neg_extendedCylinderPsi_temperateGrowth hθx) hSym
  let a₀ : ℝ := histJet hKinit hU X T₀ 4 p.1 0
  let bK : ℝ := bStar hKinit hU X ^ kappa
  let g : ℝ → ℝ := fun v => histF hKinit hU X T₀ p.1 (boxFrame hKinit hU X T₀ p v)
  have hgEq : ∀ v : ℝ, g v = (a₄.onReal v - a₀) / bK := fun v => by
    dsimp only [g, histF, a₀, bK]
    rw [histJet_boxFrame hKinit hU X hT₀ 4 p v, ha₄]
  obtain ⟨A₀, hA₀, hGlob⟩ := histF_global_poly_bound hKinit hU hT₀
  have hFpoly : ∀ s : ℝ, |histF hKinit hU X T₀ p.1 s| ≤ A₀ * (1 + |s|) ^ (2 : ℕ) :=
    fun s => (hGlob X p.1 s).2
  let τp := boxTau hKinit hU X T₀ p
  have hFrameC : Continuous (boxFrame hKinit hU X T₀ p) :=
    continuous_iff_continuousAt.mpr fun v =>
      (Lemma01PairCoordinate.hasDerivAt_frameLabel hRadCont (w := v)).continuousAt
  have hgCont : Continuous g :=
    (histF_continuous hKinit hU X hT₀).comp ((continuous_const (y := p.1)).prodMk hFrameC)
  have hD_int (τ₀ : ℝ) (hτ₀ : |τ₀| ≤ dmax C / ((1 / 2 : ℝ) * Real.exp (-(3 * T₀))) ^ (3 : ℕ)) :
      Integrable (fun w => Lemma01PairKernelSymbol.angularKernel θx w *
        Lemma01PairFrameLimit.frameSymmetricDifference g τ₀ w) := by
    let D (w : ℝ) := Lemma01PairFrameLimit.frameSymmetricDifference g τ₀ w
    let cR := (1 / 2 : ℝ) * Real.exp (-(3 * T₀))
    let Bτ := dmax C / cR ^ (3 : ℕ)
    have hDmeas : Measurable D :=
      (((hgCont.comp (continuous_const.add continuous_id)).add
        (hgCont.comp (continuous_const.sub continuous_id))).sub
        (continuous_const (y := 2 * g τ₀))).measurable
    have hDzero : D 0 = 0 := by simp only [D, Lemma01PairFrameLimit.frameSymmetricDifference, add_zero, sub_zero]; ring
    let Rw := |p.2| + |boxRho hKinit hU X T₀ p| * (1 + (Bτ + 1)) ^ (3 : ℕ)
    have hRw0 : 0 ≤ Rw := by
      have hcR : 0 < cR := by dsimp only [cR]; positivity
      have : 0 ≤ Bτ := div_nonneg (dmax_pos C).le (pow_nonneg hcR.le 3)
      positivity
    have hKR : IsCompact (Icc (-Rw) Rw) := isCompact_Icc
    obtain ⟨MF1, hMF1⟩ := hKR.exists_bound_of_continuousOn
      ((histF1_continuous hKinit hU X hT₀).comp ((continuous_const (y := p.1)).prodMk continuous_id)).continuousOn
    obtain ⟨MF2, hMF2⟩ := hKR.exists_bound_of_continuousOn
      ((histF2_continuous hKinit hU X hT₀).comp ((continuous_const (y := p.1)).prodMk continuous_id)).continuousOn
    obtain ⟨MRad, hMRad⟩ := (isCompact_Icc (a := τ₀ - 1) (b := τ₀ + 1)).exists_bound_of_continuousOn
      hRadCont.continuousOn
    let MRad1 := C.Cσ * X.S.ε * C.Hout ^ omega
    have hMF1_0 : 0 ≤ MF1 := (norm_nonneg _).trans (hMF1 0 ⟨by linarith only [hRw0], hRw0⟩)
    have hMF2_0 : 0 ≤ MF2 := (norm_nonneg _).trans (hMF2 0 ⟨by linarith only [hRw0], hRw0⟩)
    have hMRad_0 : 0 ≤ MRad := (norm_nonneg _).trans (hMRad τ₀ ⟨by linarith, by linarith⟩)
    have hMRad1_0 : 0 ≤ MRad1 := by
      have := C.one_le_Cσ; have := X.S.hε; have := C.Hout_pos; positivity
    let Mq := 2 * (MF2 * (|boxRho hKinit hU X T₀ p| * MRad ^ (2 : ℕ)) ^ (2 : ℕ) +
      MF1 * (2 * |boxRho hKinit hU X T₀ p| * MRad * MRad1))
    let Mp := 4 * (A₀ * (1 + |p.2| + |boxRho hKinit hU X T₀ p|) ^ (2 : ℕ) * (1 + Bτ) ^ (6 : ℕ)) * 64
    let Mtot := max Mq Mp
    have hMtot : 0 ≤ Mtot := le_trans (by positivity) (le_max_left _ _)
    refine Lemma01PairFrameConvolution.angularKernel_integrable_mul (p := 6) hθx hMtot hDmeas hDzero ?_ ?_
    · intro w hw
      have hQ := Lemma01PairFrameLimit.frame_symmetricDifference_quadratic_at hRadCont
        (fun v _ => boxRad_hasDerivAt hKinit hU X hT₀ p v)
        (fun s => (histF_hasDerivAt hKinit hU X hT₀ p.1 s).1)
        (fun s => (histF_hasDerivAt hKinit hU X hT₀ p.1 s).2.1)
        (M := Mq / 2) ?_ (x := p.2) (ρ := boxRho hKinit hU X T₀ p) (τ := τ₀) (w := w)
      · exact hQ.trans ((mul_le_mul_of_nonneg_right (by ring_nf : 2 * (Mq / 2) = Mq).le (sq_nonneg _)).trans
          ((mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans_eq (by rw [sq_abs])))
      · intro v hv
        have hv1 : v ∈ Icc (τ₀ - 1) (τ₀ + 1) := ⟨by linarith only [hv.1, hw], by linarith only [hv.2, hw]⟩
        have hvB : |v| ≤ Bτ + 1 := by
          have ⟨hl, hh⟩ := abs_le.mp hτ₀
          exact abs_le.mpr ⟨by linarith only [hv1.1, hl], by linarith only [hv1.2, hh]⟩
        have hDisp := Lemma01PairCoordinate.frameLabel_displacement_le (x := p.2)
          (ρ := boxRho hKinit hU X T₀ p) (w := v) (fun u _ => hRadHeight u)
        have hFinR : |boxFrame hKinit hU X T₀ p v| ≤ Rw := by
          have h1 : |boxFrame hKinit hU X T₀ p v - p.2| ≤ |boxRho hKinit hU X T₀ p| * (1 + (Bτ + 1)) ^ (3 : ℕ) :=
            hDisp.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (by linarith only [hvB]) 3) (abs_nonneg _))
          have hTri := abs_add_le p.2 (boxFrame hKinit hU X T₀ p v - p.2)
          rw [show p.2 + (boxFrame hKinit hU X T₀ p v - p.2) = boxFrame hKinit hU X T₀ p v by ring] at hTri
          linarith only [hTri, h1]
        have hf1 := hMF1 (boxFrame hKinit hU X T₀ p v) (abs_le.mp hFinR)
        have hf2 := hMF2 (boxFrame hKinit hU X T₀ p v) (abs_le.mp hFinR)
        have hr0 := hMRad v hv1
        have hr1 : |jet (liftCircle X.S.L (X.S.h (physTime hKinit hU X T₀ p.1))) 1
            (boxZ hKinit hU X T₀ p + boxH hKinit hU X T₀ p * v)| ≤ MRad1 :=
          jet1_global_envelope X.S hTauPhys _
        rw [Real.norm_eq_abs] at hf1 hf2 hr0
        have hT1 : |histF2 hKinit hU X T₀ p.1 (boxFrame hKinit hU X T₀ p v) *
            (boxRho hKinit hU X T₀ p * boxRad hKinit hU X T₀ p v ^ (2 : ℕ)) ^ (2 : ℕ)| ≤
            MF2 * (|boxRho hKinit hU X T₀ p| * MRad ^ (2 : ℕ)) ^ (2 : ℕ) := by
          rw [abs_mul, abs_pow, abs_mul, abs_pow]
          exact mul_le_mul hf2 (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hr0 2) (abs_nonneg _)) 2)
            (by positivity) hMF2_0
        have hT2 : |histF1 hKinit hU X T₀ p.1 (boxFrame hKinit hU X T₀ p v) *
            (2 * boxRho hKinit hU X T₀ p * boxRad hKinit hU X T₀ p v *
              jet (liftCircle X.S.L (X.S.h (physTime hKinit hU X T₀ p.1))) 1
                (boxZ hKinit hU X T₀ p + boxH hKinit hU X T₀ p * v))| ≤
            MF1 * (2 * |boxRho hKinit hU X T₀ p| * MRad * MRad1) := by
          rw [abs_mul]
          have hFac : |2 * boxRho hKinit hU X T₀ p * boxRad hKinit hU X T₀ p v *
              jet (liftCircle X.S.L (X.S.h (physTime hKinit hU X T₀ p.1))) 1
                (boxZ hKinit hU X T₀ p + boxH hKinit hU X T₀ p * v)| ≤
              2 * |boxRho hKinit hU X T₀ p| * MRad * MRad1 := by
            have hRadMul : |2 * boxRho hKinit hU X T₀ p * boxRad hKinit hU X T₀ p v| ≤
                2 * |boxRho hKinit hU X T₀ p| * MRad := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              exact (mul_le_mul_of_nonneg_left hr0 (by positivity)).trans_eq (by ring)
            rw [abs_mul]
            exact mul_le_mul hRadMul hr1 (abs_nonneg _) (by positivity)
          exact mul_le_mul hf1 hFac (abs_nonneg _) hMF1_0
        exact ((abs_add_le _ _).trans (add_le_add hT1 hT2)).trans_eq (by dsimp only [Mq]; ring)
    · intro w hw
      have hRaw : |Lemma01PairFrameLimit.frameSymmetricDifference
          (fun v => histF hKinit hU X T₀ p.1 (boxFrame hKinit hU X T₀ p v)) τ₀ w| ≤
          4 * (A₀ * (1 + |p.2| + |boxRho hKinit hU X T₀ p|) ^ (2 : ℕ) * (1 + Bτ) ^ (3 * 2)) *
            (1 + |w|) ^ (3 * 2) :=
        Lemma01PairFrameLimit.frame_symmetricDifference_polynomial_at
          (f := histF hKinit hU X T₀ p.1) (h := boxRad hKinit hU X T₀ p)
          (x := p.2) (ρ := boxRho hKinit hU X T₀ p) (τ := τ₀) (B := Bτ) (w := w) (p := 2)
          hA₀ hτ₀ hRadHeight hFpoly
      have hW : (1 + |w|) ^ (6 : ℕ) ≤ 64 * (1 + |w| ^ (6 : ℕ)) := by
        have h1w : 1 + |w| ≤ 2 * |w| := by linarith only [hw]
        have hP : (1 + |w|) ^ (6 : ℕ) ≤ 64 * |w| ^ (6 : ℕ) :=
          (pow_le_pow_left₀ (by positivity) h1w 6).trans_eq (by rw [mul_pow]; norm_num)
        linarith only [hP]
      have hP : 4 * (A₀ * (1 + |p.2| + |boxRho hKinit hU X T₀ p|) ^ (2 : ℕ) * (1 + Bτ) ^ (3 * 2)) *
          (1 + |w|) ^ (3 * 2) ≤ Mp * (1 + |w| ^ (6 : ℕ)) := by
        calc
          _ ≤ 4 * (A₀ * (1 + |p.2| + |boxRho hKinit hU X T₀ p|) ^ (2 : ℕ) * (1 + Bτ) ^ (6 : ℕ)) *
              (64 * (1 + |w| ^ (6 : ℕ))) := mul_le_mul_of_nonneg_left hW (by positivity)
          _ = Mp * (1 + |w| ^ (6 : ℕ)) := by dsimp only [Mp]; ring
      exact hRaw.trans (hP.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hI0 := hD_int 0 (by
    have : 0 ≤ dmax C / ((1 / 2 : ℝ) * Real.exp (-(3 * T₀))) ^ (3 : ℕ) := by
      have := (dmax_pos C).le; positivity
    simpa only [abs_zero] using this)
  have hIT := hD_int τp hTauBd
  have hCenter : ∀ z : ℝ, Lemma01PairKernelWeakTest.frozenConvolution θx 1 (fun v => (g v : ℂ)) z =
      Lemma01PairKernelWeakTest.frozenConvolution θx 1 f z / (bK : ℂ) := fun z => by
    have hFun : (fun v => (g v : ℂ)) = fun v => (f v - (a₀ : ℂ)) / (bK : ℂ) := by
      funext v
      dsimp only [f]
      rw [hgEq v]
      push_cast
      rfl
    rw [hFun]
    exact Lemma01PairFrameConvolution.frozenConvolution_center_div θx 1 z f (a₀ : ℂ) (bK : ℂ)
  have hDiffEq : (Lemma01PairFrameConvolution.frameConvolution θx (boxDiff hKinit hU X T₀ p) : ℂ) =
      (((Pa₄.onReal 0 - Pa₄.onReal (boxTau hKinit hU X T₀ p)) / bStar hKinit hU X ^ kappa : ℝ) : ℂ) := by
    have hD_eq : boxDiff hKinit hU X T₀ p = fun w =>
        Lemma01PairFrameLimit.frameSymmetricDifference g 0 (1 * w) -
          Lemma01PairFrameLimit.frameSymmetricDifference g (boxTau hKinit hU X T₀ p) (1 * w) := by
      funext w
      dsimp only [boxDiff, g]
      simp only [one_mul]
    rw [hD_eq]
    rw [Lemma01PairFrameConvolution.frameConvolution_pair_eq_difference (r := 1)
      (by simpa only [one_mul] using hI0) (by simpa only [one_mul] using hIT),
      hCenter 0, hCenter (boxTau hKinit hU X T₀ p), ← hF_eq]
    dsimp only [F, bK]
    push_cast
    ring
  exact (Complex.ofReal_injective hDiffEq).symm

private theorem rawClosure0_star_continuous {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants}
    (hKinit : 0 ≤ Kinit) (hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j)
    (X : ContactItem Kinit U C) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    Continuous (fun p : ℝ × ℝ =>
      rawClosure X.S 0 (physTime hKinit hU X T₀ p.1) (uStar hKinit hU X)) :=
  continuous_comp_timeSpace X.S (α := ℝ × ℝ)
    (jointSpatialJets_rawClosure X.S (i := 0) (by decide)).continuous
    ((physTime_continuous hKinit hU X T₀).comp continuous_fst)
    (fun p => physTime_mem_tEnd hKinit hU X hT₀ p.1) continuous_const

private theorem pairFrameLimits_on_box {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants} {T₀ : ℝ}
    {hKinit : 0 ≤ Kinit} {hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j} (hT₀ : 0 < T₀)
    {J : FirstContactLimitPackage Kinit U C T₀ hKinit hU}
    (W : WeakSubseqPackage hKinit hU J)
    {CD' M₂ pstar CD ε₀D : ℝ} (hCD' : 1 ≤ CD') (hM₂ : 1 ≤ M₂) (hpstar : 0 ≤ pstar)
    (hCD : 0 < CD) (_hε₀D : 0 < ε₀D) (hEpsLe : ∀ᶠ n in atTop, (W.Jsub.Y n).S.ε ≤ ε₀D)
    (hD2Conc : ∀ {L : ℝ} [Fact (0 < L)] (S : AppF.Lemma03Statement.Slice L) (Z : ℝ → ℝ) {ε : ℝ},
      0 < ε → ε ≤ ε₀D →
      AppD.Lemma02Statement.SliceHypotheses S alpha omega kappa 1 C.C₄ C.C₅ C.Cσ ε Z →
      AppD.Lemma02Statement.Conclusion S Z alpha CD' M₂ pstar CD ε C.Cσ omega)
    {t₁ t₂ Rx : ℝ} (ht₁₂ : t₁ ≤ t₂) (hIcc : Icc t₁ t₂ ⊆ Ioo W.Jsub.s₀ 0) (hRx : 0 < Rx) :
    ∃ F₀ F₁ E : ℕ → ℝ × ℝ → ℝ, ∃ F₀Lim F₁Lim : ℝ × ℝ → ℝ,
      (∀ᶠ n in atTop,
        ContinuousOn (F₀ n) (Icc t₁ t₂ ×ˢ Icc (-Rx) Rx) ∧
        ContinuousOn (F₁ n) (Icc t₁ t₂ ×ˢ Icc (-Rx) Rx) ∧
        ContinuousOn (E n) (Icc t₁ t₂ ×ˢ Icc (-Rx) Rx) ∧
        (∀ t ∈ Icc t₁ t₂, ∀ x ∈ Icc (-Rx) Rx,
          HasDerivAt (fun u => histV hKinit hU (W.Jsub.Y n) T₀ (u, x))
            (W.weak.cSeq n t * histV hKinit hU (W.Jsub.Y n) T₀ (t, x) +
              F₀ n (t, x) + W.weak.θ₀Seq n t * F₁ n (t, x) + E n (t, x)) t)) ∧
      ContinuousOn F₀Lim (Icc t₁ t₂ ×ˢ Icc (-Rx) Rx) ∧
      ContinuousOn F₁Lim (Icc t₁ t₂ ×ˢ Icc (-Rx) Rx) ∧
      TendstoUniformlyOn F₀ F₀Lim atTop (Icc t₁ t₂ ×ˢ Icc (-Rx) Rx) ∧
      TendstoUniformlyOn F₁ F₁Lim atTop (Icc t₁ t₂ ×ˢ Icc (-Rx) Rx) ∧
      TendstoUniformlyOn E (fun _ => 0) atTop (Icc t₁ t₂ ×ˢ Icc (-Rx) Rx) ∧
      (∀ p ∈ Icc t₁ t₂ ×ˢ Icc (-Rx) Rx, ∀ θ ∈ Icc (0 : ℝ) (3 / 2),
        (F₀Lim p : ℂ) + θ • (F₁Lim p : ℂ) =
          Lemma01PairKernelWeakTest.frozenConvolution θ (W.Jsub.rLimit p.1)
            (fun y => (W.Jsub.v (p.1, y) : ℂ)) p.2) := by
  let Jsub := W.Jsub
  let Kbox := Icc t₁ t₂ ×ˢ Icc (-Rx) Rx
  have hKbox : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM, N₀, hEvGood, hLimBds, hDiffUnif⟩ := boxDiff_uniform_bounds hT₀ Jsub ht₁₂ hRx
  let F₀ (n : ℕ) (p : ℝ × ℝ) : ℝ :=
    histPrefactor hKinit hU (Jsub.Y n) T₀ p.1 *
      Lemma01PairFrameConvolution.frameConvolution 0 (boxDiff hKinit hU (Jsub.Y n) T₀ p)
  let F₁ (n : ℕ) (p : ℝ × ℝ) : ℝ :=
    histPrefactor hKinit hU (Jsub.Y n) T₀ p.1 *
      (Lemma01PairFrameConvolution.frameConvolution 1 (boxDiff hKinit hU (Jsub.Y n) T₀ p) -
        Lemma01PairFrameConvolution.frameConvolution 0 (boxDiff hKinit hU (Jsub.Y n) T₀ p))
  let c₀Fn (n : ℕ) (t : ℝ) : ℝ :=
    11 - 10 * W.weak.θ₀Seq n t +
      11 * rawClosure (Jsub.Y n).S 0 (physTime hKinit hU (Jsub.Y n) T₀ t) (uStar hKinit hU (Jsub.Y n))
  let rhsNoC (n : ℕ) (p : ℝ × ℝ) : ℝ :=
    histPrefactor hKinit hU (Jsub.Y n) T₀ p.1 *
        (histRateF hKinit hU (Jsub.Y n) T₀ p.1 p.2 -
          histRateF hKinit hU (Jsub.Y n) T₀ p.1 (p.2 + dSigned hKinit hU (Jsub.Y n))) -
      c₀Fn n p.1 * histV hKinit hU (Jsub.Y n) T₀ p
  let E (n : ℕ) (p : ℝ × ℝ) : ℝ := rhsNoC n p - (F₀ n p + W.weak.θ₀Seq n p.1 * F₁ n p)
  let F₀Lim (p : ℝ × ℝ) : ℝ :=
    Jsub.W p.1 * Lemma01PairFrameConvolution.frameConvolution 0 (limDiff Jsub p)
  let F₁Lim (p : ℝ × ℝ) : ℝ :=
    Jsub.W p.1 *
      (Lemma01PairFrameConvolution.frameConvolution 1 (limDiff Jsub p) -
        Lemma01PairFrameConvolution.frameConvolution 0 (limDiff Jsub p))
  have hConv0 : TendstoUniformlyOn
      (fun n p => Lemma01PairFrameConvolution.frameConvolution 0 (boxDiff hKinit hU (Jsub.Y n) T₀ p))
      (fun p => Lemma01PairFrameConvolution.frameConvolution 0 (limDiff Jsub p)) atTop Kbox := by
    have h0Mem : (0 : ℝ) ∈ Icc (0 : ℝ) (3 / 2) := ⟨le_rfl, by norm_num⟩
    have hShift := Lemma01PairFrameConvolution.tendstoUniformlyOn_frameConvolution h0Mem hM
      (fun k p hp => (hEvGood (k + N₀) (by omega)).2.2 p hp |>.2.2.2.1)
      (fun p hp => (hLimBds p hp).1)
      (fun k p hp => (hEvGood (k + N₀) (by omega)).2.2 p hp |>.2.2.2.2.1)
      (fun p hp => (hLimBds p hp).2.1)
      (fun k p hp w hw => (hEvGood (k + N₀) (by omega)).2.2 p hp |>.2.2.2.2.2.1 w hw)
      (fun p hp w hw => (hLimBds p hp).2.2.1 w hw)
      (fun k p hp w hw => (hEvGood (k + N₀) (by omega)).2.2 p hp |>.2.2.2.2.2.2 w hw)
      (fun p hp w hw => (hLimBds p hp).2.2.2 w hw)
      (fun w => by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp (hDiffUnif w)) ε hε)
        exact eventually_atTop.mpr ⟨N, fun k hk p hp => hN (k + N₀) (by omega) p hp⟩)
    rw [Metric.tendstoUniformlyOn_iff] at hShift ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hShift ε hε)
    exact eventually_atTop.mpr ⟨N₀ + N, fun n hn p hp => by
      have hk := hN (n - N₀) (by omega) p hp
      rwa [show n - N₀ + N₀ = n by omega] at hk⟩
  have hConv1 : TendstoUniformlyOn
      (fun n p => Lemma01PairFrameConvolution.frameConvolution 1 (boxDiff hKinit hU (Jsub.Y n) T₀ p))
      (fun p => Lemma01PairFrameConvolution.frameConvolution 1 (limDiff Jsub p)) atTop Kbox := by
    have h1Mem : (1 : ℝ) ∈ Icc (0 : ℝ) (3 / 2) := ⟨zero_le_one, by norm_num⟩
    have hShift := Lemma01PairFrameConvolution.tendstoUniformlyOn_frameConvolution h1Mem hM
      (fun k p hp => (hEvGood (k + N₀) (by omega)).2.2 p hp |>.2.2.2.1)
      (fun p hp => (hLimBds p hp).1)
      (fun k p hp => (hEvGood (k + N₀) (by omega)).2.2 p hp |>.2.2.2.2.1)
      (fun p hp => (hLimBds p hp).2.1)
      (fun k p hp w hw => (hEvGood (k + N₀) (by omega)).2.2 p hp |>.2.2.2.2.2.1 w hw)
      (fun p hp w hw => (hLimBds p hp).2.2.1 w hw)
      (fun k p hp w hw => (hEvGood (k + N₀) (by omega)).2.2 p hp |>.2.2.2.2.2.2 w hw)
      (fun p hp w hw => (hLimBds p hp).2.2.2 w hw)
      (fun w => by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp (hDiffUnif w)) ε hε)
        exact eventually_atTop.mpr ⟨N, fun k hk p hp => hN (k + N₀) (by omega) p hp⟩)
    rw [Metric.tendstoUniformlyOn_iff] at hShift ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hShift ε hε)
    exact eventually_atTop.mpr ⟨N₀ + N, fun n hn p hp => by
      have hk := hN (n - N₀) (by omega) p hp
      rwa [show n - N₀ + N₀ = n by omega] at hk⟩
  obtain ⟨β, hβ, Aκ, hAκ, hKdecay⟩ := Lemma01PairKernelSymbol.angularKernel_decay
  let Mconv : ℝ := (1 / 2 : ℝ) * ∫ w : ℝ, (Aκ * M) * ((1 + |w| ^ (6 : ℕ)) * Real.exp (-β * |w|))
  have hDomInt : Integrable (fun w : ℝ => (Aκ * M) * ((1 + |w| ^ (6 : ℕ)) * Real.exp (-β * |w|))) :=
    Lemma01PairKernelLimit.integrable_symmetricKernelEnvelope (Aκ * M) β 6 hβ
  have hMconv : 0 ≤ Mconv := mul_nonneg (by norm_num) (integral_nonneg fun w => by
    have := Real.exp_pos (-β * |w|); positivity)
  have hConvBd : ∀ {θ : ℝ} {D : ℝ → ℝ}, θ ∈ Icc (0 : ℝ) (3 / 2) → Measurable D → D 0 = 0 →
      (∀ w, |w| ≤ 1 → |D w| ≤ M * |w| ^ (2 : ℕ)) →
      (∀ w, 1 ≤ |w| → |D w| ≤ M * (1 + |w| ^ (6 : ℕ))) →
      |Lemma01PairFrameConvolution.frameConvolution θ D| ≤ Mconv := by
    intro θ D hθ hDm hDz hDn hDf
    rw [Lemma01PairFrameConvolution.frameConvolution, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left
      ((norm_integral_le_integral_norm (fun w => Lemma01PairKernelSymbol.angularKernel θ w * D w)).trans ?_)
      (by norm_num)
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hDomInt (Eventually.of_forall fun w => ?_)
    have hKw : ∀ z ≠ 0, |Lemma01PairKernelSymbol.angularKernel θ z| ≤
        Aκ * |z|⁻¹ ^ (2 : ℕ) * Real.exp (-β * |z|) := fun z hz => by
      refine (hKdecay θ hθ z hz).trans_eq ?_; rw [div_eq_mul_inv, inv_pow]; ring
    simpa only [Real.norm_eq_abs] using
      Lemma01PairKernelLimit.kernel_mul_symmetricDifference_le hAκ hM hDz hKw hDn hDf w
  have hPastLt : ∀ᶠ n in atTop, pastTime hKinit hU (Jsub.Y n) T₀ < t₁ := by
    have ht1 : Jsub.s₀ < t₁ := (hIcc ⟨le_rfl, ht₁₂⟩).1
    exact Jsub.hPastTend.eventually (gt_mem_nhds ht1)
  have hEvParts : ∀ᶠ n in atTop,
      ContinuousOn (F₀ n) Kbox ∧
      ContinuousOn (F₁ n) Kbox ∧
      ContinuousOn (E n) Kbox ∧
      (∀ t ∈ Icc t₁ t₂, ∀ x ∈ Icc (-Rx) Rx,
        HasDerivAt (fun u => histV hKinit hU (Jsub.Y n) T₀ (u, x))
          (W.weak.cSeq n t * histV hKinit hU (Jsub.Y n) T₀ (t, x) +
            F₀ n (t, x) + W.weak.θ₀Seq n t * F₁ n (t, x) + E n (t, x)) t) := by
    filter_upwards [eventually_ge_atTop N₀, hPastLt] with n hn hPastN
    have hPreCont : Continuous (fun p : ℝ × ℝ => histPrefactor hKinit hU (Jsub.Y n) T₀ p.1) :=
      (histPrefactor_continuous hKinit hU (Jsub.Y n) hT₀).comp continuous_fst
    have hFC0 : ContinuousOn (fun p => Lemma01PairFrameConvolution.frameConvolution 0
        (boxDiff hKinit hU (Jsub.Y n) T₀ p)) Kbox :=
      frameConvolution_continuousOn_of_bounds hKbox ⟨le_rfl, by norm_num⟩ hM
        (boxDiff_continuous hKinit hU (Jsub.Y n) hT₀)
        (fun p hp => (hEvGood n hn).2.2 p hp |>.2.2.2.1)
        (fun p hp => (hEvGood n hn).2.2 p hp |>.2.2.2.2.1)
        (fun p hp => (hEvGood n hn).2.2 p hp |>.2.2.2.2.2.1)
        (fun p hp => (hEvGood n hn).2.2 p hp |>.2.2.2.2.2.2)
    have hFC1 : ContinuousOn (fun p => Lemma01PairFrameConvolution.frameConvolution 1
        (boxDiff hKinit hU (Jsub.Y n) T₀ p)) Kbox :=
      frameConvolution_continuousOn_of_bounds hKbox ⟨zero_le_one, by norm_num⟩ hM
        (boxDiff_continuous hKinit hU (Jsub.Y n) hT₀)
        (fun p hp => (hEvGood n hn).2.2 p hp |>.2.2.2.1)
        (fun p hp => (hEvGood n hn).2.2 p hp |>.2.2.2.2.1)
        (fun p hp => (hEvGood n hn).2.2 p hp |>.2.2.2.2.2.1)
        (fun p hp => (hEvGood n hn).2.2 p hp |>.2.2.2.2.2.2)
    have hF0C : ContinuousOn (F₀ n) Kbox := hPreCont.continuousOn.mul hFC0
    have hF1C : ContinuousOn (F₁ n) Kbox := hPreCont.continuousOn.mul (hFC1.sub hFC0)
    have hRhsCont : Continuous (rhsNoC n) := by
      have hRateCont : Continuous (fun p : ℝ × ℝ => histRateF hKinit hU (Jsub.Y n) T₀ p.1 p.2) :=
        histRateF_continuous hKinit hU (Jsub.Y n) hT₀
      have hRateD : Continuous (fun p : ℝ × ℝ =>
          histRateF hKinit hU (Jsub.Y n) T₀ p.1 (p.2 + dSigned hKinit hU (Jsub.Y n))) :=
        hRateCont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
      have hE0Cont : Continuous (fun p : ℝ × ℝ =>
          rawClosure (Jsub.Y n).S 0 (physTime hKinit hU (Jsub.Y n) T₀ p.1) (uStar hKinit hU (Jsub.Y n))) :=
        rawClosure0_star_continuous hKinit hU (Jsub.Y n) hT₀
      have hc0Cont : Continuous (fun p : ℝ × ℝ => c₀Fn n p.1) :=
        ((continuous_const.sub (continuous_const.mul ((W.weak.hθCont n).comp continuous_fst))).add
          (continuous_const.mul hE0Cont))
      exact (hPreCont.mul (hRateCont.sub hRateD)).sub (hc0Cont.mul (histV_continuous hKinit hU (Jsub.Y n) hT₀))
    have hEC : ContinuousOn (E n) Kbox :=
      hRhsCont.continuousOn.sub (hF0C.add (((W.weak.hθCont n).comp continuous_fst).continuousOn.mul hF1C))
    refine ⟨hF0C, hF1C, hEC, fun t ht x hx => ?_⟩
    have htIoo : t ∈ Ioo (pastTime hKinit hU (Jsub.Y n) T₀) 0 :=
      ⟨hPastN.trans_le ht.1, (hIcc ht).2⟩
    have hD := histV_hasDerivAt_of_mem_Ioo hKinit hU (Jsub.Y n) hT₀ htIoo x
    refine hD.congr_deriv ?_
    have hcEq := W.weak.hcSeq_eq n t htIoo
    have hθEq := W.weak.hθ₀Seq_eq n t
    dsimp only [E, rhsNoC, c₀Fn]
    rw [← hcEq, hθEq]
    ring
  have hW_unif : TendstoUniformlyOn (fun n (p : ℝ × ℝ) => histPrefactor hKinit hU (Jsub.Y n) T₀ p.1)
      (fun p => Jsub.W p.1) atTop Kbox := by
    have hT := tendstoUniformlyOn_of_locally_compact (isCompact_Icc (a := t₁) (b := t₂)) Jsub.hWTend
    rw [Metric.tendstoUniformlyOn_iff] at hT ⊢
    intro ε hε
    filter_upwards [hT ε hε] with n hn p hp
    exact hn p.1 hp.1
  have hMulUnif : ∀ {g : ℕ → ℝ × ℝ → ℝ} {gLim : ℝ × ℝ → ℝ},
      TendstoUniformlyOn g gLim atTop Kbox →
      (∀ᶠ n in atTop, ∀ p ∈ Kbox, |g n p| ≤ 2 * Mconv) →
      (∀ p ∈ Kbox, |gLim p| ≤ 2 * Mconv) →
      TendstoUniformlyOn (fun n p => histPrefactor hKinit hU (Jsub.Y n) T₀ p.1 * g n p)
        (fun p => Jsub.W p.1 * gLim p) atTop Kbox := by
    intro g gLim hgUnif hgBd hgLimBd
    obtain ⟨MW, hMW⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc t₁ t₂) Jsub.hWCont.continuousOn
    have hMW_pos : 0 ≤ MW := (norm_nonneg _).trans (hMW t₁ ⟨le_rfl, ht₁₂⟩)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let η := ε / (2 * (MW + 1) * (2 * Mconv + 1))
    have hDen : 0 < 2 * (MW + 1) * (2 * Mconv + 1) := by positivity
    have hη : 0 < η := div_pos hε hDen
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hW_unif) η hη,
      (Metric.tendstoUniformlyOn_iff.mp hgUnif) η hη, hgBd] with n hWn hgn hgBdn p hp
    have hwD : |histPrefactor hKinit hU (Jsub.Y n) T₀ p.1 - Jsub.W p.1| < η := by
      simpa only [Real.dist_eq, abs_sub_comm] using hWn p hp
    have hgD : |g n p - gLim p| < η := by
      simpa only [Real.dist_eq, abs_sub_comm] using hgn p hp
    have hwB : |Jsub.W p.1| ≤ MW := by simpa only [Real.norm_eq_abs] using hMW p.1 hp.1
    rw [dist_comm, Real.dist_eq, show histPrefactor hKinit hU (Jsub.Y n) T₀ p.1 * g n p - Jsub.W p.1 * gLim p =
        (histPrefactor hKinit hU (Jsub.Y n) T₀ p.1 - Jsub.W p.1) * g n p +
          Jsub.W p.1 * (g n p - gLim p) by ring]
    have h1 : |(histPrefactor hKinit hU (Jsub.Y n) T₀ p.1 - Jsub.W p.1) * g n p| ≤ η * (2 * Mconv) := by
      rw [abs_mul]; exact mul_le_mul hwD.le (hgBdn p hp) (abs_nonneg _) hη.le
    have h2 : |Jsub.W p.1 * (g n p - gLim p)| ≤ MW * η := by
      rw [abs_mul]; exact mul_le_mul hwB hgD.le (abs_nonneg _) hMW_pos
    calc
      _ ≤ |(histPrefactor hKinit hU (Jsub.Y n) T₀ p.1 - Jsub.W p.1) * g n p| +
          |Jsub.W p.1 * (g n p - gLim p)| := abs_add_le _ _
      _ ≤ η * (2 * Mconv) + MW * η := add_le_add h1 h2
      _ ≤ (MW + 1) * (2 * Mconv + 1) * η := by
          rw [show η * (2 * Mconv) + MW * η = (MW + 2 * Mconv) * η by ring]
          exact mul_le_mul_of_nonneg_right (by nlinarith only [hMW_pos, hMconv]) hη.le
      _ = ε / 2 := by dsimp only [η]; field_simp [(by positivity : MW + 1 ≠ 0), (by positivity : 2 * Mconv + 1 ≠ 0)]
      _ < ε := half_lt_self hε
  have hF0LimTend : TendstoUniformlyOn F₀ F₀Lim atTop Kbox := by
    refine hMulUnif hConv0 ?_ ?_
    · filter_upwards [eventually_ge_atTop N₀] with n hn p hp
      have hG := (hEvGood n hn).2.2 p hp
      exact (hConvBd ⟨le_rfl, by norm_num⟩ hG.2.2.2.1 hG.2.2.2.2.1 hG.2.2.2.2.2.1 hG.2.2.2.2.2.2).trans
        (by linarith only [hMconv])
    · intro p hp
      have hL := hLimBds p hp
      exact (hConvBd ⟨le_rfl, by norm_num⟩ hL.1 hL.2.1 hL.2.2.1 hL.2.2.2).trans (by linarith only [hMconv])
  have hF1LimTend : TendstoUniformlyOn F₁ F₁Lim atTop Kbox := by
    have hDiffConv : TendstoUniformlyOn
        (fun n p => Lemma01PairFrameConvolution.frameConvolution 1 (boxDiff hKinit hU (Jsub.Y n) T₀ p) -
          Lemma01PairFrameConvolution.frameConvolution 0 (boxDiff hKinit hU (Jsub.Y n) T₀ p))
        (fun p => Lemma01PairFrameConvolution.frameConvolution 1 (limDiff Jsub p) -
          Lemma01PairFrameConvolution.frameConvolution 0 (limDiff Jsub p)) atTop Kbox := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hConv1) (ε / 2) (half_pos hε),
        (Metric.tendstoUniformlyOn_iff.mp hConv0) (ε / 2) (half_pos hε)] with n h1 h0 p hp
      have h1p := h1 p hp
      have h0p := h0 p hp
      rw [Real.dist_eq] at h1p h0p ⊢
      calc
        |(Lemma01PairFrameConvolution.frameConvolution 1 (limDiff Jsub p) -
            Lemma01PairFrameConvolution.frameConvolution 0 (limDiff Jsub p)) -
            (Lemma01PairFrameConvolution.frameConvolution 1 (boxDiff hKinit hU (Jsub.Y n) T₀ p) -
              Lemma01PairFrameConvolution.frameConvolution 0 (boxDiff hKinit hU (Jsub.Y n) T₀ p))|
          = |(Lemma01PairFrameConvolution.frameConvolution 1 (limDiff Jsub p) -
              Lemma01PairFrameConvolution.frameConvolution 1 (boxDiff hKinit hU (Jsub.Y n) T₀ p)) -
              (Lemma01PairFrameConvolution.frameConvolution 0 (limDiff Jsub p) -
              Lemma01PairFrameConvolution.frameConvolution 0 (boxDiff hKinit hU (Jsub.Y n) T₀ p))| := by
            congr 1; ring
        _ ≤ _ := abs_sub _ _
        _ < ε / 2 + ε / 2 := add_lt_add h1p h0p
        _ = ε := add_halves ε
    refine hMulUnif hDiffConv ?_ ?_
    · filter_upwards [eventually_ge_atTop N₀] with n hn p hp
      have hG := (hEvGood n hn).2.2 p hp
      have hb1 := hConvBd ⟨zero_le_one, by norm_num⟩ hG.2.2.2.1 hG.2.2.2.2.1 hG.2.2.2.2.2.1 hG.2.2.2.2.2.2
      have hb0 := hConvBd ⟨le_rfl, by norm_num⟩ hG.2.2.2.1 hG.2.2.2.2.1 hG.2.2.2.2.2.1 hG.2.2.2.2.2.2
      exact (abs_sub _ _).trans (add_le_add hb1 hb0 |>.trans_eq (by ring))
    · intro p hp
      have hL := hLimBds p hp
      have hb1 := hConvBd ⟨zero_le_one, by norm_num⟩ hL.1 hL.2.1 hL.2.2.1 hL.2.2.2
      have hb0 := hConvBd ⟨le_rfl, by norm_num⟩ hL.1 hL.2.1 hL.2.2.1 hL.2.2.2
      exact (abs_sub _ _).trans (add_le_add hb1 hb0 |>.trans_eq (by ring))
  have hF0LimCont : ContinuousOn F₀Lim Kbox :=
    hF0LimTend.continuousOn (hEvParts.mono fun _ h => h.1).frequently
  have hF1LimCont : ContinuousOn F₁Lim Kbox :=
    hF1LimTend.continuousOn (hEvParts.mono fun _ h => h.2.1).frequently
  have hE_unif : TendstoUniformlyOn E (fun _ => 0) atTop Kbox := by
    let cR := (1 / 2 : ℝ) * Real.exp (-(3 * T₀))
    let CR := (3 / 2 : ℝ) * Real.exp (3 * T₀)
    let Bτ := dmax C / cR ^ (3 : ℕ)
    let Rw := Rx + dmax C + 1
    have hRw : 0 < Rw := by have := (dmax_pos C).le; positivity
    obtain ⟨C_coeff, hC_coeff, C_jet, hC_jet, C_rem, hC_rem, hDecay⟩ :=
      histCoeff_and_rem_decay hKinit hU hT₀ hRw
    have hPreBd : ∃ MW ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ p ∈ Kbox,
        |histPrefactor hKinit hU (Jsub.Y n) T₀ p.1| ≤ MW := by
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc t₁ t₂) Jsub.hWCont.continuousOn
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB t₁ ⟨le_rfl, ht₁₂⟩)
      refine ⟨B + 1, by linarith only [hB0], ?_⟩
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hW_unif) 1 zero_lt_one] with n hn p hp
      have h1 := hn p hp; rw [Real.dist_eq, abs_sub_comm] at h1
      have h2 : |Jsub.W p.1| ≤ B := by simpa only [Real.norm_eq_abs] using hB p.1 hp.1
      have ⟨hl, hr⟩ := abs_le.mp h1.le
      have ⟨wl, wr⟩ := abs_le.mp h2
      exact abs_le.mpr ⟨by linarith only [hl, wl], by linarith only [hr, wr]⟩
    obtain ⟨MW, hMW, hEvPreBd⟩ := hPreBd
    let Cu := CD' * C.Cσ * CR ^ omega
    have hcR : 0 < cR := by dsimp only [cR]; positivity
    have hCR : 0 < CR := by dsimp only [CR]; positivity
    have hCu : 0 < Cu := by have := C.one_le_Cσ; positivity
    have hBτ : 0 ≤ Bτ := div_nonneg (dmax_pos C).le (pow_nonneg hcR.le 3)
    have hCutThresh : ∀ᶠ n in atTop, Cu * bStar hKinit hU (Jsub.Y n) < min 1 (Real.exp (-(128 * Bτ / M₂))) := by
      have hLim : Tendsto (fun n => Cu * bStar hKinit hU (Jsub.Y n)) atTop (𝓝 0) := by
        simpa only [mul_zero] using Jsub.hbTend.const_mul Cu
      exact hLim.eventually (gt_mem_nhds (lt_min one_pos (Real.exp_pos _)))
    let uFn (n : ℕ) (p : ℝ × ℝ) : ℝ :=
      CD' * envelope (C.Cσ * (Jsub.Y n).S.ε) omega (boxH hKinit hU (Jsub.Y n) T₀ p)
    let MFn (n : ℕ) (p : ℝ × ℝ) : ℝ := M₂ * Real.log (1 / uFn n p)
    let freezErr (n : ℕ) (p : ℝ × ℝ) : ℝ :=
      let X := Jsub.Y n
      let τ := physTime hKinit hU X T₀ p.1
      let Hx := boxH hKinit hU X T₀ p
      let θx := tension 1 1 X.S.h X.S.u X.S.π τ / Hx
      let Ex := rawClosure X.S 4 τ (rescaledLabel hKinit hU X p.2)
      let Hxd := histH hKinit hU X T₀ p.1 (p.2 + dSigned hKinit hU X)
      let Exd := rawClosure X.S 4 τ (rescaledLabel hKinit hU X (p.2 + dSigned hKinit hU X))
      let res := Hx * (Ex / Hx - Exd / Hxd)
      res - bStar hKinit hU X ^ kappa * Lemma01PairFrameConvolution.frameConvolution θx (boxDiff hKinit hU X T₀ p)
    have hFreezeBound : ∀ᶠ n in atTop, ∀ p ∈ Kbox,
        0 < bStar hKinit hU (Jsub.Y n) ∧ 0 < uFn n p ∧ uFn n p ≤ Cu * bStar hKinit hU (Jsub.Y n) ∧
        (0 ≤ MFn n p ∧ MFn n p ≤ 2 * M₂ * Real.log (1 / uFn n p)) ∧
        |boxTau hKinit hU (Jsub.Y n) T₀ p| ≤ Bτ ∧
        |freezErr n p| ≤ CD * ((1 + MFn n p) ^ (pstar + 1) * uFn n p ^ (5 : ℝ) *
          |boxTau hKinit hU (Jsub.Y n) T₀ p| + uFn n p ^ (7 : ℝ) * |boxTau hKinit hU (Jsub.Y n) T₀ p| ^ alpha) := by
      filter_upwards [eventually_ge_atTop N₀, hPastLt, hCutThresh, hEpsLe] with
        n hn hPastN hUthresh hEpsN p hp
      have hG := (hEvGood n hn).2.2 p hp
      have hTailN := (hEvGood n hn).1
      have hTailX : heightRelConst T₀ C * bStar hKinit hU (Jsub.Y n) * Rx ≤ 1 / 2 := by
        have h1 : 0 ≤ heightRelConst T₀ C * bStar hKinit hU (Jsub.Y n) :=
          mul_nonneg (heightRelConst_pos T₀ C).le (bStar_pos hKinit hU (Jsub.Y n)).le
        exact (mul_le_mul_of_nonneg_left (by linarith only [(dmax_pos C).le] : Rx ≤ Rw) h1).trans hTailN
      have hbPos := bStar_pos hKinit hU (Jsub.Y n)
      have hRat := histH_tail_ratio_bounds hKinit hU (Jsub.Y n) hT₀ hRx.le hTailX p.1 (abs_le.mpr hp.2)
      have hHxPos := boxH_pos hKinit hU (Jsub.Y n) hT₀ p
      have hHstarPos := Hstar_pos hKinit hU (Jsub.Y n)
      have huPos : 0 < uFn n p := by
        have hMin : 0 < min 1 (boxH hKinit hU (Jsub.Y n) T₀ p) := lt_min one_pos hHxPos
        have hEnv : 0 < envelope (C.Cσ * (Jsub.Y n).S.ε) omega (boxH hKinit hU (Jsub.Y n) T₀ p) := by
          unfold envelope
          exact mul_pos (mul_pos (by linarith only [C.one_le_Cσ]) (Jsub.Y n).S.hε)
            (Real.rpow_pos_of_pos hMin _)
        exact mul_pos (by linarith only [hCD']) hEnv
      have huUb : uFn n p ≤ Cu * bStar hKinit hU (Jsub.Y n) := by
        dsimp only [uFn, Cu]
        have hE : envelope (C.Cσ * (Jsub.Y n).S.ε) omega (boxH hKinit hU (Jsub.Y n) T₀ p) ≤
            (C.Cσ * CR ^ omega) * (Jsub.Y n).S.ε * Hstar hKinit hU (Jsub.Y n) ^ omega := by
          have h1 := envelope_le_scale (mul_nonneg (by linarith only [C.one_le_Cσ]) (Jsub.Y n).S.hε.le) hHxPos
          have hHxLe : boxH hKinit hU (Jsub.Y n) T₀ p ≤ CR * Hstar hKinit hU (Jsub.Y n) :=
            (div_le_iff₀ hHstarPos).mp hRat.2.1
          have hPow : boxH hKinit hU (Jsub.Y n) T₀ p ^ omega ≤ (CR * Hstar hKinit hU (Jsub.Y n)) ^ omega :=
            Real.rpow_le_rpow hHxPos.le hHxLe omega_mem_Ioo.1.le
          rw [Real.mul_rpow hCR.le hHstarPos.le] at hPow
          exact h1.trans ((mul_le_mul_of_nonneg_left hPow (mul_nonneg (by linarith only [C.one_le_Cσ]) (Jsub.Y n).S.hε.le)).trans_eq (by ring))
        exact (mul_le_mul_of_nonneg_left hE (by linarith only [hCD'])).trans_eq (by dsimp only [bStar]; ring)
      have huSmall : uFn n p < min 1 (Real.exp (-(128 * Bτ / M₂))) := huUb.trans_lt hUthresh
      have hLogPos : 0 < Real.log (1 / uFn n p) := by
        rw [one_div, Real.log_inv, neg_pos]
        exact Real.log_neg huPos (huSmall.trans_le (min_le_left _ _))
      have hM0 : 0 ≤ MFn n p := mul_nonneg (by linarith only [hM₂]) hLogPos.le
      have hM2 : MFn n p ≤ 2 * M₂ * Real.log (1 / uFn n p) := by
        dsimp only [MFn]; linarith only [mul_nonneg (by linarith only [hM₂] : 0 ≤ M₂) hLogPos.le]
      have hTauWin : |boxTau hKinit hU (Jsub.Y n) T₀ p| ≤ (MFn n p / 16) / 8 := by
        have hLogLt := Real.log_lt_log huPos (huSmall.trans_le (min_le_right _ _))
        rw [Real.log_exp] at hLogLt
        have hRecip : 128 * Bτ / M₂ < Real.log (1 / uFn n p) := by rw [one_div, Real.log_inv]; linarith only [hLogLt]
        have hTerm : 128 * Bτ < MFn n p :=
          ((div_lt_iff₀ (by linarith only [hM₂] : 0 < M₂)).mp hRecip).trans_eq (by dsimp only [MFn]; ring)
        linarith only [hG.2.1, hTerm]
      have htMem := physTime_mem_tEnd hKinit hU (Jsub.Y n) hT₀ p.1
      have hSymm0 : 0 < (clockIso hKinit hU (Jsub.Y n)).symm p.1 := by
        have haSpec := pastTime_spec hKinit hU (Jsub.Y n) hT₀
        have hLe : 0 ≤ (clockIso hKinit hU (Jsub.Y n)).symm (pastTime hKinit hU (Jsub.Y n) T₀) :=
          (clockIso_symm_mem_Icc hKinit hU (Jsub.Y n) hT₀ (left_mem_Icc.mpr haSpec.1.2.le)).1
        exact lt_of_le_of_lt hLe ((clockIso hKinit hU (Jsub.Y n)).symm.strictMono (hPastN.trans_le hp.1.1))
      have hτPos : 0 < physTime hKinit hU (Jsub.Y n) T₀ p.1 := by
        have hHt : Lemma01PairCompactness.historyTime (pastTime hKinit hU (Jsub.Y n) T₀) p.1 = p.1 :=
          Lemma01PairCompactness.historyTime_eq_on ⟨hPastN.le.trans hp.1.1, (hIcc hp.1).2.le⟩
        dsimp only [physTime, rawPhysTime]
        rw [hHt]
        exact mul_pos (by norm_num) hSymm0
      have hτIoc : physTime hKinit hU (Jsub.Y n) T₀ p.1 ∈ Ioc 0 (Jsub.Y n).S.tEnd :=
        ⟨hτPos, htMem.2⟩
      let _hL : Fact (0 < (Jsub.Y n).S.L) := ⟨(Jsub.Y n).S.hL⟩
      have hConc := hD2Conc (sliceOfSetting (Jsub.Y n).S (physTime hKinit hU (Jsub.Y n) T₀ p.1) hτIoc)
        (fun s => (Jsub.Y n).S.Z s (physTime hKinit hU (Jsub.Y n) T₀ p.1))
        (Jsub.Y n).S.hε hEpsN
        (sliceHypothesesOfSetting (Jsub.Y n).S _ hτIoc)
      have hC := hConc (rescaledLabel hKinit hU (Jsub.Y n) p.2)
        (rescaledLabel hKinit hU (Jsub.Y n) (p.2 + dSigned hKinit hU (Jsub.Y n))) (MFn n p)
        le_rfl hM2 hTauWin
      obtain ⟨a₄, Pa₄, ha₄, hSym, hFreez⟩ := hC
      have hRadCont : Continuous (boxRad hKinit hU (Jsub.Y n) T₀ p) :=
        continuous_iff_continuousAt.mpr fun v => (boxRad_hasDerivAt hKinit hU (Jsub.Y n) hT₀ p v).continuousAt
      have hPairEq := pairFrozen_D2_eq_frameConvolution hKinit hU (Jsub.Y n) hT₀
        hRadCont hG.2.2.1 hG.2.1 a₄ Pa₄ (by
          dsimp only [sliceOfSetting, boxZ, boxH, histH, rawHeight, labelHeight] at ha₄ ⊢
          exact ha₄) hSym
      have hPairMul : Pa₄.onReal 0 - Pa₄.onReal (boxTau hKinit hU (Jsub.Y n) T₀ p) =
          bStar hKinit hU (Jsub.Y n) ^ kappa *
            Lemma01PairFrameConvolution.frameConvolution
              (tension 1 1 (Jsub.Y n).S.h (Jsub.Y n).S.u (Jsub.Y n).S.π
                (physTime hKinit hU (Jsub.Y n) T₀ p.1) / boxH hKinit hU (Jsub.Y n) T₀ p)
              (boxDiff hKinit hU (Jsub.Y n) T₀ p) := by
        rw [← hPairEq]
        have hbKne : bStar hKinit hU (Jsub.Y n) ^ kappa ≠ 0 := (Real.rpow_pos_of_pos hbPos kappa).ne'
        field_simp [hbKne]
      refine ⟨hbPos, huPos, huUb, ⟨hM0, hM2⟩, hG.2.1, ?_⟩
      have hRawSliceEq :
          (fun u =>
            sectionError 1 1
              (fun _ => (Jsub.Y n).S.h (physTime hKinit hU (Jsub.Y n) T₀ p.1))
              (fun _ => (Jsub.Y n).S.u (physTime hKinit hU (Jsub.Y n) T₀ p.1))
              (fun _ => (Jsub.Y n).S.π (physTime hKinit hU (Jsub.Y n) T₀ p.1))
              ((Jsub.Y n).S.Z u (physTime hKinit hU (Jsub.Y n) T₀ p.1)) 0 /
              liftCircle (Jsub.Y n).S.L ((Jsub.Y n).S.h (physTime hKinit hU (Jsub.Y n) T₀ p.1))
                ((Jsub.Y n).S.Z u (physTime hKinit hU (Jsub.Y n) T₀ p.1))) =
            rawErrorRatio (Jsub.Y n).S (physTime hKinit hU (Jsub.Y n) T₀ p.1) := funext fun _ => rfl
      dsimp only [sliceOfSetting] at hFreez
      rw [hRawSliceEq] at hFreez
      have hFreezMod : |freezErr n p| ≤
          CD * ((1 + MFn n p) ^ (pstar + 1) * uFn n p ^ (5 : ℝ) *
            |boxTau hKinit hU (Jsub.Y n) T₀ p| + uFn n p ^ (7 : ℝ) * |boxTau hKinit hU (Jsub.Y n) T₀ p| ^ alpha) := by
        dsimp only [freezErr]
        rw [← hPairMul]
        exact hFreez
      exact hFreezMod
    have hFreezLim : TendstoUniformlyOn (fun n p => freezErr n p / bStar hKinit hU (Jsub.Y n) ^ kappa)
        (fun _ => 0) atTop Kbox :=
      Lemma01PairUniformFreezeError.tendstoUniformlyOn_normalizedFreezeError
        hCu.le (by linarith only [hM₂]) (by linarith only [hpstar]) alpha_mem_Ioo.1.le
        (by linarith only [kappa_eq, alpha_mem_Ioo.1]) kappa_lt_five hCD.le Jsub.hbTend hFreezeBound
    have hCoeffRemTend : TendstoUniformlyOn (fun n p =>
        E n p - histPrefactor hKinit hU (Jsub.Y n) T₀ p.1 *
          ((histH1 hKinit hU (Jsub.Y n) T₀ p.1 / boxH hKinit hU (Jsub.Y n) T₀ p) *
            (freezErr n p / bStar hKinit hU (Jsub.Y n) ^ kappa) +
            ((histH1 hKinit hU (Jsub.Y n) T₀ p.1 / boxH hKinit hU (Jsub.Y n) T₀ p - 1) *
              Lemma01PairFrameConvolution.frameConvolution
                (tension 1 1 (Jsub.Y n).S.h (Jsub.Y n).S.u (Jsub.Y n).S.π
                  (physTime hKinit hU (Jsub.Y n) T₀ p.1) / boxH hKinit hU (Jsub.Y n) T₀ p)
                (boxDiff hKinit hU (Jsub.Y n) T₀ p) +
              (Lemma01PairFrameConvolution.frameConvolution
                (tension 1 1 (Jsub.Y n).S.h (Jsub.Y n).S.u (Jsub.Y n).S.π
                  (physTime hKinit hU (Jsub.Y n) T₀ p.1) / boxH hKinit hU (Jsub.Y n) T₀ p)
                (boxDiff hKinit hU (Jsub.Y n) T₀ p) -
                Lemma01PairFrameConvolution.frameConvolution
                  (W.weak.θ₀Seq n p.1) (boxDiff hKinit hU (Jsub.Y n) T₀ p)))))
        (fun _ => 0) atTop Kbox := by
      have hMainBd : ∀ᶠ n in atTop, ∀ p ∈ Kbox,
          |E n p - histPrefactor hKinit hU (Jsub.Y n) T₀ p.1 *
            ((histH1 hKinit hU (Jsub.Y n) T₀ p.1 / boxH hKinit hU (Jsub.Y n) T₀ p) *
              (freezErr n p / bStar hKinit hU (Jsub.Y n) ^ kappa) +
            ((histH1 hKinit hU (Jsub.Y n) T₀ p.1 / boxH hKinit hU (Jsub.Y n) T₀ p - 1) *
              Lemma01PairFrameConvolution.frameConvolution
                (tension 1 1 (Jsub.Y n).S.h (Jsub.Y n).S.u (Jsub.Y n).S.π
                  (physTime hKinit hU (Jsub.Y n) T₀ p.1) / boxH hKinit hU (Jsub.Y n) T₀ p)
                (boxDiff hKinit hU (Jsub.Y n) T₀ p) +
              (Lemma01PairFrameConvolution.frameConvolution
                (tension 1 1 (Jsub.Y n).S.h (Jsub.Y n).S.u (Jsub.Y n).S.π
                  (physTime hKinit hU (Jsub.Y n) T₀ p.1) / boxH hKinit hU (Jsub.Y n) T₀ p)
                (boxDiff hKinit hU (Jsub.Y n) T₀ p) -
                Lemma01PairFrameConvolution.frameConvolution
                  (W.weak.θ₀Seq n p.1) (boxDiff hKinit hU (Jsub.Y n) T₀ p))))| ≤
            MW * ((2 * C_coeff * C_jet + 2 * C_rem) * bStar hKinit hU (Jsub.Y n) ^ (5 - kappa)) := by
        filter_upwards [eventually_ge_atTop N₀, hPastLt, hEvPreBd] with n hn hPastN hPreN p hp
        let X := Jsub.Y n
        have hbPos := bStar_pos hKinit hU X
        have hbKpos := Real.rpow_pos_of_pos hbPos kappa
        have hTailN := (hEvGood n hn).1
        have hG := (hEvGood n hn).2.2 p hp
        have htMem : p.1 ∈ Icc (pastTime hKinit hU X T₀) 0 := ⟨hPastN.le.trans hp.1.1, (hIcc hp.1).2.le⟩
        have hyx : |p.2| ≤ Rw := (abs_le.mpr hp.2).trans (by linarith only [(dmax_pos C).le])
        have hyd : |p.2 + dSigned hKinit hU X| ≤ Rw := by
          have hd := (dSigned_abs_mem hKinit hU X).2
          have hTri := abs_add_le p.2 (dSigned hKinit hU X)
          linarith only [hTri, abs_le.mpr hp.2, hd]
        have hDx := hDecay X hTailN p.1 p.2 htMem hyx
        have hDxd := hDecay X hTailN p.1 (p.2 + dSigned hKinit hU X) htMem hyd
        let τ := physTime hKinit hU X T₀ p.1
        let H₁ := histH1 hKinit hU X T₀ p.1
        let Hx := boxH hKinit hU X T₀ p
        let Hxd := histH hKinit hU X T₀ p.1 (p.2 + dSigned hKinit hU X)
        let θ₀ := tension 1 1 X.S.h X.S.u X.S.π τ / H₁
        let θx := tension 1 1 X.S.h X.S.u X.S.π τ / Hx
        let e0 := rawClosure X.S 0 τ (uStar hKinit hU X)
        let ex := rawClosure X.S 0 τ (rescaledLabel hKinit hU X p.2)
        let exd := rawClosure X.S 0 τ (rescaledLabel hKinit hU X (p.2 + dSigned hKinit hU X))
        let ax := histJet hKinit hU X T₀ 4 p.1 p.2
        let axd := histJet hKinit hU X T₀ 4 p.1 (p.2 + dSigned hKinit hU X)
        let Py := Lemma01Material.remainder
          (tension 1 1 X.S.h X.S.u X.S.π τ / Hx) ex
          (rawClosure X.S 1 τ (rescaledLabel hKinit hU X p.2))
          (rawClosure X.S 2 τ (rescaledLabel hKinit hU X p.2))
          (rawClosure X.S 3 τ (rescaledLabel hKinit hU X p.2))
          (histJet hKinit hU X T₀ 1 p.1 p.2) (histJet hKinit hU X T₀ 2 p.1 p.2) (histJet hKinit hU X T₀ 3 p.1 p.2)
        let Pyd := Lemma01Material.remainder
          (tension 1 1 X.S.h X.S.u X.S.π τ / Hxd) exd
          (rawClosure X.S 1 τ (rescaledLabel hKinit hU X (p.2 + dSigned hKinit hU X)))
          (rawClosure X.S 2 τ (rescaledLabel hKinit hU X (p.2 + dSigned hKinit hU X)))
          (rawClosure X.S 3 τ (rescaledLabel hKinit hU X (p.2 + dSigned hKinit hU X)))
          (histJet hKinit hU X T₀ 1 p.1 (p.2 + dSigned hKinit hU X))
          (histJet hKinit hU X T₀ 2 p.1 (p.2 + dSigned hKinit hU X))
          (histJet hKinit hU X T₀ 3 p.1 (p.2 + dSigned hKinit hU X))
        let P0 := Lemma01Material.remainder θ₀ e0
          (rawClosure X.S 1 τ (uStar hKinit hU X))
          (rawClosure X.S 2 τ (uStar hKinit hU X))
          (rawClosure X.S 3 τ (uStar hKinit hU X))
          (histJet hKinit hU X T₀ 1 p.1 0) (histJet hKinit hU X T₀ 2 p.1 0) (histJet hKinit hU X T₀ 3 p.1 0)
        have hAng0 : Integrable (fun w => Lemma01PairKernelSymbol.angularKernel 0 w * boxDiff hKinit hU X T₀ p w) :=
          Lemma01PairFrameConvolution.angularKernel_integrable_mul ⟨le_rfl, by norm_num⟩ hM hG.2.2.2.1
            hG.2.2.2.2.1 hG.2.2.2.2.2.1 hG.2.2.2.2.2.2
        have hAng1 : Integrable (fun w => Lemma01PairKernelSymbol.angularKernel 1 w * boxDiff hKinit hU X T₀ p w) :=
          Lemma01PairFrameConvolution.angularKernel_integrable_mul ⟨zero_le_one, by norm_num⟩ hM hG.2.2.2.1
            hG.2.2.2.2.1 hG.2.2.2.2.2.1 hG.2.2.2.2.2.2
        have hAff : F₀ n p + W.weak.θ₀Seq n p.1 * F₁ n p =
            histPrefactor hKinit hU X T₀ p.1 *
              Lemma01PairFrameConvolution.frameConvolution (W.weak.θ₀Seq n p.1) (boxDiff hKinit hU X T₀ p) := by
          dsimp only [F₀, F₁]
          rw [Lemma01PairFrameConvolution.frameConvolution_affine (W.weak.θ₀Seq n p.1) _ hAng0 hAng1]
          ring
        have hHxne : histH hKinit hU (W.Jsub.Y n) T₀ p.1 p.2 ≠ 0 := (boxH_pos hKinit hU X hT₀ p).ne'
        have hTauMem' := physTime_mem_tEnd hKinit hU X hT₀ p.1
        have hH1ne : histH1 hKinit hU (W.Jsub.Y n) T₀ p.1 ≠ 0 :=
          (rawHeight_pos X.S hTauMem' (uStar hKinit hU X)).ne'
        have hHxdne : histH hKinit hU (W.Jsub.Y n) T₀ p.1 (p.2 + dSigned hKinit hU (W.Jsub.Y n)) ≠ 0 :=
          (rawHeight_pos X.S hTauMem' _).ne'
        have hbKne : bStar hKinit hU (W.Jsub.Y n) ^ kappa ≠ 0 := hbKpos.ne'
        have hAlg : E n p - histPrefactor hKinit hU X T₀ p.1 *
            ((H₁ / Hx) * (freezErr n p / bStar hKinit hU X ^ kappa) +
              ((H₁ / Hx - 1) * Lemma01PairFrameConvolution.frameConvolution θx (boxDiff hKinit hU X T₀ p) +
                (Lemma01PairFrameConvolution.frameConvolution θx (boxDiff hKinit hU X T₀ p) -
                  Lemma01PairFrameConvolution.frameConvolution (W.weak.θ₀Seq n p.1) (boxDiff hKinit hU X T₀ p)))) =
            histPrefactor hKinit hU X T₀ p.1 *
              ((((H₁ / Hx) * (11 - 10 * θx + 11 * ex) - (11 - 10 * θ₀ + 11 * e0)) * ax / bStar hKinit hU X ^ kappa -
                ((H₁ / Hxd) * (11 - 10 * (tension 1 1 X.S.h X.S.u X.S.π τ / Hxd) + 11 * exd) -
                  (11 - 10 * θ₀ + 11 * e0)) * axd / bStar hKinit hU X ^ kappa) +
                ((H₁ / Hx * Py - P0) / bStar hKinit hU X ^ kappa -
                  (H₁ / Hxd * Pyd - P0) / bStar hKinit hU X ^ kappa)) := by
          dsimp only [E, rhsNoC, freezErr, histV, histRateF, histF, c₀Fn]
          rw [hAff]
          have hθ₀Eq : W.weak.θ₀Seq n p.1 = θ₀ := W.weak.hθ₀Seq_eq n p.1
          rw [hθ₀Eq]
          dsimp only [boxH, θ₀, θx, ex, exd, e0, Py, Pyd, P0, ax, axd, H₁, Hx, Hxd, τ, X, Jsub]
          field_simp [hbKne, hHxne, hH1ne, hHxdne]
          ring
        rw [hAlg, abs_mul]
        have hc1 : |((H₁ / Hx) * (11 - 10 * θx + 11 * ex) - (11 - 10 * θ₀ + 11 * e0)) * ax /
            bStar hKinit hU X ^ kappa| ≤ C_coeff * C_jet * bStar hKinit hU X ^ (5 - kappa) := by
          rw [abs_div, abs_mul, abs_of_pos hbKpos]
          have h5 : bStar hKinit hU X * bStar hKinit hU X ^ (4 : ℕ) / bStar hKinit hU X ^ kappa =
              bStar hKinit hU X ^ (5 - kappa) := by
            rw [Real.rpow_sub hbPos, show (5 : ℝ) = (1 : ℝ) + 4 by norm_num, Real.rpow_add hbPos,
              Real.rpow_one, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
          calc
            _ ≤ (C_coeff * bStar hKinit hU X) * (C_jet * bStar hKinit hU X ^ (4 : ℕ)) / bStar hKinit hU X ^ kappa :=
                div_le_div_of_nonneg_right (mul_le_mul hDx.1 hDx.2.1 (abs_nonneg _)
                  (mul_nonneg hC_coeff hbPos.le)) hbKpos.le
            _ = C_coeff * C_jet * (bStar hKinit hU X * bStar hKinit hU X ^ (4 : ℕ) / bStar hKinit hU X ^ kappa) := by
                ring
            _ = C_coeff * C_jet * bStar hKinit hU X ^ (5 - kappa) := by rw [h5]
        have hc2 : |((H₁ / Hxd) * (11 - 10 * (tension 1 1 X.S.h X.S.u X.S.π τ / Hxd) + 11 * exd) -
            (11 - 10 * θ₀ + 11 * e0)) * axd / bStar hKinit hU X ^ kappa| ≤
            C_coeff * C_jet * bStar hKinit hU X ^ (5 - kappa) := by
          rw [abs_div, abs_mul, abs_of_pos hbKpos]
          have h5 : bStar hKinit hU X * bStar hKinit hU X ^ (4 : ℕ) / bStar hKinit hU X ^ kappa =
              bStar hKinit hU X ^ (5 - kappa) := by
            rw [Real.rpow_sub hbPos, show (5 : ℝ) = (1 : ℝ) + 4 by norm_num, Real.rpow_add hbPos,
              Real.rpow_one, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
          calc
            _ ≤ (C_coeff * bStar hKinit hU X) * (C_jet * bStar hKinit hU X ^ (4 : ℕ)) / bStar hKinit hU X ^ kappa :=
                div_le_div_of_nonneg_right (mul_le_mul hDxd.1 hDxd.2.1 (abs_nonneg _)
                  (mul_nonneg hC_coeff hbPos.le)) hbKpos.le
            _ = C_coeff * C_jet * (bStar hKinit hU X * bStar hKinit hU X ^ (4 : ℕ) / bStar hKinit hU X ^ kappa) := by
                ring
            _ = C_coeff * C_jet * bStar hKinit hU X ^ (5 - kappa) := by rw [h5]
        have hTriIn : |(((H₁ / Hx) * (11 - 10 * θx + 11 * ex) - (11 - 10 * θ₀ + 11 * e0)) * ax /
              bStar hKinit hU X ^ kappa -
              ((H₁ / Hxd) * (11 - 10 * (tension 1 1 X.S.h X.S.u X.S.π τ / Hxd) + 11 * exd) -
                (11 - 10 * θ₀ + 11 * e0)) * axd / bStar hKinit hU X ^ kappa) +
            ((H₁ / Hx * Py - P0) / bStar hKinit hU X ^ kappa -
              (H₁ / Hxd * Pyd - P0) / bStar hKinit hU X ^ kappa)| ≤
            (2 * C_coeff * C_jet + 2 * C_rem) * bStar hKinit hU X ^ (5 - kappa) := by
          have h1 := (abs_sub _ _).trans (add_le_add hc1 hc2)
          have h2 := (abs_sub _ _).trans (add_le_add hDx.2.2 hDxd.2.2)
          exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
        exact mul_le_mul (hPreN p hp) hTriIn (abs_nonneg _) hMW
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hb5κ : Tendsto (fun n => MW * ((2 * C_coeff * C_jet + 2 * C_rem) * bStar hKinit hU (Jsub.Y n) ^ (5 - kappa)))
          atTop (𝓝 0) := by
        have hPow : Tendsto (fun n => bStar hKinit hU (Jsub.Y n) ^ (5 - kappa)) atTop (𝓝 0) := by
          have h := Jsub.hbTend.rpow_const (Or.inr (by linarith only [kappa_lt_five] : 0 ≤ 5 - kappa))
          simpa only [Real.zero_rpow (by linarith only [kappa_lt_five] : 5 - kappa ≠ 0)] using h
        simpa only [mul_zero] using (hPow.const_mul (2 * C_coeff * C_jet + 2 * C_rem)).const_mul MW
      filter_upwards [hMainBd, hb5κ.eventually (gt_mem_nhds hε)] with n hn hLim p hp
      rw [Real.dist_eq, zero_sub, abs_neg]
      exact (hn p hp).trans_lt hLim
    have hRatTend : TendstoUniformlyOn
        (fun n p => histH1 hKinit hU (Jsub.Y n) T₀ p.1 / boxH hKinit hU (Jsub.Y n) T₀ p - 1)
        (fun _ => 0) atTop Kbox := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hLim : Tendsto (fun n => 2 * heightRelConst T₀ C * bStar hKinit hU (Jsub.Y n) * Rx) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul] using
          ((Jsub.hbTend.const_mul (2 * heightRelConst T₀ C)).mul_const Rx)
      filter_upwards [eventually_ge_atTop N₀, hLim.eventually (gt_mem_nhds hε)] with n hn hB p hp
      have hTailX : heightRelConst T₀ C * bStar hKinit hU (Jsub.Y n) * Rx ≤ 1 / 2 := by
        have h1 : 0 ≤ heightRelConst T₀ C * bStar hKinit hU (Jsub.Y n) :=
          mul_nonneg (heightRelConst_pos T₀ C).le (bStar_pos hKinit hU (Jsub.Y n)).le
        exact (mul_le_mul_of_nonneg_left (by linarith only [(dmax_pos C).le] : Rx ≤ Rw) h1).trans
          (hEvGood n hn).1
      have hRat := histH_tail_ratio_bounds hKinit hU (Jsub.Y n) hT₀ hRx.le hTailX p.1 (abs_le.mpr hp.2)
      rw [Real.dist_eq, zero_sub, abs_neg]
      exact hRat.2.2.trans_lt ((mul_le_mul_of_nonneg_left (abs_le.mpr hp.2)
        (mul_nonneg (mul_nonneg (by norm_num) (heightRelConst_pos T₀ C).le)
          (bStar_pos hKinit hU (Jsub.Y n)).le)).trans_lt hB)
    have hRatFreezAdj : TendstoUniformlyOn (fun n p =>
        histPrefactor hKinit hU (Jsub.Y n) T₀ p.1 *
          ((histH1 hKinit hU (Jsub.Y n) T₀ p.1 / boxH hKinit hU (Jsub.Y n) T₀ p) *
            (freezErr n p / bStar hKinit hU (Jsub.Y n) ^ kappa) +
          ((histH1 hKinit hU (Jsub.Y n) T₀ p.1 / boxH hKinit hU (Jsub.Y n) T₀ p - 1) *
            Lemma01PairFrameConvolution.frameConvolution
              (tension 1 1 (Jsub.Y n).S.h (Jsub.Y n).S.u (Jsub.Y n).S.π
                (physTime hKinit hU (Jsub.Y n) T₀ p.1) / boxH hKinit hU (Jsub.Y n) T₀ p)
              (boxDiff hKinit hU (Jsub.Y n) T₀ p) +
            (Lemma01PairFrameConvolution.frameConvolution
              (tension 1 1 (Jsub.Y n).S.h (Jsub.Y n).S.u (Jsub.Y n).S.π
                (physTime hKinit hU (Jsub.Y n) T₀ p.1) / boxH hKinit hU (Jsub.Y n) T₀ p)
              (boxDiff hKinit hU (Jsub.Y n) T₀ p) -
              Lemma01PairFrameConvolution.frameConvolution
                (W.weak.θ₀Seq n p.1) (boxDiff hKinit hU (Jsub.Y n) T₀ p)))))
        (fun _ => 0) atTop Kbox := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      let η := ε / (3 * (MW + 1) * (2 + 4 * Mconv + 1) + 1)
      have hη : 0 < η := by positivity
      filter_upwards [eventually_ge_atTop N₀, hEvPreBd,
        (Metric.tendstoUniformlyOn_iff.mp hFreezLim) η hη,
        (Metric.tendstoUniformlyOn_iff.mp hRatTend) (min η (1 / 2)) (lt_min hη (by norm_num))]
        with n hn hPreN hFrN hRtN p hp
      have hG := (hEvGood n hn).2.2 p hp
      have hTauPhys := physTime_mem_tEnd hKinit hU (Jsub.Y n) hT₀ p.1
      let θx := tension 1 1 (Jsub.Y n).S.h (Jsub.Y n).S.u (Jsub.Y n).S.π
        (physTime hKinit hU (Jsub.Y n) T₀ p.1) / boxH hKinit hU (Jsub.Y n) T₀ p
      have hθxMem : θx ∈ Icc (0 : ℝ) (3 / 2) := by
        have hr := (Jsub.Y n).S.tension_ratio (physTime hKinit hU (Jsub.Y n) T₀ p.1) hTauPhys
          (rescaledLabel hKinit hU (Jsub.Y n) p.2)
        change 0 < θx ∧ θx < 3 / 2 at hr
        exact ⟨hr.1.le, hr.2.le⟩
      have hAng0 : Integrable (fun w => Lemma01PairKernelSymbol.angularKernel 0 w * boxDiff hKinit hU (Jsub.Y n) T₀ p w) :=
        Lemma01PairFrameConvolution.angularKernel_integrable_mul ⟨le_rfl, by norm_num⟩ hM hG.2.2.2.1
          hG.2.2.2.2.1 hG.2.2.2.2.2.1 hG.2.2.2.2.2.2
      have hAng1 : Integrable (fun w => Lemma01PairKernelSymbol.angularKernel 1 w * boxDiff hKinit hU (Jsub.Y n) T₀ p w) :=
        Lemma01PairFrameConvolution.angularKernel_integrable_mul ⟨zero_le_one, by norm_num⟩ hM hG.2.2.2.1
          hG.2.2.2.2.1 hG.2.2.2.2.2.1 hG.2.2.2.2.2.2
      have hFC0Bd : |Lemma01PairFrameConvolution.frameConvolution 0 (boxDiff hKinit hU (Jsub.Y n) T₀ p)| ≤ Mconv :=
        hConvBd ⟨le_rfl, by norm_num⟩ hG.2.2.2.1 hG.2.2.2.2.1 hG.2.2.2.2.2.1 hG.2.2.2.2.2.2
      have hFC1Bd : |Lemma01PairFrameConvolution.frameConvolution 1 (boxDiff hKinit hU (Jsub.Y n) T₀ p)| ≤ Mconv :=
        hConvBd ⟨zero_le_one, by norm_num⟩ hG.2.2.2.1 hG.2.2.2.2.1 hG.2.2.2.2.2.1 hG.2.2.2.2.2.2
      have hFCxBd : |Lemma01PairFrameConvolution.frameConvolution θx (boxDiff hKinit hU (Jsub.Y n) T₀ p)| ≤ Mconv :=
        hConvBd hθxMem hG.2.2.2.1 hG.2.2.2.2.1 hG.2.2.2.2.2.1 hG.2.2.2.2.2.2
      have hRt : |histH1 hKinit hU (Jsub.Y n) T₀ p.1 / boxH hKinit hU (Jsub.Y n) T₀ p - 1| < min η (1 / 2) := by
        simpa only [Real.dist_eq, zero_sub, abs_neg] using hRtN p hp
      have hRtLe : |histH1 hKinit hU (Jsub.Y n) T₀ p.1 / boxH hKinit hU (Jsub.Y n) T₀ p| ≤ 2 := by
        have hTri := abs_add_le (1 : ℝ) (histH1 hKinit hU (Jsub.Y n) T₀ p.1 / boxH hKinit hU (Jsub.Y n) T₀ p - 1)
        rw [add_sub_cancel, abs_one] at hTri
        linarith only [hTri, hRt.trans_le (min_le_right _ _)]
      have hFr : |freezErr n p / bStar hKinit hU (Jsub.Y n) ^ kappa| < η := by
        simpa only [Real.dist_eq, zero_sub, abs_neg] using hFrN p hp
      have hθ₀Eq := W.weak.hθ₀Seq_eq n p.1
      have hθxDiff : |θx - W.weak.θ₀Seq n p.1| ≤ (3 / 2 : ℝ) *
          |histH1 hKinit hU (Jsub.Y n) T₀ p.1 / boxH hKinit hU (Jsub.Y n) T₀ p - 1| := by
        have h0Pos : 0 ≤ W.weak.θ₀Seq n p.1 := (W.weak.hθBounds n p.1).1
        have h0Le : W.weak.θ₀Seq n p.1 ≤ 3 / 2 := (W.weak.hθBounds n p.1).2
        have hH1ne : histH1 hKinit hU (W.Jsub.Y n) T₀ p.1 ≠ 0 :=
          (rawHeight_pos (W.Jsub.Y n).S hTauPhys (uStar hKinit hU (W.Jsub.Y n))).ne'
        have hHxne : boxH hKinit hU (W.Jsub.Y n) T₀ p ≠ 0 := (boxH_pos hKinit hU (Jsub.Y n) hT₀ p).ne'
        have hEq : θx - W.weak.θ₀Seq n p.1 = W.weak.θ₀Seq n p.1 *
            (histH1 hKinit hU (Jsub.Y n) T₀ p.1 / boxH hKinit hU (Jsub.Y n) T₀ p - 1) := by
          dsimp only [θx, Jsub]
          rw [hθ₀Eq]
          field_simp [hH1ne, hHxne]
        rw [hEq, abs_mul, abs_of_nonneg h0Pos]
        exact mul_le_mul_of_nonneg_right h0Le (abs_nonneg _)
      have hFCdiff : |Lemma01PairFrameConvolution.frameConvolution θx (boxDiff hKinit hU (Jsub.Y n) T₀ p) -
            Lemma01PairFrameConvolution.frameConvolution (W.weak.θ₀Seq n p.1) (boxDiff hKinit hU (Jsub.Y n) T₀ p)| ≤
          3 * Mconv * |histH1 hKinit hU (Jsub.Y n) T₀ p.1 / boxH hKinit hU (Jsub.Y n) T₀ p - 1| := by
        rw [Lemma01PairFrameConvolution.frameConvolution_affine θx _ hAng0 hAng1,
          Lemma01PairFrameConvolution.frameConvolution_affine (W.weak.θ₀Seq n p.1) _ hAng0 hAng1]
        have hAlgFC :
            (Lemma01PairFrameConvolution.frameConvolution 0 (boxDiff hKinit hU (Jsub.Y n) T₀ p) +
                θx * (Lemma01PairFrameConvolution.frameConvolution 1 (boxDiff hKinit hU (Jsub.Y n) T₀ p) -
                  Lemma01PairFrameConvolution.frameConvolution 0 (boxDiff hKinit hU (Jsub.Y n) T₀ p))) -
              (Lemma01PairFrameConvolution.frameConvolution 0 (boxDiff hKinit hU (Jsub.Y n) T₀ p) +
                W.weak.θ₀Seq n p.1 * (Lemma01PairFrameConvolution.frameConvolution 1 (boxDiff hKinit hU (Jsub.Y n) T₀ p) -
                  Lemma01PairFrameConvolution.frameConvolution 0 (boxDiff hKinit hU (Jsub.Y n) T₀ p))) =
            (θx - W.weak.θ₀Seq n p.1) *
              (Lemma01PairFrameConvolution.frameConvolution 1 (boxDiff hKinit hU (Jsub.Y n) T₀ p) -
                Lemma01PairFrameConvolution.frameConvolution 0 (boxDiff hKinit hU (Jsub.Y n) T₀ p)) := by ring
        rw [hAlgFC, abs_mul]
        have h10 : |Lemma01PairFrameConvolution.frameConvolution 1 (boxDiff hKinit hU (Jsub.Y n) T₀ p) -
            Lemma01PairFrameConvolution.frameConvolution 0 (boxDiff hKinit hU (Jsub.Y n) T₀ p)| ≤ 2 * Mconv :=
          (abs_sub _ _).trans ((add_le_add hFC1Bd hFC0Bd).trans_eq (by ring))
        exact (mul_le_mul hθxDiff h10 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      rw [Real.dist_eq, zero_sub, abs_neg, abs_mul]
      have hT1 : |(histH1 hKinit hU (Jsub.Y n) T₀ p.1 / boxH hKinit hU (Jsub.Y n) T₀ p) *
          (freezErr n p / bStar hKinit hU (Jsub.Y n) ^ kappa)| ≤ 2 * η := by
        rw [abs_mul]; exact mul_le_mul hRtLe hFr.le (abs_nonneg _) (by norm_num)
      have hT2 : |(histH1 hKinit hU (Jsub.Y n) T₀ p.1 / boxH hKinit hU (Jsub.Y n) T₀ p - 1) *
          Lemma01PairFrameConvolution.frameConvolution θx (boxDiff hKinit hU (Jsub.Y n) T₀ p)| ≤ η * Mconv := by
        rw [abs_mul]; exact mul_le_mul (hRt.le.trans (min_le_left _ _)) hFCxBd (abs_nonneg _) hη.le
      have hT3 : |Lemma01PairFrameConvolution.frameConvolution θx (boxDiff hKinit hU (Jsub.Y n) T₀ p) -
          Lemma01PairFrameConvolution.frameConvolution (W.weak.θ₀Seq n p.1) (boxDiff hKinit hU (Jsub.Y n) T₀ p)| ≤
          3 * Mconv * η :=
        hFCdiff.trans (mul_le_mul_of_nonneg_left (hRt.le.trans (min_le_left _ _)) (by positivity))
      have hSum : |(histH1 hKinit hU (Jsub.Y n) T₀ p.1 / boxH hKinit hU (Jsub.Y n) T₀ p) *
            (freezErr n p / bStar hKinit hU (Jsub.Y n) ^ kappa) +
          ((histH1 hKinit hU (Jsub.Y n) T₀ p.1 / boxH hKinit hU (Jsub.Y n) T₀ p - 1) *
            Lemma01PairFrameConvolution.frameConvolution θx (boxDiff hKinit hU (Jsub.Y n) T₀ p) +
            (Lemma01PairFrameConvolution.frameConvolution θx (boxDiff hKinit hU (Jsub.Y n) T₀ p) -
              Lemma01PairFrameConvolution.frameConvolution (W.weak.θ₀Seq n p.1) (boxDiff hKinit hU (Jsub.Y n) T₀ p)))| ≤
          (2 + 4 * Mconv) * η := by
        exact (abs_add_le _ _).trans ((add_le_add hT1 ((abs_add_le _ _).trans (add_le_add hT2 hT3))).trans_eq (by ring))
      calc
        |histPrefactor hKinit hU (Jsub.Y n) T₀ p.1| * _ ≤ MW * ((2 + 4 * Mconv) * η) :=
          mul_le_mul (hPreN p hp) hSum (abs_nonneg _) hMW
        _ < ε := by
          dsimp only [η]
          have hDen : 0 < 3 * (MW + 1) * (2 + 4 * Mconv + 1) + 1 := by positivity
          calc
            MW * ((2 + 4 * Mconv) * (ε / (3 * (MW + 1) * (2 + 4 * Mconv + 1) + 1)))
              = (MW * (2 + 4 * Mconv) / (3 * (MW + 1) * (2 + 4 * Mconv + 1) + 1)) * ε := by ring
            _ < 1 * ε := by
                refine mul_lt_mul_of_pos_right ((div_lt_one hDen).mpr ?_) hε
                nlinarith only [hMW, hMconv]
            _ = ε := one_mul ε
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hCoeffRemTend) (ε / 2) (half_pos hε),
      (Metric.tendstoUniformlyOn_iff.mp hRatFreezAdj) (ε / 2) (half_pos hε)] with n h1 h2 p hp
    have ha := h1 p hp
    have hb := h2 p hp
    rw [Real.dist_eq, zero_sub, abs_neg] at ha hb ⊢
    calc
      |E n p| = |(E n p - _) + _| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add ha hb
      _ = ε := add_halves ε
  have hLimitId : ∀ p ∈ Kbox, ∀ θ ∈ Icc (0 : ℝ) (3 / 2),
      (F₀Lim p : ℂ) + θ • (F₁Lim p : ℂ) =
        Lemma01PairKernelWeakTest.frozenConvolution θ (Jsub.rLimit p.1)
          (fun y => (Jsub.v (p.1, y) : ℂ)) p.2 := by
    intro p hp θ hθ
    have hL := hLimBds p hp
    have hAng0 : Integrable (fun w => Lemma01PairKernelSymbol.angularKernel 0 w * limDiff Jsub p w) :=
      Lemma01PairFrameConvolution.angularKernel_integrable_mul ⟨le_rfl, by norm_num⟩ hM hL.1
        hL.2.1 hL.2.2.1 hL.2.2.2
    have hAng1 : Integrable (fun w => Lemma01PairKernelSymbol.angularKernel 1 w * limDiff Jsub p w) :=
      Lemma01PairFrameConvolution.angularKernel_integrable_mul ⟨zero_le_one, by norm_num⟩ hM hL.1
        hL.2.1 hL.2.2.1 hL.2.2.2
    have hComb : F₀Lim p + θ * F₁Lim p =
        Jsub.W p.1 * Lemma01PairFrameConvolution.frameConvolution θ (limDiff Jsub p) := by
      dsimp only [F₀Lim, F₁Lim]
      rw [Lemma01PairFrameConvolution.frameConvolution_affine θ (limDiff Jsub p) hAng0 hAng1]
      ring
    have hIncr := Lemma01PairFrameConvolution.frameConvolution_eq_frozenConvolution_increment
      θ (Jsub.rLimit p.1) p.2 Jsub.D (fun y => Jsub.F (p.1, y))
    have hCast : (F₀Lim p : ℂ) + θ • (F₁Lim p : ℂ) = ((F₀Lim p + θ * F₁Lim p : ℝ) : ℂ) := by
      rw [Complex.real_smul]
      push_cast
      ring
    rw [hCast, hComb, Complex.ofReal_mul]
    have hFC_eq : (Lemma01PairFrameConvolution.frameConvolution θ (limDiff Jsub p) : ℂ) =
        Lemma01PairKernelWeakTest.frozenConvolution θ (Jsub.rLimit p.1)
          (fun y => ((Jsub.F (p.1, y) - Jsub.F (p.1, y + Jsub.D) : ℝ) : ℂ)) p.2 := by
      unfold limDiff
      exact hIncr
    rw [hFC_eq]
    unfold Lemma01PairKernelWeakTest.frozenConvolution
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have hvEq : ∀ y : ℝ, (Jsub.v (p.1, y) : ℂ) = (Jsub.W p.1 : ℂ) * ((Jsub.F (p.1, y) - Jsub.F (p.1, y + Jsub.D) : ℝ) : ℂ) :=
      fun y => by rw [Jsub.hv_def]; push_cast; rfl
    simp only [Lemma01PairKernelWeakTest.symmetricIncrement, hvEq]
    ring
  exact ⟨F₀, F₁, E, F₀Lim, F₁Lim, hEvParts, hF0LimCont, hF1LimCont, hF0LimTend, hF1LimTend, hE_unif, hLimitId⟩

private theorem integrable_smul_boxPairing {sLim t₁ t₂ Rx : ℝ}
    (ht₁₂ : t₁ ≤ t₂) (hRx : 0 < Rx)
    {φ₀ : ℝ → ℝ} (hφ₀Cont : Continuous φ₀) (hφ₀Supp : ∀ t ∉ Ioo t₁ t₂, φ₀ t = 0)
    {g : ℝ → ℂ} (hg : Continuous g) (hgSupp : tsupport g ⊆ Icc (-Rx) Rx)
    {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H (Icc t₁ t₂ ×ˢ Icc (-Rx) Rx)) :
    Integrable (fun t => φ₀ t • ∫ x, (H (t, x) : ℂ) * g x) (volume.restrict (Ioo sLim 0)) ∧
    ∃ M : ℝ, ∀ t, ‖φ₀ t • ∫ x, (H (t, x) : ℂ) * g x‖ ≤ M := by
  have hgZero : ∀ x ∉ Icc (-Rx) Rx, g x = 0 := fun x hx =>
    Function.notMem_support.mp (fun h => hx (hgSupp (subset_tsupport g h)))
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc t₁ t₂) hφ₀Cont.continuousOn
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-Rx) Rx) hg.continuousOn
  obtain ⟨MH, hMH⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hH
  have hMφ_pos : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ t₁ ⟨le_rfl, ht₁₂⟩)
  have hMg_pos : 0 ≤ Mg := (norm_nonneg _).trans (hMg 0 ⟨by linarith, hRx.le⟩)
  have hMH_pos : 0 ≤ MH := (norm_nonneg _).trans (hMH (t₁, 0) ⟨⟨le_rfl, ht₁₂⟩, ⟨by linarith, hRx.le⟩⟩)
  have hPairCont : ContinuousOn (fun t => ∫ x, (H (t, x) : ℂ) * g x) (Icc t₁ t₂) := by
    have hEq : (fun t => ∫ x, (H (t, x) : ℂ) * g x) =
        fun t => ∫ x in Icc (-Rx) Rx, (H (t, x) : ℂ) * g x := by
      funext t
      exact (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hgZero x hx, mul_zero]).symm
    rw [hEq]
    refine MeasureTheory.continuousOn_of_dominated (μ := volume.restrict (Icc (-Rx) Rx))
      (bound := fun _ => MH * Mg) ?_ ?_
      (integrableOn_const (μ := volume) (hs := isCompact_Icc.measure_lt_top.ne)) ?_
    · intro t ht
      exact ((Complex.continuous_ofReal.comp_continuousOn
        (hH.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
          (fun x hx => ⟨ht, hx⟩))).mul hg.continuousOn).aestronglyMeasurable measurableSet_Icc
    · intro t ht
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (hMH (t, x) ⟨ht, hx⟩) (hMg x hx) (norm_nonneg _) hMH_pos
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact (Complex.continuous_ofReal.comp_continuousOn
        (hH.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
          (fun t ht => ⟨ht, hx⟩))).mul continuousOn_const
  have hFnCont : ContinuousOn (fun t => φ₀ t • ∫ x, (H (t, x) : ℂ) * g x) (Icc t₁ t₂) :=
    hφ₀Cont.continuousOn.smul hPairCont
  have hSupp : Function.support (fun t => φ₀ t • ∫ x, (H (t, x) : ℂ) * g x) ⊆ Icc t₁ t₂ := fun t ht => by
    by_contra ht'
    exact ht (by dsimp only; rw [hφ₀Supp t (fun h => ht' ⟨h.1.le, h.2.le⟩), zero_smul])
  have hIntGlob : Integrable (fun t => φ₀ t • ∫ x, (H (t, x) : ℂ) * g x) volume :=
    (integrableOn_iff_integrable_of_support_subset hSupp).mp (hFnCont.integrableOn_compact isCompact_Icc)
  refine ⟨hIntGlob.restrict, Mφ * (MH * Mg * (2 * Rx)), fun t => ?_⟩
  by_cases ht : t ∈ Icc t₁ t₂
  · have hCOn : ContinuousOn (fun x => (H (t, x) : ℂ) * g x) (Icc (-Rx) Rx) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (hH.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
          (fun x hx => ⟨ht, hx⟩))).mul hg.continuousOn
    have hIntX : Integrable (fun x => (H (t, x) : ℂ) * g x) volume :=
      (integrableOn_iff_integrable_of_support_subset (fun x hx => by
        by_contra hx'; exact hx (by dsimp only [Function.mem_support]; rw [hgZero x hx', mul_zero]))).mp
        (hCOn.integrableOn_compact isCompact_Icc)
    have hRest : (∫ x, (H (t, x) : ℂ) * g x) = ∫ x in Icc (-Rx) Rx, (H (t, x) : ℂ) * g x :=
      (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hgZero x hx, mul_zero]).symm
    have hNormX : ‖∫ x, (H (t, x) : ℂ) * g x‖ ≤ MH * Mg * (2 * Rx) := by
      rw [hRest]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      have hBd : ∀ x ∈ Icc (-Rx) Rx, ‖(H (t, x) : ℂ) * g x‖ ≤ MH * Mg := fun x hx => by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (hMH (t, x) ⟨ht, hx⟩) (hMg x hx) (norm_nonneg _) hMH_pos
      refine (MeasureTheory.setIntegral_mono_on hIntX.norm.integrableOn
        (integrableOn_const (μ := volume) (hs := isCompact_Icc.measure_lt_top.ne))
        measurableSet_Icc hBd).trans ?_
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith only [hRx])]
      have hLen : Rx - -Rx = 2 * Rx := by ring
      rw [hLen]
      exact le_of_eq (by ring)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hMφ t ht) hNormX (norm_nonneg _) hMφ_pos
  · have hZero : φ₀ t = 0 := hφ₀Supp t (fun h => ht ⟨h.1.le, h.2.le⟩)
    rw [hZero, zero_smul, norm_zero]
    positivity

private theorem limiting_adjointTestIdentity {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants} {T₀ : ℝ}
    {hKinit : 0 ≤ Kinit} {hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j} (hT₀ : 0 < T₀)
    {J : FirstContactLimitPackage Kinit U C T₀ hKinit hU}
    (W : WeakSubseqPackage hKinit hU J)
    {CD' M₂ pstar CD ε₀D : ℝ} (hCD' : 1 ≤ CD') (hM₂ : 1 ≤ M₂) (hpstar : 0 ≤ pstar)
    (hCD : 0 < CD) (hε₀D : 0 < ε₀D)
    (hD2Conc : ∀ {L : ℝ} [Fact (0 < L)] (S : AppF.Lemma03Statement.Slice L) (Z : ℝ → ℝ) {ε : ℝ},
      0 < ε → ε ≤ ε₀D →
      AppD.Lemma02Statement.SliceHypotheses S alpha omega kappa 1 C.C₄ C.C₅ C.Cσ ε Z →
      AppD.Lemma02Statement.Conclusion S Z alpha CD' M₂ pstar CD ε C.Cσ omega)
    (g : 𝓢(ℝ, ℂ)) (hgSupp : HasCompactSupport (g : ℝ → ℂ)) :
    Lemma01PairCompactTestExtension.AdjointTestIdentity
      (fun p => (W.Jsub.v p : ℂ)) W.Jsub.rLimit W.weak.θLim W.weak.cLim W.Jsub.s₀ 0 g := by
  intro ψ hψ hψComp hψSupp
  let Jsub := W.Jsub
  by_cases hNe : (tsupport ψ).Nonempty
  · obtain ⟨Rg, hRg⟩ := hgSupp.isBounded.subset_closedBall (0 : ℝ)
    let Rx : ℝ := max Rg 1
    have hRx : 0 < Rx := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hgIcc : tsupport (g : ℝ → ℂ) ⊆ Icc (-Rx) Rx := fun x hx => by
      have hd : |x| ≤ Rg := by
        simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hRg hx
      exact abs_le.mp (hd.trans (le_max_left _ _))
    have hgZero : ∀ x ∉ Icc (-Rx) Rx, g x = 0 := fun x hx =>
      Function.notMem_support.mp (fun h => hx (hgIcc (subset_tsupport (g : ℝ → ℂ) h)))
    let tLo := sInf (tsupport ψ)
    let tHi := sSup (tsupport ψ)
    have htLoMem : tLo ∈ Ioo Jsub.s₀ 0 := hψSupp (hψComp.sInf_mem hNe)
    have htHiMem : tHi ∈ Ioo Jsub.s₀ 0 := hψSupp (hψComp.sSup_mem hNe)
    have htLoHi : tLo ≤ tHi := by
      obtain ⟨u, hu⟩ := hNe
      exact (csInf_le hψComp.bddBelow hu).trans (le_csSup hψComp.bddAbove hu)
    let t₁ := (Jsub.s₀ + tLo) / 2
    let t₂ := tHi / 2
    have ht₁Lo : t₁ < tLo := by dsimp only [t₁]; linarith only [htLoMem.1]
    have ht₂Hi : tHi < t₂ := by dsimp only [t₂]; linarith only [htHiMem.2]
    have ht₁₂ : t₁ ≤ t₂ := ((ht₁Lo.trans_le htLoHi).trans ht₂Hi).le
    have hIcc : Icc t₁ t₂ ⊆ Ioo Jsub.s₀ 0 := fun t ht =>
      ⟨by dsimp only [t₁] at ht; linarith only [ht.1, htLoMem.1],
       by dsimp only [t₂] at ht; linarith only [ht.2, htHiMem.2]⟩
    have hψIoo : tsupport ψ ⊆ Ioo t₁ t₂ := fun u hu =>
      ⟨ht₁Lo.trans_le (csInf_le hψComp.bddBelow hu), (le_csSup hψComp.bddAbove hu).trans_lt ht₂Hi⟩
    have hEpsLe : ∀ᶠ n in atTop, (Jsub.Y n).S.ε ≤ ε₀D :=
      (Jsub.hEps.eventually (gt_mem_nhds hε₀D)).mono fun _ h => h.le
    obtain ⟨F₀, F₁, E, F₀Lim, F₁Lim, hEvParts, hF0LimCont, hF1LimCont, hF0LimTend, hF1LimTend, hE_unif, hLimitId⟩ :=
      pairFrameLimits_on_box hT₀ W hCD' hM₂ hpstar hCD hε₀D hEpsLe hD2Conc ht₁₂ hIcc hRx
    obtain ⟨N₁, hEvN⟩ := eventually_atTop.mp hEvParts
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    have hDerivCont : Continuous (deriv ψ) := hψ1.continuous_deriv le_rfl
    have hψZero : ∀ t ∉ Ioo t₁ t₂, ψ t = 0 ∧ deriv ψ t = 0 := by
      intro t ht
      have htNot : t ∉ tsupport ψ := fun h => ht (hψIoo h)
      refine ⟨Function.notMem_support.mp (fun h => htNot (subset_tsupport ψ h)), ?_⟩
      have hEv : ψ =ᶠ[𝓝 t] 0 := eventually_nhds_iff.mpr
        ⟨(tsupport ψ)ᶜ, fun u hu => Function.notMem_support.mp (fun h => hu (subset_tsupport ψ h)),
          isOpen_compl_iff.mpr (isClosed_tsupport ψ), htNot⟩
      exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEv).deriv
    let Kbox := Icc t₁ t₂ ×ˢ Icc (-Rx) Rx
    have hKbox : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
    let μ := volume.restrict (Ioo Jsub.s₀ 0)
    let vTime (k : ℕ) (t : ℝ) : ℂ :=
      deriv ψ t • ∫ x, (histV hKinit hU (Jsub.Y (k + N₁)) T₀ (t, x) : ℂ) * g x
    let vReaction (k : ℕ) (t : ℝ) : ℂ :=
      ψ t • ∫ x, (histV hKinit hU (Jsub.Y (k + N₁)) T₀ (t, x) : ℂ) * g x
    let basisZero (k : ℕ) (t : ℝ) : ℂ := ψ t • ∫ x, (F₀ (k + N₁) (t, x) : ℂ) * g x
    let basisDifference (k : ℕ) (t : ℝ) : ℂ := ψ t • ∫ x, (F₁ (k + N₁) (t, x) : ℂ) * g x
    let errSeq (k : ℕ) (t : ℝ) : ℂ := ψ t • ∫ x, (E (k + N₁) (t, x) : ℂ) * g x
    let VTime (t : ℝ) : ℂ := deriv ψ t • ∫ x, (Jsub.v (t, x) : ℂ) * g x
    let VReaction (t : ℝ) : ℂ := ψ t • ∫ x, (Jsub.v (t, x) : ℂ) * g x
    let BZero (t : ℝ) : ℂ := ψ t • ∫ x, (F₀Lim (t, x) : ℂ) * g x
    let BDifference (t : ℝ) : ℂ := ψ t • ∫ x, (F₁Lim (t, x) : ℂ) * g x
    have hVTimeP := integrable_smul_boxPairing (sLim := Jsub.s₀) ht₁₂ hRx hDerivCont
      (fun t ht => (hψZero t ht).2) g.continuous hgIcc Jsub.hvCont.continuousOn
    have hVReactionP := integrable_smul_boxPairing (sLim := Jsub.s₀) ht₁₂ hRx hψ1.continuous
      (fun t ht => (hψZero t ht).1) g.continuous hgIcc Jsub.hvCont.continuousOn
    have hBZeroP := integrable_smul_boxPairing (sLim := Jsub.s₀) ht₁₂ hRx hψ1.continuous
      (fun t ht => (hψZero t ht).1) g.continuous hgIcc hF0LimCont
    have hBDiffP := integrable_smul_boxPairing (sLim := Jsub.s₀) ht₁₂ hRx hψ1.continuous
      (fun t ht => (hψZero t ht).1) g.continuous hgIcc hF1LimCont
    have hTime (k : ℕ) : Integrable (vTime k) μ :=
      (integrable_smul_boxPairing (sLim := Jsub.s₀) ht₁₂ hRx hDerivCont
        (fun t ht => (hψZero t ht).2) g.continuous hgIcc
        (histV_continuous hKinit hU (Jsub.Y (k + N₁)) hT₀).continuousOn).1
    have hReaction (k : ℕ) : Integrable (vReaction k) μ :=
      (integrable_smul_boxPairing (sLim := Jsub.s₀) ht₁₂ hRx hψ1.continuous
        (fun t ht => (hψZero t ht).1) g.continuous hgIcc
        (histV_continuous hKinit hU (Jsub.Y (k + N₁)) hT₀).continuousOn).1
    have hZero (k : ℕ) : Integrable (basisZero k) μ :=
      (integrable_smul_boxPairing (sLim := Jsub.s₀) ht₁₂ hRx hψ1.continuous
        (fun t ht => (hψZero t ht).1) g.continuous hgIcc (hEvN (k + N₁) (by omega)).1).1
    have hDiff (k : ℕ) : Integrable (basisDifference k) μ :=
      (integrable_smul_boxPairing (sLim := Jsub.s₀) ht₁₂ hRx hψ1.continuous
        (fun t ht => (hψZero t ht).1) g.continuous hgIcc (hEvN (k + N₁) (by omega)).2.1).1
    have hcV : Integrable (fun t => W.weak.cLim t • VReaction t) μ :=
      (hVReactionP.1.norm.const_mul 200).mono'
        (W.weak.hcLimMeas.aestronglyMeasurable.smul hVReactionP.1.aestronglyMeasurable)
        (Eventually.of_forall fun t => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            (abs_le.mpr ⟨(W.weak.hcLimBounds t).1, (W.weak.hcLimBounds t).2.trans (by norm_num)⟩)
            (norm_nonneg _))
    have hθD : Integrable (fun t => W.weak.θLim t • BDifference t) μ :=
      (hBDiffP.1.norm.const_mul 200).mono'
        (W.weak.hθLimMeas.aestronglyMeasurable.smul hBDiffP.1.aestronglyMeasurable)
        (Eventually.of_forall fun t => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            (abs_le.mpr ⟨by linarith only [(W.weak.hθLimBounds t).1],
              (W.weak.hθLimBounds t).2.trans (by norm_num)⟩)
            (norm_nonneg _))
    have hVUnif : TendstoUniformlyOn (fun n => histV hKinit hU (Jsub.Y n) T₀) Jsub.v atTop Kbox :=
      tendstoUniformlyOn_of_locally_compact hKbox Jsub.hvTend
    have hTimeLimit : Tendsto (fun k => ∫ t, ‖vTime k t - VTime t‖ ∂μ) atTop (𝓝 0) :=
      (tendsto_integralNorm_of_tendstoUniformlyOn ht₁₂ hIcc hRx hDerivCont
        (fun t ht => (hψZero t ht).2) g.continuous hgIcc
        (Eventually.of_forall fun n => (histV_continuous hKinit hU (Jsub.Y n) hT₀).continuousOn)
        Jsub.hvCont.continuousOn hVUnif).comp (tendsto_add_atTop_nat N₁)
    have hReactionLimit : Tendsto (fun k => ∫ t, ‖vReaction k t - VReaction t‖ ∂μ) atTop (𝓝 0) :=
      (tendsto_integralNorm_of_tendstoUniformlyOn ht₁₂ hIcc hRx hψ1.continuous
        (fun t ht => (hψZero t ht).1) g.continuous hgIcc
        (Eventually.of_forall fun n => (histV_continuous hKinit hU (Jsub.Y n) hT₀).continuousOn)
        Jsub.hvCont.continuousOn hVUnif).comp (tendsto_add_atTop_nat N₁)
    have hZeroLimit : Tendsto (fun k => ∫ t, ‖basisZero k t - BZero t‖ ∂μ) atTop (𝓝 0) :=
      (tendsto_integralNorm_of_tendstoUniformlyOn ht₁₂ hIcc hRx hψ1.continuous
        (fun t ht => (hψZero t ht).1) g.continuous hgIcc
        (hEvParts.mono fun _ h => h.1) hF0LimCont hF0LimTend).comp (tendsto_add_atTop_nat N₁)
    have hDiffLimit : Tendsto (fun k => ∫ t, ‖basisDifference k t - BDifference t‖ ∂μ) atTop (𝓝 0) :=
      (tendsto_integralNorm_of_tendstoUniformlyOn ht₁₂ hIcc hRx hψ1.continuous
        (fun t ht => (hψZero t ht).1) g.continuous hgIcc
        (hEvParts.mono fun _ h => h.2.1) hF1LimCont hF1LimTend).comp (tendsto_add_atTop_nat N₁)
    have hError : Tendsto (fun k => ∫ t, errSeq k t ∂μ) atTop (𝓝 0) := by
      have hNorm := (tendsto_integralNorm_of_tendstoUniformlyOn (HLim := fun _ => (0 : ℝ))
        ht₁₂ hIcc hRx hψ1.continuous (fun t ht => (hψZero t ht).1) g.continuous hgIcc
        (hEvParts.mono fun _ h => h.2.2.1) continuousOn_const hE_unif).comp (tendsto_add_atTop_nat N₁)
      have hNormSimp : Tendsto (fun k => ∫ t, ‖errSeq k t‖ ∂μ) atTop (𝓝 0) := by
        simpa only [Function.comp_def, errSeq, Complex.ofReal_zero, zero_mul, integral_zero,
          smul_zero, sub_zero] using hNorm
      exact squeeze_zero_norm (fun k => norm_integral_le_integral_norm _) hNormSimp
    have hTest : ∀ᶠ k in atTop, (∫ t, vTime k t ∂μ) =
        -((∫ t, W.weak.cSeq (k + N₁) t • vReaction k t ∂μ) +
          (∫ t, basisZero k t ∂μ) +
          (∫ t, W.weak.θ₀Seq (k + N₁) t • basisDifference k t ∂μ) +
          ∫ t, errSeq k t ∂μ) := by
      refine Eventually.of_forall fun k => ?_
      have hk := hEvN (k + N₁) (by omega)
      exact adjointIdentity_of_finite_step ht₁₂ hIcc hRx hψ hψIoo g.continuous hgIcc
        (B := 200) (histV_continuous hKinit hU (Jsub.Y (k + N₁)) hT₀)
        (W.weak.hcMeas (k + N₁))
        (fun t => abs_le.mpr ⟨(W.weak.hcBounds (k + N₁) t).1,
          (W.weak.hcBounds (k + N₁) t).2.trans (by norm_num)⟩)
        (W.weak.hθCont (k + N₁)) hk.1 hk.2.1 hk.2.2.1 hk.2.2.2
    have hLimId := Lemma01PairSpacetimeLimit.complexPairTest_identity_of_limits
      (μ := μ) (A := 200)
      (fun k => (W.weak.hcMeas (k + N₁)).aestronglyMeasurable)
      (fun k => (W.weak.hθCont (k + N₁)).measurable.aestronglyMeasurable)
      (fun k => Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨(W.weak.hcBounds (k + N₁) t).1,
          (W.weak.hcBounds (k + N₁) t).2.trans (by norm_num)⟩)
      (fun k => Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith only [(W.weak.hθBounds (k + N₁) t).1],
          (W.weak.hθBounds (k + N₁) t).2.trans (by norm_num)⟩)
      hTime hVTimeP.1 hReaction hVReactionP.1 hZero hBZeroP.1 hDiff hBDiffP.1 hcV hθD
      hTimeLimit hReactionLimit hZeroLimit hDiffLimit
      (fun L => (W.weak.hcWeak VReaction hVReactionP.1.aestronglyMeasurable hVReactionP.2 L).comp
        (tendsto_add_atTop_nat N₁))
      (fun L => (W.weak.hθWeak BDifference hBDiffP.1.aestronglyMeasurable hBDiffP.2 L).comp
        (tendsto_add_atTop_nat N₁))
      hError hTest
    have hIntSlice : ∀ {H : ℝ × ℝ → ℝ}, ContinuousOn H Kbox → ∀ t ∈ Icc t₁ t₂,
        Integrable (fun x => (H (t, x) : ℂ) * g x) volume := fun {H} hH t ht => by
      have hCOn : ContinuousOn (fun x => (H (t, x) : ℂ) * g x) (Icc (-Rx) Rx) :=
        (Complex.continuous_ofReal.comp_continuousOn
          (hH.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
            (fun x hx => ⟨ht, hx⟩))).mul g.continuous.continuousOn
      exact (integrableOn_iff_integrable_of_support_subset (fun x hx => by
        by_contra hx'; exact hx (by dsimp only [Function.mem_support]; rw [hgZero x hx', mul_zero]))).mp
        (hCOn.integrableOn_compact isCompact_Icc)
    have hRhsEq : (∫ t in Ioo Jsub.s₀ 0, W.weak.cLim t • VReaction t) +
        (∫ t in Ioo Jsub.s₀ 0, BZero t) +
        ∫ t in Ioo Jsub.s₀ 0, W.weak.θLim t • BDifference t =
        ∫ u in Ioo Jsub.s₀ 0, ψ u •
          (W.weak.cLim u • Lemma01PairCompactTestExtension.spatialPairing (fun p => (Jsub.v p : ℂ)) g u +
            Lemma01PairCompactTestExtension.convolutionPairing (fun p => (Jsub.v p : ℂ)) Jsub.rLimit
              W.weak.θLim g u) := by
      have hSumB : (∫ t in Ioo Jsub.s₀ 0, BZero t) +
          ∫ t in Ioo Jsub.s₀ 0, W.weak.θLim t • BDifference t =
          ∫ t in Ioo Jsub.s₀ 0, (BZero t + W.weak.θLim t • BDifference t) :=
        (integral_add hBZeroP.1 hθD).symm
      have hSumAll : (∫ t in Ioo Jsub.s₀ 0, W.weak.cLim t • VReaction t) +
          ∫ t in Ioo Jsub.s₀ 0, (BZero t + W.weak.θLim t • BDifference t) =
          ∫ t in Ioo Jsub.s₀ 0, (W.weak.cLim t • VReaction t + (BZero t + W.weak.θLim t • BDifference t)) :=
        (integral_add hcV (hBZeroP.1.add hθD)).symm
      rw [add_assoc, hSumB, hSumAll]
      refine integral_congr_ae (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht => ?_)
      by_cases htIn : t ∈ Ioo t₁ t₂
      · have htIcc : t ∈ Icc t₁ t₂ := ⟨htIn.1.le, htIn.2.le⟩
        have hI0t := hIntSlice hF0LimCont t htIcc
        have hI1t := hIntSlice hF1LimCont t htIcc
        have hConvT : (∫ x, (F₀Lim (t, x) : ℂ) * g x) +
            W.weak.θLim t • ∫ x, (F₁Lim (t, x) : ℂ) * g x =
            Lemma01PairCompactTestExtension.convolutionPairing (fun p => (Jsub.v p : ℂ))
              Jsub.rLimit W.weak.θLim g t := by
          have hI1smul : Integrable (fun x => W.weak.θLim t • ((F₁Lim (t, x) : ℂ) * g x)) volume :=
            hI1t.smul (W.weak.θLim t)
          rw [← integral_smul, ← integral_add hI0t hI1smul]
          have hStep : (∫ x, (F₀Lim (t, x) : ℂ) * g x + W.weak.θLim t • ((F₁Lim (t, x) : ℂ) * g x)) =
              ∫ x, Lemma01PairKernelWeakTest.frozenConvolution (W.weak.θLim t) (Jsub.rLimit t)
                (fun y => (Jsub.v (t, y) : ℂ)) x * g x := by
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            dsimp only
            rw [← smul_mul_assoc, ← add_mul]
            by_cases hx : x ∈ Icc (-Rx) Rx
            · rw [hLimitId (t, x) ⟨htIcc, hx⟩ (W.weak.θLim t) (W.weak.hθLimBounds t)]
            · rw [hgZero x hx, mul_zero, mul_zero]
          rw [hStep]
          have hvEqFun : (fun y => (Jsub.v (t, y) : ℂ)) =
              fun y => ((Jsub.W t * (Jsub.F (t, y) - Jsub.F (t, y + Jsub.D)) : ℝ) : ℂ) := by
            funext y
            rw [Jsub.hv_def]
          have hf₁ : ∀ y : ℝ, HasDerivAt (fun y => (Jsub.v (t, y) : ℂ))
              ((Jsub.W t * (Jsub.F₁ (t, y) - Jsub.F₁ (t, y + Jsub.D)) : ℝ) : ℂ) y := fun y => by
            rw [hvEqFun]
            have hD1 := Jsub.hF_deriv t y
            have hD2 := (Jsub.hF_deriv t (y + Jsub.D)).comp y ((hasDerivAt_id' y).add_const Jsub.D)
            have hR : HasDerivAt (fun z => Jsub.W t * (Jsub.F (t, z) - Jsub.F (t, z + Jsub.D)))
                (Jsub.W t * (Jsub.F₁ (t, y) - Jsub.F₁ (t, y + Jsub.D))) y :=
              ((hD1.sub hD2).const_mul (Jsub.W t)).congr_deriv (by simp only [mul_one])
            exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hR
          have hf₂ : ∀ y : ℝ, HasDerivAt
              (fun y => ((Jsub.W t * (Jsub.F₁ (t, y) - Jsub.F₁ (t, y + Jsub.D)) : ℝ) : ℂ))
              ((Jsub.W t * (Jsub.F₂ (t, y) - Jsub.F₂ (t, y + Jsub.D)) : ℝ) : ℂ) y := fun y => by
            have hD1 := Jsub.hF₁_deriv t y
            have hD2 := (Jsub.hF₁_deriv t (y + Jsub.D)).comp y ((hasDerivAt_id' y).add_const Jsub.D)
            have hR : HasDerivAt (fun z => Jsub.W t * (Jsub.F₁ (t, z) - Jsub.F₁ (t, z + Jsub.D)))
                (Jsub.W t * (Jsub.F₂ (t, y) - Jsub.F₂ (t, y + Jsub.D))) y :=
              ((hD1.sub hD2).const_mul (Jsub.W t)).congr_deriv (by simp only [mul_one])
            exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hR
          have hf₂c : Continuous
              (fun y => ((Jsub.W t * (Jsub.F₂ (t, y) - Jsub.F₂ (t, y + Jsub.D)) : ℝ) : ℂ)) := by
            have h1 : Continuous (fun y => Jsub.F₂ (t, y)) :=
              Jsub.hF₂Cont.comp ((continuous_const (y := t)).prodMk continuous_id)
            have h2 : Continuous (fun y => Jsub.F₂ (t, y + Jsub.D)) :=
              h1.comp (continuous_id.add continuous_const)
            exact Complex.continuous_ofReal.comp ((continuous_const (y := Jsub.W t)).mul (h1.sub h2))
          have hfB : ∀ y : ℝ, ‖(Jsub.v (t, y) : ℂ)‖ ≤ contactLevel Kinit U := fun y => by
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact Jsub.hvBound t ⟨ht.1.le, ht.2.le⟩ y
          exact Lemma01PairCompactKernelPairing.integral_frozenConvolution_comm_of_compactSupport
            (W.weak.hθLimBounds t) (contactLevel_pos hKinit U).le hf₁ hf₂ hf₂c hfB (g.smooth 2) hgSupp
        dsimp only [VReaction, BZero, BDifference]
        rw [smul_comm (W.weak.cLim t) (ψ t), smul_comm (W.weak.θLim t) (ψ t), ← smul_add,
          ← smul_add, hConvT]
        rfl
      · have h0 := (hψZero t htIn).1
        dsimp only [VReaction, BZero, BDifference]
        simp only [h0, zero_smul, smul_zero, add_zero]
    rw [← hRhsEq]
    exact hLimId
  · have hψFun : ψ = fun _ => 0 := funext fun t =>
      Function.notMem_support.mp fun h => hNe ⟨t, subset_tsupport ψ h⟩
    simp only [hψFun, deriv_const, zero_smul, integral_zero, neg_zero]

private theorem contradiction_of_limitPackage {Kinit : ℝ} {U : ℕ → ℝ} {C : Constants} {T₀ : ℝ}
    {hKinit : 0 ≤ Kinit} {hU : ∀ j ∈ Icc (1 : ℕ) 4, 0 ≤ U j} (hT₀ : 0 < T₀)
    {J : FirstContactLimitPackage Kinit U C T₀ hKinit hU}
    (W : WeakSubseqPackage hKinit hU J)
    {Cprop : ℝ} (hCprop : 0 < Cprop) (hT₀Log : Real.log (2 * Cprop) < T₀)
    (hProp : ∀ (s t : ℝ) (a r θ : ℝ → ℝ) (R : ℝ)
      (h : DropFormation.Manuscript.AppD.Lemma01PropagatorPhase.PhaseCoefficients
        (volume.restrict (Ioc s t)) a r θ R),
      ‖DropFormation.Manuscript.AppD.Lemma01.angularFrequencyPropagator h‖ ≤ Cprop)
    {CD' M₂ pstar CD ε₀D : ℝ} (hCD' : 1 ≤ CD') (hM₂ : 1 ≤ M₂) (hpstar : 0 ≤ pstar)
    (hCD : 0 < CD) (hε₀D : 0 < ε₀D)
    (hD2Conc : ∀ {L : ℝ} [Fact (0 < L)] (S : AppF.Lemma03Statement.Slice L) (Z : ℝ → ℝ) {ε : ℝ},
      0 < ε → ε ≤ ε₀D →
      AppD.Lemma02Statement.SliceHypotheses S alpha omega kappa 1 C.C₄ C.C₅ C.Cσ ε Z →
      AppD.Lemma02Statement.Conclusion S Z alpha CD' M₂ pstar CD ε C.Cσ omega) :
    False := by
  let Jsub := W.Jsub
  have hcInt : IntervalIntegrable W.weak.cLim volume Jsub.s₀ 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Jsub.hs₀.2]
    exact ((continuousOn_const : ContinuousOn (fun _ : ℝ => (200 : ℝ)) (Icc Jsub.s₀ 0)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).mono'
      W.weak.hcLimMeas.aestronglyMeasurable (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨(W.weak.hcLimBounds t).1, (W.weak.hcLimBounds t).2.trans (by norm_num)⟩)
  exact Lemma01PairHistoryContradiction.no_contact_of_compactAdjointHistory
    Jsub.hs₀.2 (Real.exp_pos (9 * T₀)).le hCprop hT₀Log (contactLevel_pos hKinit U)
    Jsub.hrCont.measurable.aemeasurable
    (Eventually.of_forall fun t => (Real.exp_pos _).trans_le (Jsub.hrRange t).1)
    (Eventually.of_forall fun t => (Jsub.hrRange t).2)
    W.weak.hθLimMeas.aemeasurable
    (Eventually.of_forall W.weak.hθLimBounds)
    hcInt
    (Eventually.of_forall fun t => (W.weak.hcLimBounds t).2)
    (fun h => hProp _ _ _ _ _ _ h)
    Jsub.hvCont
    Jsub.hvBound
    (fun g hg => limiting_adjointTestIdentity hT₀ W hCD' hM₂ hpstar hCD hε₀D hD2Conc g hg)
    Jsub.hvContact
    Jsub.hvPastCases

end Contradiction

theorem of_inputs (hD2 : AppD.Lemma02Statement.statement) :
    AppE.Lemma01Statement.statement := by
  intro Kinit U hKinit hU
  refine ⟨Real.exp 32 * contactLevel Kinit U, mul_pos (Real.exp_pos 32) (contactLevel_pos hKinit U), ?_⟩
  intro C
  by_contra hNo
  obtain ⟨Cprop, h1Cprop, T₀, hT₀Log, hProp⟩ :=
    Lemma01PairDampedEvolution.exists_contactHistoryLength
  have hCprop : 0 < Cprop := lt_of_lt_of_le zero_lt_one h1Cprop
  have hT₀ : 0 < T₀ := (Real.log_pos (by linarith only [h1Cprop])).trans hT₀Log
  obtain ⟨CD', hCD', M₂, hM₂, pstar, hpstar, CD, hCD, ε₀D, hε₀D, hD2Conc⟩ :=
    hD2 alpha_mem_Ioo.1 alpha_mem_Ioo.2 omega_mem_Ioo.1 omega_mem_Ioo.2
      (by linarith only [kappa_eq] : 4 + alpha ≤ kappa) le_rfl C.C₄_nonneg C.one_le_C₅
      (lt_of_lt_of_le zero_lt_one C.one_le_Cσ)
  obtain ⟨Y, _, hEps⟩ := exists_contactItem_seq hKinit hU hε₀D hNo
  obtain ⟨J⟩ := exists_firstContact_limit_package hKinit hU hEps hT₀
  obtain ⟨W⟩ := exists_weakHistoryData hKinit hU hT₀ J
  exact contradiction_of_limitPackage hT₀ W hCprop hT₀Log hProp hCD' hM₂ hpstar hCD hε₀D hD2Conc

/-- Lemma E.1 on the exterior fourth-derivative modulus. -/
theorem result : Lemma01Statement.statement :=
  of_inputs AppD.Lemma02.result

end

end DropFormation.Manuscript.AppE.Lemma01



