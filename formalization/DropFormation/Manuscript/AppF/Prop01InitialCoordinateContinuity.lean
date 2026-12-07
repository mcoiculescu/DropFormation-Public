import DropFormation.Manuscript.AppF.Prop01InitialLabelJets
import DropFormation.Manuscript.AppF.Prop01ParametricJets
import DropFormation.Definitions.PeriodicSobolevContinuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuous dependence of the initial volume coordinate

The positive Sobolev profiles give a family of normalized volume-label
coordinates. Their real lifts, inverse coordinates, and height profiles
have jointly continuous spatial jets.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01Model

open MeasureTheory
open DropFormation.Manuscript.S02.Prop01Labels

/-- Positive periodic Sobolev data, with the topology inherited from the
weighted Fourier norm. -/
abbrev PositiveInitialProfiles (L s : ℝ) [Fact (0 < L)] :=
  {f : PeriodicSobolev L s // ∀ z : AddCircle L, 0 < f.continuousProfile z}

private def periodicJetMap {L s : ℝ} [Fact (0 < L)] (n : ℕ) (hs : (n : ℝ) + 1 / 2 < s)
    (j : ℕ) (hj : j ≤ n) (f : PeriodicSobolev L s) : C(AddCircle L, ℝ) :=
  ⟨(circleJet_periodic L j f.continuousProfile).lift,
    continuous_quot_lift _ ((f.contDiff_continuousProfile_lift n hs).continuous_iteratedDeriv j
      (by exact_mod_cast hj))⟩

private theorem continuous_periodicJetMap {L s : ℝ} [Fact (0 < L)] (n : ℕ)
    (hs : (n : ℝ) + 1 / 2 < s) (j : ℕ) (hj : j ≤ n) :
    Continuous (periodicJetMap (L := L) n hs j hj) := by
  let K : NNReal := ⟨PeriodicSobolev.uniformJetConstant L s n hs, norm_nonneg _⟩
  apply (LipschitzWith.of_dist_le_mul (K := K) ?_).continuous
  intro f g
  apply (ContinuousMap.dist_le (mul_nonneg K.2 dist_nonneg)).mpr
  intro x
  induction x using Quotient.inductionOn with
  | _ x =>
    change dist (circleJet L j f.continuousProfile x) (circleJet L j g.continuousProfile x) ≤ _
    rw [Real.dist_eq]
    exact PeriodicSobolev.abs_jet_profile_sub_le f g j n hj hs x

/-- Joint Sobolev and spatial continuity of the axial derivatives through
any order below the one-dimensional Sobolev threshold. -/
theorem jointSpatialJets_sobolev {L s : ℝ} [Fact (0 < L)] (n : ℕ)
    (hs : (n : ℝ) + 1 / 2 < s) :
    JointSpatialJets n (fun f : PeriodicSobolev L s => liftCircle L f.continuousProfile) := by
  refine ⟨fun f => f.contDiff_continuousProfile_lift n hs, ?_⟩
  intro j hj
  exact continuous_eval.comp (((continuous_periodicJetMap n hs j hj).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' L).comp continuous_snd))

/-- The volume coordinate normalized to have period one in its range. -/
def initialNormalizedLabelIso {L : ℝ} (hL : 0 < L) (h : C(AddCircle L, ℝ))
    (hp : ∀ z : AddCircle L, 0 < h z) : ℝ ≃o ℝ :=
  (initialLabelIso hL h hp).trans (OrderIso.divRight₀ _ (initialLabelPeriod_pos hL h hp))

@[simp] theorem initialNormalizedLabelIso_apply {L : ℝ} (hL : 0 < L)
    (h : C(AddCircle L, ℝ)) (hp : ∀ z : AddCircle L, 0 < h z) (x : ℝ) :
    initialNormalizedLabelIso hL h hp x = initialLabelIso hL h hp x / initialLabelPeriod h := rfl

theorem initialNormalizedLabelIso_add_period {L : ℝ} (hL : 0 < L)
    (h : C(AddCircle L, ℝ)) (hp : ∀ z : AddCircle L, 0 < h z) (x : ℝ) :
    initialNormalizedLabelIso hL h hp (x + L) = initialNormalizedLabelIso hL h hp x + 1 := by
  simp only [initialNormalizedLabelIso_apply, initialLabelIso_add_period, add_div,
    div_self (initialLabelPeriod_pos hL h hp).ne']

private theorem initialLabelIso_eq_integral {L : ℝ} (hL : 0 < L) (h : C(AddCircle L, ℝ))
    (hp : ∀ z : AddCircle L, 0 < h z) (x : ℝ) :
    initialLabelIso hL h hp x = ∫ z in (0 : ℝ)..x, liftCircle L h z ^ (2 : ℕ) := by
  change volumeLabel (fun z _ => liftCircle L h z) (fun _ _ => 0) 0 0 x 0 = _
  simp only [volumeLabel, intervalIntegral.integral_same, mul_zero, sub_zero]

theorem hasDerivAt_initialNormalizedLabelIso {L : ℝ} (hL : 0 < L)
    (h : C(AddCircle L, ℝ)) (hp : ∀ z : AddCircle L, 0 < h z) (x : ℝ) :
    HasDerivAt (initialNormalizedLabelIso hL h hp)
      (liftCircle L h x ^ (2 : ℕ) / initialLabelPeriod h) x := by
  have hd : HasDerivAt (initialLabelIso hL h hp) (liftCircle L h x ^ (2 : ℕ)) x :=
    hasDerivAt_volumeLabel_axial (h := fun z _ => liftCircle L h z) (Q := fun _ _ => 0)
      0 0 x 0 (h.continuous.comp (AddCircle.continuous_mk' L))
  exact hd.div_const _

section PositiveSobolev

variable {L s : ℝ} [Fact (0 < L)]

private abbrev positiveAxialRadius (f : PositiveInitialProfiles L s) : ℝ → ℝ :=
  liftCircle L f.1.continuousProfile

private theorem JointSpatialJets.on_subtype {A : Type*} [TopologicalSpace A]
    {p : A → Prop} {n : ℕ} {F : A → ℝ → ℝ} (hF : JointSpatialJets n F) :
    JointSpatialJets n (fun a : Subtype p => F a.val) := by
  have hEmbed : Continuous (fun z : Subtype p × ℝ => (z.1.val, z.2)) :=
    (continuous_subtype_val.comp' continuous_fst).prodMk continuous_snd
  exact ⟨fun a => hF.slices a.val, fun j hj => (hF.joint j hj).comp' hEmbed⟩

private theorem positiveAxialRadius_jets (n : ℕ) (hs : (n : ℝ) + 1 / 2 < s) :
    JointSpatialJets n (positiveAxialRadius (L := L) (s := s)) :=
  JointSpatialJets.on_subtype (p := fun f : PeriodicSobolev L s => ∀ z, 0 < f.continuousProfile z)
    (jointSpatialJets_sobolev (L := L) n hs)

/-- The normalized volume-label coordinate of a positive Sobolev datum. -/
def sobolevNormalizedLabel (f : PositiveInitialProfiles L s) : ℝ ≃o ℝ :=
  initialNormalizedLabelIso Fact.out f.1.continuousProfile f.2

theorem jointSpatialJets_sobolevNormalizedLabel (n : ℕ) (hs : (n : ℝ) + 1 / 2 < s) :
    JointSpatialJets (n + 1) (fun (f : PositiveInitialProfiles L s) x => sobolevNormalizedLabel f x) := by
  let A := PositiveInitialProfiles L s
  let b : A → ℝ → ℝ := fun f x => positiveAxialRadius f x ^ (2 : ℕ)
  let S : A → ℝ := fun f => initialLabelPeriod f.1.continuousProfile
  have hb : JointSpatialJets n b := by
    simpa only [b, pow_two] using
      (positiveAxialRadius_jets (L := L) n hs).mul (positiveAxialRadius_jets n hs)
  have hbJoint := hb.continuous
  have hS : Continuous S := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hbJoint 0 L
  have hSpos (f : A) : 0 < S f := initialLabelPeriod_pos Fact.out _ f.2
  have hi : Continuous (fun p : A × ℝ => ∫ y in (0 : ℝ)..p.2, b p.1 y) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) hbJoint
  have hLabel : Continuous (fun p : A × ℝ => sobolevNormalizedLabel p.1 p.2) := by
    simp only [sobolevNormalizedLabel, initialNormalizedLabelIso_apply, initialLabelIso_eq_integral]
    exact hi.div (hS.comp' continuous_fst) (fun p => (hSpos p.1).ne')
  have hDeriv (f : A) (x : ℝ) : HasDerivAt (sobolevNormalizedLabel f) (b f x / S f) x :=
    hasDerivAt_initialNormalizedLabelIso Fact.out _ f.2 x
  apply JointSpatialJets.of_deriv hLabel (fun f x => (hDeriv f x).differentiableAt)
  have hEq : (fun f : A => deriv (sobolevNormalizedLabel f : ℝ → ℝ)) =
      fun f x => b f x * (S f)⁻¹ := by
    funext f x
    exact (hDeriv f x).deriv.trans (div_eq_mul_inv _ _)
  rw [hEq]
  exact hb.mul (.constant_in_space (hS.inv₀ (fun f => (hSpos f).ne')))

theorem jointSpatialJets_sobolevNormalizedLabel_symm (n : ℕ) (hs : (n : ℝ) + 1 / 2 < s) :
    JointSpatialJets (n + 1)
      (fun (f : PositiveInitialProfiles L s) x => (sobolevNormalizedLabel f).symm x) := by
  apply (jointSpatialJets_sobolevNormalizedLabel n hs).orderIso_symm
  intro f x
  change deriv (initialNormalizedLabelIso Fact.out f.1.continuousProfile f.2) x ≠ 0
  rw [(hasDerivAt_initialNormalizedLabelIso Fact.out _ f.2 x).deriv]
  exact div_ne_zero (pow_ne_zero _ (f.2 (x : AddCircle L)).ne')
    (initialLabelPeriod_pos Fact.out _ f.2).ne'

/-- Joint continuity of the normalized label profile and its spatial jets. -/
theorem jointSpatialJets_sobolevNormalizedHeight (n : ℕ) (hs : (n : ℝ) + 1 / 2 < s) :
    JointSpatialJets n (fun (f : PositiveInitialProfiles L s) x =>
      liftCircle L f.1.continuousProfile ((sobolevNormalizedLabel f).symm x)) :=
  (positiveAxialRadius_jets n hs).comp
    ((jointSpatialJets_sobolevNormalizedLabel_symm n hs).of_le (Nat.le_succ n))

end PositiveSobolev

end DropFormation.Manuscript.AppF.Prop01Model
