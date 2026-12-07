import DropFormation.Definitions.PeriodicSobolevContinuity
import DropFormation.Definitions.PinchOff
import DropFormation.Manuscript.AppF.Prop01InitialLabelJets
import DropFormation.Manuscript.AppF.Prop01PhysicalTension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.ContinuousMap.Units

/-!
# Openness of the initial tension and height inequalities

The volume label changes the inverse third and fourth height moments
into the inverse first and second axial moments, respectively. The
minimum and these axial moments are continuous near positive profiles
in the uniform metric. The periodic Sobolev embedding gives the same
continuity for the initial data in Proposition F.1.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01InitialTensionOpen

open Filter MeasureTheory Set
open DropFormation.Manuscript.AppF.Prop01Model
open DropFormation.Manuscript.S02.Prop01Labels
open scoped Interval NNReal Topology

/-- The inverse-power moment over one physical axial period. -/
def axialInverseMoment {L : ℝ} (f : C(AddCircle L, ℝ)) (k : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..L, (liftCircle L f x ^ k)⁻¹

/-- The unforced initial tension written as a functional of the axial graph. -/
def eulerianTension {L : ℝ} (f : C(AddCircle L, ℝ)) : ℝ :=
  axialInverseMoment f 1 / (minimumRadius f * axialInverseMoment f 2)

private theorem continuous_lift {L : ℝ} (f : C(AddCircle L, ℝ)) :
    Continuous (liftCircle L f) :=
  f.continuous.comp (AddCircle.continuous_mk' L)

/-- The minimum of a continuous radius is 1-Lipschitz in the uniform metric. -/
theorem lipschitzWith_minimumRadius {L : ℝ} [Fact (0 < L)] :
    LipschitzWith 1 (fun f : C(AddCircle L, ℝ) => minimumRadius f) := by
  have hOneSide (f g : C(AddCircle L, ℝ)) :
      minimumRadius f - minimumRadius g ≤ dist f g := by
    obtain ⟨x, hx⟩ := (isLeast_minimumRadius g.continuous).1
    have hmin : minimumRadius f ≤ f x :=
      (isLeast_minimumRadius f.continuous).2 (mem_range_self x)
    have hdist := ContinuousMap.dist_apply_le_dist (f := f) (g := g) x
    rw [Real.dist_eq, hx] at hdist
    exact (sub_le_sub_right hmin _).trans ((le_abs_self _).trans hdist)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  refine ⟨?_, hOneSide f g⟩
  have h := hOneSide g f
  rw [dist_comm g f] at h
  linarith

/-- A continuous profile is everywhere positive exactly when its minimum is positive. -/
theorem minimumRadius_pos_iff {L : ℝ} [Fact (0 < L)] (f : C(AddCircle L, ℝ)) :
    0 < minimumRadius f ↔ ∀ x, 0 < f x := by
  constructor
  · intro h x
    exact h.trans_le ((isLeast_minimumRadius f.continuous).2 (mem_range_self x))
  · intro h
    obtain ⟨x, hx⟩ := (isLeast_minimumRadius f.continuous).1
    rw [← hx]
    exact h x

private theorem continuous_axialIntegral (L : ℝ) [Fact (0 < L)] :
    Continuous (fun f : C(AddCircle L, ℝ) => ∫ x in (0 : ℝ)..L, liftCircle L f x) := by
  have hLip : LipschitzWith (⟨|L|, abs_nonneg L⟩ : ℝ≥0)
      (fun f : C(AddCircle L, ℝ) => ∫ x in (0 : ℝ)..L, liftCircle L f x) := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    change dist (∫ x in (0 : ℝ)..L, liftCircle L f x)
      (∫ x in (0 : ℝ)..L, liftCircle L g x) ≤ |L| * dist f g
    rw [Real.dist_eq, ← intervalIntegral.integral_sub
      ((continuous_lift f).intervalIntegrable 0 L) ((continuous_lift g).intervalIntegrable 0 L),
      ← Real.norm_eq_abs, mul_comm |L| (dist f g)]
    have hpoint (x : ℝ) : ‖liftCircle L f x - liftCircle L g x‖ ≤ dist f g := by
      simpa only [Real.norm_eq_abs, liftCircle, Real.dist_eq] using
        ContinuousMap.dist_apply_le_dist (f := f) (g := g) (x : AddCircle L)
    simpa only [sub_zero] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L)
        (fun x _ => hpoint x)
  exact hLip.continuous

private theorem isUnit_of_pos {L : ℝ} [Fact (0 < L)] {f : C(AddCircle L, ℝ)}
    (hf : ∀ x, 0 < f x) : IsUnit f :=
  (ContinuousMap.isUnit_iff_forall_isUnit f).mpr
    fun x => isUnit_iff_ne_zero.mpr (hf x).ne'

private theorem inverse_apply_of_pos {L : ℝ} [Fact (0 < L)] {f : C(AddCircle L, ℝ)}
    (hf : ∀ x, 0 < f x) (x : AddCircle L) :
    (Ring.inverse f) x = (f x)⁻¹ := by
  let hu := isUnit_of_pos hf
  let U := hu.unit
  have hU : (U : C(AddCircle L, ℝ)) = f := hu.unit_spec
  have hMul : ((U : C(AddCircle L, ℝ)) x) * ((↑U⁻¹ : C(AddCircle L, ℝ)) x) = 1 := by
    exact ContinuousMap.congr_fun U.mul_inv x
  rw [← hU, Ring.inverse_unit]
  exact eq_inv_of_mul_eq_one_right hMul

/-- On positive profiles the axial inverse moments are continuous. -/
theorem continuousOn_axialInverseMoment {L : ℝ} [Fact (0 < L)] (k : ℕ) :
    ContinuousOn (fun f : C(AddCircle L, ℝ) => axialInverseMoment f k)
      {f | 0 < minimumRadius f} := by
  let P := {f : C(AddCircle L, ℝ) | 0 < minimumRadius f}
  have hInv : ContinuousOn (Ring.inverse : C(AddCircle L, ℝ) → C(AddCircle L, ℝ)) P := by
    intro f hf
    let hu := isUnit_of_pos ((minimumRadius_pos_iff f).mp hf)
    have h := NormedRing.inverse_continuousAt hu.unit
    rw [hu.unit_spec] at h
    exact h.continuousWithinAt
  have hInt := (continuous_axialIntegral L).comp_continuousOn (hInv.pow k)
  refine hInt.congr ?_
  intro f hf
  change (∫ x in (0 : ℝ)..L, (liftCircle L f x ^ k)⁻¹) =
    ∫ x in (0 : ℝ)..L, liftCircle L ((Ring.inverse f) ^ k) x
  apply intervalIntegral.integral_congr
  intro x _
  simp only [liftCircle, ContinuousMap.pow_apply,
    inverse_apply_of_pos ((minimumRadius_pos_iff f).mp hf), inv_pow]

/-- The axial inverse-power moments of a positive radius are positive. -/
theorem axialInverseMoment_pos {L : ℝ} [Fact (0 < L)]
    (f : C(AddCircle L, ℝ)) (hf : ∀ x, 0 < f x) (k : ℕ) :
    0 < axialInverseMoment f k := by
  have hL : 0 < L := Fact.out
  have hpoint (x : ℝ) : 0 < (liftCircle L f x ^ k)⁻¹ :=
    inv_pos.mpr (pow_pos (hf (x : AddCircle L)) k)
  have hcont : Continuous (fun x => (liftCircle L f x ^ k)⁻¹) :=
    ((continuous_lift f).pow k).inv₀ fun x => pow_ne_zero k (hf (x : AddCircle L)).ne'
  exact intervalIntegral.integral_pos hL hcont.continuousOn
    (fun x _ => (hpoint x).le) ⟨0, ⟨le_rfl, hL.le⟩, hpoint 0⟩

/-- The unforced tension is continuous on the set of positive axial graphs. -/
theorem continuousOn_eulerianTension {L : ℝ} [Fact (0 < L)] :
    ContinuousOn (eulerianTension : C(AddCircle L, ℝ) → ℝ)
      {f | 0 < minimumRadius f} := by
  unfold eulerianTension
  exact (continuousOn_axialInverseMoment 1).div
    (lipschitzWith_minimumRadius.continuous.continuousOn.mul (continuousOn_axialInverseMoment 2))
    (fun f hf => (mul_pos hf
      (axialInverseMoment_pos f ((minimumRadius_pos_iff f).mp hf) 2)).ne')

/-- The canonical axial profile varies continuously in the sup metric. -/
theorem continuous_sobolevProfile_sup {L s : ℝ} [Fact (0 < L)] (hs : 1 / 2 < s) :
    Continuous (fun f : PeriodicSobolev L s => f.continuousProfile) := by
  have hs₀ : ((0 : ℕ) : ℝ) + 1 / 2 < s := by simpa using hs
  let K : ℝ≥0 := ⟨PeriodicSobolev.uniformJetConstant L s 0 hs₀, norm_nonneg _⟩
  have hK : LipschitzWith K (fun f : PeriodicSobolev L s => f.continuousProfile) := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    apply (ContinuousMap.dist_le (mul_nonneg K.2 dist_nonneg)).mpr
    intro z
    induction z using Quotient.inductionOn with
    | _ x =>
      change dist (f.continuousProfile (x : AddCircle L))
        (g.continuousProfile (x : AddCircle L)) ≤ _
      rw [Real.dist_eq]
      simpa only [circleJet, iteratedDeriv_zero, liftCircle] using
        PeriodicSobolev.abs_jet_profile_sub_le f g 0 0 le_rfl hs₀ x
  exact hK.continuous

/-- The strict minimum-height cutoff in (boot:data-stage) is open. -/
theorem isOpen_strict_initial_height_stage {L s : ℝ} [Fact (0 < L)]
    (hs : 1 / 2 < s) (stage : ℝ) :
    IsOpen {f : PeriodicSobolev L s | minimumRadius f.continuousProfile < stage} :=
  isOpen_lt (lipschitzWith_minimumRadius.continuous.comp (continuous_sobolevProfile_sup hs))
    continuous_const

/-- The positive graphs with the two strict initial bounds form an open Sobolev set. -/
theorem isOpen_strict_initial_tension_and_stage {L s : ℝ} [Fact (0 < L)]
    (hs : 1 / 2 < s) (qInfinity η stage : ℝ) :
    IsOpen {f : PeriodicSobolev L s |
      (∀ z : ℝ, 0 < liftCircle L f.continuousProfile z) ∧
        |eulerianTension f.continuousProfile - qInfinity| < η / 4 ∧
        minimumRadius f.continuousProfile < stage} := by
  let P := {f : C(AddCircle L, ℝ) | 0 < minimumRadius f}
  let Q := {f : C(AddCircle L, ℝ) | f ∈ P ∧
    |eulerianTension f - qInfinity| < η / 4 ∧ minimumRadius f < stage}
  have hP : IsOpen P :=
    isOpen_lt continuous_const lipschitzWith_minimumRadius.continuous
  have hQ : IsOpen Q := by
    apply isOpen_iff_mem_nhds.mpr
    intro f hf
    have hPnear : P ∈ 𝓝 f := hP.mem_nhds hf.1
    have hT : ContinuousAt eulerianTension f :=
      (continuousOn_eulerianTension f hf.1).continuousAt hPnear
    have hTnear : ∀ᶠ g in 𝓝 f, |eulerianTension g - qInfinity| < η / 4 :=
      (hT.sub continuousAt_const).abs.eventually_lt continuousAt_const hf.2.1
    have hMnear : ∀ᶠ g in 𝓝 f, minimumRadius (g : C(AddCircle L, ℝ)) < stage :=
      lipschitzWith_minimumRadius.continuous.continuousAt.eventually_lt
        continuousAt_const hf.2.2
    filter_upwards [hPnear, hTnear, hMnear] with g hgP hgT hgM
    exact ⟨hgP, hgT, hgM⟩
  convert hQ.preimage (continuous_sobolevProfile_sup hs) using 1
  ext f
  have hpos : (∀ z : ℝ, 0 < liftCircle L f.continuousProfile z) ↔
      0 < minimumRadius f.continuousProfile := by
    rw [minimumRadius_pos_iff]
    constructor
    · intro h z
      induction z using Quotient.inductionOn with
      | _ x => exact h x
    · intro h x
      exact h (x : AddCircle L)
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Q, P, hpos]

/-- Substitution in the actual initial volume coordinate removes two inverse powers. -/
theorem initialLabelMoment_eq_axial {L : ℝ} (hL : 0 < L)
    (f : C(AddCircle L, ℝ)) (hf : ∀ x, 0 < f x) (k : ℕ) :
    (∫ s in (0 : ℝ)..initialLabelPeriod f,
      (initialLabelHeight (liftCircle L f) (initialLabelIso hL f hf).symm s ^ (k + 2))⁻¹) =
      axialInverseMoment f k := by
  let h := liftCircle L f
  let e := initialLabelIso hL f hf
  let g := fun s => (initialLabelHeight h e.symm s ^ (k + 2))⁻¹
  have he (z : ℝ) : HasDerivAt e (h z ^ (2 : ℕ)) z :=
    hasDerivAt_volumeLabel_axial (h := fun x _ => h x) (Q := fun _ _ => 0)
      0 0 z 0 (continuous_lift f)
  have he₀ : e 0 = 0 := by
    change volumeLabel (fun x _ => h x) (fun _ _ => 0) 0 0 0 0 = 0
    simp only [volumeLabel, intervalIntegral.integral_same, mul_zero, sub_zero]
  have heL : e L = initialLabelPeriod f := by
    have hShift := initialLabelIso_add_period hL f hf 0
    change e (0 + L) = e 0 + initialLabelPeriod f at hShift
    simpa only [zero_add, he₀] using hShift
  have hg : Continuous g := by
    apply (((continuous_lift f).comp e.symm.continuous).pow (k + 2)).inv₀
    intro s
    exact pow_ne_zero _ (hf ((e.symm s) : AddCircle L)).ne'
  have hSub := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := L) (fun z _ => he z) ((continuous_lift f).pow 2).continuousOn hg
  rw [he₀, heL] at hSub
  change (∫ s in (0 : ℝ)..initialLabelPeriod f, g s) = ∫ x in (0 : ℝ)..L, (h x ^ k)⁻¹
  refine hSub.symm.trans (intervalIntegral.integral_congr fun z _ => ?_)
  change (h (e.symm (e z)) ^ (k + 2))⁻¹ * h z ^ (2 : ℕ) = (h z ^ k)⁻¹
  have hz : h z ≠ 0 := (hf (z : AddCircle L)).ne'
  rw [e.symm_apply_apply, pow_add, mul_inv_rev, mul_comm (h z ^ (2 : ℕ))⁻¹,
    mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hz), mul_one]

/-- The moment identity holds for any full period of the initial volume label. -/
theorem initialLabelMoment_eq_axial_on_period {L : ℝ} (hL : 0 < L)
    (f : C(AddCircle L, ℝ)) (hf : ∀ x, 0 < f x) (k : ℕ) (a : ℝ) :
    (∫ s in Icc a (a + initialLabelPeriod f),
      (initialLabelHeight (liftCircle L f) (initialLabelIso hL f hf).symm s ^ (k + 2))⁻¹) =
      axialInverseMoment f k := by
  let g := fun s =>
    (initialLabelHeight (liftCircle L f) (initialLabelIso hL f hf).symm s ^ (k + 2))⁻¹
  have hPeriodic : Function.Periodic g (initialLabelPeriod f) := by
    intro s
    unfold g
    rw [initialLabelHeight_periodic hL f hf s]
  have hShift := hPeriodic.intervalIntegral_add_eq a 0
  have hS := initialLabelPeriod_pos hL f hf
  change (∫ s in Icc a (a + initialLabelPeriod f), g s) = axialInverseMoment f k
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (le_add_of_nonneg_right hS.le), hShift, zero_add]
  exact initialLabelMoment_eq_axial hL f hf k

/-- A chart representing the initial volume label has the same unforced tension. -/
theorem uncorrectedTension_eq_eulerian_of_initialLabel {L : ℝ} (hL : 0 < L)
    (f : C(AddCircle L, ℝ)) (hf : ∀ x, 0 < f x) {C : S04.Prop02.Chart}
    (hPeriod : C.period = initialLabelPeriod f)
    (hHeight : EqOn (C.H 0)
      (initialLabelHeight (liftCircle L f) (initialLabelIso hL f hf).symm) C.periodSet)
    (hMin : C.m 0 = minimumRadius f) :
    Prop01PhysicalTension.uncorrectedTension C = eulerianTension f := by
  have hMoment (k : ℕ) :
      (∫ s in C.periodSet, (C.H 0 s ^ (k + 2))⁻¹) = axialInverseMoment f k := by
    calc
      _ = ∫ s in C.periodSet,
          (initialLabelHeight (liftCircle L f) (initialLabelIso hL f hf).symm s ^ (k + 2))⁻¹ := by
        apply setIntegral_congr_fun (show MeasurableSet C.periodSet from measurableSet_Icc)
        intro s hs
        exact congrArg (fun H : ℝ => (H ^ (k + 2))⁻¹) (hHeight hs)
      _ = _ := by
        rw [S04.Prop02.Chart.periodSet, hPeriod]
        exact initialLabelMoment_eq_axial_on_period hL f hf k C.periodStart
  unfold Prop01PhysicalTension.uncorrectedTension eulerianTension
  rw [hMoment 1, hMoment 2, hMin]

end DropFormation.Manuscript.AppF.Prop01InitialTensionOpen
