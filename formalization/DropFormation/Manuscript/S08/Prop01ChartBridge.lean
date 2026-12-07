import DropFormation.Manuscript.S02.Prop01Period
import Mathlib.Analysis.Calculus.ImplicitContDiff
import DropFormation.Manuscript.S08.BootstrapGlobalMinimum
import DropFormation.Manuscript.S08.BootstrapHeightCap
import DropFormation.Manuscript.S08.BootstrapScalarImprovement
import DropFormation.Manuscript.S08.BootstrapForcingBudgetMonotone
import DropFormation.Manuscript.S08.ChartClockAgreement
import DropFormation.Manuscript.S08.Prop01Conversion
import DropFormation.Manuscript.S08.Prop01Statement
import DropFormation.Manuscript.S04.Prop02PhysicalDynamics
import DropFormation.Manuscript.S04.Prop02ForcingCoordinates
import DropFormation.Manuscript.S04.Prop02SignedLaw
import DropFormation.Manuscript.S06.Prop01
import DropFormation.Manuscript.AppF.Prop01InitialData
import DropFormation.Manuscript.AppF.Lemma05BootstrapFields

/-!
# Scalar, global-minimum, tension, and height-cap bridge for Proposition 8.1

Translates the initial sublevel neck, `VolumeLabelReduction`, `RegularNeck`, and
provisional bootstrap bounds on `[0, t_b]` into:
1. Initial label alignment with `PositiveInitialNeckClass`;
2. Global minimum, exterior linear lower bound, tension ratio bounds, and the
   uniform height cap on `[0, t_b]`;
3. The physical `S04.Prop02.Chart`, `InitialHypotheses`, `ProvisionalPrefix`,
   `ChartHypotheses`, `S06.Prop01.Hypotheses`, and `ScalarImprovement`.
-/

noncomputable section

namespace DropFormation.Manuscript.S08.Prop01ChartBridge

open Filter MeasureTheory Set Similarity
open scoped Topology ContDiff
open S02.Prop01 (VolumeLabelReduction sectionError tension)
open S03.Prop01 (deltaZero two_lt_deltaZero deltaZero_bounds)
open S04.Prop02 (Chart ChartHypotheses InitialHypotheses Parameters)
open S04.Prop02Selected (gain weight weight_spec)
open S06.Prop01 (neckParameter signedRadius)
open S06.Prop01Tension (labelBracket)
open AppF (PositiveInitialNeckClass modelScalarParameters)
open AppF.Prop01 (InitialBounds initialTension)
open AppF.Prop01Model (initialLabelIso_add_period hasDerivAt_initialLabelIso_symm
  initialLabelHeight_periodic)
open AppF.Lemma05Statement (RegularNeck)
open AppF.Lemma05BootstrapPeriod (volumePeriod labelHeight labelError labelRemainder labelJet
  labelHeight_periodic labelError_periodic)
open AppF.Lemma05BootstrapMinimum (curvatureLength)
open AppF.Lemma05BootstrapClock (inverseMinimumClock inverseMinimumClock_on_prefix clock_on_prefix)
open AppF.Lemma05BootstrapNeck (PhysicalNeckGeometry PhysicalNeckJets continuous_physicalNeckJets)
open AppF.Lemma05BootstrapModulation (continuousOn_modulation_of_neck)
open AppF.Lemma05BootstrapFields (physicalFields physicalNeckGeometry_on RegularNeckOn
  minimumHeight)
open BootstrapContinuation (lifespan)
open BootstrapContinuationAssembly (Bounds)
open BootstrapNeckDecay (gammaC gammaC_pos)
open BootstrapForcingPrefix (ProvisionalPrefix ForcingBounds)
open BootstrapScalarParameters (thetaW parameters weight_lt_gammaC)
open Prop01Bootstrap
open Prop01Statement (Evolution weight_le)

/-! ## Step 1: Initial neck alignment and global-minimum / height-cap estimates -/

section GlobalAndCap

/-- Physical volume-label parametrizations of `h 0 = f.val.val.continuousProfile`
agree up to an additive constant in volume label: `f.labelIso (Z x 0) = x + k`. -/
theorem labelIso_comp_initial_label_eq_add {L s c κ A a0 l r b B : ℝ} [Fact (0 < L)]
    (f : PositiveInitialNeckClass L s c κ A a0 l r b B)
    {T : WithTop ℝ} {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {π : ℝ → Pressure L}
    {A_red Z : ℝ → ℝ → ℝ}
    (hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u π A_red Z)
    (hInit : h 0 = f.val.val.continuousProfile)
    (h0T : (0 : ℝ) ∈ lifespan T) :
    ∃ k : ℝ, ∀ x : ℝ, f.labelIso (Z x 0) = x + k := by
  let hp : ∀ z : AddCircle L, 0 < f.val.val.continuousProfile z := f.property
  have hZderiv (x : ℝ) : HasDerivAt (fun y => Z y 0) ((labelHeight h Z 0 x ^ 2)⁻¹) x := by
    have hz := hRed.inverseAxial x 0 h0T
    simpa only [labelHeight, pow_two] using hz
  have hIsoSymm (v : ℝ) :
      HasDerivAt f.labelIso.symm ((f.axialHeight (f.labelIso.symm v) ^ 2)⁻¹) v :=
    hasDerivAt_initialLabelIso_symm Fact.out _ hp v
  have hIsoDeriv (z : ℝ) : HasDerivAt f.labelIso (f.axialHeight z ^ 2) z := by
    let v := f.labelIso z
    have hv : f.labelIso.symm v = z := f.labelIso.symm_apply_apply z
    have hPos : (f.axialHeight z ^ 2)⁻¹ ≠ 0 :=
      inv_ne_zero (pow_ne_zero 2 (by
        change liftCircle L f.val.val.continuousProfile z ≠ 0
        exact (hp (z : AddCircle L)).ne'))
    have hSymmAt := hIsoSymm v
    rw [hv] at hSymmAt
    have hLocalInv : ∀ᶠ w in 𝓝 z, f.labelIso.symm (f.labelIso w) = w :=
      Eventually.of_forall (fun w => f.labelIso.symm_apply_apply w)
    have hIsoCont : ContinuousAt f.labelIso z :=
      (f.labelIso.monotone.continuous_of_surjective f.labelIso.surjective).continuousAt
    have hInv := HasDerivAt.of_local_left_inverse hIsoCont hSymmAt hPos hLocalInv
    simpa only [inv_inv] using hInv
  have hCompDeriv (x : ℝ) : HasDerivAt (fun y => f.labelIso (Z y 0)) 1 x := by
    have hH : labelHeight h Z 0 x = f.axialHeight (Z x 0) := by
      simp only [labelHeight, PositiveInitialNeckClass.axialHeight, hInit]
    have hPos : f.axialHeight (Z x 0) ≠ 0 := by
      change liftCircle L f.val.val.continuousProfile (Z x 0) ≠ 0
      exact (hp (Z x 0 : AddCircle L)).ne'
    have hd := (hIsoDeriv (Z x 0)).comp x (hZderiv x)
    refine hd.congr_deriv ?_
    rw [hH]
    exact mul_inv_cancel₀ (pow_ne_zero 2 hPos)
  have hDerivDiff (x : ℝ) : HasDerivAt (fun y => f.labelIso (Z y 0) - y) 0 x := by
    simpa only [sub_self, id_eq] using (hCompDeriv x).fun_sub (hasDerivAt_id x)
  have hk := is_const_of_deriv_eq_zero (fun x => (hDerivDiff x).differentiableAt)
    (fun x => (hDerivDiff x).deriv)
  refine ⟨f.labelIso (Z 0 0), fun x => ?_⟩
  have hx : f.labelIso (Z x 0) - x = f.labelIso (Z 0 0) - 0 := hk x 0
  linarith

private theorem initial_curvatureScale_pos {L s c κ A a l r b B : ℝ} [Fact (0 < L)]
    (f : PositiveInitialNeckClass L s c κ A a l r b B) (δ : ℝ) (hδ : 2 < δ) :
    0 < f.val.curvatureScale δ hδ := by
  have hProf : 0 < deriv (deriv (profile δ hδ)) 0 := by
    rw [profile_curvature]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  have hCurv : 0 < f.val.axialCurvature := f.val.singleNeck.min_nondegenerate
  exact Real.sqrt_pos.mpr (div_pos (mul_pos (pow_pos f.val.minHeight_pos 5) hProf) hCurv)

private theorem initial_curvatureScale_sq_eq_label {L s c κ A a l r b B : ℝ} [Fact (0 < L)]
    {f : PositiveInitialNeckClass L s c κ A a l r b B}
    (hs : 23 / 2 < s) (δ : ℝ) (hδ : 2 < δ) {Z : ℝ → ℝ} {s₀ : ℝ}
    (hZ : ∀ q, HasDerivAt Z ((liftCircle L f.val.val.continuousProfile (Z q) ^ (2 : ℕ))⁻¹) q)
    (hAt : Z s₀ = f.val.minPoint) :
    f.val.curvatureScale δ hδ ^ 2 =
      f.val.minHeight * deriv (deriv (profile δ hδ)) 0 /
        deriv (deriv (liftCircle L f.val.val.continuousProfile ∘ Z)) s₀ := by
  let h := liftCircle L f.val.val.continuousProfile
  have hh : ContDiff ℝ 2 h := f.val.val.contDiff_continuousProfile_lift 2 (by norm_num; linarith)
  have hPos : 0 < h (Z s₀) := by rw [hAt]; exact f.val.minHeight_pos
  have hCrit : deriv h (Z s₀) = 0 := by rw [hAt]; exact f.val.singleNeck.min_critical
  have hLabel := AppF.labelCurvature_at_critical_of_inverseArea hh hZ hPos hCrit
  have hProf : 0 < deriv (deriv (profile δ hδ)) 0 := by
    rw [profile_curvature]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  have hCurv : 0 < f.val.axialCurvature := f.val.singleNeck.min_nondegenerate
  have hRhs : 0 ≤ f.val.minHeight ^ 5 * deriv (deriv (profile δ hδ)) 0 / f.val.axialCurvature :=
    div_nonneg (mul_nonneg (pow_nonneg f.val.minHeight_pos.le _) hProf.le) hCurv.le
  rw [AppF.InitialNeckClass.curvatureScale, Real.sq_sqrt hRhs, hLabel, hAt]
  change f.val.minHeight ^ 5 * deriv (deriv (profile δ hδ)) 0 / f.val.axialCurvature =
    f.val.minHeight * deriv (deriv (profile δ hδ)) 0 /
      (f.val.axialCurvature / f.val.minHeight ^ 4)
  rw [div_div_eq_mul_div]
  congr 1
  ring

/-- Alignment of the initial volume-label datum `f` with `(labelHeight h Z 0, center 0, a, b')`,
without requiring positivity of the auxiliary `κ` parameter. -/
theorem initial_neck_alignment_uncond {L s c κ b d : ℝ} [Fact (0 < L)]
    (f : PositiveInitialNeckClass L s c κ (-(L / 2)) (-b) (-d) d b (L / 2))
    (hs : 23 / 2 < s)
    {T : WithTop ℝ} {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {π : ℝ → Pressure L}
    {A_red Z : ℝ → ℝ → ℝ}
    (hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u π A_red Z)
    (hInit : h 0 = f.val.val.continuousProfile)
    (h0T : (0 : ℝ) ∈ lifespan T)
    {origin a b' : ℝ} {center : ℝ → ℝ}
    (hInitNeck : IsInitialSublevelNeck (labelHeight h Z 0) c origin (volumePeriod h 0) a b')
    (hCenterInt : center 0 ∈ Ioo a b')
    (hCenterMin : ∀ x ∈ Icc a b', x ≠ center 0 → labelHeight h Z 0 (center 0) < labelHeight h Z 0 x) :
    volumePeriod h 0 = f.volumePeriod ∧
      ∃ shift : ℝ,
        (∀ x : ℝ, labelHeight h Z 0 x = f.labelHeight (x + shift)) ∧
        a + shift = f.labelLeft ∧
        b' + shift = f.labelRight ∧
        center 0 + shift = f.labelCentre ∧
        labelHeight h Z 0 (center 0) = f.val.minHeight ∧
        curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center
          (minimumHeight h Z center) 0 = f.val.curvatureScale deltaZero two_lt_deltaZero ∧
        (∀ y : ℝ, labelHeight h Z 0 (center 0 +
            curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center
              (minimumHeight h Z center) 0 * y) / labelHeight h Z 0 (center 0) =
          f.normalizedHeight deltaZero two_lt_deltaZero y) ∧
        (a - center 0) / curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center
            (minimumHeight h Z center) 0 = f.rescaledLeft deltaZero two_lt_deltaZero ∧
        (b' - center 0) / curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center
            (minimumHeight h Z center) 0 = f.rescaledRight deltaZero two_lt_deltaZero := by
  have hPeriodFun : L / 2 = -(L / 2) + L := by ring
  have hVolPer : volumePeriod h 0 = f.volumePeriod := by
    change S02.Prop01Labels.labelPeriod (fun x τ => liftCircle L (h τ) x) L 0 =
      AppF.Prop01Model.initialLabelPeriod f.val.val.continuousProfile
    simp only [S02.Prop01Labels.labelPeriod, AppF.Prop01Model.initialLabelPeriod, hInit]
  obtain ⟨k0, hk0⟩ := labelIso_comp_initial_label_eq_add f hRed hInit h0T
  have hH0_eq (x : ℝ) : labelHeight h Z 0 x = f.labelHeight (x + k0) := by
    change liftCircle L (h 0) (Z x 0) = f.axialHeight (f.labelIso.symm (x + k0))
    rw [← hk0 x, f.labelIso.symm_apply_apply, PositiveInitialNeckClass.axialHeight, hInit]
  let S := f.volumePeriod
  have hS : 0 < S := f.volumePeriod_pos
  have hPerLabel : Function.Periodic f.labelHeight S := by
    intro v
    dsimp only [S, PositiveInitialNeckClass.volumePeriod]
    simpa only [PositiveInitialNeckClass.labelHeight, PositiveInitialNeckClass.axialHeight,
      PositiveInitialNeckClass.labelIso, AppF.Prop01Model.initialLabelHeight, Function.comp_apply] using
      initialLabelHeight_periodic Fact.out f.val.val.continuousProfile f.property v
  let x₀ := center 0 + k0
  let v₀ := toIcoMod hS (f.labelIso (-(L / 2))) x₀
  let q := toIcoDiv hS (f.labelIso (-(L / 2))) x₀
  have hxq : v₀ + q • S = x₀ := toIcoMod_add_toIcoDiv_zsmul hS (f.labelIso (-(L / 2))) x₀
  let shift := k0 - q • S
  have hv₀_eq : center 0 + shift = v₀ := by dsimp only [shift]; linarith only [hxq]
  have hShift_eq (x : ℝ) : labelHeight h Z 0 x = f.labelHeight (x + shift) := by
    rw [hH0_eq x]
    have hArg : x + k0 = (x + shift) + q • S := by dsimp only [shift]; ring
    rw [hArg]
    exact (hPerLabel.zsmul q) (x + shift)
  have hv₀_mem : v₀ ∈ Icc (f.labelIso (-(L / 2))) (f.labelIso (-(L / 2)) + S) :=
    Ico_subset_Icc_self (toIcoMod_mem_Ico hS _ x₀)
  have hv₀_lt : f.labelHeight v₀ < c := by
    rw [← hv₀_eq, ← hShift_eq (center 0)]
    exact hInitNeck.inside (center 0) hCenterInt
  have hv₀_neck : v₀ ∈ f.movingLabelNeck := by
    rw [f.movingLabelNeck_eq_period_sublevel hPeriodFun]
    exact ⟨hv₀_mem, hv₀_lt⟩
  have hMoving_eq : f.movingLabelNeck = Ioo f.labelLeft f.labelRight := by
    change f.labelIso '' {x | x ∈ Icc (-(L / 2)) (L / 2) ∧
      liftCircle L f.val.val.continuousProfile x < c} = _
    rw [f.val.singleNeck.sublevel, f.labelIso.image_Ioo]
    rfl
  rw [hMoving_eq] at hv₀_neck
  have hfInside : ∀ v ∈ Ioo f.labelLeft f.labelRight, f.labelHeight v < c := by
    intro v hv
    rw [← hMoving_eq, f.movingLabelNeck_eq_period_sublevel hPeriodFun] at hv
    exact hv.2
  have ha_shift : a + shift = f.labelLeft := by
    apply le_antisymm
    · by_contra hgt
      have hlt : f.labelLeft < a + shift := lt_of_not_ge hgt
      have ha_in : a + shift ∈ Ioo f.labelLeft f.labelRight :=
        ⟨hlt, by linarith only [hv₀_eq, hv₀_neck.2, hCenterInt.1]⟩
      have hbad := hfInside _ ha_in
      rw [← hShift_eq a, hInitNeck.leftEnd] at hbad
      exact lt_irrefl c hbad
    · by_contra hlt
      have hgt : a + shift < f.labelLeft := lt_of_not_ge hlt
      have hl_in : f.labelLeft - shift ∈ Ioo a b' :=
        ⟨by linarith only [hgt], by linarith only [hv₀_eq, hv₀_neck.1, hCenterInt.2]⟩
      have hbad := hInitNeck.inside _ hl_in
      rw [hShift_eq, sub_add_cancel, f.labelHeight_left] at hbad
      exact lt_irrefl c hbad
  have hb_shift : b' + shift = f.labelRight := by
    apply le_antisymm
    · by_contra hgt
      have hlt : f.labelRight < b' + shift := lt_of_not_ge hgt
      have hr_in : f.labelRight - shift ∈ Ioo a b' :=
        ⟨by linarith only [hv₀_eq, hv₀_neck.2, hCenterInt.1], by linarith only [hlt]⟩
      have hbad := hInitNeck.inside _ hr_in
      rw [hShift_eq, sub_add_cancel, f.labelHeight_right] at hbad
      exact lt_irrefl c hbad
    · by_contra hlt
      have hgt : b' + shift < f.labelRight := lt_of_not_ge hlt
      have hb_in : b' + shift ∈ Ioo f.labelLeft f.labelRight :=
        ⟨by linarith only [hv₀_eq, hv₀_neck.1, hCenterInt.2], hgt⟩
      have hbad := hfInside _ hb_in
      rw [← hShift_eq b', hInitNeck.rightEnd] at hbad
      exact lt_irrefl c hbad
  have hc_shift : center 0 + shift = f.labelCentre := by
    let c₀ := f.labelCentre - shift
    have hc₀_in : c₀ ∈ Icc a b' := by
      have hL := f.labelLeft_lt_centre.le
      have hR := f.labelCentre_lt_right.le
      exact ⟨by linarith only [ha_shift, hL], by linarith only [hb_shift, hR]⟩
    by_contra hne
    have hne' : c₀ ≠ center 0 := fun e => hne (by dsimp only [c₀] at e; linarith)
    have hlt := hCenterMin c₀ hc₀_in hne'
    have hGe : f.val.minHeight ≤ labelHeight h Z 0 (center 0) := by
      rw [hShift_eq (center 0)]
      change f.val.minHeight ≤ f.axialHeight (f.labelIso.symm (center 0 + shift))
      exact f.minHeight_le_axialHeight hPeriodFun _
    have hEq : labelHeight h Z 0 c₀ = f.val.minHeight := by
      rw [hShift_eq c₀]
      simp only [c₀, sub_add_cancel, f.labelHeight_centre]
    linarith only [hlt, hGe, hEq]
  have hm0 : labelHeight h Z 0 (center 0) = f.val.minHeight := by
    rw [hShift_eq (center 0), hc_shift, f.labelHeight_centre]
  have hCurvEq : deriv (deriv (labelHeight h Z 0)) (center 0) =
      deriv (deriv f.labelHeight) f.labelCentre := by
    have hFun : labelHeight h Z 0 = fun x => f.labelHeight (x + shift) :=
      funext hShift_eq
    rw [hFun]
    have hd1 : deriv (fun x => f.labelHeight (x + shift)) = fun x => deriv f.labelHeight (x + shift) := by
      funext x
      exact deriv_comp_add_const f.labelHeight shift x
    rw [hd1]
    have hd2 := deriv_comp_add_const (deriv f.labelHeight) shift (center 0)
    simpa only [hc_shift] using hd2
  have hl0 : curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center
        (minimumHeight h Z center) 0 = f.val.curvatureScale deltaZero two_lt_deltaZero := by
    have hZ (v : ℝ) : HasDerivAt f.labelIso.symm ((f.axialHeight (f.labelIso.symm v) ^ (2 : ℕ))⁻¹) v :=
      hasDerivAt_initialLabelIso_symm Fact.out f.val.val.continuousProfile f.property v
    have hAt : f.labelIso.symm f.labelCentre = f.val.minPoint :=
      OrderIso.symm_apply_apply f.labelIso _
    have hScaleSq := initial_curvatureScale_sq_eq_label hs deltaZero two_lt_deltaZero hZ hAt
    have hScalePos := initial_curvatureScale_pos f deltaZero two_lt_deltaZero
    have hmEq : minimumHeight h Z center 0 = f.val.minHeight := hm0
    have hCurvDef : AppF.Lemma05Minimizer.labelCurvature (labelHeight h Z) 0 (center 0) =
        deriv (deriv (liftCircle L f.val.val.continuousProfile ∘ f.labelIso.symm)) f.labelCentre :=
      hCurvEq
    unfold curvatureLength
    rw [hmEq, hCurvDef, ← hScaleSq, Real.sqrt_sq hScalePos.le]
  refine ⟨hVolPer, shift, hShift_eq, ha_shift, hb_shift, hc_shift, hm0, hl0, ?_, ?_, ?_⟩
  · intro y
    rw [hl0, hm0, hShift_eq]
    change f.labelHeight (center 0 + f.val.curvatureScale deltaZero two_lt_deltaZero * y + shift) /
        f.val.minHeight = f.labelHeight (f.labelCentre + f.val.curvatureScale deltaZero two_lt_deltaZero * y) /
        f.val.minHeight
    rw [show center 0 + f.val.curvatureScale deltaZero two_lt_deltaZero * y + shift =
      (center 0 + shift) + f.val.curvatureScale deltaZero two_lt_deltaZero * y by ring, hc_shift]
  · rw [hl0, show a - center 0 = (a + shift) - (center 0 + shift) by ring, ha_shift, hc_shift]
    rfl
  · rw [hl0, show b' - center 0 = (b' + shift) - (center 0 + shift) by ring, hb_shift, hc_shift]
    rfl

/-- Alignment of the initial volume-label datum `f` with `(labelHeight h Z 0, center 0, a, b')`. -/
theorem initial_neck_alignment {L s c κ b d : ℝ} [Fact (0 < L)]
    (f : PositiveInitialNeckClass L s c κ (-(L / 2)) (-b) (-d) d b (L / 2))
    (hs : 23 / 2 < s) (_hκ : 0 < κ)
    {T : WithTop ℝ} {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {π : ℝ → Pressure L}
    {A_red Z : ℝ → ℝ → ℝ}
    (hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u π A_red Z)
    (hInit : h 0 = f.val.val.continuousProfile)
    (h0T : (0 : ℝ) ∈ lifespan T)
    {origin a b' : ℝ} {center : ℝ → ℝ}
    (hInitNeck : IsInitialSublevelNeck (labelHeight h Z 0) c origin (volumePeriod h 0) a b')
    (hCenterInt : center 0 ∈ Ioo a b')
    (hCenterMin : ∀ x ∈ Icc a b', x ≠ center 0 → labelHeight h Z 0 (center 0) < labelHeight h Z 0 x) :
    volumePeriod h 0 = f.volumePeriod ∧
      ∃ shift : ℝ,
        (∀ x : ℝ, labelHeight h Z 0 x = f.labelHeight (x + shift)) ∧
        a + shift = f.labelLeft ∧
        b' + shift = f.labelRight ∧
        center 0 + shift = f.labelCentre ∧
        labelHeight h Z 0 (center 0) = f.val.minHeight ∧
        curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center
          (minimumHeight h Z center) 0 = f.val.curvatureScale deltaZero two_lt_deltaZero ∧
        (∀ y : ℝ, labelHeight h Z 0 (center 0 +
            curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center
              (minimumHeight h Z center) 0 * y) / labelHeight h Z 0 (center 0) =
          f.normalizedHeight deltaZero two_lt_deltaZero y) ∧
        (a - center 0) / curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center
            (minimumHeight h Z center) 0 = f.rescaledLeft deltaZero two_lt_deltaZero ∧
        (b' - center 0) / curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center
            (minimumHeight h Z center) 0 = f.rescaledRight deltaZero two_lt_deltaZero :=
  initial_neck_alignment_uncond f hs hRed hInit h0T hInitNeck hCenterInt hCenterMin

/-- On `[0, tb]` with `tb ∈ lifespan T`, the provisional bootstrap bounds,
`InitialBounds`, `IsInitialSublevelNeck`, and `RegularNeck` imply:
1. global minimum `m t ≤ H t s`;
2. exterior lower bound `c + 5/48 * t ≤ H t s` off `((↑) '' Icc a b')` on `AddCircle S`;
3. tension ratio bounds `1 ≤ T t / m t < 3/2` and `0 < T t / H t s < 3/2`;
4. uniform height cap `H t s ≤ c + Bd * L₁ / 2 + 1`. -/
theorem global_minimum_tension_height_cap {L₁ L ε c Bd stage tb : ℝ}
    (hL₁ : 0 < L₁) (hε : 0 < ε) (hL : L = L₁ / ε)
    (hc : 0 < c) (hc1 : c ≤ 1) (hBd : 0 ≤ Bd)
    (hStage : stage ≤ chiMin deltaZero * c / 4)
    {T : WithTop ℝ} {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {π : ℝ → Pressure L}
    {A Z : ℝ → ℝ → ℝ}
    (hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u π A Z)
    (htb : tb ∈ lifespan T)
    (hPos : ∀ t ∈ lifespan T, ∀ z : AddCircle L, 0 < h t z)
    (hPer₀ : Function.Periodic (liftCircle L (h 0)) L)
    (hDiff₀ : Differentiable ℝ (liftCircle L (h 0)))
    (hInitSlope : ∀ z : ℝ, |deriv (liftCircle L (h 0)) z| ≤ Bd * ε)
    (hOuter₀ : ∀ z : ℝ, liftCircle L (h 0) z < c + Bd * L₁ / 2 + 1)
    {origin a b' : ℝ} {center : ℝ → ℝ}
    (hS : 0 < volumePeriod h 0)
    (hInitNeck : IsInitialSublevelNeck (labelHeight h Z 0) c origin (volumePeriod h 0) a b')
    (hm₀_lt : labelHeight h Z 0 (center 0) < stage)
    (hReg : RegularNeck (Icc 0 tb) (labelHeight h Z) center a b')
    (hmc : ContinuousOn (fun t => labelHeight h Z t (center t)) (Icc 0 tb))
    (hMd : ∀ t ∈ Ioo 0 tb,
      HasDerivAt (fun r => labelHeight h Z r (center r))
        ((1 - (qOfDelta deltaZero +
          ((tension 1 1 h u π t - labelError 1 1 h u π Z t (center t)) /
            labelHeight h Z t (center t) - qOfDelta deltaZero))) / 6) t)
    (hHc : ∀ s : ℝ, ContinuousOn (fun t => labelHeight h Z t s) (Icc 0 tb))
    (hHd : ∀ s : ℝ, ∀ t ∈ Icc 0 tb,
      HasDerivWithinAt (fun r => labelHeight h Z r s)
        ((1 / 6 : ℝ) * (1 - (tension 1 1 h u π t - labelError 1 1 h u π Z t s) /
          labelHeight h Z t s)) (Icc 0 tb) t)
    (hProv : ∀ t ∈ Icc 0 tb,
      |(tension 1 1 h u π t - labelError 1 1 h u π Z t (center t)) /
          labelHeight h Z t (center t) - qOfDelta deltaZero| ≤ 3 / 200 ∧
      ∀ s : ℝ, |labelError 1 1 h u π Z t s / labelHeight h Z t s| ≤ 3 / 200) :
    let S := volumePeriod h 0
    let H := labelHeight h Z
    let m (t : ℝ) := H t (center t)
    let Tc := tension 1 1 h u π
    AntitoneOn m (Icc 0 tb) ∧
      (∀ t ∈ Icc 0 tb, (∀ s : ℝ, m t ≤ H t s) ∧
        1 ≤ Tc t / m t ∧ Tc t / m t < 3 / 2 ∧
        (∀ s : ℝ, 0 < Tc t / H t s ∧ Tc t / H t s < 3 / 2)) ∧
      (∀ t ∈ Icc 0 tb, ∀ s : ℝ, (s : AddCircle S) ∉ ((fun x : ℝ => (x : AddCircle S)) '' Icc a b') →
        c + (5 / 48 : ℝ) * t ≤ H t s) ∧
      (∀ t ∈ Icc 0 tb, ∀ s : ℝ, H t s ≤ c + Bd * L₁ / 2 + 1) := by
  let S := volumePeriod h 0
  let H := labelHeight h Z
  let m (t : ℝ) := H t (center t)
  let Tc := tension 1 1 h u π
  let e (t s : ℝ) := labelError 1 1 h u π Z t s / H t s
  let p (t : ℝ) := (Tc t - labelError 1 1 h u π Z t (center t)) / m t - qOfDelta deltaZero
  have hSub : Icc 0 tb ⊆ lifespan T := fun _ ht => ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt htb.2⟩
  have hHpos (t : ℝ) (ht : t ∈ Icc 0 tb) (s : ℝ) : 0 < H t s :=
    hPos t (hSub ht) (Z s t : AddCircle L)
  have hmPos (t : ℝ) (ht : t ∈ Icc 0 tb) : 0 < m t := hHpos t ht (center t)
  have hTens (t : ℝ) (ht : t ∈ Icc 0 tb) :
      Tc t / m t = qOfDelta deltaZero + p t + e t (center t) := by
    dsimp only [p, e, m]
    have hm0 : H t (center t) ≠ 0 := (hmPos t ht).ne'
    field_simp [hm0]
    ring
  have hm0_le_c : m 0 ≤ c := by
    have hχ : chiMin deltaZero < 1 := by
      unfold chiMin
      rw [div_lt_one (by linarith only [two_lt_deltaZero])]
      linarith only [two_lt_deltaZero]
    have hStage_lt : stage < c := by
      calc stage ≤ chiMin deltaZero * c / 4 := hStage
        _ < 1 * c / 4 := by gcongr
        _ < c := by linarith only [hc]
    exact hm₀_lt.le.trans hStage_lt.le
  let _ : Fact (0 < S) := ⟨hS⟩
  let neckC : Set (AddCircle S) := (fun x : ℝ => (x : AddCircle S)) '' Icc a b'
  let rep (z : AddCircle S) : ℝ := (AddCircle.equivIco S origin z : ℝ)
  have hRepCoe (z : AddCircle S) : ((rep z : ℝ) : AddCircle S) = z := AddCircle.coe_equivIco
  have hRepMem (z : AddCircle S) : rep z ∈ Icc origin (origin + S) :=
    Ico_subset_Icc_self (AddCircle.equivIco S origin z).2
  have hRepEq (t : ℝ) (ht : t ∈ Icc 0 tb) (s : ℝ) : H t (rep (s : AddCircle S)) = H t s := by
    have hPer : Function.Periodic (H t) S := labelHeight_periodic hRed (hSub ht)
    have hCoe : ((rep (s : AddCircle S) : ℝ) : AddCircle S) = (s : AddCircle S) := hRepCoe _
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hCoe)
    have hEqS : s = rep (s : AddCircle S) + k • S := by linarith only [hk]
    change H t (rep (s : AddCircle S)) = H t s
    conv_rhs => rw [hEqS]
    exact ((hPer.zsmul k) _).symm
  have hInitial_off (z : AddCircle S) (hz : z ∉ neckC) : c ≤ H 0 (rep z) := by
    refine hInitNeck.outside (rep z) ⟨hRepMem z, fun hMem => hz ?_⟩
    exact ⟨rep z, hMem, hRepCoe z⟩
  rcases htb.1.eq_or_lt with htb0 | htb_pos
  · subst tb
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 0 := ⟨le_rfl, le_rfl⟩
    have hMin0 (s : ℝ) : m 0 ≤ H 0 s := by
      by_cases hs : (s : AddCircle S) ∈ neckC
      · obtain ⟨x, hx, hEq⟩ := hs
        have hEqH : H 0 x = H 0 s := by
          have := congrArg (fun z : AddCircle S => H 0 (rep z)) hEq
          rwa [hRepEq 0 h0 x, hRepEq 0 h0 s] at this
        rw [← hEqH]
        by_cases hxc : x = center 0
        · rw [hxc]
        · exact (hReg.uniqueMinimum 0 h0 x hx hxc).le
      · rw [← hRepEq 0 h0 s]
        exact hm0_le_c.trans (hInitial_off _ hs)
    have hBounds0 := BootstrapScalarBounds.scalar_tension_and_rate (hmPos 0 h0) rfl
      (hProv 0 h0).1 ((hProv 0 h0).2 (center 0)) (hTens 0 h0)
    have hTc0_pos : 0 < Tc 0 := by
      have hm_le_T : m 0 ≤ Tc 0 := by
        simpa only [one_mul] using (le_div_iff₀ (hmPos 0 h0)).mp hBounds0.2.2.1
      exact (hmPos 0 h0).trans_le hm_le_T
    refine ⟨fun x hx y hy _ => by
      rw [mem_Icc] at hx hy
      rw [show x = y by linarith only [hx.1, hx.2, hy.1, hy.2]], ?_, ?_, ?_⟩
    · intro t ht
      obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      refine ⟨hMin0, hBounds0.2.2.1, hBounds0.2.2.2.1, fun s => ?_⟩
      exact ⟨div_pos hTc0_pos (hHpos 0 h0 s),
        (div_le_div_of_nonneg_left hTc0_pos.le (hmPos 0 h0) (hMin0 s)).trans_lt hBounds0.2.2.2.1⟩
    · intro t ht s hs
      obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      change c + (5 / 48 : ℝ) * 0 ≤ H 0 s
      rw [← hRepEq 0 h0 s]
      simpa only [mul_zero, add_zero] using hInitial_off _ hs
    · intro t ht s
      obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      simpa only [H, labelHeight] using (hOuter₀ (Z s 0)).le
  · have hStage0 : TerminalMass.tauMin deltaZero m 0 ≤ c / 4 := by
      change m 0 / chiMin deltaZero ≤ c / 4
      exact (div_le_iff₀ (TerminalMass.chiMin_pos two_lt_deltaZero)).2
        (hm₀_lt.le.trans (by linarith only [hStage]))
    have hMin_neck (t : ℝ) (ht : t ∈ Icc 0 tb) :
        H t (rep (center t : AddCircle S)) = m t ∧ ∀ z ∈ neckC, m t ≤ H t (rep z) := by
      refine ⟨hRepEq t ht (center t), ?_⟩
      rintro z ⟨x, hx, rfl⟩
      rw [hRepEq t ht x]
      by_cases hxc : x = center t
      · rw [hxc]
      · exact (hReg.uniqueMinimum t ht x hx hxc).le
    let eC (t : ℝ) (z : AddCircle S) := e t (rep z)
    have hLaw (t : ℝ) (ht : t ∈ Icc 0 tb) (z : AddCircle S) :
        (1 / 6 : ℝ) * (1 - (Tc t - labelError 1 1 h u π Z t (rep z)) / H t (rep z)) =
          (1 / 6 : ℝ) * (1 - Tc t / H t (rep z) + eC t z) := by
      dsimp only [eC, e]
      ring
    have hHd' (z : AddCircle S) (_ : z ∉ neckC) (t : ℝ) (ht : t ∈ Icc 0 tb) :
        HasDerivWithinAt (fun r => H r (rep z))
          ((1 / 6 : ℝ) * (1 - Tc t / H t (rep z) + eC t z)) (Icc 0 tb) t := by
      rw [← hLaw t ht z]
      exact hHd (rep z) t ht
    have hProvE (t : ℝ) (ht : t ∈ Icc 0 tb) (z : AddCircle S) : |eC t z| ≤ 3 / 200 :=
      (hProv t ht).2 (rep z)
    have hTensC (t : ℝ) (ht : t ∈ Icc 0 tb) :
        Tc t / m t = qOfDelta deltaZero + p t + eC t (center t : AddCircle S) := by
      have hPerErr : Function.Periodic (labelError 1 1 h u π Z t) S :=
        labelError_periodic hRed (hSub ht)
      have hCoe : ((rep (center t : AddCircle S) : ℝ) : AddCircle S) = (center t : AddCircle S) :=
        hRepCoe _
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hCoe)
      have hEqS : center t = rep (center t : AddCircle S) + k • S := by linarith only [hk]
      have hRepErr : labelError 1 1 h u π Z t (rep (center t : AddCircle S)) =
          labelError 1 1 h u π Z t (center t) := by
        conv_rhs => rw [hEqS]
        exact ((hPerErr.zsmul k) _).symm
      have hRepH : H t (rep (center t : AddCircle S)) = H t (center t) := hRepEq t ht (center t)
      dsimp only [eC, e]
      rw [hRepErr, hRepH]
      exact hTens t ht
    obtain ⟨hAnti, hBounds, hExterior, hGlobal⟩ := BootstrapGlobalMinimum.global_minimum_and_tension_on_prefix
      (X := AddCircle S) (neck := neckC) (T := tb) (b := c) (m := m) (p := p) (q := Tc)
      (centre := fun t => (center t : AddCircle S)) (H := fun t z => H t (rep z))
      (Ht := fun t z => (1 / 6 : ℝ) * (1 - Tc t / H t (rep z) + eC t z)) (e := eC)
      htb_pos hc hStage0 hm0_le_c hmPos hmc hMin_neck hMd
      (fun t ht => (hProv t ht).1) hProvE hTensC
      hInitial_off (fun z _ => hHc (rep z)) hHd' (fun _ _ _ => rfl)
    let Ht_law (t s : ℝ) := (1 / 6 : ℝ) * (1 - (Tc t - labelError 1 1 h u π Z t s) / H t s)
    have hCap := BootstrapHeightCap.height_cap_of_bootstrap_prefix (X := ℝ)
      (T := tb) (b := c) (B := Bd) (L := L) (L₁ := L₁) (ε := ε) (z₀ := Z (center 0) 0)
      (h₀ := liftCircle L (h 0)) (m := m) (p := p) (q := Tc) (Z₀ := fun s => Z s 0)
      (H := H) (Ht := Ht_law) (e := e)
      htb_pos (show 0 < L by rw [hL]; exact div_pos hL₁ hε)
      (show ε * L = L₁ by rw [hL]; exact mul_div_cancel₀ L₁ hε.ne') hBd hε.le hc1 hStage0
      hPer₀ hDiff₀ hInitSlope
      (by dsimp only [H, m, labelHeight] at hm0_le_c; exact hm0_le_c)
      (fun s => rfl) hmPos hmc hMd
      (fun t ht => ⟨(hBounds t ht).1, (hBounds t ht).2.1⟩) hHc hHd
      (fun t ht => ⟨by
        have h1 := (hBounds t ht).2.2.1
        have hm0 : 0 < m t := hmPos t ht
        exact (hm0.trans_le (by simpa only [one_mul] using (le_div_iff₀ hm0).mp h1)).le,
        fun s => hHpos t ht s⟩)
      (fun t ht s => (hProv t ht).2 s)
      (fun t ht s => by
        have hH0 : H t s ≠ 0 := (hHpos t ht s).ne'
        dsimp only [Ht_law, e]
        field_simp [hH0]
        ring)
    refine ⟨hAnti, ?_, ?_, hCap⟩
    · intro t ht
      refine ⟨fun s => ?_, (hBounds t ht).2.2.1, (hBounds t ht).2.2.2.1, fun s => ?_⟩
      · change m t ≤ H t s
        rw [← hRepEq t ht s]
        exact (hGlobal t ht).1 (s : AddCircle S)
      · change 0 < Tc t / H t s ∧ Tc t / H t s < 3 / 2
        rw [← hRepEq t ht s]
        exact (hGlobal t ht).2.2 (s : AddCircle S)
    · intro t ht s hs
      change c + (5 / 48 : ℝ) * t ≤ H t s
      rw [← hRepEq t ht s]
      exact hExterior t ht (s : AddCircle S) hs

end GlobalAndCap

/-! ## Step 2: Bivariate `HasFDerivAt`, regular collar, and `physicalChart` -/

section ChartConstruction

/-- A bivariate function `f : ℝ × ℝ → ℝ` with continuous partial derivatives in a neighborhood
of `p₀` is Fréchet differentiable at `p₀` with derivative `ft p₀ • fst + fs p₀ • snd`. -/
theorem hasFDerivAt_of_partials {f ft fs : ℝ × ℝ → ℝ} {p₀ : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hFt : ∀ p ∈ Metric.ball p₀ r, HasDerivAt (fun t => f (t, p.2)) (ft p) p.1)
    (hFs : ∀ p ∈ Metric.ball p₀ r, HasDerivAt (fun s => f (p.1, s)) (fs p) p.2)
    (hftC : ContinuousAt ft p₀) (hfsC : ContinuousAt fs p₀) :
    HasFDerivAt f (ft p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
      fs p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := by
  have _ : ContinuousAt fs p₀ := hfsC
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hft_near⟩ := Metric.mem_nhds_iff.mp
    (hftC.eventually (Metric.ball_mem_nhds (ft p₀) (half_pos hε)))
  have hFs₀ : ∀ᶠ s : ℝ in 𝓝 0,
      ‖f (p₀.1, p₀.2 + s) - f p₀ - fs p₀ * s‖ ≤ (ε / 2) * ‖s‖ := by
    have hD : HasDerivAt (fun s => f (p₀.1, p₀.2 + s)) (fs p₀) (0 : ℝ) := by
      have h0 : HasDerivAt (fun s => f (p₀.1, s)) (fs p₀) (p₀.2 + 0) := by
        simpa only [add_zero] using hFs p₀ (Metric.mem_ball_self hr)
      have hShift := h0.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add p₀.2)
      change HasDerivAt (fun s => f (p₀.1, p₀.2 + s)) (fs p₀ * 1) (0 : ℝ) at hShift
      simpa only [mul_one] using hShift
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hD
    simpa only [zero_add, add_zero, smul_eq_mul, mul_comm] using hD (half_pos hε)
  obtain ⟨δ₂, hδ₂, hfs_near⟩ := Metric.mem_nhds_iff.mp hFs₀
  let δ := min (r / 2) (min (δ₁ / 2) δ₂)
  have hδ : 0 < δ := lt_min (half_pos hr) (lt_min (half_pos hδ₁) hδ₂)
  refine Metric.mem_nhds_iff.mpr ⟨δ, hδ, ?_⟩
  intro h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh₁ : ‖h.1‖ ≤ ‖h‖ := norm_fst_le h
  have hh₂ : ‖h.2‖ ≤ ‖h‖ := norm_snd_le h
  have hh₂_lt : dist h.2 0 < δ₂ := by
    rw [dist_zero_right]
    exact hh₂.trans_lt (hh.trans_le (min_le_of_right_le (min_le_right _ _)))
  have hSec : |f (p₀.1, p₀.2 + h.2) - f p₀ - fs p₀ * h.2| ≤ (ε / 2) * ‖h‖ := by
    have hle : ‖f (p₀.1, p₀.2 + h.2) - f p₀ - fs p₀ * h.2‖ ≤ (ε / 2) * ‖h.2‖ :=
      hfs_near hh₂_lt
    exact hle.trans (mul_le_mul_of_nonneg_left hh₂ (half_pos hε).le)
  let g (t : ℝ) := f (t, p₀.2 + h.2) - ft p₀ * t
  have hgD (t : ℝ) (ht : t ∈ uIcc p₀.1 (p₀.1 + h.1)) :
      HasDerivWithinAt g (ft (t, p₀.2 + h.2) - ft p₀) (uIcc p₀.1 (p₀.1 + h.1)) t ∧
        ‖ft (t, p₀.2 + h.2) - ft p₀‖ ≤ ε / 2 := by
    have ht_dist : |t - p₀.1| ≤ |h.1| := by
      rcases le_total p₀.1 (p₀.1 + h.1) with hle | hge
      · rw [uIcc_of_le hle] at ht
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (by linarith)]
        linarith [ht.2]
      · rw [uIcc_of_ge hge] at ht
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (by linarith)]
        linarith [ht.1]
    have hNorm : ‖(t, p₀.2 + h.2) - p₀‖ ≤ ‖h‖ := by
      rw [Prod.norm_def]
      exact max_le (by simpa only [Prod.fst_sub, Real.norm_eq_abs] using ht_dist.trans hh₁)
        (by simpa only [Prod.snd_sub, add_sub_cancel_left] using hh₂)
    have hp_ball : (t, p₀.2 + h.2) ∈ Metric.ball p₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hNorm.trans_lt (hh.trans_le ((min_le_left _ _).trans (half_le_self hr.le)))
    have hp_δ₁ : (t, p₀.2 + h.2) ∈ Metric.ball p₀ δ₁ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hNorm.trans_lt (hh.trans_le ((min_le_right _ _).trans
        ((min_le_left _ _).trans (half_le_self hδ₁.le))))
    have hDeriv := (hFt (t, p₀.2 + h.2) hp_ball).fun_sub
      ((hasDerivAt_id t).const_mul (ft p₀))
    have hDeriv' : HasDerivAt g (ft (t, p₀.2 + h.2) - ft p₀) t := by
      simpa only [g, id_eq, mul_one] using hDeriv
    have hBound : dist (ft (t, p₀.2 + h.2)) (ft p₀) < ε / 2 := hft_near hp_δ₁
    exact ⟨hDeriv'.hasDerivWithinAt,
      (dist_eq_norm (ft (t, p₀.2 + h.2)) (ft p₀) ▸ hBound).le⟩
  have hMVT := (convex_uIcc p₀.1 (p₀.1 + h.1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hgD t ht).1) (fun t ht => (hgD t ht).2)
    (left_mem_uIcc) (right_mem_uIcc)
  have hFirst : |f (p₀ + h) - f (p₀.1, p₀.2 + h.2) - ft p₀ * h.1| ≤ (ε / 2) * ‖h‖ := by
    have hEq : g (p₀.1 + h.1) - g p₀.1 = f (p₀ + h) - f (p₀.1, p₀.2 + h.2) - ft p₀ * h.1 := by
      have hp : p₀ + h = (p₀.1 + h.1, p₀.2 + h.2) := Prod.ext rfl rfl
      rw [hp]
      dsimp only [g]
      ring
    rw [← hEq]
    have hDist : ‖p₀.1 + h.1 - p₀.1‖ ≤ ‖h‖ := by
      simpa only [add_sub_cancel_left] using hh₁
    exact hMVT.trans (mul_le_mul_of_nonneg_left hDist (half_pos hε).le)
  have hLin : (ft p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + fs p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) h =
      ft p₀ * h.1 + fs p₀ * h.2 := by
    simp [smul_eq_mul]
  change ‖f (p₀ + h) - f p₀ - (ft p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + fs p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) h‖ ≤
    ε * ‖h‖
  rw [hLin]
  have hSplit : f (p₀ + h) - f p₀ - (ft p₀ * h.1 + fs p₀ * h.2) =
      (f (p₀ + h) - f (p₀.1, p₀.2 + h.2) - ft p₀ * h.1) +
        (f (p₀.1, p₀.2 + h.2) - f p₀ - fs p₀ * h.2) := by ring
  change |f (p₀ + h) - f p₀ - (ft p₀ * h.1 + fs p₀ * h.2)| ≤ ε * ‖h‖
  rw [hSplit]
  calc
    |(f (p₀ + h) - f (p₀.1, p₀.2 + h.2) - ft p₀ * h.1) +
        (f (p₀.1, p₀.2 + h.2) - f p₀ - fs p₀ * h.2)|
      ≤ |f (p₀ + h) - f (p₀.1, p₀.2 + h.2) - ft p₀ * h.1| +
          |f (p₀.1, p₀.2 + h.2) - f p₀ - fs p₀ * h.2| := abs_add_le _ _
    _ ≤ (ε / 2) * ‖h‖ + (ε / 2) * ‖h‖ := add_le_add hFirst hSec
    _ = ε * ‖h‖ := by ring

/-- Open collar `[a - r, b' + r]` around `[a, b']` preserving `RegularNeck`
and fitting inside `[a - S/4, a + 3*S/4]`. -/
theorem collar_of_regularNeck {tb S a b' : ℝ} {H : ℝ → ℝ → ℝ} {center : ℝ → ℝ}
    (_htb : 0 ≤ tb) (hS : 0 < S) (hb_gap : b' - a < S / 4)
    (hH : AppF.JointSpatialJets 10 (fun (t : Icc (0 : ℝ) tb) => H t))
    (hReg : RegularNeck (Icc 0 tb) H center a b') :
    ∃ r > 0, r < S / 8 ∧ r < 1 ∧
      (∀ t ∈ Icc 0 tb, ∀ s ∈ Icc (a - r) a, deriv (H t) s < 0) ∧
      (∀ t ∈ Icc 0 tb, ∀ s ∈ Icc b' (b' + r), 0 < deriv (H t) s) ∧
      RegularNeck (Icc 0 tb) H center (a - r) (b' + r) := by
  let D := Icc (0 : ℝ) tb
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp isCompact_Icc
  have hDerivCont : Continuous (fun p : D × ℝ => deriv (H p.1) p.2) := by
    have hj1 := hH.joint 1 (by norm_num)
    simpa only [iteratedDeriv_one] using hj1
  have hOpenNeg : IsOpen {p : D × ℝ | deriv (H p.1) p.2 < 0} :=
    isOpen_lt hDerivCont continuous_const
  have hOpenPos : IsOpen {p : D × ℝ | 0 < deriv (H p.1) p.2} :=
    isOpen_lt continuous_const hDerivCont
  have haSub : (univ : Set D) ×ˢ {a} ⊆ {p : D × ℝ | deriv (H p.1) p.2 < 0} := by
    intro p hp
    have hp2 : p.2 = a := mem_singleton_iff.mp hp.2
    show deriv (H p.1.1) p.2 < 0
    rw [hp2]
    exact hReg.decreasing p.1.1 p.1.2 a ⟨le_rfl, (hReg.interior p.1.1 p.1.2).1⟩
  have hbSub : (univ : Set D) ×ˢ {b'} ⊆ {p : D × ℝ | 0 < deriv (H p.1) p.2} := by
    intro p hp
    have hp2 : p.2 = b' := mem_singleton_iff.mp hp.2
    show 0 < deriv (H p.1.1) p.2
    rw [hp2]
    exact hReg.increasing p.1.1 p.1.2 b' ⟨(hReg.interior p.1.1 p.1.2).2, le_rfl⟩
  obtain ⟨U₁, V₁, hU₁O, hV₁O, hU₁, hV₁, hSub₁⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hOpenNeg haSub
  obtain ⟨U₂, V₂, hU₂O, hV₂O, hU₂, hV₂, hSub₂⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hOpenPos hbSub
  obtain ⟨r₁, hr₁, hBall₁⟩ := Metric.mem_nhds_iff.mp (hV₁O.mem_nhds (hV₁ (mem_singleton a)))
  obtain ⟨r₂, hr₂, hBall₂⟩ := Metric.mem_nhds_iff.mp (hV₂O.mem_nhds (hV₂ (mem_singleton b')))
  let r := min (r₁ / 2) (min (r₂ / 2) (min (S / 16) (1 / 2)))
  have hr : 0 < r := lt_min (half_pos hr₁) (lt_min (half_pos hr₂) (lt_min (by positivity) (by norm_num)))
  have hr₁_le : r < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁)
  have hr₂_le : r < r₂ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₂)
  have hrS : r < S / 8 := by
    have : r ≤ S / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [hS, this]
  have hr1 : r < 1 := by
    have : r ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [this]
  have hNeg : ∀ t ∈ Icc 0 tb, ∀ s ∈ Icc (a - r) a, deriv (H t) s < 0 := by
    intro t ht s hs
    have hsBall : s ∈ Metric.ball a r₁ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
      linarith only [hs.1, hr₁_le]
    exact hSub₁ (⟨hU₁ (mem_univ (⟨t, ht⟩ : D)), hBall₁ hsBall⟩ : ((⟨t, ht⟩ : D), s) ∈ U₁ ×ˢ V₁)
  have hPos : ∀ t ∈ Icc 0 tb, ∀ s ∈ Icc b' (b' + r), 0 < deriv (H t) s := by
    intro t ht s hs
    have hsBall : s ∈ Metric.ball b' r₂ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith only [hs.2, hr₂_le]
    exact hSub₂ (⟨hU₂ (mem_univ (⟨t, ht⟩ : D)), hBall₂ hsBall⟩ : ((⟨t, ht⟩ : D), s) ∈ U₂ ×ˢ V₂)
  have _ : b' - a < S / 4 := hb_gap
  refine ⟨r, hr, hrS, hr1, hNeg, hPos, ?_⟩
  have hDec : ∀ t ∈ Icc 0 tb, ∀ s ∈ Ico (a - r) (center t), deriv (H t) s < 0 := by
    intro t ht s hs
    rcases le_or_gt s a with hsa | has
    · exact hNeg t ht s ⟨hs.1, hsa⟩
    · exact hReg.decreasing t ht s ⟨has.le, hs.2⟩
  have hInc : ∀ t ∈ Icc 0 tb, ∀ s ∈ Ioc (center t) (b' + r), 0 < deriv (H t) s := by
    intro t ht s hs
    rcases le_or_gt b' s with hbs | hsb
    · exact hPos t ht s ⟨hbs, hs.2⟩
    · exact hReg.increasing t ht s ⟨hs.1, hsb.le⟩
  refine ⟨fun t ht => ⟨(by linarith [(hReg.interior t ht).1]), by linarith [(hReg.interior t ht).2]⟩,
    ?_, hReg.nondegenerate, hDec, hInc⟩
  intro t ht s hs hne
  have hCont : Continuous (H t) := ((hH.slices ⟨t, ht⟩).of_le (by norm_num : (2 : ℕ∞ω) ≤ 10)).continuous
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hAnti : StrictAntiOn (H t) (Icc (a - r) (center t)) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hCont.continuousOn
      intro x hx
      rw [interior_Icc] at hx
      exact hDec t ht x ⟨hx.1.le, hx.2⟩
    exact hAnti ⟨hs.1, hlt.le⟩ ⟨by linarith [(hReg.interior t ht).1], le_rfl⟩ hlt
  · have hMono : StrictMonoOn (H t) (Icc (center t) (b' + r)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hCont.continuousOn
      intro x hx
      rw [interior_Icc] at hx
      exact hInc t ht x ⟨hx.1, hx.2.le⟩
    exact hMono ⟨le_rfl, by linarith [(hReg.interior t ht).2]⟩ ⟨hgt.le, hs.2⟩ hgt

/-! ### Helper identities for the clock, chart derivatives, and `InitialHypotheses` -/

/-- The logarithmic clock `σ` and inverse clock `τ` are inverse bijections between `[0, tb]`
and `[0, σ tb]`, with `HasDerivAt τ (6 * m (τ u)) u` on `(0, σ tb)`. -/
theorem inverseMinimumClock_deriv_on_prefix {T : WithTop ℝ} {m : ℝ → ℝ} {tb : ℝ}
    (htb : tb ∈ lifespan T) (hmC : ContinuousOn m (lifespan T))
    (hmPos : ∀ t ∈ lifespan T, 0 < m t) :
    let σ := TerminalMass.logarithmicTime m
    let τ := inverseMinimumClock T m
    0 ≤ σ tb ∧
      ContinuousOn σ (Icc 0 tb) ∧ ContinuousOn τ (Icc 0 (σ tb)) ∧
      MapsTo σ (Icc 0 tb) (Icc 0 (σ tb)) ∧ MapsTo τ (Icc 0 (σ tb)) (Icc 0 tb) ∧
      (∀ t ∈ Icc 0 tb, τ (σ t) = t) ∧ (∀ u ∈ Icc 0 (σ tb), σ (τ u) = u) ∧
      τ 0 = 0 ∧
      (∀ u ∈ Ioo 0 (σ tb), τ u ∈ Ioo 0 tb ∧ HasDerivAt τ (6 * m (τ u)) u) := by
  let σ := TerminalMass.logarithmicTime m
  let τ := inverseMinimumClock T m
  have hSub : Icc 0 tb ⊆ lifespan T := fun _ ht => ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt htb.2⟩
  obtain ⟨hσC, hσMono, hσImg⟩ := clock_on_prefix htb.1 (hmC.mono hSub) (fun t ht => hmPos t (hSub ht))
  obtain ⟨hτC, hτMaps⟩ := inverseMinimumClock_on_prefix htb hmC hmPos
  have hσ0 : σ 0 = 0 := by simp [σ, TerminalMass.logarithmicTime]
  have hσ_nonneg : 0 ≤ σ tb := by
    rw [← hσ0]
    exact hσMono.monotoneOn ⟨le_rfl, htb.1⟩ ⟨htb.1, le_rfl⟩ htb.1
  have hσMaps : MapsTo σ (Icc 0 tb) (Icc 0 (σ tb)) := by
    intro t ht
    rw [← hσImg]
    exact mem_image_of_mem _ ht
  have hLogDeriv {t : ℝ} (ht : t ∈ lifespan T) (htPos : 0 < t) :
      HasDerivAt σ ((6 * m t)⁻¹) t := by
    have hSub0 : Icc 0 t ⊆ lifespan T := fun _ hr => ⟨hr.1, (WithTop.coe_le_coe.mpr hr.2).trans_lt ht.2⟩
    have hmInvC : ContinuousOn (fun r => (6 * m r)⁻¹) (lifespan T) :=
      (continuousOn_const.mul hmC).inv₀ (fun r hr => (mul_pos (by norm_num) (hmPos r hr)).ne')
    have hNH : lifespan T ∈ 𝓝 t := by
      cases T using WithTop.recTopCoe with
      | top => exact mem_of_superset (Ioi_mem_nhds htPos) (fun x hx => ⟨hx.le, WithTop.coe_lt_top _⟩)
      | coe T0 =>
        have hlt : t < T0 := WithTop.coe_lt_coe.mp ht.2
        exact mem_of_superset (Ioo_mem_nhds htPos hlt) (fun x hx => ⟨hx.1.le, WithTop.coe_lt_coe.mpr hx.2⟩)
    obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp hNH
    have hm_ext : ContinuousOn (fun r => (6 * m r)⁻¹) (Icc (t - δ / 2) (t + δ / 2)) := by
      refine hmInvC.mono (fun x hx => hBall ?_)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith only [hx.1, hx.2, hδ]
    have hInt0 : IntervalIntegrable (fun r => (6 * m r)⁻¹) volume 0 t :=
      (hmInvC.mono hSub0).intervalIntegrable_of_Icc ht.1
    have hMeas : StronglyMeasurableAtFilter (fun r => (6 * m r)⁻¹) (𝓝 t) volume :=
      ⟨Icc (t - δ / 2) (t + δ / 2), Icc_mem_nhds (by linarith) (by linarith),
        hm_ext.aestronglyMeasurable measurableSet_Icc⟩
    have hContAt : ContinuousAt (fun r => (6 * m r)⁻¹) t := hmInvC.continuousAt hNH
    exact intervalIntegral.integral_hasDerivAt_right hInt0 hMeas hContAt
  have hStrictMonoLifespan : StrictMonoOn σ (lifespan T) := by
    intro x hx y hy hxy
    have hSubXY : Icc x y ⊆ lifespan T := fun r hr =>
      ⟨hx.1.trans hr.1, (WithTop.coe_le_coe.mpr hr.2).trans_lt hy.2⟩
    have hSub0X : Icc 0 x ⊆ lifespan T := fun r hr =>
      ⟨hr.1, (WithTop.coe_le_coe.mpr hr.2).trans_lt hx.2⟩
    have hmInvC : ContinuousOn (fun r => (6 * m r)⁻¹) (lifespan T) :=
      (continuousOn_const.mul hmC).inv₀ (fun r hr => (mul_pos (by norm_num) (hmPos r hr)).ne')
    have hInt0X : IntervalIntegrable (fun r => (6 * m r)⁻¹) volume 0 x :=
      (hmInvC.mono hSub0X).intervalIntegrable_of_Icc hx.1
    have hIntXY : IntervalIntegrable (fun r => (6 * m r)⁻¹) volume x y :=
      (hmInvC.mono hSubXY).intervalIntegrable_of_Icc hxy.le
    have hAdd : (∫ r in (0 : ℝ)..x, (6 * m r)⁻¹) + (∫ r in x..y, (6 * m r)⁻¹) =
        ∫ r in (0 : ℝ)..y, (6 * m r)⁻¹ :=
      intervalIntegral.integral_add_adjacent_intervals hInt0X hIntXY
    have hPosInt : 0 < ∫ r in x..y, (6 * m r)⁻¹ :=
      intervalIntegral.intervalIntegral_pos_of_pos_on hIntXY
        (fun r hr => inv_pos.mpr (mul_pos (by norm_num) (hmPos r (hSubXY (Ioo_subset_Icc_self hr))))) hxy
    change (∫ r in (0 : ℝ)..x, (6 * m r)⁻¹) < ∫ r in (0 : ℝ)..y, (6 * m r)⁻¹
    linarith only [hAdd, hPosInt]
  have hLeftInv : ∀ t ∈ Icc 0 tb, τ (σ t) = t := fun t ht =>
    hStrictMonoLifespan.injOn.leftInvOn_invFunOn (hSub ht)
  have hRightInv : ∀ u ∈ Icc 0 (σ tb), σ (τ u) = u := by
    intro u hu
    rw [← hσImg] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    rw [hLeftInv t ht]
  have hτ0 : τ 0 = 0 := by
    conv_lhs => rw [← hσ0]
    exact hLeftInv 0 ⟨le_rfl, htb.1⟩
  refine ⟨hσ_nonneg, hσC, hτC, hσMaps, hτMaps, hLeftInv, hRightInv, hτ0, ?_⟩
  intro u hu
  have huMem : u ∈ Icc 0 (σ tb) := Ioo_subset_Icc_self hu
  have hτMem : τ u ∈ Icc 0 tb := hτMaps huMem
  have hStrictτ : τ u ∈ Ioo 0 tb := by
    refine ⟨?_, ?_⟩
    · by_contra hle
      have h0 : τ u = 0 := le_antisymm (le_of_not_gt hle) hτMem.1
      have : u = 0 := by rw [← hRightInv u huMem, h0, hσ0]
      linarith only [hu.1, this]
    · by_contra hge
      have htb_eq : τ u = tb := le_antisymm hτMem.2 (le_of_not_gt hge)
      have : u = σ tb := by rw [← hRightInv u huMem, htb_eq]
      linarith only [hu.2, this]
  refine ⟨hStrictτ, ?_⟩
  have hContτ : ContinuousAt τ u := hτC.continuousAt (Icc_mem_nhds hu.1 hu.2)
  have hD := hLogDeriv (hSub hτMem) hStrictτ.1
  have hLocal : ∀ᶠ v in 𝓝 u, σ (τ v) = v :=
    Filter.mem_of_superset (Ioo_mem_nhds hu.1 hu.2) (fun v hv => hRightInv v (Ioo_subset_Icc_self hv))
  exact (HasDerivAt.of_local_left_inverse hContτ hD
    (inv_ne_zero (mul_pos (by norm_num) (hmPos _ (hSub hτMem))).ne') hLocal).congr_deriv
    (inv_inv _)

/-- Elementary algebraic check: `1 - 2 * qOfDelta δ = -2 * responseRate δ` for `2 < δ`. -/
theorem one_sub_two_qOfDelta {δ : ℝ} (hδ : 2 < δ) :
    1 - 2 * qOfDelta δ = -2 * responseRate δ := by
  simp only [responseRate, qOfDelta]
  have hne : δ - 1 ≠ 0 := by linarith
  field_simp [hne]
  ring

theorem profile_deriv_zero {δ : ℝ} (hδ : 2 < δ) : deriv (profile δ hδ) 0 = 0 := by
  have hMin : IsLocalMin (profile δ hδ) 0 := Eventually.of_forall fun y => by
    rw [profile_zero]
    exact one_le_profile δ hδ y
  exact hMin.deriv_eq_zero

theorem iteratedDeriv_three_profile_zero {δ : ℝ} (hδ : 2 < δ) :
    iteratedDeriv 3 (profile δ hδ) 0 = 0 := by
  have hEven : (fun y => profile δ hδ (-y)) = profile δ hδ := funext (profile_even δ hδ)
  have hComp := iteratedDeriv_comp_neg 3 (profile δ hδ) 0
  change iteratedDeriv 3 (fun y => profile δ hδ (-y)) 0 = (-1 : ℝ) ^ 3 * iteratedDeriv 3 (profile δ hδ) (-0) at hComp
  rw [hEven, neg_zero] at hComp
  have hNegPow : (-1 : ℝ) ^ (3 : ℕ) = -1 := by norm_num
  rw [hNegPow] at hComp
  linarith only [hComp]

theorem profile_deriv_two_zero_pos_and_forcingFactor {δ : ℝ} (hδ : 2 < δ) :
    0 < deriv (deriv (profile δ hδ)) 0 ∧
      S04.Prop02ForcingCoordinates.forcingFactor δ hδ 0 = (deriv (deriv (profile δ hδ)) 0)⁻¹ ∧
      deriv (S04.Prop02ForcingCoordinates.forcingFactor δ hδ) 0 = 0 := by
  let f := profile δ hδ
  have hf3 : ContDiff ℝ 3 f := contDiff_iff_contDiffAt.mpr fun x =>
    ((analyticAt_profile δ hδ x).contDiffAt (n := 3))
  have hf0 : f 0 = 1 := profile_zero δ hδ
  have hf1 : deriv f 0 = 0 := profile_deriv_zero hδ
  let B (y : ℝ) := (f y + (2 * δ - 1)) ^ (2 * δ - 1)
  have hBasePos : ∀ y : ℝ, 0 < f y + (2 * δ - 1) := fun y => by linarith [one_le_profile δ hδ y]
  have hB_cd : ContDiff ℝ 2 B := contDiff_iff_contDiffAt.mpr fun y => by
    have hp2 : ContDiffAt ℝ 2 f y := (analyticAt_profile δ hδ y).contDiffAt
    exact (hp2.add contDiffAt_const).rpow_const_of_ne (hBasePos y).ne'
  have hEqSq (y : ℝ) : (f y - 1) * B y = y ^ 2 := by
    have hCoord := heightCoordinate_profile δ hδ y
    have hPosB : 0 ≤ f y + (2 * δ - 1) := (hBasePos y).le
    have hPow : (B y / (f y + (2 * δ - 1)) ^ ((2 * δ - 1) / 2)) =
        (f y + (2 * δ - 1)) ^ ((2 * δ - 1) / 2) := by
      dsimp only [B]
      rw [div_eq_iff (Real.rpow_pos_of_pos (hBasePos y) _).ne', ← Real.rpow_add (hBasePos y)]
      congr 1; ring
    have hSq : (Real.sqrt (f y - 1) * (f y + (2 * δ - 1)) ^ ((2 * δ - 1) / 2)) ^ 2 = |y| ^ 2 :=
      congrArg (· ^ 2) hCoord
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr (one_le_profile δ hδ y)),
      ← Real.rpow_two, ← Real.rpow_mul hPosB, sq_abs] at hSq
    simpa only [B, show ((2 * δ - 1) / 2) * 2 = 2 * δ - 1 by ring] using hSq
  let g (y : ℝ) := (f y - 1) * B y
  have hfg1 : ∀ᶠ y in 𝓝 0, deriv g y = deriv f y * B y + (f y - 1) * deriv B y := by
    refine Eventually.of_forall fun y => ?_
    have hdF := ((hf3.differentiable (by norm_num)) y).hasDerivAt.sub_const 1
    have hdB := ((hB_cd.differentiable (by norm_num)) y).hasDerivAt
    simpa only [g] using (hdF.fun_mul hdB).deriv
  have hd2g : deriv (deriv g) 0 = deriv (deriv f) 0 * B 0 := by
    have hD1 : HasDerivAt (fun y => deriv f y * B y)
        (deriv (deriv f) 0 * B 0 + deriv f 0 * deriv B 0) 0 := by
      have hdF1 : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 := by
        rw [← iteratedDeriv_one]
        exact (hf3.differentiable_iteratedDeriv 1 (by norm_num) 0).hasDerivAt
      have hdB0 := ((hB_cd.differentiable (by norm_num)) 0).hasDerivAt
      exact hdF1.fun_mul hdB0
    have hD2 : HasDerivAt (fun y => (f y - 1) * deriv B y)
        (deriv f 0 * deriv B 0 + (f 0 - 1) * deriv (deriv B) 0) 0 := by
      have hdF := ((hf3.differentiable (by norm_num)) 0).hasDerivAt.sub_const 1
      have hdB1 : HasDerivAt (deriv B) (deriv (deriv B) 0) 0 := by
        rw [← iteratedDeriv_one]
        exact (hB_cd.differentiable_iteratedDeriv 1 (by norm_num) 0).hasDerivAt
      exact hdF.fun_mul hdB1
    have hSum := (hD1.fun_add hD2).congr_of_eventuallyEq hfg1
    rw [hSum.deriv, hf0, hf1]
    ring
  have hgSq : g = fun y => y ^ 2 := funext hEqSq
  have hRHS2 : deriv (deriv g) 0 = 2 := by
    rw [hgSq]
    have h1 : deriv (fun y : ℝ => y ^ 2) = fun y => 2 * y := by
      funext y
      simp
    rw [h1]
    simp
  have hCurvFormula : deriv (deriv f) 0 * B 0 = 2 := hd2g.symm.trans hRHS2
  have hB0_pos : 0 < B 0 := Real.rpow_pos_of_pos (hBasePos 0) _
  have hCurvPos : 0 < deriv (deriv f) 0 := by
    by_contra hle
    have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hle) hB0_pos.le
    linarith only [hCurvFormula, this]
  have hFF : S04.Prop02ForcingCoordinates.forcingFactor δ hδ 0 = (deriv (deriv f) 0)⁻¹ := by
    have hδ0 : 0 < δ := by linarith only [hδ]
    have hB0_eq : B 0 = (2 * δ) ^ (2 * δ - 1) := by
      change (f 0 + (2 * δ - 1)) ^ (2 * δ - 1) = (2 * δ) ^ (2 * δ - 1)
      rw [hf0]
      congr 1; ring
    have hFF0 : S04.Prop02ForcingCoordinates.forcingFactor δ hδ 0 = δ * (2 * δ) ^ (2 * δ - 2) := by
      unfold S04.Prop02ForcingCoordinates.forcingFactor
      change δ * (f 0 + (2 * δ - 1)) ^ (2 * δ - 2) = _
      rw [hf0]
      congr 2; ring
    have hPow : (2 * δ) ^ (2 * δ - 1) = (2 * δ) * (2 * δ) ^ (2 * δ - 2) := by
      rw [show 2 * δ - 1 = (2 * δ - 2) + 1 by ring, Real.rpow_add_one (by positivity), mul_comm]
    rw [hB0_eq, hPow] at hCurvFormula
    have hProd : S04.Prop02ForcingCoordinates.forcingFactor δ hδ 0 * deriv (deriv f) 0 = 1 := by
      rw [hFF0]
      calc (δ * (2 * δ) ^ (2 * δ - 2)) * deriv (deriv f) 0
          = (deriv (deriv f) 0 * ((2 * δ) * (2 * δ) ^ (2 * δ - 2))) / 2 := by ring
        _ = 2 / 2 := by rw [hCurvFormula]
        _ = 1 := by norm_num
    exact eq_inv_of_mul_eq_one_left hProd
  have hFF_deriv : deriv (S04.Prop02ForcingCoordinates.forcingFactor δ hδ) 0 = 0 := by
    have hd : HasDerivAt (fun y => δ * (f y + (2 * δ - 1)) ^ (2 * δ - 2))
        (δ * ((2 * δ - 2) * (f 0 + (2 * δ - 1)) ^ (2 * δ - 2 - 1) * deriv f 0)) 0 := by
      have hBase := ((hf3.differentiable (by norm_num)) 0).hasDerivAt.add_const (2 * δ - 1)
      have hRpow := hBase.rpow_const (p := 2 * δ - 2) (Or.inl (hBasePos 0).ne')
      exact (hRpow.const_mul δ).congr_deriv (by ring)
    have hEq := hd.deriv
    rw [hf1, mul_zero, mul_zero] at hEq
    exact hEq
  exact ⟨hCurvPos, hFF, hFF_deriv⟩

/-- Construction of the signed `S04.Prop02.Chart` on the physical neck with collar `[a - r, b' + r]`,
reparametrized by logarithmic clock `τ = inverseMinimumClock T (minimumHeight h Z center)`. -/
def physicalChart {L : ℝ} (T : WithTop ℝ)
    (h : ℝ → AddCircle L → ℝ) (u' : ℝ → Velocity L) (π : ℝ → Pressure L) (Z : ℝ → ℝ → ℝ)
    (center : ℝ → ℝ) (S_per a b' r c ε CF : ℝ) : Chart :=
  let H := labelHeight h Z
  let E := labelError 1 1 h u' π Z
  let Tc := tension 1 1 h u' π
  let m := minimumHeight h Z center
  let ℓ := curvatureLength deltaZero two_lt_deltaZero H center m
  let τ := inverseMinimumClock T m
  let a' := a - r
  let b'' := b' + r
  let S_inv := AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero H center m ℓ a' b''
  let Zneck_ab := AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero H center m a b'
  let S_ab := AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero H center m ℓ a b'
  let base : Chart :=
    { H := fun u s => H (τ u) s
      E := fun u s => E (τ u) s
      T := fun u => Tc (τ u)
      m := fun u => m (τ u)
      l := fun u => ℓ (τ u)
      centre := fun u => center (τ u)
      left := fun u => AppF.Lemma05BootstrapNeck.signedLeft deltaZero H center m a (τ u)
      right := fun u => AppF.Lemma05BootstrapNeck.signedRight deltaZero H center m b' (τ u)
      S := fun u y => S_inv (τ u) y
      slope := fun u y => deriv (S_inv (τ u)) y
      M₀ := fun u => AppF.Lemma05BootstrapModulation.modulationZero deltaZero two_lt_deltaZero E m Zneck_ab S_ab (τ u)
      M₁ := fun u => AppF.Lemma05BootstrapModulation.modulationOne deltaZero two_lt_deltaZero E m Zneck_ab S_ab (τ u)
      W := fun _ _ => 0
      periodStart := a - S_per / 4
      period := S_per
      neckStart := a
      neckEnd := b'
      Lh := heightCoordinate deltaZero (c / m 0)
      Lb := heightCoordinate deltaZero (c / m 0)
      c₀ := c
      εM := CF * (m 0 ^ (3 : ℕ) / ℓ 0) ^ (2 : ℕ)
      εW := CF * (m 0 ^ (3 : ℕ) / ℓ 0) ^ (2 : ℕ)
      εI := CF * ε * (m 0 ^ (3 : ℕ) / ℓ 0) }
  { base with
    W := fun u y => S06.Prop01.modulationProduct base u y - base.M₀ u - base.M₁ u * base.S u y }

/-- Local `ContDiffAt ℝ 4` and slope positivity of the collar chart `normalizedNeckInverse`,
plus agreement with the uncollared `[a, b']` inverse chart on `[signedLeft a, signedRight b']`. -/
theorem collar_neck_identities {tb S_per a b' r : ℝ}
    {H : ℝ → ℝ → ℝ} {center m : ℝ → ℝ}
    (htb : 0 ≤ tb) (hS : 0 < S_per) (hb_gap : b' - a < S_per / 4) (hr : 0 < r) (hrS : r < S_per / 8)
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => H t))
    (hPos : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, 0 < H t s)
    (hMin : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, H t (center t) ≤ H t s)
    (hm_eq : ∀ t ∈ Icc 0 tb, m t = H t (center t))
    (hReg : RegularNeck (Icc 0 tb) H center a b')
    (hReg_col : RegularNeck (Icc 0 tb) H center (a - r) (b' + r)) :
    let ℓ := curvatureLength deltaZero two_lt_deltaZero H center m
    let a' := a - r
    let b'' := b' + r
    let Lf := AppF.Lemma05BootstrapNeck.signedLeft deltaZero H center m a
    let Rf := AppF.Lemma05BootstrapNeck.signedRight deltaZero H center m b'
    let Lf' := AppF.Lemma05BootstrapNeck.signedLeft deltaZero H center m a'
    let Rf' := AppF.Lemma05BootstrapNeck.signedRight deltaZero H center m b''
    let S_raw := AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero H center m a' b''
    let S_norm := AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero H center m ℓ a' b''
    ContinuousOn center (Icc 0 tb) ∧
      ContinuousOn m (Icc 0 tb) ∧
      ContinuousOn ℓ (Icc 0 tb) ∧
      (∀ t ∈ Icc 0 tb, 0 < m t ∧ 0 < ℓ t) ∧
      ContinuousOn Lf (Icc 0 tb) ∧
      ContinuousOn Rf (Icc 0 tb) ∧
      AppF.Lemma05BootstrapNeck.PhysicalNeckGeometry (Icc 0 tb) a' b'' H center m ℓ ∧
      AppF.Lemma05BootstrapNeck.PhysicalNeckJets (Icc 0 tb) deltaZero a' b'' H center m ℓ ∧
      (∀ t ∈ Icc 0 tb, Lf' t < Lf t ∧ Lf t < 0 ∧ 0 < Rf t ∧ Rf t < Rf' t) ∧
      (∀ t ∈ Icc 0 tb, ∀ y ∈ Icc (Lf t) (Rf t),
        ContDiffAt ℝ 4 (S_raw t) y ∧ ContDiffAt ℝ 4 (S_norm t) y ∧
        0 < deriv (S_norm t) y ∧
        S_raw t y = AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero H center m a b' t y ∧
        H t (center t + ℓ t * S_norm t y) / m t = profile deltaZero two_lt_deltaZero y) ∧
      (∀ t ∈ Icc 0 tb, S_norm t 0 = 0 ∧ deriv (S_norm t) 0 = 1) := by
  let ℓ := curvatureLength deltaZero two_lt_deltaZero H center m
  let a' := a - r
  let b'' := b' + r
  let Lf := AppF.Lemma05BootstrapNeck.signedLeft deltaZero H center m a
  let Rf := AppF.Lemma05BootstrapNeck.signedRight deltaZero H center m b'
  let Lf' := AppF.Lemma05BootstrapNeck.signedLeft deltaZero H center m a'
  let Rf' := AppF.Lemma05BootstrapNeck.signedRight deltaZero H center m b''
  let S_raw := AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero H center m a' b''
  let S_norm := AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero H center m ℓ a' b''
  have hSub_col : Icc a' b'' ⊆ Icc a' (a' + (b'' - a')) := fun s hs =>
    ⟨hs.1, by linarith only [hs.2]⟩
  have hRegOn_col : RegularNeckOn (Icc 0 tb) H center a' (b'' - a') a' b'' :=
    ⟨hReg_col.interior, fun t ht s hs hne => by
        rw [show a' + (b'' - a') = b'' by ring] at hs
        exact hReg_col.uniqueMinimum t ht s hs hne,
      hReg_col.nondegenerate, fun t ht s hs hne => by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hReg_col.decreasing t ht s ⟨hs.1, hlt⟩).ne
        · exact (hReg_col.increasing t ht s ⟨hgt, hs.2⟩).ne'⟩
  have hGeo_mcol : PhysicalNeckGeometry (Icc 0 tb) a' b'' H center (fun t => H t (center t))
      (curvatureLength deltaZero two_lt_deltaZero H center (fun t => H t (center t))) :=
    physicalNeckGeometry_on two_lt_deltaZero hSub_col hH_jets hPos hMin hRegOn_col
  have hmC : ContinuousOn m (Icc 0 tb) := by
    have hm0C : ContinuousOn (fun t => H t (center t)) (Icc 0 tb) :=
      continuousOn_iff_continuous_domRestrict.mpr
        (hH_jets.continuous.comp (continuous_id.prodMk (continuousOn_iff_continuous_domRestrict.mp hGeo_mcol.centerContinuous)))
    exact hm0C.congr (fun t ht => hm_eq t ht)
  have hℓ_eq : ∀ t ∈ Icc 0 tb, ℓ t =
      curvatureLength deltaZero two_lt_deltaZero H center (fun t => H t (center t)) t := fun t ht => by
    unfold ℓ curvatureLength
    rw [hm_eq t ht]
  have hℓC : ContinuousOn ℓ (Icc 0 tb) := hGeo_mcol.lengthContinuous.congr hℓ_eq
  have hm_pos : ∀ t ∈ Icc 0 tb, 0 < m t := fun t ht => by
    rw [hm_eq t ht]
    exact hPos t ht (center t)
  have hℓ_pos : ∀ t ∈ Icc 0 tb, 0 < ℓ t := fun t ht => by
    rw [hℓ_eq t ht]
    exact hGeo_mcol.lengthPositive t ht
  have hGeo_col : PhysicalNeckGeometry (Icc 0 tb) a' b'' H center m ℓ :=
    ⟨hGeo_mcol.heightJets, hGeo_mcol.centerContinuous, hℓC, hGeo_mcol.centerInterior,
      hm_eq, hm_pos, hℓ_pos, fun t ht s => (hm_eq t ht).symm ▸ hMin t ht s,
      fun t ht s hs hne => (hm_eq t ht).symm ▸ hGeo_mcol.strictNeckMinimum t ht s hs hne,
      hGeo_mcol.stationary, hGeo_mcol.curvaturePositive, hGeo_mcol.noncritical⟩
  have hJets_col : PhysicalNeckJets (Icc 0 tb) deltaZero a' b'' H center m ℓ :=
    continuous_physicalNeckJets isCompact_Icc two_lt_deltaZero (by linarith [(hReg.interior 0 ⟨le_rfl, htb⟩).1, (hReg.interior 0 ⟨le_rfl, htb⟩).2, hr]) hGeo_col
  have _ : 0 < S_per := hS
  have _ : b' - a < S_per / 4 := hb_gap
  have _ : r < S_per / 8 := hrS
  have hSub_ab : Icc a b' ⊆ Icc a' (a' + S_per) := fun s hs =>
    ⟨by linarith [hs.1, hr], by linarith [hs.2, hb_gap, hr, hrS]⟩
  have hGeo_ab : PhysicalNeckGeometry (Icc 0 tb) a b' H center m ℓ :=
    ⟨hGeo_mcol.heightJets, hGeo_mcol.centerContinuous, hℓC, hReg.interior, hm_eq, hm_pos, hℓ_pos,
      fun t ht s => (hm_eq t ht).symm ▸ hMin t ht s,
      fun t ht s hs hne => (hm_eq t ht).symm ▸ hGeo_mcol.strictNeckMinimum t ht s ⟨by linarith [hs.1, hr], by linarith [hs.2, hr]⟩ hne,
      hGeo_mcol.stationary, hGeo_mcol.curvaturePositive, fun t ht s hs hne => hGeo_mcol.noncritical t ht s ⟨by linarith [hs.1, hr], by linarith [hs.2, hr]⟩ hne⟩
  have hJets_ab : PhysicalNeckJets (Icc 0 tb) deltaZero a b' H center m ℓ :=
    continuous_physicalNeckJets isCompact_Icc two_lt_deltaZero
      ((hReg.interior 0 ⟨le_rfl, htb⟩).1.trans (hReg.interior 0 ⟨le_rfl, htb⟩).2) hGeo_ab
  have hOrdPts : ∀ t ∈ Icc 0 tb, Lf' t < Lf t ∧ Lf t < 0 ∧ 0 < Rf t ∧ Rf t < Rf' t := fun t ht => by
    have hCenter := hReg.interior t ht
    have hFwd := hJets_col.strictMono t ht
    have ha'_in : a' ∈ Icc a' b'' := ⟨le_rfl, by linarith [hCenter.1, hCenter.2, hr]⟩
    have ha_in : a ∈ Icc a' b'' := ⟨by linarith [hr], by linarith [hCenter.1, hCenter.2, hr]⟩
    have hc_in : center t ∈ Icc a' b'' := ⟨by linarith [hCenter.1, hr], by linarith [hCenter.2, hr]⟩
    have hb_in : b' ∈ Icc a' b'' := ⟨by linarith [hCenter.1, hCenter.2, hr], by linarith [hr]⟩
    have hb''_in : b'' ∈ Icc a' b'' := ⟨by linarith [hCenter.1, hCenter.2, hr], le_rfl⟩
    have hC0 : AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m t (center t) = 0 := by
      dsimp only [AppF.Lemma05BootstrapNeck.signedForward, AppF.Lemma06ChartLimit.signedChart]
      rw [ite_eq_right (lt_irrefl _), hm_eq t ht, div_self (hPos t ht (center t)).ne',
        heightCoordinate_one]
    have hLa' : Lf' t = AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m t a' := by
      simp [Lf', AppF.Lemma05BootstrapNeck.signedLeft, AppF.Lemma05BootstrapNeck.signedForward,
        AppF.Lemma06ChartLimit.signedChart, show a' < center t by linarith [hCenter.1, hr]]
    have hLa : Lf t = AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m t a := by
      simp [Lf, AppF.Lemma05BootstrapNeck.signedLeft, AppF.Lemma05BootstrapNeck.signedForward,
        AppF.Lemma06ChartLimit.signedChart, hCenter.1]
    have hRb : Rf t = AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m t b' := by
      simp [Rf, AppF.Lemma05BootstrapNeck.signedRight, AppF.Lemma05BootstrapNeck.signedForward,
        AppF.Lemma06ChartLimit.signedChart, not_lt.mpr hCenter.2.le]
    have hRb'' : Rf' t = AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m t b'' := by
      have hnb : ¬ b'' < center t := not_lt.mpr (by linarith [hCenter.2, hr] : center t ≤ b'')
      simp [Rf', AppF.Lemma05BootstrapNeck.signedRight, AppF.Lemma05BootstrapNeck.signedForward,
        AppF.Lemma06ChartLimit.signedChart, hnb]
    rw [hLa', hLa, hRb, hRb'', ← hC0]
    exact ⟨hFwd ha'_in ha_in (by linarith [hr]), hFwd ha_in hc_in hCenter.1,
      hFwd hc_in hb_in hCenter.2, hFwd hb_in hb''_in (by linarith [hr])⟩
  have hPointwise : ∀ t ∈ Icc 0 tb, ∀ y ∈ Icc (Lf t) (Rf t),
      ContDiffAt ℝ 4 (S_raw t) y ∧ ContDiffAt ℝ 4 (S_norm t) y ∧
      0 < deriv (S_norm t) y ∧
      S_raw t y = AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero H center m a b' t y ∧
      H t (center t + ℓ t * S_norm t y) / m t = profile deltaZero two_lt_deltaZero y := by
    intro t ht y hy
    have hOrd := hOrdPts t ht
    have hyIoo : y ∈ Ioo (Lf' t) (Rf' t) := ⟨hOrd.1.trans_le hy.1, hy.2.trans_lt hOrd.2.2.2⟩
    have hyMem : y ∈ Icc (Lf' t) (Rf' t) := Ioo_subset_Icc_self hyIoo
    have hCD_raw : ContDiffAt ℝ 4 (S_raw t) y :=
      (hJets_col.rawContDiff t ht).contDiffAt (Icc_mem_nhds hyIoo.1 hyIoo.2)
    have hCD_norm : ContDiffAt ℝ 4 (S_norm t) y :=
      (hCD_raw.sub contDiffAt_const).div_const (ℓ t)
    have hS_maps := hJets_col.rawMapsTo t ht hyMem
    have hS_eq := hJets_col.rawRightInverse t ht hyMem
    have hEq_ab : S_raw t y = AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero H center m a b' t y := by
      have hy_ab : y ∈ Icc (Lf t) (Rf t) := hy
      have hMaps_ab := hJets_ab.rawMapsTo t ht hy_ab
      have hMaps_col : AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero H center m a b' t y ∈ Icc a' b'' :=
        ⟨by linarith [hMaps_ab.1, hr], by linarith [hMaps_ab.2, hr]⟩
      have hRight_ab := hJets_ab.rawRightInverse t ht hy_ab
      exact hJets_col.strictMono t ht |>.injOn hS_maps hMaps_col (hS_eq.trans hRight_ab.symm)
    have hProfile : H t (center t + ℓ t * S_norm t y) / m t = profile deltaZero two_lt_deltaZero y := by
      have hArg : center t + ℓ t * S_norm t y = S_raw t y := by
        dsimp only [S_norm, AppF.Lemma05BootstrapNeck.normalizedNeckInverse]
        rw [mul_div_cancel₀ _ (hℓ_pos t ht).ne']
        ring
      rw [hArg]
      have hFwdEq : AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m t (S_raw t y) = y := hS_eq
      change AppF.Lemma06ChartLimit.signedChart deltaZero (center t) (H t (S_raw t y) / m t) (S_raw t y) = y at hFwdEq
      have hx1 : 1 ≤ H t (S_raw t y) / m t := (le_div_iff₀ (hm_pos t ht)).mpr (by
        rw [one_mul, hm_eq t ht]; exact hMin t ht _)
      have hAbs : heightCoordinate deltaZero (H t (S_raw t y) / m t) = |y| := by
        by_cases hlt : S_raw t y < center t
        · rw [AppF.Lemma06ChartLimit.signedChart, ite_eq_left hlt] at hFwdEq
          have hPosHC : heightCoordinate deltaZero (H t (S_raw t y) / m t) = -y := by
            linarith only [hFwdEq]
          rw [hPosHC, abs_of_nonpos (by linarith only [hPosHC, heightCoordinate_nonneg two_lt_deltaZero hx1])]
        · rw [AppF.Lemma06ChartLimit.signedChart, ite_eq_right hlt] at hFwdEq
          rw [hFwdEq, abs_of_nonneg (hFwdEq ▸ heightCoordinate_nonneg two_lt_deltaZero hx1)]
      exact eq_profile_of_heightCoordinate_eq two_lt_deltaZero hx1 hAbs
    have hSlopePos : 0 < deriv (S_norm t) y := by
      let s := S_raw t y
      have hs : s ∈ Icc a' b'' := hS_maps
      have hX_cd : ContDiff ℝ 2 (fun x => H t x / m t) :=
        ((hH_jets.slices ⟨t, ht⟩).of_le (by norm_num : (2 : ℕ∞ω) ≤ 10)).div_const (m t)
      have hSignPos : 0 < deriv (AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m t) s := by
        apply AppF.Lemma05ChartSlope.deriv_signedChart_pos_on two_lt_deltaZero hX_cd
          (Ioo_subset_Icc_self (hReg_col.interior t ht))
          (by rw [hm_eq t ht, div_self (hPos t ht (center t)).ne'])
          (by simp only [deriv_div_const, hGeo_col.stationary t ht, zero_div])
          (by
            have hd1 : deriv (fun x => H t x / m t) = fun x => deriv (H t) x / m t :=
              funext fun x => by simp only [deriv_div_const]
            rw [hd1, deriv_div_const]
            exact div_pos (hReg.nondegenerate t ht) (hm_pos t ht))
          (fun x hx hne => (lt_div_iff₀ (hm_pos t ht)).mpr (by
            rw [one_mul]
            exact hGeo_col.strictNeckMinimum t ht x hx hne))
          (fun x hx hne => by
            rw [deriv_div_const]
            exact div_ne_zero (hGeo_col.noncritical t ht x hx hne) (hm_pos t ht).ne')
          s hs
      have hSignDiff : DifferentiableAt ℝ
          (AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m t) s := by
        by_cases hsc : s = center t
        · rw [hsc]
          exact (AppF.Lemma06ChartLimit.hasDerivAt_signedChart_at_minimum two_lt_deltaZero hX_cd
            (by rw [hm_eq t ht, div_self (hPos t ht (center t)).ne'])
            (by simp only [deriv_div_const, hGeo_col.stationary t ht, zero_div])).differentiableAt
        · have hGt : 1 < H t s / m t := (lt_div_iff₀ (hm_pos t ht)).mpr (by
            rw [one_mul]; exact hGeo_col.strictNeckMinimum t ht s hs hsc)
          have hHD := Similarity.hasDerivAt_heightCoordinate (one_lt_two.trans two_lt_deltaZero) hGt
          have hComp : HasDerivAt (fun x => heightCoordinate deltaZero (H t x / m t))
              (deriv (heightCoordinate deltaZero) (H t s / m t) * (deriv (H t) s / m t)) s := by
            simpa only [Function.comp_def, deriv_div_const] using
              hHD.differentiableAt.hasDerivAt.comp s ((hX_cd.differentiable (by norm_num) s).hasDerivAt)
          rcases lt_or_gt_of_ne hsc with hlt | hgt
          · refine (hComp.neg.congr_of_eventuallyEq ?_).differentiableAt
            filter_upwards [Iio_mem_nhds hlt] with x hx
            exact ite_eq_left hx
          · refine (hComp.congr_of_eventuallyEq ?_).differentiableAt
            filter_upwards [Ioi_mem_nhds hgt] with x hx
            exact ite_eq_right (not_lt.mpr hx.le)
      have hRawDeriv : HasDerivAt (S_raw t) (deriv (S_raw t) y) y :=
        (hCD_raw.differentiableAt (by norm_num)).hasDerivAt
      have hCompInv : HasDerivAt
          (fun w => AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m t (S_raw t w))
          (deriv (AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m t) s * deriv (S_raw t) y) y := by
        simpa only [Function.comp_def] using hSignDiff.hasDerivAt.comp y hRawDeriv
      have hCompId : HasDerivAt
          (fun w => AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m t (S_raw t w)) 1 y := by
        refine (hasDerivAt_id y).congr_of_eventuallyEq ?_
        filter_upwards [Icc_mem_nhds hyIoo.1 hyIoo.2] with w hw
        exact hJets_col.rawRightInverse t ht hw
      have hProdOne : deriv (AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m t) s *
          deriv (S_raw t) y = 1 := hCompInv.unique hCompId
      have hRawPos : 0 < deriv (S_raw t) y := by
        by_contra hle
        have hBad := mul_nonpos_of_nonneg_of_nonpos hSignPos.le (le_of_not_gt hle)
        linarith only [hProdOne, hBad]
      have hDerivNorm : deriv (S_norm t) y = deriv (S_raw t) y / ℓ t :=
        ((hRawDeriv.sub_const (center t)).div_const (ℓ t)).deriv
      rw [hDerivNorm]
      exact div_pos hRawPos (hℓ_pos t ht)
    exact ⟨hCD_raw, hCD_norm, hSlopePos, hEq_ab, hProfile⟩
  refine ⟨hGeo_col.centerContinuous, hmC, hℓC, fun t ht => ⟨hm_pos t ht, hℓ_pos t ht⟩,
    hJets_ab.leftContinuous, hJets_ab.rightContinuous, hGeo_col, hJets_col, hOrdPts, hPointwise, ?_⟩
  intro t ht
  have hOrd := hOrdPts t ht
  have h0Mem : (0 : ℝ) ∈ Icc (Lf t) (Rf t) := ⟨hOrd.2.1.le, hOrd.2.2.1.le⟩
  have hC0 : AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m t (center t) = 0 := by
    dsimp only [AppF.Lemma05BootstrapNeck.signedForward, AppF.Lemma06ChartLimit.signedChart]
    rw [ite_eq_right (lt_irrefl _), hm_eq t ht, div_self (hPos t ht (center t)).ne', heightCoordinate_one]
  have hcIn : center t ∈ Icc a' b'' := Ioo_subset_Icc_self (hGeo_col.centerInterior t ht)
  have hRaw0 : S_raw t 0 = center t := by
    simpa only [hC0] using hJets_col.rawLeftInverse t ht hcIn
  have hNorm0 : S_norm t 0 = 0 := by
    change (S_raw t 0 - center t) / ℓ t = 0
    rw [hRaw0, sub_self, zero_div]
  refine ⟨hNorm0, ?_⟩
  obtain ⟨hCD_raw0, hCD_norm0, hSlopePos0, _, _⟩ := hPointwise t ht 0 h0Mem
  let g (x : ℝ) := H t (center t + ℓ t * x) / m t
  have hgCD : ContDiff ℝ 4 g :=
    (((hH_jets.slices ⟨t, ht⟩).of_le (by norm_num : (4 : ℕ∞ω) ≤ 10)).comp
      (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const (m t)
  have hfgEq : ∀ᶠ y in 𝓝 (0 : ℝ), g (S_norm t y) = profile deltaZero two_lt_deltaZero y := by
    filter_upwards [Icc_mem_nhds hOrd.2.1 hOrd.2.2.1] with y hy
    exact (hPointwise t ht y hy).2.2.2.2
  have hg0' : deriv g 0 = 0 := by
    have hLin : HasDerivAt (fun x : ℝ => center t + ℓ t * x) (ℓ t) (0 : ℝ) := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul (ℓ t)).const_add (center t)
    have hH0 : HasDerivAt (H t) 0 (center t + ℓ t * 0) := by
      have hh := (((hH_jets.slices ⟨t, ht⟩).of_le (by norm_num : (2 : ℕ∞ω) ≤ 10)).differentiable
        (by norm_num) (center t)).hasDerivAt
      rw [hGeo_col.stationary t ht] at hh
      simpa only [mul_zero, add_zero] using hh
    have hd := ((hH0.comp (0 : ℝ) hLin).div_const (m t)).deriv
    simpa only [Function.comp_apply, mul_zero, add_zero, zero_mul, zero_div] using hd
  have hg0'' : deriv (deriv g) 0 = deriv (deriv (profile deltaZero two_lt_deltaZero)) 0 := by
    have hCurvDef : ℓ t ^ 2 = m t * deriv (deriv (profile deltaZero two_lt_deltaZero)) 0 /
        deriv (deriv (H t)) (center t) := by
      unfold ℓ curvatureLength
      rw [hm_eq t ht, Real.sq_sqrt]
      · rfl
      · exact div_nonneg (mul_nonneg (hPos t ht _).le (profile_deriv_two_zero_pos_and_forcingFactor two_lt_deltaZero).1.le)
          (hGeo_col.curvaturePositive t ht).le
    have hDiffg : deriv (deriv g) 0 = ℓ t ^ 2 * deriv (deriv (H t)) (center t) / m t := by
      have hHt : ContDiff ℝ 2 (H t) := (hH_jets.slices ⟨t, ht⟩).of_le (by norm_num : (2 : ℕ∞ω) ≤ 10)
      have hTr : ContDiff ℝ 2 (fun x => H t (center t + x)) := hHt.comp (contDiff_const.add contDiff_id)
      have hg' : g = fun x => (fun z => H t (center t + z)) (ℓ t * x) / m t := rfl
      rw [← iteratedDeriv_one (f := deriv g), ← iteratedDeriv_succ', hg', iteratedDeriv_div_const,
        iteratedDeriv_comp_const_mul hTr]
      change ℓ t ^ 2 * iteratedDeriv 2 (fun z => H t (center t + z)) (ℓ t * 0) / m t = _
      rw [mul_zero, iteratedDeriv_comp_const_add]
      dsimp only
      rw [add_zero, iteratedDeriv_succ, iteratedDeriv_one]
    rw [hDiffg, hCurvDef, div_mul_cancel₀ _ (hGeo_col.curvaturePositive t ht).ne',
      mul_div_cancel_left₀ _ (hm_pos t ht).ne']
  have hChain2 : deriv (deriv (fun y => g (S_norm t y))) 0 =
      deriv (deriv g) (S_norm t 0) * (deriv (S_norm t) 0) ^ 2 +
      deriv g (S_norm t 0) * deriv (deriv (S_norm t)) 0 := by
    have hNear : ∀ᶠ y in 𝓝 0, deriv (fun w => g (S_norm t w)) y =
        deriv g (S_norm t y) * deriv (S_norm t) y := by
      filter_upwards [Icc_mem_nhds hOrd.2.1 hOrd.2.2.1] with y hy
      have hSy := ((hPointwise t ht y hy).2.1.differentiableAt (by norm_num)).hasDerivAt
      have hgSy := ((hgCD.differentiable (by norm_num)) (S_norm t y)).hasDerivAt
      exact (hgSy.comp y hSy).deriv
    have hD1 : HasDerivAt (fun y => deriv g (S_norm t y))
        (deriv (deriv g) (S_norm t 0) * deriv (S_norm t) 0) 0 := by
      have hg1 : HasDerivAt (deriv g) (deriv (deriv g) (S_norm t 0)) (S_norm t 0) := by
        rw [← iteratedDeriv_one]
        exact (hgCD.differentiable_iteratedDeriv 1 (by norm_num) _).hasDerivAt
      exact hg1.comp 0 (hCD_norm0.differentiableAt (by norm_num)).hasDerivAt
    have hD2 : HasDerivAt (deriv (S_norm t)) (deriv (deriv (S_norm t)) 0) 0 := by
      have hS1 : ContDiffAt ℝ (1 : ℕ) (deriv (S_norm t)) 0 := by
        have hW := (hCD_norm0.contDiffWithinAt (s := univ)).derivWithin uniqueDiffOn_univ
          (by norm_num : ((1 : ℕ) + 1 : ℕ∞ω) ≤ 4) (mem_univ 0)
        simpa only [derivWithin_univ] using hW.contDiffAt univ_mem
      exact (hS1.differentiableAt (by norm_num)).hasDerivAt
    have hMul := (hD1.fun_mul hD2).congr_of_eventuallyEq hNear
    rw [hMul.deriv]
    ring
  have hRHS_eq : deriv (deriv (fun y => g (S_norm t y))) 0 =
      deriv (deriv (profile deltaZero two_lt_deltaZero)) 0 :=
    (Filter.EventuallyEq.deriv (Filter.EventuallyEq.deriv hfgEq)).eq_of_nhds
  rw [hNorm0, hg0', hg0'', zero_mul, add_zero] at hChain2
  have hSq1 : (deriv (S_norm t) 0) ^ 2 = 1 := by
    have hPosC := (profile_deriv_two_zero_pos_and_forcingFactor two_lt_deltaZero).1
    have hEq := hChain2.symm.trans hRHS_eq
    nlinarith [hPosC]
  nlinarith [hSq1, hSlopePos0]

/-- `InitialHypotheses`, strict chart smallness margins, and initial endpoint tail bound
for `physicalChart` from `InitialBounds` and `initial_neck_alignment_uncond`. -/
theorem initialHypotheses_physicalChart_uncond {L₁ L ε s c κ b d Bd CF cLambda CLambda bEnd BEnd ηp stage dStar
    tb S_per a b' r : ℝ} [Fact (0 < L)]
    (f : PositiveInitialNeckClass L s c κ (-(L / 2)) (-b) (-d) d b (L / 2))
    (hs : 23 / 2 < s) (hc : 0 < c) (hCF : 0 ≤ CF) (hε : 0 < ε)
    (e : ℝ ≃o ℝ) (hInit : InitialBounds (L₁ := L₁) (modelScalarParameters _ weight_le)
      f e ε Bd CF cLambda CLambda bEnd BEnd ηp stage dStar)
    {T : WithTop ℝ} {h : ℝ → AddCircle L → ℝ} {u' : ℝ → Velocity L} {π : ℝ → Pressure L}
    {A_red Z : ℝ → ℝ → ℝ}
    (hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u' π A_red Z)
    (hEv0 : h 0 = f.val.val.continuousProfile)
    (htb : tb ∈ lifespan T)
    {origin : ℝ} {center : ℝ → ℝ}
    (hS : S_per = volumePeriod h 0) (hS_pos : 0 < S_per)
    (hInitNeck : IsInitialSublevelNeck (labelHeight h Z 0) c origin S_per a b')
    (hReg : RegularNeck (Icc 0 tb) (labelHeight h Z) center a b')
    (hmC_life : ContinuousOn (minimumHeight h Z center) (lifespan T))
    (hmPos_life : ∀ t ∈ lifespan T, 0 < minimumHeight h Z center t)
    (hm_eq : ∀ t ∈ Icc 0 tb, minimumHeight h Z center t = labelHeight h Z t (center t))
    (hr : 0 < r) (hrS : r < S_per / 8)
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t))
    (hPos : ∀ t ∈ Icc 0 tb, ∀ x : ℝ, 0 < labelHeight h Z t x)
    (hMin : ∀ t ∈ Icc 0 tb, ∀ x : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t x)
    (hReg_col : RegularNeck (Icc 0 tb) (labelHeight h Z) center (a - r) (b' + r)) :
    let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
    S_per = f.volumePeriod ∧
      b' - a < S_per / 4 ∧
      phys.left 0 = -phys.Lh ∧
      phys.right 0 = phys.Lh ∧
      phys.Lh = heightCoordinate deltaZero (c / f.val.minHeight) ∧
      InitialHypotheses (μ := weight) phys ∧
      phys.endpointBudget parameters < 1 ∧
      phys.εM < parameters.κ / 2 ∧
      phys.smallness weight < dStar ∧
      neckParameter phys 0 * labelBracket phys.Lb ^ ((3 - deltaZero) / deltaZero) ≤
        (CLambda * (2 * BEnd) ^ ((3 - deltaZero) / deltaZero)) * ε := by
  have h0_T : (0 : ℝ) ∈ lifespan T := ⟨le_rfl, (WithTop.coe_le_coe.mpr htb.1).trans_lt htb.2⟩
  have h0_Icc : (0 : ℝ) ∈ Icc 0 tb := ⟨le_rfl, htb.1⟩
  have hInitNeck' : IsInitialSublevelNeck (labelHeight h Z 0) c origin (volumePeriod h 0) a b' :=
    hS ▸ hInitNeck
  obtain ⟨hVolPer, shift, _, ha_shift, hb_shift, _, hm0_eq, hl0_eq, hNorm_eq, hLeft_eq, hRight_eq⟩ :=
    initial_neck_alignment_uncond f hs hRed hEv0 h0_T hInitNeck' (hReg.interior 0 h0_Icc)
      (hReg.uniqueMinimum 0 h0_Icc)
  have hS_eq : S_per = f.volumePeriod := hS.trans hVolPer
  have hMargin : b' - a < S_per / 4 := by
    have hm := hInit.label_neck
    have hGapL : f.labelCentre - f.volumePeriod / 8 < f.labelLeft := hm.1
    have hGapR : f.labelRight < f.labelCentre + f.volumePeriod / 8 := hm.2
    rw [← ha_shift] at hGapL
    rw [← hb_shift] at hGapR
    rw [hS_eq]
    linarith only [hGapL, hGapR]
  have hCol := collar_neck_identities htb.1 hS_pos hMargin hr hrS hH_jets hPos hMin hm_eq hReg hReg_col
  have hClock := inverseMinimumClock_deriv_on_prefix htb hmC_life hmPos_life
  let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
  let m := minimumHeight h Z center
  let ℓ := curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center m
  have hm0 : m 0 = f.val.minHeight := (hm_eq 0 h0_Icc).trans hm0_eq
  have hl0 : ℓ 0 = f.val.curvatureScale deltaZero two_lt_deltaZero := hl0_eq
  have hτ0 : inverseMinimumClock T m 0 = 0 := hClock.2.2.2.2.2.2.2.1
  have hLh_eq : phys.Lh = heightCoordinate deltaZero (c / f.val.minHeight) := by
    dsimp only [phys, physicalChart]
    rw [show minimumHeight h Z center 0 = f.val.minHeight from hm0]
  have hLh_pos : 0 < phys.Lh := by
    rw [hLh_eq]
    exact lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hInit.lower_endpoint.le)
  have hLeft0 : phys.left 0 = -phys.Lh := by
    dsimp only [phys, physicalChart, AppF.Lemma05BootstrapNeck.signedLeft,
      AppF.Lemma05BootstrapNeck.signedForward, AppF.Lemma06ChartLimit.signedChart]
    rw [hτ0, ite_eq_left (hReg.interior 0 h0_Icc).1, hInitNeck'.leftEnd,
      show minimumHeight h Z center 0 = f.val.minHeight from hm0]
  have hRight0 : phys.right 0 = phys.Lh := by
    dsimp only [phys, physicalChart, AppF.Lemma05BootstrapNeck.signedRight,
      AppF.Lemma05BootstrapNeck.signedForward, AppF.Lemma06ChartLimit.signedChart]
    rw [hτ0, ite_eq_right (not_lt.mpr (hReg.interior 0 h0_Icc).2.le), hInitNeck'.rightEnd,
      show minimumHeight h Z center 0 = f.val.minHeight from hm0]
  have hNeck_sub : phys.neck ⊆ phys.periodSet := by
    intro x hx
    change a ≤ x ∧ x ≤ b' at hx
    change x ∈ Icc (a - S_per / 4) (a - S_per / 4 + S_per)
    exact ⟨by linarith only [hx.1, hS_pos], by linarith only [hx.2, hMargin, hS_pos]⟩
  have hS0_eq : ∀ y ∈ Icc (-phys.Lh) phys.Lh, phys.S 0 y = e.symm y := by
    intro y hy
    have hy' : y ∈ Icc (-heightCoordinate deltaZero (c / f.val.minHeight))
        (heightCoordinate deltaZero (c / f.val.minHeight)) := by
      rwa [← hLh_eq]
    have hx_in : e.symm y ∈ Icc (f.rescaledLeft deltaZero two_lt_deltaZero)
        (f.rescaledRight deltaZero two_lt_deltaZero) := by
      rw [← hInit.signed_geometry.inverse_image]
      exact mem_image_of_mem _ hy'
    let x := e.symm y
    let s₀ := center 0 + ℓ 0 * x
    have hℓ0_pos : 0 < ℓ 0 := (hCol.2.2.2.1 0 h0_Icc).2
    have hs₀_in : s₀ ∈ Icc (a - r) (b' + r) := by
      have ha_res : (a - center 0) / ℓ 0 ≤ x := hLeft_eq.symm ▸ hx_in.1
      have hb_res : x ≤ (b' - center 0) / ℓ 0 := hRight_eq.symm ▸ hx_in.2
      have hMulL := (div_le_iff₀ hℓ0_pos).mp ha_res
      have hMulR := (le_div_iff₀ hℓ0_pos).mp hb_res
      exact ⟨by dsimp only [s₀]; linarith only [hMulL, hr],
        by dsimp only [s₀]; linarith only [hMulR, hr]⟩
    have hFwd_eq : AppF.Lemma05BootstrapNeck.signedForward deltaZero (labelHeight h Z) center m 0 s₀ = y := by
      have hSign : s₀ < center 0 ↔ x < 0 := by
        dsimp only [s₀]
        constructor
        · intro hlt
          by_contra hge
          have : 0 ≤ ℓ 0 * x := mul_nonneg hℓ0_pos.le (le_of_not_gt hge)
          linarith only [hlt, this]
        · intro hlt
          have : ℓ 0 * x < 0 := mul_neg_of_pos_of_neg hℓ0_pos hlt
          linarith only [this]
      have hHeight : labelHeight h Z 0 s₀ / m 0 = f.normalizedHeight deltaZero two_lt_deltaZero x := by
        dsimp only [s₀]
        change labelHeight h Z 0 (center 0 + ℓ 0 * x) / minimumHeight h Z center 0 = _
        rw [hm_eq 0 h0_Icc]
        exact hNorm_eq x
      change AppF.Lemma06ChartLimit.signedChart deltaZero (center 0) (labelHeight h Z 0 s₀ / m 0) s₀ = y
      have hChartEq : AppF.Lemma06ChartLimit.signedChart deltaZero (center 0) (labelHeight h Z 0 s₀ / m 0) s₀ =
          AppF.Lemma06ChartLimit.signedChart deltaZero 0 (f.normalizedHeight deltaZero two_lt_deltaZero x) x := by
        dsimp only [AppF.Lemma06ChartLimit.signedChart]
        rw [hHeight]
        by_cases hlt : x < 0
        · rw [ite_eq_left (hSign.mpr hlt), ite_eq_left hlt]
        · rw [ite_eq_right (mt hSign.mp hlt), ite_eq_right hlt]
      rw [hChartEq]
      have hFwd := hInit.signed_geometry.forward_eq hx_in
      dsimp only at hFwd
      change AppF.Lemma06ChartLimit.signedChart deltaZero 0
          (f.normalizedHeight deltaZero two_lt_deltaZero (e.symm y)) (e.symm y) = y
      rw [← hFwd, e.apply_symm_apply]
    have hRaw_eq := hCol.2.2.2.2.2.2.2.1.rawLeftInverse 0 h0_Icc hs₀_in
    rw [hFwd_eq] at hRaw_eq
    change (AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero (labelHeight h Z) center m (a - r) (b' + r)
      (inverseMinimumClock T m 0) y - center (inverseMinimumClock T m 0)) /
      ℓ (inverseMinimumClock T m 0) = x
    rw [hτ0, hRaw_eq]
    dsimp only [s₀]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hℓ0_pos.ne']
  have hSlope0_eq : ∀ y ∈ Icc (-phys.Lh) phys.Lh, phys.slope 0 y = deriv e.symm y := by
    intro y hy
    have hUniq : UniqueDiffOn ℝ (Icc (-phys.Lh) phys.Lh) :=
      uniqueDiffOn_Icc (by linarith only [hLh_pos])
    have hy0_dom : y ∈ Icc (phys.left 0) (phys.right 0) := by rwa [hLeft0, hRight0]
    have hτ0' : inverseMinimumClock T (minimumHeight h Z center) 0 = 0 := hτ0
    have hS0_fun : phys.S 0 = AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero (labelHeight h Z)
        center (minimumHeight h Z center) (curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z)
          center (minimumHeight h Z center)) (a - r) (b' + r) 0 := by
      ext w
      dsimp only [phys, physicalChart]
      rw [hτ0']
    have hCD_S : DifferentiableAt ℝ (phys.S 0) y := by
      have hy_ab : y ∈ Icc (AppF.Lemma05BootstrapNeck.signedLeft deltaZero (labelHeight h Z) center
          (minimumHeight h Z center) a 0)
          (AppF.Lemma05BootstrapNeck.signedRight deltaZero (labelHeight h Z) center
          (minimumHeight h Z center) b' 0) := by
        simpa only [phys, physicalChart, hτ0'] using hy0_dom
      have hcd := (hCol.2.2.2.2.2.2.2.2.2.1 0 h0_Icc y hy_ab).2.1
      rw [hS0_fun]
      exact hcd.differentiableAt (by norm_num)
    have hCD_e : DifferentiableAt ℝ e.symm y :=
      (hInit.inverse_smooth.differentiable (by norm_num) y)
    have hDW : derivWithin (phys.S 0) (Icc (-phys.Lh) phys.Lh) y =
        derivWithin e.symm (Icc (-phys.Lh) phys.Lh) y :=
      derivWithin_congr (fun w hw => hS0_eq w hw) (hS0_eq y hy)
    change deriv (phys.S 0) y = deriv e.symm y
    rw [← hCD_S.hasDerivAt.hasDerivWithinAt.derivWithin (hUniq y hy), hDW,
      hCD_e.hasDerivAt.hasDerivWithinAt.derivWithin (hUniq y hy)]
  have hDefectEq : phys.initialSlopeDefect weight =
      AppF.initialSignedDefect e.symm (heightCoordinate deltaZero (c / f.val.minHeight))
        (weight / responseRate deltaZero) := by
    let eChart : Chart := { phys with S := fun _ => e.symm, slope := fun _ => deriv e.symm }
    have hEq_charts : phys.initialSlopeDefect weight = eChart.initialSlopeDefect weight := by
      dsimp only [Chart.initialSlopeDefect, Chart.initialSlopeDefectSet]
      congr 1
      ext d
      constructor
      · rintro ⟨y, hy, hy0, rfl⟩
        exact ⟨y, hy, hy0, by rw [hSlope0_eq y hy]⟩
      · rintro ⟨y, hy, hy0, rfl⟩
        exact ⟨y, hy, hy0, by change |deriv e.symm y - 1| / _ = _; rw [← hSlope0_eq y hy]⟩
    have hWle : weight / responseRate deltaZero ≤ 1 := by
      have hG : 0 < responseRate deltaZero := Similarity.responseRate_pos two_lt_deltaZero
      have hGhalf : (1 / 2 : ℝ) < responseRate deltaZero := by
        unfold Similarity.responseRate Similarity.qOfDelta
        have hδ : deltaZero < 9 / 4 := by linarith only [deltaZero_bounds.2]
        have h1 : (0 : ℝ) < 2 * (deltaZero - 1) := by linarith only [two_lt_deltaZero]
        rw [div_sub_one h1.ne']
        have hNum : deltaZero * ((2 * deltaZero - 1) - 2 * (deltaZero - 1)) = deltaZero := by ring
        rw [mul_div_assoc', hNum]
        exact (lt_div_iff₀ h1).2 (by linarith only [two_lt_deltaZero])
      exact (div_le_one hG).mpr (by linarith only [weight_spec.2.1, hGhalf])
    have hSigned := AppF.initialSignedDefect_eq_chart eChart weight hLh_pos hWle
      (hInit.inverse_smooth.of_le (by norm_num : (2 : ℕ∞ω) ≤ 4))
      hInit.signed_geometry.inverse_deriv_zero.deriv (fun _ _ => rfl)
    have hLh_e : eChart.Lh = heightCoordinate deltaZero (c / f.val.minHeight) := hLh_eq
    rw [hEq_charts, ← hSigned, hLh_e]
  have hDefect_bdd : BddAbove (phys.initialSlopeDefectSet weight) := by
    have hD1 : ContDiff ℝ 1 (deriv e.symm) :=
      (hInit.inverse_smooth.of_le (by norm_num : (2 : ℕ∞ω) ≤ 4)).deriv'
    have hD2_cont : Continuous (deriv (deriv e.symm)) := hD1.continuous_deriv_one
    obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := -phys.Lh) (b := phys.Lh)).exists_bound_of_continuousOn
      hD2_cont.continuousOn
    refine ⟨|M₂| * max 1 (phys.Lh ^ (1 - weight / responseRate deltaZero)), ?_⟩
    rintro d ⟨y, hy, hy0, rfl⟩
    rw [hSlope0_eq y hy]
    have h0_mem : (0 : ℝ) ∈ Icc (-phys.Lh) phys.Lh := ⟨by linarith only [hLh_pos], hLh_pos.le⟩
    have hDeriv0 : deriv e.symm 0 = 1 := hInit.signed_geometry.inverse_deriv_zero.deriv
    have hMVT := (convex_Icc (-phys.Lh) phys.Lh).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv e.symm) (f' := deriv (deriv e.symm))
      (fun x _ => (hD1.differentiable (by norm_num) x).hasDerivAt.hasDerivWithinAt)
      (fun x hx => by
        have hMx := hM₂ x hx
        simpa only [Real.norm_eq_abs] using hMx.trans (le_abs_self M₂))
      h0_mem hy
    rw [hDeriv0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hMVT
    have hrPos : 0 < |y| ^ (weight / responseRate deltaZero) :=
      Real.rpow_pos_of_pos (abs_pos.mpr hy0) _
    apply (div_le_iff₀ hrPos).mpr
    have hExp : 0 ≤ 1 - weight / responseRate deltaZero := by
      have hW := weight_spec.2.1
      have hG := Similarity.responseRate_pos two_lt_deltaZero
      have hGhalf : (1 / 2 : ℝ) < responseRate deltaZero := by
        unfold Similarity.responseRate Similarity.qOfDelta
        have hδ : deltaZero < 9 / 4 := by linarith only [deltaZero_bounds.2]
        have h1 : (0 : ℝ) < 2 * (deltaZero - 1) := by linarith only [two_lt_deltaZero]
        rw [div_sub_one h1.ne']
        have hNum : deltaZero * ((2 * deltaZero - 1) - 2 * (deltaZero - 1)) = deltaZero := by ring
        rw [mul_div_assoc', hNum]
        exact (lt_div_iff₀ h1).2 (by linarith only [two_lt_deltaZero])
      have : weight / responseRate deltaZero ≤ (1 / 100) / (1 / 2) :=
        div_le_div_of_nonneg_right hW (by positivity) |>.trans
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hGhalf.le)
      linarith only [this]
    have hy_le : |y| ≤ phys.Lh := abs_le.mpr hy
    have hPow1 : |y| ^ (1 - weight / responseRate deltaZero) * |y| ^ (weight / responseRate deltaZero) = |y| := by
      rw [← Real.rpow_add (abs_pos.mpr hy0), sub_add_cancel, Real.rpow_one]
    have hPowBound : |y| ^ (1 - weight / responseRate deltaZero) ≤ max 1 (phys.Lh ^ (1 - weight / responseRate deltaZero)) :=
      (Real.rpow_le_rpow (abs_nonneg y) hy_le hExp).trans (le_max_right _ _)
    calc |deriv e.symm y - 1| ≤ |M₂| * |y| := by linarith only [hMVT]
      _ = |M₂| * |y| ^ (1 - weight / responseRate deltaZero) * |y| ^ (weight / responseRate deltaZero) := by
          rw [mul_assoc, hPow1]
      _ ≤ |M₂| * max 1 (phys.Lh ^ (1 - weight / responseRate deltaZero)) * |y| ^ (weight / responseRate deltaZero) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowBound (abs_nonneg M₂)) hrPos.le
  have hIH : InitialHypotheses (μ := weight) phys :=
    { period_pos := hS_pos
      neck_subset := hNeck_sub
      core_lower := by
        rw [hLh_eq]
        exact (Real.exp_le_exp.mpr (by rfl)).trans (le_trans (le_max_left _ _) hInit.lower_endpoint.le)
      initial_core := by
        intro y hy
        change y ∈ Icc (phys.left 0) (phys.right 0)
        rw [hLeft0, hRight0]
        exact hy
      initial_box := by
        intro y hy
        change y ∈ Icc (phys.left 0) (phys.right 0) at hy
        rw [hLeft0, hRight0] at hy
        exact hy
      exterior_height_pos := hc
      modulation_nonneg := by
        dsimp only [phys, physicalChart]
        exact mul_nonneg hCF (sq_nonneg _)
      forcing_nonneg := by
        dsimp only [phys, physicalChart]
        exact mul_nonneg hCF (sq_nonneg _)
      forcing_moment_nonneg := by
        dsimp only [phys, physicalChart]
        exact mul_nonneg (mul_nonneg hCF hε.le)
          (div_pos (pow_pos (hCol.2.2.2.1 0 h0_Icc).1 3) (hCol.2.2.2.1 0 h0_Icc).2).le
      finite_initial_defect := hDefect_bdd }
  have hBudgets : phys.endpointBudget parameters < 1 ∧ phys.εM < parameters.κ / 2 ∧
      phys.smallness weight < dStar := by
    have hScalar := hInit.scalar_bounds
    have hIff := (AppF.initialScalarBounds_iff_chart_budgets (modelScalarParameters weight weight_le) phys
      rfl (by dsimp only [phys, physicalChart, neckParameter]; rw [hτ0])
      (by dsimp only [phys, physicalChart, neckParameter]; rw [hτ0])
      (by dsimp only [phys, physicalChart, neckParameter]; rw [hτ0])).mp
      (by
        have hPer_eq : phys.period = f.volumePeriod := hS_eq
        have hm_eq0 : phys.m 0 = f.val.minHeight := by
          dsimp only [phys, physicalChart]; rw [hτ0]; exact hm0
        have hl_eq0 : phys.l 0 = f.val.curvatureScale deltaZero two_lt_deltaZero := by
          dsimp only [phys, physicalChart]; rw [hτ0]; exact hl0
        have hc0_eq : phys.c₀ = c := rfl
        simpa only [hPer_eq, hm_eq0, hl_eq0, hLh_eq, hDefectEq, hc0_eq] using hScalar)
    have ha₁ : parameters.a₁ = (modelScalarParameters weight weight_le).a₁ := rfl
    have hA₁ : parameters.A₁ = (modelScalarParameters weight weight_le).A₁ := rfl
    have hκEq : parameters.κ = (modelScalarParameters weight weight_le).κ := rfl
    have hθEq : parameters.θ = (modelScalarParameters weight weight_le).θ := rfl
    refine ⟨?_, ?_, hIff.2.2⟩
    · simpa only [Chart.endpointBudget, ha₁, hA₁, hκEq, hθEq] using hIff.1
    · simpa only [hκEq] using hIff.2.1
  have hTail : neckParameter phys 0 * labelBracket phys.Lb ^ ((3 - deltaZero) / deltaZero) ≤
      (CLambda * (2 * BEnd) ^ ((3 - deltaZero) / deltaZero)) * ε := by
    have hm_pos0 : 0 < phys.m 0 := by
      dsimp only [phys, physicalChart]; rw [hτ0]; exact (hCol.2.2.2.1 0 h0_Icc).1
    have hl_pos0 : 0 < phys.l 0 := by
      dsimp only [phys, physicalChart]; rw [hτ0]; exact (hCol.2.2.2.1 0 h0_Icc).2
    have hLb_eq0 : phys.Lb = heightCoordinate deltaZero (c / f.val.minHeight) := hLh_eq
    have hm0_val : phys.m 0 = f.val.minHeight := by dsimp only [phys, physicalChart]; rw [hτ0]; exact hm0
    have hl0_val : phys.l 0 = f.val.curvatureScale deltaZero two_lt_deltaZero := by
      dsimp only [phys, physicalChart]; rw [hτ0]; exact hl0
    have hRad0 : signedRadius phys 0 = phys.Lb := by
      dsimp only [signedRadius]
      rw [hLeft0, hRight0, abs_neg, abs_of_pos hLh_pos, max_self]
      rfl
    have hLb_ge1 : 1 ≤ signedRadius phys 0 := by
      rw [hRad0, hLb_eq0]
      linarith only [le_trans (le_max_right _ _) hInit.lower_endpoint.le]
    have hEnd_le : signedRadius phys 0 ≤ BEnd * phys.m 0 ^ (-deltaZero) := by
      rw [hRad0, hLb_eq0, hm0_val]
      exact hInit.endpoint_scale.2
    have hInv_le : phys.m 0 ^ deltaZero / phys.l 0 ≤ CLambda * ε := by
      rw [hm0_val, hl0_val]
      exact hInit.inverse_scale.2.le
    have hBEnd_pos : 0 < BEnd := by
      have hm_rpow : 0 < phys.m 0 ^ (-deltaZero) := Real.rpow_pos_of_pos hm_pos0 (-deltaZero)
      have hMul : 0 < BEnd * phys.m 0 ^ (-deltaZero) := by
        linarith only [hLb_ge1, hEnd_le]
      exact pos_of_mul_pos_left hMul hm_rpow.le
    have hTail_rad := AppF.initial_forcing_tail_le hm_pos0 hl_pos0 hBEnd_pos hLb_ge1 hInv_le hEnd_le
    rwa [hRad0] at hTail_rad
  exact ⟨hS_eq, hMargin, hLeft0, hRight0, hLh_eq, hIH, hBudgets.1, hBudgets.2.1, hBudgets.2.2, hTail⟩

/-- `InitialHypotheses`, strict chart smallness margins, and initial endpoint tail bound
for `physicalChart` from `InitialBounds` and `initial_neck_alignment`. -/
theorem initialHypotheses_physicalChart {L₁ L ε s c κ b d Bd CF cLambda CLambda bEnd BEnd ηp stage dStar
    tb S_per a b' r : ℝ} [Fact (0 < L)]
    (f : PositiveInitialNeckClass L s c κ (-(L / 2)) (-b) (-d) d b (L / 2))
    (hs : 23 / 2 < s) (_hκ : 0 < κ) (hc : 0 < c) (hCF : 0 ≤ CF) (hε : 0 < ε)
    (e : ℝ ≃o ℝ) (hInit : InitialBounds (L₁ := L₁) (modelScalarParameters _ weight_le)
      f e ε Bd CF cLambda CLambda bEnd BEnd ηp stage dStar)
    {T : WithTop ℝ} {h : ℝ → AddCircle L → ℝ} {u' : ℝ → Velocity L} {π : ℝ → Pressure L}
    {A_red Z : ℝ → ℝ → ℝ}
    (hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u' π A_red Z)
    (hEv0 : h 0 = f.val.val.continuousProfile)
    (htb : tb ∈ lifespan T)
    {origin : ℝ} {center : ℝ → ℝ}
    (hS : S_per = volumePeriod h 0) (hS_pos : 0 < S_per)
    (hInitNeck : IsInitialSublevelNeck (labelHeight h Z 0) c origin S_per a b')
    (hReg : RegularNeck (Icc 0 tb) (labelHeight h Z) center a b')
    (hmC_life : ContinuousOn (minimumHeight h Z center) (lifespan T))
    (hmPos_life : ∀ t ∈ lifespan T, 0 < minimumHeight h Z center t)
    (hm_eq : ∀ t ∈ Icc 0 tb, minimumHeight h Z center t = labelHeight h Z t (center t))
    (hr : 0 < r) (hrS : r < S_per / 8)
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t))
    (hPos : ∀ t ∈ Icc 0 tb, ∀ x : ℝ, 0 < labelHeight h Z t x)
    (hMin : ∀ t ∈ Icc 0 tb, ∀ x : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t x)
    (hReg_col : RegularNeck (Icc 0 tb) (labelHeight h Z) center (a - r) (b' + r)) :
    let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
    S_per = f.volumePeriod ∧
      b' - a < S_per / 4 ∧
      phys.left 0 = -phys.Lh ∧
      phys.right 0 = phys.Lh ∧
      phys.Lh = heightCoordinate deltaZero (c / f.val.minHeight) ∧
      InitialHypotheses (μ := weight) phys ∧
      phys.endpointBudget parameters < 1 ∧
      phys.εM < parameters.κ / 2 ∧
      phys.smallness weight < dStar ∧
      neckParameter phys 0 * labelBracket phys.Lb ^ ((3 - deltaZero) / deltaZero) ≤
        (CLambda * (2 * BEnd) ^ ((3 - deltaZero) / deltaZero)) * ε :=
  initialHypotheses_physicalChart_uncond f hs hc hCF hε e hInit hRed hEv0 htb hS hS_pos
    hInitNeck hReg hmC_life hmPos_life hm_eq hr hrS hH_jets hPos hMin hReg_col

end ChartConstruction

/-! ## Step 2: Time laws, `ChartHypotheses`, `S06.Prop01.Hypotheses`, and `ScalarImprovement` -/

section TimeLawsAndScalar

private theorem heightCoordinate_monoOn {δ : ℝ} (hδ : 2 < δ) :
    MonotoneOn (heightCoordinate δ) (Ici 1) := by
  intro x hx y _ hxy
  have hx1 : (1 : ℝ) ≤ x := hx
  dsimp only [heightCoordinate]
  have hBaseX : 0 ≤ x + (2 * δ - 1) := by linarith only [hx1, hδ]
  have hExp : 0 ≤ (2 * δ - 1) / 2 := by linarith only [hδ]
  exact mul_le_mul (Real.sqrt_le_sqrt (sub_le_sub_right hxy 1))
    (Real.rpow_le_rpow hBaseX (by linarith only [hxy]) hExp)
    (Real.rpow_nonneg hBaseX _) (Real.sqrt_nonneg _)

/-- Period integral identities for `physicalChart`:
1. `L₁ / ε = ∫ s in periodStart..periodStart + period, (H 0 s ^ 2)⁻¹`;
2. `T u = (∫ s in periodSet, (H u s + E u s) * (H u s ^ 4)⁻¹) / ∫ s in periodSet, (H u s ^ 4)⁻¹`. -/
theorem physicalChart_period_relations {L₁ ε tb S_per a b' r c CF : ℝ} (hL₁ : 0 < L₁) (hε : 0 < ε)
    (htb : 0 ≤ tb) (hS_pos : 0 < S_per)
    {T : WithTop ℝ} {h : ℝ → AddCircle (L₁ / ε) → ℝ} {u' : ℝ → Velocity (L₁ / ε)}
    {π : ℝ → Pressure (L₁ / ε)} {A_red Z : ℝ → ℝ → ℝ}
    (hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u' π A_red Z)
    (hFixed : AppF.Lemma05BootstrapFields.FixedCylinderData (lifespan T) h u' π)
    (htb_life : tb ∈ lifespan T)
    (hS : S_per = volumePeriod h 0)
    (center : ℝ → ℝ)
    (hmC_life : ContinuousOn (minimumHeight h Z center) (lifespan T))
    (hmPos_life : ∀ t ∈ lifespan T, 0 < minimumHeight h Z center t)
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t))
    (hE_jets : AppF.JointSpatialJets 8 (fun t : Icc (0 : ℝ) tb => labelError 1 1 h u' π Z t))
    (hPos : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, 0 < labelHeight h Z t s) :
    let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
    (L₁ / ε = ∫ s in phys.periodStart..phys.periodStart + phys.period, (phys.H 0 s ^ (2 : ℕ))⁻¹) ∧
      (∀ u ∈ Icc 0 (TerminalMass.logarithmicTime (minimumHeight h Z center) tb),
        Continuous (phys.H u) ∧ Continuous (phys.E u) ∧
        phys.T u =
          (∫ s in phys.periodSet, (phys.H u s + phys.E u s) * (phys.H u s ^ (4 : ℕ))⁻¹) /
            ∫ s in phys.periodSet, (phys.H u s ^ (4 : ℕ))⁻¹) := by
  have : Fact (0 < L₁ / ε) := ⟨div_pos hL₁ hε⟩
  let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
  have hClock := inverseMinimumClock_deriv_on_prefix htb_life hmC_life hmPos_life
  let τ := inverseMinimumClock T (minimumHeight h Z center)
  have hSub_life : Icc 0 tb ⊆ lifespan T := fun _ hr =>
    ⟨hr.1, (WithTop.coe_le_coe.mpr hr.2).trans_lt htb_life.2⟩
  have hPerLen : L₁ / ε = ∫ s in phys.periodStart..phys.periodStart + phys.period,
      (phys.H 0 s ^ (2 : ℕ))⁻¹ := by
    have h0_Icc : (0 : ℝ) ∈ Icc 0 tb := ⟨le_rfl, htb⟩
    have h0_life : (0 : ℝ) ∈ lifespan T := hSub_life h0_Icc
    have hτ0 : inverseMinimumClock T (minimumHeight h Z center) 0 = 0 := hClock.2.2.2.2.2.2.2.1
    let z (s : ℝ) := Z (phys.periodStart + s) 0
    let H0 (s : ℝ) := phys.H 0 (phys.periodStart + s)
    have hZ_deriv : ∀ s : ℝ, HasDerivAt z ((H0 s ^ (2 : ℕ))⁻¹) s := fun s => by
      have hz0 := hRed.inverseAxial (phys.periodStart + s) 0 h0_life
      have hLin : HasDerivAt (fun r : ℝ => phys.periodStart + r) 1 s :=
        (hasDerivAt_id s).const_add phys.periodStart
      have hH0_eq : H0 s = liftCircle (L₁ / ε) (h 0) (Z (phys.periodStart + s) 0) := by
        dsimp only [H0, phys, physicalChart]
        rw [hτ0]
        rfl
      simpa only [z, Function.comp_def, mul_one, ← hH0_eq, sq] using hz0.comp s hLin
    have hH0_cont : Continuous H0 := by
      have hH_cont : Continuous (phys.H 0) := by
        have hc := (hH_jets.slices ⟨0, h0_Icc⟩).continuous
        simpa only [phys, physicalChart, hτ0] using hc
      exact hH_cont.comp (continuous_const.add continuous_id)
    have hH0_pos : ∀ s : ℝ, 0 < H0 s := fun s => by
      dsimp only [H0, phys, physicalChart]
      rw [hτ0]
      exact hPos 0 h0_Icc _
    have hzPer : z phys.period = z 0 + L₁ / ε := by
      dsimp only [z, phys, physicalChart]
      rw [add_zero]
      simpa only [← hS] using
        AppF.Lemma05BootstrapPeriod.inverse_add_volumePeriod hRed h0_life (a - S_per / 4)
    have hInt0 := S02.Prop01Period.periodLength hH0_cont hH0_pos hZ_deriv hzPer
    rw [hInt0]
    have hComp := intervalIntegral.integral_comp_add_left (fun s => (phys.H 0 s ^ (2 : ℕ))⁻¹)
      phys.periodStart (a := (0 : ℝ)) (b := phys.period)
    rw [add_zero] at hComp
    exact hComp
  refine ⟨hPerLen, ?_⟩
  intro u hu
  have htu : τ u ∈ Icc 0 tb := hClock.2.2.2.2.1 hu
  have htu_life : τ u ∈ lifespan T := hSub_life htu
  have hH_cont : Continuous (phys.H u) :=
    (hH_jets.slices ⟨τ u, htu⟩).continuous
  have hE_cont : Continuous (phys.E u) :=
    (hE_jets.slices ⟨τ u, htu⟩).continuous
  refine ⟨hH_cont, hE_cont, ?_⟩
  let t := τ u
  have hPeriod_eq : phys.period = volumePeriod h t := by
    change S_per = volumePeriod h t
    rw [hS]
    exact (hRed.conservedVolume t htu_life).symm
  let Hs (s : ℝ) := labelHeight h Z t (phys.periodStart + s)
  let Es (s : ℝ) := labelError 1 1 h u' π Z t (phys.periodStart + s)
  let zs (s : ℝ) := Z (phys.periodStart + s) t
  let vel (x : ℝ) := S02.Prop01.meanVelocity (fun y r => liftCircle (L₁ / ε) (h r) y)
    (S02.Prop01.flux h u') x t
  let velGrad (x : ℝ) := deriv vel x
  have hHs_cont : Continuous Hs := hH_cont.comp (continuous_const.add continuous_id)
  have hEs_cont : Continuous Es := hE_cont.comp (continuous_const.add continuous_id)
  have hHs_pos : ∀ s : ℝ, 0 < Hs s := fun s => hPos t htu _
  have hzs_deriv : ∀ s : ℝ, HasDerivAt zs ((Hs s ^ (2 : ℕ))⁻¹) s := fun s => by
    have hz0 := hRed.inverseAxial (phys.periodStart + s) t htu_life
    have hLin : HasDerivAt (fun r : ℝ => phys.periodStart + r) 1 s :=
      (hasDerivAt_id s).const_add phys.periodStart
    simpa only [zs, Hs, labelHeight, Function.comp_def, mul_one, sq] using hz0.comp s hLin
  have hV_jets := AppF.Lemma05MeanVelocityJets.meanVelocity_jets hFixed.positive
    (fun r hr => (hFixed.stokes r hr).axisymmetric) hFixed.velocityJets
  have hVel_cd : ContDiff ℝ 2 vel :=
    (hV_jets.slices ⟨t, htu_life⟩).of_le (by norm_num : (2 : ℕ∞ω) ≤ 9)
  have hVelGrad_cont : Continuous velGrad :=
    hVel_cd.continuous_deriv (by norm_num)
  have hVel_deriv : ∀ x : ℝ, HasDerivAt vel (velGrad x) x := fun x =>
    (hVel_cd.differentiable (by norm_num) x).hasDerivAt
  have hFconst : ∀ z : ℝ, S02.Prop01.force 1 1 h u' π z t = S02.Prop01.force 1 1 h u' π 0 t :=
    fun z => is_const_of_deriv_eq_zero (fun x => (hRed.forceBalance x t htu_life).differentiableAt)
      (fun x => (hRed.forceBalance x t htu_life).deriv) z 0
  have hErr_eq : ∀ s : ℝ, Es s = phys.T u - 1 * Hs s - 3 * 1 * Hs s ^ (2 : ℕ) * velGrad (zs s) := by
    intro s
    change S02.Prop01.sectionError 1 1 h u' π (Z (phys.periodStart + s) t) t =
      S02.Prop01.tension 1 1 h u' π t - 1 * labelHeight h Z t (phys.periodStart + s) -
      3 * 1 * labelHeight h Z t (phys.periodStart + s) ^ (2 : ℕ) * velGrad (Z (phys.periodStart + s) t)
    dsimp only [S02.Prop01.sectionError, S02.Prop01.tension, labelHeight]
    rw [hFconst (Z (phys.periodStart + s) t)]
  have hVelPer : vel (zs phys.period) = vel (zs 0) := by
    have hPer_s : zs phys.period = zs 0 + L₁ / ε := by
      dsimp only [zs, phys, physicalChart]
      rw [add_zero]
      simpa only [← hS] using
        AppF.Lemma05BootstrapPeriod.inverse_add_volumePeriod hRed htu_life (a - S_per / 4)
    rw [hPer_s]
    dsimp only [vel, S02.Prop01.meanVelocity, S02.Prop01.flux, liftCircle]
    have hAdd : ((zs 0 + L₁ / ε : ℝ) : AddCircle (L₁ / ε)) = (zs 0 : AddCircle (L₁ / ε)) := by
      rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
    rw [hAdd, S02.Prop01Balance.sectionFlux_periodic (u' t) (zs 0)]
  have hTQ := S02.Prop01Period.tensionQuotient (show (0 : ℝ) < phys.period from hS_pos)
    hHs_cont hHs_pos hEs_cont hVelGrad_cont hzs_deriv hVel_deriv hVelPer hErr_eq
  have hShift_int (g : ℝ → ℝ) :
      (∫ s in (0 : ℝ)..phys.period, g (phys.periodStart + s)) =
        ∫ s in phys.periodSet, g s := by
    have hComp := intervalIntegral.integral_comp_add_left g phys.periodStart (a := (0 : ℝ)) (b := phys.period)
    rw [add_zero] at hComp
    rw [hComp]
    change (∫ s in phys.periodStart..phys.periodStart + phys.period, g s) =
      ∫ s in Icc phys.periodStart (phys.periodStart + phys.period), g s
    rw [intervalIntegral.integral_of_le (by dsimp only [phys, physicalChart]; linarith only [hS_pos])]
    exact integral_Ioc_eq_integral_Ioo.trans integral_Icc_eq_integral_Ioo.symm
  have hInt3 : (∫ s in (0 : ℝ)..phys.period, (Hs s ^ (3 : ℕ))⁻¹) =
      ∫ s in phys.periodSet, phys.H u s * (phys.H u s ^ (4 : ℕ))⁻¹ := by
    rw [← hShift_int (fun s => phys.H u s * (phys.H u s ^ (4 : ℕ))⁻¹)]
    congr 1
    ext s
    have hp : 0 < phys.H u (phys.periodStart + s) := hPos t htu _
    change (Hs s ^ (3 : ℕ))⁻¹ = Hs s * (Hs s ^ (4 : ℕ))⁻¹
    field_simp [hp.ne']
  have hIntE : (∫ s in (0 : ℝ)..phys.period, Es s * (Hs s ^ (4 : ℕ))⁻¹) =
      ∫ s in phys.periodSet, phys.E u s * (phys.H u s ^ (4 : ℕ))⁻¹ :=
    hShift_int (fun s => phys.E u s * (phys.H u s ^ (4 : ℕ))⁻¹)
  have hInt4 : (∫ s in (0 : ℝ)..phys.period, (Hs s ^ (4 : ℕ))⁻¹) =
      ∫ s in phys.periodSet, (phys.H u s ^ (4 : ℕ))⁻¹ :=
    hShift_int (fun s => (phys.H u s ^ (4 : ℕ))⁻¹)
  have hAddInt :
      (∫ s in phys.periodSet, (phys.H u s + phys.E u s) * (phys.H u s ^ (4 : ℕ))⁻¹) =
        (∫ s in phys.periodSet, phys.H u s * (phys.H u s ^ (4 : ℕ))⁻¹) +
          ∫ s in phys.periodSet, phys.E u s * (phys.H u s ^ (4 : ℕ))⁻¹ := by
    have hI1 : IntegrableOn (fun s => phys.H u s * (phys.H u s ^ (4 : ℕ))⁻¹) phys.periodSet :=
      ((hH_cont.mul ((hH_cont.pow 4).inv₀ fun x => pow_ne_zero 4 (hPos t htu x).ne')).integrableOn_Icc)
    have hI2 : IntegrableOn (fun s => phys.E u s * (phys.H u s ^ (4 : ℕ))⁻¹) phys.periodSet :=
      ((hE_cont.mul ((hH_cont.pow 4).inv₀ fun x => pow_ne_zero 4 (hPos t htu x).ne')).integrableOn_Icc)
    have hEqFun : (fun s => (phys.H u s + phys.E u s) * (phys.H u s ^ (4 : ℕ))⁻¹) =
        fun s => phys.H u s * (phys.H u s ^ (4 : ℕ))⁻¹ + phys.E u s * (phys.H u s ^ (4 : ℕ))⁻¹ := by
      ext s; ring
    rw [hEqFun]
    exact integral_add hI1 hI2
  rw [hTQ, one_mul, hInt3, hIntE, hInt4, ← hAddInt]

private theorem contDiffAt_one_of_partials {f ft fs : ℝ × ℝ → ℝ} {p₀ : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hFt : ∀ p ∈ Metric.ball p₀ r, HasDerivAt (fun t => f (t, p.2)) (ft p) p.1)
    (hFs : ∀ p ∈ Metric.ball p₀ r, HasDerivAt (fun s => f (p.1, s)) (fs p) p.2)
    (hftC : ContinuousOn ft (Metric.ball p₀ r)) (hfsC : ContinuousOn fs (Metric.ball p₀ r)) :
    ContDiffAt ℝ 1 f p₀ := by
  let f' (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
    ft p • ContinuousLinearMap.fst ℝ ℝ ℝ + fs p • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hDiff : ∀ p ∈ Metric.ball p₀ r, HasFDerivAt f (f' p) p := by
    intro p hp
    obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hp)
    exact hasFDerivAt_of_partials hδ
      (fun q hq => hFt q (hBall hq)) (fun q hq => hFs q (hBall hq))
      (hftC.continuousAt (Metric.isOpen_ball.mem_nhds hp))
      (hfsC.continuousAt (Metric.isOpen_ball.mem_nhds hp))
  have hf'_cont : ContinuousOn f' (Metric.ball p₀ r) :=
    (hftC.smul continuousOn_const).add (hfsC.smul continuousOn_const)
  have hF0 : ContinuousOn f (Metric.ball p₀ r) := fun p hp =>
    (hDiff p hp).continuousAt.continuousWithinAt
  have hCD : ContDiffOn ℝ 1 f (Metric.ball p₀ r) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by rfl, contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro p hp
    refine ⟨Metric.ball p₀ r, mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hp),
      fun h0 => absurd h0 (by simp), f', fun q hq => (hDiff q hq).hasFDerivWithinAt,
      contDiffOn_zero.mpr hf'_cont⟩
  exact hCD.contDiffAt (Metric.ball_mem_nhds p₀ hr)

/-- Joint `C¹` regularity and time derivatives of `iteratedDeriv n (labelHeight h Z ·)` (`n ≤ 3`)
on `Ioo 0 tb ×ˢ ℝ`, derived from `AppF.Lemma05Statement.conclusion.height_time_jets`. -/
theorem labelHeight_joint_contDiffAt_on_prefix {L tb : ℝ} [Fact (0 < L)]
    {T : WithTop ℝ} {h : ℝ → AddCircle L → ℝ} {u' : ℝ → Velocity L} {π : ℝ → Pressure L}
    {Z : ℝ → ℝ → ℝ} (htb : 0 ≤ tb) (htb_life : tb ∈ lifespan T)
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t))
    (hHeightTime : ∀ (n : ℕ), n ≤ 8 → ∀ a₀ b₀ : ℝ, a₀ ≤ b₀ →
      let H := labelHeight h Z
      let Ht (t s : ℝ) := (1 / 6 : ℝ) *
        (1 - (tension 1 1 h u' π t - labelError 1 1 h u' π Z t s) / H t s)
      ∃ f g : ℝ → C(Icc a₀ b₀, ℝ),
        ContinuousOn f (lifespan T) ∧ ContinuousOn g (lifespan T) ∧
        (∀ t ∈ lifespan T, ∀ s : Icc a₀ b₀,
          f t s = iteratedDeriv n (H t) s ∧ g t s = iteratedDeriv n (Ht t) s) ∧
        ∀ t ∈ lifespan T, HasDerivWithinAt f (g t) (lifespan T) t)
    {n : ℕ} (hn : n ≤ 3) {t₀ x₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 tb) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => iteratedDeriv n (labelHeight h Z p.1) p.2) (t₀, x₀) ∧
      HasDerivAt (fun τ => iteratedDeriv n (labelHeight h Z τ) x₀)
        (iteratedDeriv n (fun s => (1 / 6 : ℝ) *
          (1 - (tension 1 1 h u' π t₀ - labelError 1 1 h u' π Z t₀ s) /
            labelHeight h Z t₀ s)) x₀) t₀ := by
  let H := labelHeight h Z
  let Ht (t s : ℝ) := (1 / 6 : ℝ) *
    (1 - (tension 1 1 h u' π t - labelError 1 1 h u' π Z t s) / H t s)
  have hSub_life : Icc 0 tb ⊆ lifespan T := fun _ hr =>
    ⟨hr.1, (WithTop.coe_le_coe.mpr hr.2).trans_lt htb_life.2⟩
  let a₀ := x₀ - 1
  let b₀ := x₀ + 1
  have hab : a₀ ≤ b₀ := by dsimp only [a₀, b₀]; linarith
  obtain ⟨f, g, _, hgC, hfg_eq, hfg_deriv⟩ := hHeightTime n (by omega) a₀ b₀ hab
  let r := min (min t₀ (tb - t₀)) 1
  have hr : 0 < r := lt_min (lt_min ht₀.1 (sub_pos.mpr ht₀.2)) one_pos
  have hBall_sub : ∀ p ∈ Metric.ball (t₀, x₀) r, p.1 ∈ Ioo 0 tb ∧ p.2 ∈ Icc a₀ b₀ := by
    intro p hp
    have hDist := Metric.mem_ball.mp hp
    have hd1 : |p.1 - t₀| < r := (abs_le.mp (le_trans (by
      simpa only [Prod.dist_eq, Real.dist_eq] using le_max_left |p.1 - t₀| |p.2 - x₀|)
      (le_refl _))) |>.1 |> fun _ => by
      have hm := (le_max_left |p.1 - t₀| |p.2 - x₀|).trans_lt
        (by simpa only [Prod.dist_eq, Real.dist_eq] using hDist)
      exact hm
    have hd2 : |p.2 - x₀| < r := (le_max_right |p.1 - t₀| |p.2 - x₀|).trans_lt
      (by simpa only [Prod.dist_eq, Real.dist_eq] using hDist)
    have hr1 : r ≤ t₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hr2 : r ≤ tb - t₀ := (min_le_left _ _).trans (min_le_right _ _)
    have hr3 : r ≤ 1 := min_le_right _ _
    rw [abs_lt] at hd1 hd2
    exact ⟨⟨by linarith only [hd1.1, hr1], by linarith only [hd1.2, hr2]⟩,
      ⟨by dsimp only [a₀]; linarith only [hd2.1, hr3], by dsimp only [b₀]; linarith only [hd2.2, hr3]⟩⟩
  have hTimeDeriv : ∀ p ∈ Metric.ball (t₀, x₀) r,
      HasDerivAt (fun τ => iteratedDeriv n (H τ) p.2) (iteratedDeriv n (Ht p.1) p.2) p.1 := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := hBall_sub p hp
    have hp1_life : p.1 ∈ lifespan T := hSub_life (Ioo_subset_Icc_self hp1)
    let eval : C(Icc a₀ b₀, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ ⟨p.2, hp2⟩
    have hComp : HasDerivWithinAt (fun τ => eval (f τ)) (eval (g p.1)) (lifespan T) p.1 :=
      eval.hasFDerivAt.comp_hasDerivWithinAt p.1 (hfg_deriv p.1 hp1_life)
    have hNH : lifespan T ∈ 𝓝 p.1 :=
      Filter.mem_of_superset (Ioo_mem_nhds hp1.1 hp1.2)
        (fun τ hτ => hSub_life (Ioo_subset_Icc_self hτ))
    have hAt := hComp.hasDerivAt hNH
    have hEq : (fun τ => eval (f τ)) =ᶠ[𝓝 p.1] fun τ => iteratedDeriv n (H τ) p.2 := by
      filter_upwards [hNH] with τ hτ
      exact (hfg_eq τ hτ ⟨p.2, hp2⟩).1
    exact (hAt.congr_deriv (by
      change (g p.1) ⟨p.2, hp2⟩ = iteratedDeriv n (Ht p.1) p.2
      exact (hfg_eq p.1 hp1_life ⟨p.2, hp2⟩).2)).congr_of_eventuallyEq hEq.symm
  have hSpaceDeriv : ∀ p ∈ Metric.ball (t₀, x₀) r,
      HasDerivAt (fun s => iteratedDeriv n (H p.1) s) (iteratedDeriv (n + 1) (H p.1) p.2) p.2 := by
    intro p hp
    obtain ⟨hp1, _⟩ := hBall_sub p hp
    have hp_cd : ContDiff ℝ 10 (H p.1) := hH_jets.slices ⟨p.1, Ioo_subset_Icc_self hp1⟩
    rw [iteratedDeriv_succ]
    exact (hp_cd.differentiable_iteratedDeriv n
      ((Nat.cast_lt (α := ℕ∞ω)).mpr (by omega : n < 10)) p.2).hasDerivAt
  have hftC : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv n (Ht p.1) p.2) (Metric.ball (t₀, x₀) r) := by
    let G (p : ℝ × ℝ) : ℝ := g p.1 ⟨max a₀ (min b₀ p.2),
      ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩⟩
    have hG_eq : EqOn (fun p : ℝ × ℝ => iteratedDeriv n (Ht p.1) p.2) G (Metric.ball (t₀, x₀) r) := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := hBall_sub p hp
      have hp1_life := hSub_life (Ioo_subset_Icc_self hp1)
      have hClamp : max a₀ (min b₀ p.2) = p.2 := by
        rw [min_eq_right hp2.2, max_eq_right hp2.1]
      dsimp only [G]
      rw [← (hfg_eq p.1 hp1_life ⟨p.2, hp2⟩).2]
      congr 1
      exact Subtype.ext hClamp.symm
    have hG_cont : ContinuousOn G (Metric.ball (t₀, x₀) r) := by
      have hSub : MapsTo Prod.fst (Metric.ball (t₀, x₀) r) (lifespan T) := fun p hp =>
        hSub_life (Ioo_subset_Icc_self (hBall_sub p hp).1)
      have hg_fst : ContinuousOn (fun p : ℝ × ℝ => g p.1) (Metric.ball (t₀, x₀) r) :=
        hgC.comp continuousOn_fst hSub
      have hArg : ContinuousOn (fun p : ℝ × ℝ => (⟨max a₀ (min b₀ p.2),
          ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩⟩ : Icc a₀ b₀)) (Metric.ball (t₀, x₀) r) :=
        (continuous_const.max (continuous_const.min continuous_snd)).subtype_mk _ |>.continuousOn
      exact Continuous.comp_continuousOn continuous_eval (hg_fst.prodMk hArg)
    exact hG_cont.congr hG_eq
  have hfsC : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv (n + 1) (H p.1) p.2) (Metric.ball (t₀, x₀) r) := by
    let toIcc (p : ℝ × ℝ) : Icc (0 : ℝ) tb × ℝ :=
      (⟨max 0 (min tb p.1), ⟨le_max_left _ _, max_le htb (min_le_left _ _)⟩⟩, p.2)
    have hContTo : Continuous toIcc :=
      ((continuous_const.max (continuous_const.min continuous_fst)).subtype_mk _).prodMk continuous_snd
    have hJt := (hH_jets.joint (n + 1) (by omega)).comp hContTo
    have hEq : EqOn (fun p : ℝ × ℝ => iteratedDeriv (n + 1) (H p.1) p.2)
        (fun p : ℝ × ℝ => iteratedDeriv (n + 1) (H (toIcc p).1) (toIcc p).2) (Metric.ball (t₀, x₀) r) := by
      intro p hp
      have hp1 := Ioo_subset_Icc_self (hBall_sub p hp).1
      have hClamp : max 0 (min tb p.1) = p.1 := by rw [min_eq_right hp1.2, max_eq_right hp1.1]
      dsimp only [toIcc]
      rw [hClamp]
    exact hJt.continuousOn.congr hEq
  exact ⟨contDiffAt_one_of_partials hr hTimeDeriv hSpaceDeriv hftC hfsC,
    hTimeDeriv (t₀, x₀) (Metric.mem_ball_self hr)⟩

/-- Scalar time laws (`mass_law`, `centre_law`, `scale_law`, and endpoint differentiability)
on `Ioo 0 (σ tb)` for `physicalChart`, together with `ContDiffAt ℝ 1` of `center, m, ℓ` on `Ioo 0 tb`. -/
theorem neck_scalar_time_laws {L₁ ε tb S_per a b' r c CF : ℝ}
    (hL₁ : 0 < L₁) (hε : 0 < ε) (htb : 0 ≤ tb) (hS_pos : 0 < S_per)
    (hb_gap : b' - a < S_per / 4) (hr : 0 < r) (hrS : r < S_per / 8)
    {T : WithTop ℝ} {h : ℝ → AddCircle (L₁ / ε) → ℝ} {u' : ℝ → Velocity (L₁ / ε)}
    {π : ℝ → Pressure (L₁ / ε)} {Z : ℝ → ℝ → ℝ}
    (htb_life : tb ∈ lifespan T)
    (center : ℝ → ℝ)
    (hmC_life : ContinuousOn (minimumHeight h Z center) (lifespan T))
    (hmPos_life : ∀ t ∈ lifespan T, 0 < minimumHeight h Z center t)
    (hm_eq : ∀ t ∈ Icc 0 tb, minimumHeight h Z center t = labelHeight h Z t (center t))
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t))
    (hE_jets : AppF.JointSpatialJets 8 (fun t : Icc (0 : ℝ) tb => labelError 1 1 h u' π Z t))
    (hPos : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, 0 < labelHeight h Z t s)
    (hMin : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t s)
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
        ∀ t ∈ lifespan T, HasDerivWithinAt f (g t) (lifespan T) t) :
    let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
    let m := minimumHeight h Z center
    let ℓ := curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center m
    ∀ u ∈ Ioo 0 (TerminalMass.logarithmicTime m tb),
      let t := inverseMinimumClock T m u
      t ∈ Ioo 0 tb ∧
        ContDiffAt ℝ 1 center t ∧ ContDiffAt ℝ 1 m t ∧ ContDiffAt ℝ 1 ℓ t ∧
        HasDerivAt phys.m ((-(qOfDelta deltaZero - 1) - phys.tension u) * phys.m u) u ∧
        HasDerivAt phys.centre (-phys.l u * phys.M₀ u) u ∧
        HasDerivAt phys.l ((-responseRate deltaZero - phys.tension u - phys.M₁ u) * phys.l u) u ∧
        DifferentiableAt ℝ phys.left u ∧ DifferentiableAt ℝ phys.right u := by
  have : Fact (0 < L₁ / ε) := ⟨div_pos hL₁ hε⟩
  let H := labelHeight h Z
  let E := labelError 1 1 h u' π Z
  let Tc := tension 1 1 h u' π
  let m := minimumHeight h Z center
  let ℓ := curvatureLength deltaZero two_lt_deltaZero H center m
  let τ := inverseMinimumClock T m
  let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
  have hCol := collar_neck_identities htb hS_pos hb_gap hr hrS hH_jets hPos hMin hm_eq hReg hReg_col
  have hClock := inverseMinimumClock_deriv_on_prefix htb_life hmC_life hmPos_life
  dsimp only
  intro u hu
  obtain ⟨ht_Ioo, hτ_deriv⟩ := hClock.2.2.2.2.2.2.2.2 u hu
  have ht_Icc : τ u ∈ Icc 0 tb := Ioo_subset_Icc_self ht_Ioo
  let t := τ u
  have hτ_d : HasDerivAt τ (6 * m t) u := hτ_deriv
  have hIoo_nh : Icc 0 tb ∈ 𝓝 t := Icc_mem_nhds ht_Ioo.1 ht_Ioo.2
  have hIoo_nh' : Ioo 0 tb ∈ 𝓝 t := Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2
  have hJoint0 := labelHeight_joint_contDiffAt_on_prefix htb htb_life hH_jets hHeightTime (n := 0) (by omega)
    (x₀ := center t) ht_Ioo
  have hJoint1 := labelHeight_joint_contDiffAt_on_prefix htb htb_life hH_jets hHeightTime (n := 1) (by omega)
    (x₀ := center t) ht_Ioo
  have hJoint2 := labelHeight_joint_contDiffAt_on_prefix htb htb_life hH_jets hHeightTime (n := 2) (by omega)
    (x₀ := center t) ht_Ioo
  have hSlope_cd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => AppF.Lemma05Minimizer.labelSlope H p.1 p.2)
      (t, center t) := by
    simpa only [AppF.Lemma05Minimizer.labelSlope, iteratedDeriv_one] using hJoint1.1
  obtain ⟨s_loc, hs_eq, hs_cd, _, hs_uniq, hs_deriv⟩ :=
    AppF.Lemma05Minimizer.exists_contDiffAt_criticalLabel hSlope_cd
      (hCol.2.2.2.2.2.2.1.stationary t ht_Icc) (hCol.2.2.2.2.2.2.1.curvaturePositive t ht_Icc)
  have hCenter_eq_loc : center =ᶠ[𝓝 t] s_loc := by
    have hCenter_cont : ContinuousAt center t := hCol.1.continuousAt hIoo_nh
    have hPair_ev : ∀ᶠ τ' in 𝓝 t,
        AppF.Lemma05Minimizer.labelSlope H τ' (center τ') = 0 ↔ s_loc τ' = center τ' :=
      (continuousAt_id.prodMk hCenter_cont).eventually hs_uniq
    filter_upwards [hIoo_nh', hPair_ev] with τ' hτ'_Ioo hEquiv
    exact (hEquiv.mp (hCol.2.2.2.2.2.2.1.stationary τ' (Ioo_subset_Icc_self hτ'_Ioo))).symm
  have hCenter_cd : ContDiffAt ℝ 1 center t := hs_cd.congr_of_eventuallyEq hCenter_eq_loc
  have hm_eq_loc : m =ᶠ[𝓝 t] fun τ' => H τ' (center τ') := by
    filter_upwards [hIoo_nh] with τ' hτ'
    exact hm_eq τ' hτ'
  have hm_cd : ContDiffAt ℝ 1 m t := by
    have hComp : ContDiffAt ℝ 1 (fun τ' => H τ' (center τ')) t := by
      have hH0 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => H p.1 p.2) (t, center t) := by
        simpa only [iteratedDeriv_zero] using hJoint0.1
      exact hH0.comp t (contDiffAt_id.prodMk hCenter_cd)
    exact hComp.congr_of_eventuallyEq hm_eq_loc
  have hH_cd_t : ContDiff ℝ 10 (H t) := hH_jets.slices ⟨t, ht_Icc⟩
  have hE_cd_t : ContDiff ℝ 8 (E t) := hE_jets.slices ⟨t, ht_Icc⟩
  have hm_pos_t : 0 < m t := (hCol.2.2.2.1 t ht_Icc).1
  have hℓ_pos_t : 0 < ℓ t := (hCol.2.2.2.1 t ht_Icc).2
  have hHt_deriv1 :
      deriv (fun s => (1 / 6 : ℝ) * (1 - (Tc t - E t s) / H t s)) (center t) =
        (1 / 6 : ℝ) * (deriv (E t) (center t) / m t) := by
    have hH0 : HasDerivAt (H t) 0 (center t) := by
      have hh := (hH_cd_t.differentiable (by norm_num) (center t)).hasDerivAt
      rwa [hCol.2.2.2.2.2.2.1.stationary t ht_Icc] at hh
    have hE0 : HasDerivAt (E t) (deriv (E t) (center t)) (center t) :=
      (hE_cd_t.differentiable (by norm_num) (center t)).hasDerivAt
    have hQuot : HasDerivAt (fun s => (Tc t - E t s) / H t s)
        ((-deriv (E t) (center t) * H t (center t) - (Tc t - E t (center t)) * 0) /
          H t (center t) ^ 2) (center t) :=
      (hE0.const_sub (Tc t)).div hH0 (hPos t ht_Icc (center t)).ne'
    have hFull := ((hQuot.const_sub 1).const_mul (1 / 6 : ℝ)).deriv
    have hmt_eq : H t (center t) = m t := (hm_eq t ht_Icc).symm
    rw [hFull, hmt_eq]
    field_simp [hm_pos_t.ne']
    ring
  have hCenter_deriv : HasDerivAt center
      (-(1 / 6 : ℝ) * (deriv (E t) (center t) / (m t * deriv (deriv (H t)) (center t)))) t := by
    have hDeriv_t : deriv (fun τ' => AppF.Lemma05Minimizer.labelSlope H τ' (center t)) t =
        (1 / 6 : ℝ) * (deriv (E t) (center t) / m t) := by
      have hD1 : HasDerivAt (fun τ' => AppF.Lemma05Minimizer.labelSlope H τ' (center t))
          (deriv (fun s => (1 / 6 : ℝ) * (1 - (Tc t - E t s) / H t s)) (center t)) t := by
        simpa only [AppF.Lemma05Minimizer.labelSlope, iteratedDeriv_one] using hJoint1.2
      rw [hD1.deriv, hHt_deriv1]
    have hs_eq_deriv : HasDerivAt center (-(deriv (fun τ' => AppF.Lemma05Minimizer.labelSlope H τ' (center t)) t /
        deriv (deriv (H t)) (center t))) t :=
      hs_deriv.congr_of_eventuallyEq hCenter_eq_loc
    refine hs_eq_deriv.congr_deriv ?_
    rw [hDeriv_t]
    ring
  have hm_deriv : HasDerivAt m ((1 / 6 : ℝ) * (1 - (Tc t - E t (center t)) / m t)) t := by
    have hH0_fderiv : HasFDerivAt (fun p : ℝ × ℝ => H p.1 p.2)
        (fderiv ℝ (fun p : ℝ × ℝ => H p.1 p.2) (t, center t)) (t, center t) := by
      have h0 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => H p.1 p.2) (t, center t) := by
        simpa only [iteratedDeriv_zero] using hJoint0.1
      exact (h0.differentiableAt one_ne_zero).hasFDerivAt
    have hSpace0 : HasDerivAt (H t) 0 (center t) := by
      have hh := (hH_cd_t.differentiable (by norm_num) (center t)).hasDerivAt
      rwa [hCol.2.2.2.2.2.2.1.stationary t ht_Icc] at hh
    have hTime0 : HasDerivAt (fun τ' => H τ' (center t))
        ((1 / 6 : ℝ) * (1 - (Tc t - E t (center t)) / m t)) t := by
      have hh : HasDerivAt (fun τ' => H τ' (center t))
          ((1 / 6 : ℝ) * (1 - (Tc t - E t (center t)) / H t (center t))) t := by
        simpa only [iteratedDeriv_zero] using hJoint0.2
      dsimp only [H] at hh
      rwa [(hm_eq t ht_Icc).symm] at hh
    have hMov := S04.Prop02PhysicalDynamics.hasDerivAt_moving_minimum hH0_fderiv hCenter_deriv
      hTime0 hSpace0
    exact hMov.congr_of_eventuallyEq hm_eq_loc
  have hPhys_m_law : HasDerivAt phys.m ((-(qOfDelta deltaZero - 1) - phys.tension u) * phys.m u) u := by
    have hComp : HasDerivAt (fun v => m (τ v))
        (((1 / 6 : ℝ) * (1 - (Tc t - E t (center t)) / m t)) * (6 * m t)) u := by
      simpa only [Function.comp_def] using (hm_deriv : HasDerivAt m _ (τ u)).comp u hτ_d
    refine hComp.congr_deriv ?_
    change ((1 / 6 : ℝ) * (1 - (Tc t - E t (center t)) / m t)) * (6 * m t) =
      (-(qOfDelta deltaZero - 1) - ((Tc t - E t (center t)) / m t - qOfDelta deltaZero)) * m t
    field_simp [hm_pos_t.ne']
    ring
  have hOrd := hCol.2.2.2.2.2.2.2.2.1 t ht_Icc
  have h0Mem : (0 : ℝ) ∈ Icc (AppF.Lemma05BootstrapNeck.signedLeft deltaZero H center m a t)
      (AppF.Lemma05BootstrapNeck.signedRight deltaZero H center m b' t) :=
    ⟨hOrd.2.1.le, hOrd.2.2.1.le⟩
  have hPt0 := hCol.2.2.2.2.2.2.2.2.2.1 t ht_Icc 0 h0Mem
  have hNorm0 := hCol.2.2.2.2.2.2.2.2.2.2 t ht_Icc
  let S_raw := AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero H center m (a - r) (b' + r)
  let S_norm := AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero H center m ℓ (a - r) (b' + r)
  let S_ab := AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero H center m ℓ a b'
  let Z_ab := AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero H center m a b'
  have hS_agree : ∀ᶠ y in 𝓝 (0 : ℝ), S_norm t y = S_ab t y := by
    filter_upwards [Icc_mem_nhds hOrd.2.1 hOrd.2.2.1] with y hy
    have hRaw : S_raw t y = Z_ab t y := (hCol.2.2.2.2.2.2.2.2.2.1 t ht_Icc y hy).2.2.2.1
    change (S_raw t y - center t) / ℓ t = (Z_ab t y - center t) / ℓ t
    rw [hRaw]
  have hZ_agree : ∀ᶠ y in 𝓝 (0 : ℝ), S_raw t y = Z_ab t y := by
    filter_upwards [Icc_mem_nhds hOrd.2.1 hOrd.2.2.1] with y hy
    exact (hCol.2.2.2.2.2.2.2.2.2.1 t ht_Icc y hy).2.2.2.1
  have hRaw0 : S_raw t 0 = center t := by
    have hEq0 : S_norm t 0 = (S_raw t 0 - center t) / ℓ t := rfl
    have hN0 : S_norm t 0 = 0 := hNorm0.1
    rw [hN0] at hEq0
    have hSub : S_raw t 0 - center t = 0 := by
      calc S_raw t 0 - center t = ((S_raw t 0 - center t) / ℓ t) * ℓ t := by field_simp [hℓ_pos_t.ne']
        _ = 0 := by rw [← hEq0, zero_mul]
    linarith only [hSub]
  have hCurvDef : deriv (deriv (H t)) (center t) =
      m t * deriv (deriv (profile deltaZero two_lt_deltaZero)) 0 / ℓ t ^ 2 := by
    have hPosC := (profile_deriv_two_zero_pos_and_forcingFactor two_lt_deltaZero).1
    have hCurvPos := hCol.2.2.2.2.2.2.1.curvaturePositive t ht_Icc
    have hSq : ℓ t ^ 2 = m t * deriv (deriv (profile deltaZero two_lt_deltaZero)) 0 /
        deriv (deriv (H t)) (center t) := by
      unfold ℓ curvatureLength AppF.Lemma05Minimizer.labelCurvature AppF.Lemma05Minimizer.labelSlope
      exact Real.sq_sqrt (div_nonneg (mul_nonneg hm_pos_t.le hPosC.le) hCurvPos.le)
    calc deriv (deriv (H t)) (center t)
        = deriv (deriv (H t)) (center t) * ℓ t ^ 2 / ℓ t ^ 2 := by
          field_simp [hℓ_pos_t.ne']
      _ = m t * deriv (deriv (profile deltaZero two_lt_deltaZero)) 0 / ℓ t ^ 2 := by
          rw [hSq, mul_div_cancel₀ _ hCurvPos.ne']
  have hMod_at_0 :
      phys.M₀ u = ℓ t * deriv (E t) (center t) /
        (m t * deriv (deriv (profile deltaZero two_lt_deltaZero)) 0) ∧
      phys.M₁ u = (1 / 2 : ℝ) * (ℓ t ^ 2 * deriv (deriv (E t)) (center t)) /
          (m t * deriv (deriv (profile deltaZero two_lt_deltaZero)) 0) +
        (3 / 2 : ℝ) * phys.M₀ u * deriv (deriv (S_norm t)) 0 := by
    let U (y : ℝ) := E t (S_raw t y) / m t
    have hU_cd : ContDiffAt ℝ 2 U 0 := by
      have hSr2 : ContDiffAt ℝ 2 (S_raw t) 0 := hPt0.1.of_le (by norm_num : (2 : ℕ∞ω) ≤ 4)
      exact ((hE_cd_t.of_le (by norm_num : (2 : ℕ∞ω) ≤ 8)).contDiffAt.comp 0 hSr2).div_const (m t)
    have hSnorm2 : ContDiffAt ℝ 2 (S_norm t) 0 := hPt0.2.1.of_le (by norm_num : (2 : ℕ∞ω) ≤ 4)
    have hMod_slope := AppF.Lemma05BootstrapModulation.modulation_at_zero_of_slope two_lt_deltaZero
      (E := E) (Z := Z_ab) (S := S_ab) (m := m) t (Filter.EventuallyEq.deriv hS_agree)
    have hU_agree : AppF.Lemma05BootstrapModulation.forcingInput E m Z_ab t =ᶠ[𝓝 0] U := by
      filter_upwards [hZ_agree] with y hy
      dsimp only [AppF.Lemma05BootstrapModulation.forcingInput, U]
      rw [hy]
    have hM0_eq : phys.M₀ u =
        S04.Prop02ForcingCoordinates.signedForcing deltaZero two_lt_deltaZero U 0 * deriv (S_norm t) 0 := by
      change AppF.Lemma05BootstrapModulation.modulationZero deltaZero two_lt_deltaZero E m Z_ab S_ab t = _
      rw [← hMod_slope.1]
      congr 1
      dsimp only [S04.Prop02ForcingCoordinates.signedForcing]
      congr 1
      rw [dslope_same, dslope_same]
      exact Filter.EventuallyEq.deriv_eq hU_agree
    have hM1_eq : phys.M₁ u =
        deriv (fun y => S04.Prop02ForcingCoordinates.signedForcing deltaZero two_lt_deltaZero U y *
          deriv (S_norm t) y) 0 := by
      change AppF.Lemma05BootstrapModulation.modulationOne deltaZero two_lt_deltaZero E m Z_ab S_ab t = _
      rw [← hMod_slope.2]
      apply Filter.EventuallyEq.deriv_eq
      have hU_deriv0 : deriv (AppF.Lemma05BootstrapModulation.forcingInput E m Z_ab t) 0 = deriv U 0 :=
        Filter.EventuallyEq.deriv_eq hU_agree
      have hU_val0 : AppF.Lemma05BootstrapModulation.forcingInput E m Z_ab t 0 = U 0 :=
        hU_agree.eq_of_nhds
      filter_upwards [hU_agree] with y hy
      dsimp only [S04.Prop02ForcingCoordinates.signedForcing]
      congr 1
      by_cases hy0 : y = 0
      · subst hy0; rw [dslope_same, dslope_same, hU_deriv0]
      · rw [dslope_of_ne _ hy0, dslope_of_ne _ hy0, slope_def_field, slope_def_field, hy, hU_val0]
    have hU_d1 : deriv U 0 = ℓ t * deriv (E t) (center t) / m t := by
      have hS1 : HasDerivAt (S_raw t) (ℓ t) 0 := by
        have hEq : S_raw t = fun y => center t + ℓ t * S_norm t y := by
          ext y; change S_raw t y = center t + ℓ t * ((S_raw t y - center t) / ℓ t)
          field_simp [hℓ_pos_t.ne']
          ring
        rw [hEq]
        have hSn : HasDerivAt (S_norm t) 1 0 := by
          simpa only [hNorm0.2] using (hPt0.2.1.differentiableAt (by norm_num)).hasDerivAt
        simpa only [mul_one] using (hSn.const_mul (ℓ t)).const_add (center t)
      have hE1 : HasDerivAt (E t) (deriv (E t) (center t)) (S_raw t 0) := by
        rw [hRaw0]; exact (hE_cd_t.differentiable (by norm_num) (center t)).hasDerivAt
      have hComp := ((hE1.comp 0 hS1).div_const (m t)).deriv
      simpa only [U, Function.comp_def, mul_comm (deriv (E t) (center t))] using hComp
    have hU_d2 : deriv (deriv U) 0 =
        (ℓ t ^ 2 * deriv (deriv (E t)) (center t) +
          ℓ t * deriv (deriv (S_norm t)) 0 * deriv (E t) (center t)) / m t := by
      have hNear : (fun y => deriv U y) =ᶠ[𝓝 0]
          fun y => (deriv (E t) (S_raw t y) * deriv (S_raw t) y) / m t := by
        filter_upwards [Icc_mem_nhds hOrd.2.1 hOrd.2.2.1] with y hy
        have hSr := (hCol.2.2.2.2.2.2.2.2.2.1 t ht_Icc y hy).1
        have hD_sr := (hSr.differentiableAt (by norm_num)).hasDerivAt
        have hD_e := (hE_cd_t.differentiable (by norm_num) (S_raw t y)).hasDerivAt
        exact ((hD_e.comp y hD_sr).div_const (m t)).deriv
      have hSr_d1 : HasDerivAt (S_raw t) (ℓ t) 0 := by
        have hEq : S_raw t = fun y => center t + ℓ t * S_norm t y := by
          ext y; change S_raw t y = center t + ℓ t * ((S_raw t y - center t) / ℓ t)
          field_simp [hℓ_pos_t.ne']
          ring
        rw [hEq]
        simpa only [hNorm0.2, mul_one] using
          (((hPt0.2.1.differentiableAt (by norm_num)).hasDerivAt).const_mul (ℓ t)).const_add (center t)
      have hSr_d2 : HasDerivAt (deriv (S_raw t)) (ℓ t * deriv (deriv (S_norm t)) 0) 0 := by
        have hNear_sr : (fun y => deriv (S_raw t) y) =ᶠ[𝓝 0]
            fun y => ℓ t * deriv (S_norm t) y := by
          filter_upwards [Icc_mem_nhds hOrd.2.1 hOrd.2.2.1] with y hy
          have hSn := ((hCol.2.2.2.2.2.2.2.2.2.1 t ht_Icc y hy).2.1.differentiableAt (by norm_num)).hasDerivAt
          have hEq : S_raw t = fun w => center t + ℓ t * S_norm t w := by
            ext w; change S_raw t w = center t + ℓ t * ((S_raw t w - center t) / ℓ t)
            field_simp [hℓ_pos_t.ne']
            ring
          rw [hEq]
          exact ((hSn.const_mul (ℓ t)).const_add (center t)).deriv
        have hSn_d1 : ContDiffAt ℝ 1 (deriv (S_norm t)) 0 := by
          have hSn4 : ContDiffAt ℝ 4 (S_norm t) 0 := hPt0.2.1
          have hW := (hSn4.contDiffWithinAt (s := univ)).derivWithin uniqueDiffOn_univ
            (by norm_num : ((1 : ℕ) + 1 : ℕ∞ω) ≤ 4) (mem_univ 0)
          simpa only [derivWithin_univ, Nat.cast_one] using hW.contDiffAt univ_mem
        have hd : HasDerivAt (fun y => ℓ t * deriv (S_norm t) y) (ℓ t * deriv (deriv (S_norm t)) 0) 0 :=
          (hSn_d1.differentiableAt (by norm_num)).hasDerivAt.const_mul (ℓ t)
        exact hd.congr_of_eventuallyEq hNear_sr
      have hE_d2 : HasDerivAt (fun y => deriv (E t) (S_raw t y))
          (deriv (deriv (E t)) (center t) * ℓ t) 0 := by
        have hDe : HasDerivAt (deriv (E t)) (deriv (deriv (E t)) (S_raw t 0)) (S_raw t 0) := by
          have hD := (hE_cd_t.of_le (by norm_num : (2 : ℕ∞ω) ≤ 8)).differentiable_iteratedDeriv 1 (by norm_num) (S_raw t 0)
          rw [iteratedDeriv_one] at hD
          exact hD.hasDerivAt
        simpa only [hRaw0, Function.comp_def] using hDe.comp 0 hSr_d1
      have hSr_d1_val : HasDerivAt (fun y => deriv (S_raw t) y) (ℓ t * deriv (deriv (S_norm t)) 0) 0 := hSr_d2
      have hFull := ((hE_d2.fun_mul hSr_d1_val).div_const (m t)).congr_of_eventuallyEq hNear
      rw [hFull.deriv, hRaw0, hSr_d1.deriv]
      ring
    have hFF := profile_deriv_two_zero_pos_and_forcingFactor two_lt_deltaZero
    refine ⟨?_, ?_⟩
    · rw [hM0_eq, hNorm0.2, mul_one, S04.Prop02ForcingCoordinates.signedForcing, dslope_same, hFF.2.1, hU_d1]
      field_simp [hFF.1.ne', hm_pos_t.ne']
    · have hSF_d : HasDerivAt (S04.Prop02ForcingCoordinates.signedForcing deltaZero two_lt_deltaZero U)
          (S04.Prop02ForcingCoordinates.forcingFactor deltaZero two_lt_deltaZero 0 * (deriv (deriv U) 0 / 2)) 0 := by
        have hPhi := (S04.Prop02ForcingCoordinates.forcingFactor_differentiableAt deltaZero two_lt_deltaZero 0).hasDerivAt
        have hDs := S04.Prop02ForcingCoordinates.hasDerivAt_dslope_zero hU_cd
        have hMul := hPhi.fun_mul hDs
        rw [hFF.2.2, zero_mul, zero_add] at hMul
        exact hMul
      have hSnorm_d1 : HasDerivAt (deriv (S_norm t)) (deriv (deriv (S_norm t)) 0) 0 := by
        have hSn4 : ContDiffAt ℝ 4 (S_norm t) 0 := hPt0.2.1
        have hW := (hSn4.contDiffWithinAt (s := univ)).derivWithin uniqueDiffOn_univ
          (by norm_num : ((1 : ℕ) + 1 : ℕ∞ω) ≤ 4) (mem_univ 0)
        have hSn_cd : ContDiffAt ℝ 1 (deriv (S_norm t)) 0 := by
          simpa only [derivWithin_univ, Nat.cast_one] using hW.contDiffAt univ_mem
        exact (hSn_cd.differentiableAt (by norm_num)).hasDerivAt
      have hProd := (hSF_d.fun_mul hSnorm_d1).deriv
      have hSF0 : S04.Prop02ForcingCoordinates.signedForcing deltaZero two_lt_deltaZero U 0 = phys.M₀ u := by
        rw [hM0_eq, hNorm0.2, mul_one]
      rw [hM1_eq, hProd, hNorm0.2, mul_one, hSF0, hFF.2.1, hU_d2]
      have hM0_val : phys.M₀ u = ℓ t * deriv (E t) (center t) /
          (m t * deriv (deriv (profile deltaZero two_lt_deltaZero)) 0) := by
        rw [hM0_eq, hNorm0.2, mul_one, S04.Prop02ForcingCoordinates.signedForcing, dslope_same, hFF.2.1, hU_d1]
        field_simp [hFF.1.ne', hm_pos_t.ne']
      rw [hM0_val]
      field_simp [hFF.1.ne', hm_pos_t.ne']
      ring
  have hPhys_centre_law : HasDerivAt phys.centre (-phys.l u * phys.M₀ u) u := by
    have hComp := hCenter_deriv.comp u hτ_deriv
    refine hComp.congr_deriv ?_
    change -(1 / 6 : ℝ) * (deriv (E t) (center t) / (m t * deriv (deriv (H t)) (center t))) * (6 * m t) =
      -ℓ t * phys.M₀ u
    rw [hCurvDef, hMod_at_0.1]
    have hPosC := (profile_deriv_two_zero_pos_and_forcingFactor two_lt_deltaZero).1
    field_simp [hm_pos_t.ne', hℓ_pos_t.ne', hPosC.ne']
  have hS_third :
      ℓ t ^ 3 * iteratedDeriv 3 (H t) (center t) +
        3 * ℓ t ^ 2 * deriv (deriv (H t)) (center t) * deriv (deriv (S_norm t)) 0 = 0 := by
    have hEqProf : ∀ᶠ y in 𝓝 (0 : ℝ), H t (center t + ℓ t * S_norm t y) / m t =
        profile deltaZero two_lt_deltaZero y := by
      filter_upwards [Icc_mem_nhds hOrd.2.1 hOrd.2.2.1] with y hy
      exact (hCol.2.2.2.2.2.2.2.2.2.1 t ht_Icc y hy).2.2.2.2
    let g (x : ℝ) := H t (center t + ℓ t * x) / m t
    have hg_cd : ContDiff ℝ 4 g :=
      (((hH_cd_t.of_le (by norm_num : (4 : ℕ∞ω) ≤ 10)).comp
        (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const (m t))
    have hNear_eq : (fun y => g (S_norm t y)) =ᶠ[𝓝 0] profile deltaZero two_lt_deltaZero := hEqProf
    have hD3_eq : iteratedDeriv 3 (fun y => g (S_norm t y)) 0 = 0 := by
      rw [Filter.EventuallyEq.iteratedDeriv_eq 3 hNear_eq]
      exact iteratedDeriv_three_profile_zero two_lt_deltaZero
    have hG1 : deriv g 0 = 0 := by
      have hH0 : HasDerivAt (H t) 0 (center t + ℓ t * 0) := by
        have hh := (hH_cd_t.differentiable (by norm_num) (center t)).hasDerivAt
        rw [hCol.2.2.2.2.2.2.1.stationary t ht_Icc] at hh
        simpa only [mul_zero, add_zero] using hh
      have hLin : HasDerivAt (fun x : ℝ => center t + ℓ t * x) (ℓ t) 0 := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul (ℓ t)).const_add (center t)
      simpa only [g, Function.comp_def, zero_mul, zero_div] using ((hH0.comp 0 hLin).div_const (m t)).deriv
    have hG3 : iteratedDeriv 3 g 0 = ℓ t ^ 3 * iteratedDeriv 3 (H t) (center t) / m t := by
      have hTr : ContDiff ℝ 3 (fun z => H t (center t + z)) :=
        (hH_cd_t.of_le (by norm_num : (3 : ℕ∞ω) ≤ 10)).comp (contDiff_const.add contDiff_id)
      have hg' : g = fun x => (fun z => H t (center t + z)) (ℓ t * x) / m t := rfl
      rw [hg', iteratedDeriv_div_const, iteratedDeriv_comp_const_mul hTr]
      change ℓ t ^ 3 * iteratedDeriv 3 (fun z => H t (center t + z)) (ℓ t * 0) / m t = _
      rw [mul_zero, iteratedDeriv_comp_const_add]
      dsimp only
      rw [add_zero]
    have hG2 : deriv (deriv g) 0 = ℓ t ^ 2 * deriv (deriv (H t)) (center t) / m t := by
      have hTr : ContDiff ℝ 2 (fun z => H t (center t + z)) :=
        (hH_cd_t.of_le (by norm_num : (2 : ℕ∞ω) ≤ 10)).comp (contDiff_const.add contDiff_id)
      have hg' : g = fun x => (fun z => H t (center t + z)) (ℓ t * x) / m t := rfl
      rw [← iteratedDeriv_one (f := deriv g), ← iteratedDeriv_succ', hg', iteratedDeriv_div_const,
        iteratedDeriv_comp_const_mul hTr]
      change ℓ t ^ 2 * iteratedDeriv 2 (fun z => H t (center t + z)) (ℓ t * 0) / m t = _
      rw [mul_zero, iteratedDeriv_comp_const_add]
      dsimp only
      rw [add_zero, iteratedDeriv_succ, iteratedDeriv_one]
    have hChain : iteratedDeriv 3 (fun y => g (S_norm t y)) 0 =
        iteratedDeriv 3 g 0 * (deriv (S_norm t) 0) ^ 3 +
          3 * deriv (deriv g) 0 * deriv (S_norm t) 0 * deriv (deriv (S_norm t)) 0 +
          deriv g 0 * iteratedDeriv 3 (S_norm t) 0 := by
      have hNear1 : (fun y => deriv (fun w => g (S_norm t w)) y) =ᶠ[𝓝 0]
          fun y => deriv g (S_norm t y) * deriv (S_norm t) y := by
        filter_upwards [Icc_mem_nhds hOrd.2.1 hOrd.2.2.1] with y hy
        have hSy := ((hCol.2.2.2.2.2.2.2.2.2.1 t ht_Icc y hy).2.1.differentiableAt (by norm_num)).hasDerivAt
        have hgSy := (hg_cd.differentiable (by norm_num) (S_norm t y)).hasDerivAt
        exact (hgSy.comp y hSy).deriv
      have hNear2 : (fun y => iteratedDeriv 2 (fun w => g (S_norm t w)) y) =ᶠ[𝓝 0]
          fun y => deriv (deriv g) (S_norm t y) * (deriv (S_norm t) y) ^ 2 +
            deriv g (S_norm t y) * deriv (deriv (S_norm t)) y := by
        filter_upwards [eventually_eventually_nhds.mpr (Ioo_mem_nhds hOrd.2.1 hOrd.2.2.1),
            Icc_mem_nhds hOrd.2.1 hOrd.2.2.1] with y hy_ev hy
        have hEq_y : deriv (fun w => g (S_norm t w)) =ᶠ[𝓝 y]
            fun w => deriv g (S_norm t w) * deriv (S_norm t) w :=
          hy_ev.mono fun w hw => by
            have hw_hy : w ∈ Icc (AppF.Lemma05BootstrapNeck.signedLeft deltaZero H center m a t)
                (AppF.Lemma05BootstrapNeck.signedRight deltaZero H center m b' t) := Ioo_subset_Icc_self hw
            have hSy := ((hCol.2.2.2.2.2.2.2.2.2.1 t ht_Icc w hw_hy).2.1.differentiableAt (by norm_num)).hasDerivAt
            have hgSy := (hg_cd.differentiable (by norm_num) (S_norm t w)).hasDerivAt
            exact (hgSy.comp w hSy).deriv
        have hSn_cd : ContDiffAt ℝ 4 (S_norm t) y :=
          (hCol.2.2.2.2.2.2.2.2.2.1 t ht_Icc y hy).2.1
        have hSn_d1 : HasDerivAt (S_norm t) (deriv (S_norm t) y) y :=
          (hSn_cd.differentiableAt (by norm_num)).hasDerivAt
        have hSn_d2 : HasDerivAt (deriv (S_norm t)) (deriv (deriv (S_norm t)) y) y := by
          have hW := (hSn_cd.contDiffWithinAt (s := univ)).derivWithin uniqueDiffOn_univ
            (by norm_num : ((1 : ℕ) + 1 : ℕ∞ω) ≤ 4) (mem_univ y)
          have hCd1 : ContDiffAt ℝ 1 (deriv (S_norm t)) y := by
            simpa only [derivWithin_univ, Nat.cast_one] using hW.contDiffAt univ_mem
          exact (hCd1.differentiableAt (by norm_num)).hasDerivAt
        have hg_d1 : HasDerivAt (deriv g) (deriv (deriv g) (S_norm t y)) (S_norm t y) := by
          have hD := (hg_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ 4)).differentiable_iteratedDeriv 1 (by norm_num) (S_norm t y)
          rw [iteratedDeriv_one] at hD
          exact hD.hasDerivAt
        have hg_d0 : HasDerivAt g (deriv g (S_norm t y)) (S_norm t y) :=
          (hg_cd.differentiable (by norm_num) (S_norm t y)).hasDerivAt
        have hProd : HasDerivAt (fun w => deriv g (S_norm t w) * deriv (S_norm t) w)
            (deriv (deriv g) (S_norm t y) * (deriv (S_norm t) y) ^ 2 +
              deriv g (S_norm t y) * deriv (deriv (S_norm t)) y) y := by
          have hp := (hg_d1.comp y hSn_d1).fun_mul hSn_d2
          refine hp.congr_deriv ?_
          dsimp only [Function.comp_def]
          ring
        have hD2 : deriv (deriv (fun w => g (S_norm t w))) y =
            deriv (deriv g) (S_norm t y) * (deriv (S_norm t) y) ^ 2 +
              deriv g (S_norm t y) * deriv (deriv (S_norm t)) y := by
          have hEq_y' : deriv (fun w => g (S_norm t w)) =ᶠ[𝓝 y]
              fun w => deriv g (S_norm t w) * deriv (S_norm t) w := hEq_y
          rw [Filter.EventuallyEq.deriv_eq hEq_y', hProd.deriv]
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact hD2
      have hSn0_cd : ContDiffAt ℝ 4 (S_norm t) 0 := hPt0.2.1
      have hSn_d1 : HasDerivAt (S_norm t) (deriv (S_norm t) 0) 0 :=
        (hSn0_cd.differentiableAt (by norm_num)).hasDerivAt
      have hSn_d2 : HasDerivAt (deriv (S_norm t)) (deriv (deriv (S_norm t)) 0) 0 := by
        have hW := (hSn0_cd.contDiffWithinAt (s := univ)).derivWithin uniqueDiffOn_univ
          (by norm_num : ((1 : ℕ) + 1 : ℕ∞ω) ≤ 4) (mem_univ 0)
        have hCd1 : ContDiffAt ℝ 1 (deriv (S_norm t)) 0 := by
          simpa only [derivWithin_univ, Nat.cast_one] using hW.contDiffAt univ_mem
        exact (hCd1.differentiableAt (by norm_num)).hasDerivAt
      have hSn_d3 : HasDerivAt (deriv (deriv (S_norm t))) (iteratedDeriv 3 (S_norm t) 0) 0 := by
        have hW1 := (hSn0_cd.contDiffWithinAt (s := univ)).derivWithin uniqueDiffOn_univ
          (by norm_num : ((2 : ℕ) + 1 : ℕ∞ω) ≤ 4) (mem_univ 0)
        have hW2 := hW1.derivWithin uniqueDiffOn_univ
          (by norm_num : ((1 : ℕ) + 1 : ℕ∞ω) ≤ 2) (mem_univ 0)
        have hCd1 : ContDiffAt ℝ 1 (deriv (deriv (S_norm t))) 0 := by
          simpa only [derivWithin_univ, Nat.cast_one] using hW2.contDiffAt univ_mem
        have hd := (hCd1.differentiableAt (by norm_num)).hasDerivAt
        refine hd.congr_deriv ?_
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
      have hg_d1 : HasDerivAt (deriv g) (deriv (deriv g) (S_norm t 0)) (S_norm t 0) := by
        have hD := (hg_cd.of_le (by norm_num : (2 : ℕ∞ω) ≤ 4)).differentiable_iteratedDeriv 1 (by norm_num) (S_norm t 0)
        rw [iteratedDeriv_one] at hD
        exact hD.hasDerivAt
      have hg_d2 : HasDerivAt (deriv (deriv g)) (iteratedDeriv 3 g (S_norm t 0)) (S_norm t 0) := by
        have hD := (hg_cd.of_le (by norm_num : (3 : ℕ∞ω) ≤ 4)).differentiable_iteratedDeriv 2 (by norm_num) (S_norm t 0)
        rw [iteratedDeriv_succ, iteratedDeriv_one] at hD
        exact hD.hasDerivAt.congr_deriv (by rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one])
      have hTerm1 : HasDerivAt (fun y => deriv (deriv g) (S_norm t y) * deriv (S_norm t) y ^ 2)
          (iteratedDeriv 3 g (S_norm t 0) * deriv (S_norm t) 0 * deriv (S_norm t) 0 ^ 2 +
            deriv (deriv g) (S_norm t 0) * (2 * deriv (S_norm t) 0 ^ (2 - 1) * deriv (deriv (S_norm t)) 0)) 0 :=
        (hg_d2.comp 0 hSn_d1).fun_mul (hSn_d2.pow 2)
      have hTerm2 : HasDerivAt (fun y => deriv g (S_norm t y) * deriv (deriv (S_norm t)) y)
          (deriv (deriv g) (S_norm t 0) * deriv (S_norm t) 0 * deriv (deriv (S_norm t)) 0 +
            deriv g (S_norm t 0) * iteratedDeriv 3 (S_norm t) 0) 0 :=
        (hg_d1.comp 0 hSn_d1).fun_mul hSn_d3
      have hFull := (hTerm1.fun_add hTerm2).congr_of_eventuallyEq hNear2
      have hN0 : S_norm t 0 = 0 := hNorm0.1
      have hN1 : deriv (S_norm t) 0 = 1 := hNorm0.2
      rw [iteratedDeriv_succ (n := 2), hFull.deriv, hN0, hN1]
      norm_num
      ring
    rw [hChain, hG1, hG2, hG3, hNorm0.2] at hD3_eq
    have hMul := congrArg (fun x => m t * x) hD3_eq
    field_simp [hm_pos_t.ne'] at hMul
    linarith only [hMul]
  have hHt_deriv2 :
      iteratedDeriv 2 (fun s => (1 / 6 : ℝ) * (1 - (Tc t - E t s) / H t s)) (center t) =
        (1 / 6 : ℝ) * (deriv (deriv (E t)) (center t) / m t +
          (Tc t - E t (center t)) / m t ^ 2 * deriv (deriv (H t)) (center t)) := by
    let num (s : ℝ) := deriv (E t) s * H t s + (Tc t - E t s) * deriv (H t) s
    let den (s : ℝ) := H t s ^ 2
    have hNear_ht : (fun s => deriv (fun x => (1 / 6 : ℝ) * (1 - (Tc t - E t x) / H t x)) s) =ᶠ[𝓝 (center t)]
        fun s => (1 / 6 : ℝ) * (num s / den s) := by
      filter_upwards [Filter.univ_mem] with s _
      have hHs : HasDerivAt (H t) (deriv (H t) s) s := (hH_cd_t.differentiable (by norm_num) s).hasDerivAt
      have hEs : HasDerivAt (E t) (deriv (E t) s) s := (hE_cd_t.differentiable (by norm_num) s).hasDerivAt
      have hQuot := (hEs.const_sub (Tc t)).div hHs (hPos t ht_Icc s).ne'
      have hd := ((hQuot.const_sub 1).const_mul (1 / 6 : ℝ)).deriv
      dsimp only [Pi.div_apply] at hd
      rw [hd]
      dsimp only [num, den]
      ring
    have hH0 : deriv (H t) (center t) = 0 := hCol.2.2.2.2.2.2.1.stationary t ht_Icc
    have hH_d1 : HasDerivAt (H t) 0 (center t) := by
      have hh := (hH_cd_t.differentiable (by norm_num) (center t)).hasDerivAt
      rwa [hH0] at hh
    have hH_d2 : HasDerivAt (deriv (H t)) (deriv (deriv (H t)) (center t)) (center t) := by
      have hD := (hH_cd_t.of_le (by norm_num : (2 : ℕ∞ω) ≤ 10)).differentiable_iteratedDeriv 1 (by norm_num) (center t)
      rw [iteratedDeriv_one] at hD
      exact hD.hasDerivAt
    have hE_d1 : HasDerivAt (E t) (deriv (E t) (center t)) (center t) :=
      (hE_cd_t.differentiable (by norm_num) (center t)).hasDerivAt
    have hE_d2 : HasDerivAt (deriv (E t)) (deriv (deriv (E t)) (center t)) (center t) := by
      have hD := (hE_cd_t.of_le (by norm_num : (2 : ℕ∞ω) ≤ 8)).differentiable_iteratedDeriv 1 (by norm_num) (center t)
      rw [iteratedDeriv_one] at hD
      exact hD.hasDerivAt
    have hNum : HasDerivAt num (deriv (deriv (E t)) (center t) * H t (center t) +
        (Tc t - E t (center t)) * deriv (deriv (H t)) (center t)) (center t) := by
      have h1 := hE_d2.fun_mul hH_d1
      have h2 := (hE_d1.const_sub (Tc t)).fun_mul hH_d2
      exact (h1.fun_add h2).congr_deriv (by rw [hH0]; ring)
    have hDen : HasDerivAt den 0 (center t) := by
      have hh : HasDerivAt (fun s => H t s ^ 2) 0 (center t) := by
        simpa only [mul_zero] using (hH_d1.fun_pow 2)
      exact hh
    have hQuot0 : HasDerivAt (fun s => num s / den s)
        ((deriv (deriv (E t)) (center t) * H t (center t) +
          (Tc t - E t (center t)) * deriv (deriv (H t)) (center t)) / den (center t)) (center t) := by
      have hd := hNum.div hDen (pow_ne_zero 2 (hPos t ht_Icc (center t)).ne')
      refine hd.congr_deriv ?_
      have hDen_pos : 0 < den (center t) := pow_pos (hPos t ht_Icc (center t)) 2
      field_simp [hDen_pos.ne']
      ring
    have hQuot1 : HasDerivAt (fun s => (1 / 6 : ℝ) * (num s / den s))
        ((1 / 6 : ℝ) * ((deriv (deriv (E t)) (center t) * H t (center t) +
          (Tc t - E t (center t)) * deriv (deriv (H t)) (center t)) / den (center t))) (center t) :=
      hQuot0.const_mul (1 / 6 : ℝ)
    have hQuot := hQuot1.congr_of_eventuallyEq hNear_ht
    have hmt_eq : H t (center t) = m t := (hm_eq t ht_Icc).symm
    rw [iteratedDeriv_succ, iteratedDeriv_one, hQuot.deriv]
    dsimp only [den]
    rw [hmt_eq]
    field_simp [hm_pos_t.ne']
  let H2 (τ' : ℝ) := deriv (deriv (H τ')) (center τ')
  have hH2_cd : ContDiffAt ℝ 1 H2 t := by
    have hJ2 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => deriv (deriv (H p.1)) p.2) (t, center t) := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
        (hJoint2.1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => iteratedDeriv 2 (H p.1) p.2) (t, center t))
    exact hJ2.comp t (contDiffAt_id.prodMk hCenter_cd)
  have hH2_deriv : HasDerivAt H2
      ((1 / 6 : ℝ) * (deriv (deriv (E t)) (center t) / m t +
          (Tc t - E t (center t)) / m t ^ 2 * H2 t) +
        iteratedDeriv 3 (H t) (center t) *
          (-(1 / 6 : ℝ) * (deriv (E t) (center t) / (m t * H2 t)))) t := by
    have hJ2 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => iteratedDeriv 2 (H p.1) p.2) (t, center t) := hJoint2.1
    have hFderiv : HasFDerivAt (fun p : ℝ × ℝ => iteratedDeriv 2 (H p.1) p.2)
        (fderiv ℝ (fun p : ℝ × ℝ => iteratedDeriv 2 (H p.1) p.2) (t, center t)) (t, center t) :=
      (hJ2.differentiableAt one_ne_zero).hasFDerivAt
    have hTime2 : HasDerivAt (fun τ' => iteratedDeriv 2 (H τ') (center t))
        (iteratedDeriv 2 (fun s => (1 / 6 : ℝ) * (1 - (Tc t - E t s) / H t s)) (center t)) t :=
      hJoint2.2
    have hSpace2 : HasDerivAt (fun s => iteratedDeriv 2 (H t) s) (iteratedDeriv 3 (H t) (center t)) (center t) := by
      have hD := (hH_cd_t.of_le (by norm_num : (3 : ℕ∞ω) ≤ 10)).differentiable_iteratedDeriv 2 (by norm_num) (center t)
      exact hD.hasDerivAt.congr_deriv (by rw [← iteratedDeriv_succ])
    have hDT := (hFderiv.comp_hasDerivAt_of_eq t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (center t))) rfl).unique hTime2
    have hDS := (hFderiv.comp_hasDerivAt_of_eq (center t) ((hasDerivAt_const (center t) t).prodMk (hasDerivAt_id (center t))) rfl).unique hSpace2
    have hPath := hFderiv.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hCenter_deriv)
    have hProd_eq : H2 = fun τ' => iteratedDeriv 2 (H τ') (center τ') := by
      ext τ'; dsimp only [H2]; rw [iteratedDeriv_succ, iteratedDeriv_one]
    dsimp only [Function.comp_def, id_eq] at hPath
    rw [← hProd_eq] at hPath
    refine hPath.congr_deriv ?_
    have hLin : ∀ a b : ℝ, fderiv ℝ (fun p : ℝ × ℝ => iteratedDeriv 2 (H p.1) p.2) (t, center t) (a, b) =
        a * fderiv ℝ (fun p : ℝ × ℝ => iteratedDeriv 2 (H p.1) p.2) (t, center t) (1, 0) +
        b * fderiv ℝ (fun p : ℝ × ℝ => iteratedDeriv 2 (H p.1) p.2) (t, center t) (0, 1) := by
      intro a b
      have hDec : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hDec]
      simp only [map_add, map_smul, smul_eq_mul]
    dsimp only [H2]
    change fderiv ℝ (fun p : ℝ × ℝ => iteratedDeriv 2 (H p.1) p.2) (t, center t)
        (1, -(1 / 6) * (deriv (E t) (center t) / (m t * deriv (deriv (H t)) (center t)))) = _
    rw [hLin, one_mul, hDT, hDS, hHt_deriv2]
    ring
  have hℓ_eq_loc : ℓ =ᶠ[𝓝 t]
      fun τ' => Real.sqrt (m τ' * deriv (deriv (profile deltaZero two_lt_deltaZero)) 0 / H2 τ') := by
    filter_upwards [hIoo_nh] with τ' _
    unfold ℓ curvatureLength H2 AppF.Lemma05Minimizer.labelCurvature AppF.Lemma05Minimizer.labelSlope
    rfl
  have hℓ_cd : ContDiffAt ℝ 1 ℓ t := by
    have hArgPos : 0 < m t * deriv (deriv (profile deltaZero two_lt_deltaZero)) 0 / H2 t := by
      have hPosC := (profile_deriv_two_zero_pos_and_forcingFactor two_lt_deltaZero).1
      exact div_pos (mul_pos hm_pos_t hPosC) (hCol.2.2.2.2.2.2.1.curvaturePositive t ht_Icc)
    have hNum : ContDiffAt ℝ 1 (fun τ' => m τ' * deriv (deriv (profile deltaZero two_lt_deltaZero)) 0) t :=
      hm_cd.mul contDiffAt_const
    have hQuot : ContDiffAt ℝ 1 (fun τ' => m τ' * deriv (deriv (profile deltaZero two_lt_deltaZero)) 0 / H2 τ') t :=
      hNum.div hH2_cd (hCol.2.2.2.2.2.2.1.curvaturePositive t ht_Icc).ne'
    exact (hQuot.sqrt hArgPos.ne').congr_of_eventuallyEq hℓ_eq_loc
  have hPhys_scale_law :
      HasDerivAt phys.l ((-responseRate deltaZero - phys.tension u - phys.M₁ u) * phys.l u) u := by
    have hPosC := (profile_deriv_two_zero_pos_and_forcingFactor two_lt_deltaZero).1
    have hCurvPos := hCol.2.2.2.2.2.2.1.curvaturePositive t ht_Icc
    have hArgPos : 0 < m t * deriv (deriv (profile deltaZero two_lt_deltaZero)) 0 / H2 t :=
      div_pos (mul_pos hm_pos_t hPosC) hCurvPos
    have hArg_d : HasDerivAt (fun τ' => m τ' * deriv (deriv (profile deltaZero two_lt_deltaZero)) 0 / H2 τ')
        ((1 / 6 * (1 - (Tc t - E t (center t)) / m t) * deriv (deriv (profile deltaZero two_lt_deltaZero)) 0 * H2 t -
          m t * deriv (deriv (profile deltaZero two_lt_deltaZero)) 0 *
            (1 / 6 * (deriv (deriv (E t)) (center t) / m t + (Tc t - E t (center t)) / m t ^ 2 * H2 t) +
              iteratedDeriv 3 (H t) (center t) * (-(1 / 6) * (deriv (E t) (center t) / (m t * H2 t))))) /
          H2 t ^ 2) t :=
      (hm_deriv.mul_const (deriv (deriv (profile deltaZero two_lt_deltaZero)) 0)).div hH2_deriv hCurvPos.ne'
    have hSqrt_d := (hArg_d.sqrt hArgPos.ne').congr_of_eventuallyEq hℓ_eq_loc.symm
    have hComp := hSqrt_d.comp u hτ_deriv
    refine hComp.congr_deriv ?_
    have hSqrt_val : Real.sqrt (m t * deriv (deriv (profile deltaZero two_lt_deltaZero)) 0 / H2 t) = ℓ t := by
      unfold ℓ curvatureLength H2 AppF.Lemma05Minimizer.labelCurvature AppF.Lemma05Minimizer.labelSlope
      rfl
    have hOneSub := one_sub_two_qOfDelta two_lt_deltaZero
    have hE3 : iteratedDeriv 3 (H t) (center t) =
        -3 * H2 t * deriv (deriv (S_norm t)) 0 / ℓ t := by
      have hMul : ℓ t ^ 2 * (ℓ t * iteratedDeriv 3 (H t) (center t) +
          3 * H2 t * deriv (deriv (S_norm t)) 0) = 0 := by
        dsimp only [H2]
        linarith only [hS_third]
      have hZero := (mul_eq_zero.mp hMul).resolve_left (pow_ne_zero 2 hℓ_pos_t.ne')
      field_simp [hℓ_pos_t.ne']
      linarith only [hZero]
    change _ * (6 * m t) = (-responseRate deltaZero - ((Tc t - E t (center t)) / m t - qOfDelta deltaZero) -
      phys.M₁ u) * ℓ t
    change Real.sqrt (m t * deriv (deriv (profile deltaZero two_lt_deltaZero)) 0 / H2 t) = ℓ t at hSqrt_val
    have hM0_val := hMod_at_0.1
    rw [hSqrt_val, hMod_at_0.2, hE3, hM0_val]
    dsimp only [H2]
    rw [hCurvDef]
    field_simp [hm_pos_t.ne', hℓ_pos_t.ne', hPosC.ne', hCurvPos.ne']
    have hScaled := congrArg (fun z => m t * deriv (deriv (profile deltaZero two_lt_deltaZero)) 0 * z) hOneSub
    linarith only [hScaled]
  have hLeft_diff : DifferentiableAt ℝ phys.left u := by
    have hLt : a < center t := (hReg.interior t ht_Icc).1
    have hGt : center t < b' := (hReg.interior t ht_Icc).2
    have hτ_cont : ContinuousAt τ u := hτ_deriv.continuousAt
    have hNear_lt : ∀ᶠ v in 𝓝 u, a < center (τ v) :=
      (ContinuousAt.comp (g := center) (f := τ) (x := u) (hCol.1.continuousAt hIoo_nh) hτ_cont).eventually
        (Ioi_mem_nhds hLt)
    have hGt1 : 1 < H t a / m t := (lt_div_iff₀ hm_pos_t).mpr (by
      rw [one_mul]; exact hCol.2.2.2.2.2.2.1.strictNeckMinimum t ht_Icc a
        ⟨by linarith only [hr], by linarith only [hLt, hGt, hr]⟩ hLt.ne)
    have hJa := labelHeight_joint_contDiffAt_on_prefix htb htb_life hH_jets hHeightTime (n := 0) (by omega)
      (x₀ := a) ht_Ioo
    have hHa_d : DifferentiableAt ℝ (fun v => H (τ v) a) u := by
      have h0 : DifferentiableAt ℝ (fun τ' => H τ' a) t := by
        simpa only [iteratedDeriv_zero] using hJa.2.differentiableAt
      simpa only [Function.comp_def] using h0.comp (x := u) hτ_d.differentiableAt
    have hm_d : DifferentiableAt ℝ (fun v => m (τ v)) u := by
      simpa only [Function.comp_def] using (hm_deriv.differentiableAt : DifferentiableAt ℝ m (τ u)).comp (x := u)
        hτ_d.differentiableAt
    have hRat_d : DifferentiableAt ℝ (fun v => H (τ v) a / m (τ v)) u :=
      hHa_d.div hm_d hm_pos_t.ne'
    have hHC_d : DifferentiableAt ℝ (heightCoordinate deltaZero) (H t a / m t) :=
      (Similarity.hasDerivAt_heightCoordinate (one_lt_two.trans two_lt_deltaZero) hGt1).differentiableAt
    have hNeg0 : DifferentiableAt ℝ (fun v => heightCoordinate deltaZero (H (τ v) a / m (τ v))) u := by
      simpa only [Function.comp_def] using hHC_d.comp (x := u) hRat_d
    have hNeg_d : DifferentiableAt ℝ (fun v => -heightCoordinate deltaZero (H (τ v) a / m (τ v))) u :=
      hNeg0.neg
    refine hNeg_d.congr_of_eventuallyEq ?_
    filter_upwards [hNear_lt] with v hv
    dsimp only [phys, physicalChart, AppF.Lemma05BootstrapNeck.signedLeft,
      AppF.Lemma05BootstrapNeck.signedForward, AppF.Lemma06ChartLimit.signedChart]
    exact ite_eq_left hv
  have hRight_diff : DifferentiableAt ℝ phys.right u := by
    have hLt : a < center t := (hReg.interior t ht_Icc).1
    have hGt : center t < b' := (hReg.interior t ht_Icc).2
    have hτ_cont : ContinuousAt τ u := hτ_deriv.continuousAt
    have hNear_gt : ∀ᶠ v in 𝓝 u, center (τ v) < b' :=
      (ContinuousAt.comp (g := center) (f := τ) (x := u) (hCol.1.continuousAt hIoo_nh) hτ_cont).eventually
        (Iio_mem_nhds hGt)
    have hGt1 : 1 < H t b' / m t := (lt_div_iff₀ hm_pos_t).mpr (by
      rw [one_mul]; exact hCol.2.2.2.2.2.2.1.strictNeckMinimum t ht_Icc b'
        ⟨by linarith only [hLt, hGt, hr], by linarith only [hr]⟩ hGt.ne')
    have hJb := labelHeight_joint_contDiffAt_on_prefix htb htb_life hH_jets hHeightTime (n := 0) (by omega)
      (x₀ := b') ht_Ioo
    have hHb_d : DifferentiableAt ℝ (fun v => H (τ v) b') u := by
      have h0 : DifferentiableAt ℝ (fun τ' => H τ' b') t := by
        simpa only [iteratedDeriv_zero] using hJb.2.differentiableAt
      simpa only [Function.comp_def] using h0.comp (x := u) hτ_d.differentiableAt
    have hm_d : DifferentiableAt ℝ (fun v => m (τ v)) u := by
      simpa only [Function.comp_def] using (hm_deriv.differentiableAt : DifferentiableAt ℝ m (τ u)).comp (x := u)
        hτ_d.differentiableAt
    have hRat_d : DifferentiableAt ℝ (fun v => H (τ v) b' / m (τ v)) u :=
      hHb_d.div hm_d hm_pos_t.ne'
    have hHC_d : DifferentiableAt ℝ (heightCoordinate deltaZero) (H t b' / m t) :=
      (Similarity.hasDerivAt_heightCoordinate (one_lt_two.trans two_lt_deltaZero) hGt1).differentiableAt
    have hPos_d : DifferentiableAt ℝ (fun v => heightCoordinate deltaZero (H (τ v) b' / m (τ v))) u := by
      simpa only [Function.comp_def] using hHC_d.comp (x := u) hRat_d
    refine hPos_d.congr_of_eventuallyEq ?_
    filter_upwards [hNear_gt] with v hv
    dsimp only [phys, physicalChart, AppF.Lemma05BootstrapNeck.signedRight,
      AppF.Lemma05BootstrapNeck.signedForward, AppF.Lemma06ChartLimit.signedChart]
    exact ite_eq_right (not_lt.mpr hv.le)
  exact ⟨ht_Ioo, hCenter_cd, hm_cd, hℓ_cd, hPhys_m_law, hPhys_centre_law, hPhys_scale_law,
    hLeft_diff, hRight_diff⟩

private theorem heightCoordinate_contDiffAt_one {δ x : ℝ} (hδ : 2 < δ) (hx : 1 < x) :
    ContDiffAt ℝ 1 (heightCoordinate δ) x := by
  have h1 : ContDiffAt ℝ 1 (fun z => Real.sqrt (z - 1)) x :=
    (contDiffAt_id.sub contDiffAt_const).sqrt (sub_pos.mpr hx).ne'
  have h2 : ContDiffAt ℝ 1 (fun z => (z + (2 * δ - 1)) ^ ((2 * δ - 1) / 2)) x :=
    (contDiffAt_id.add contDiffAt_const).rpow_const_of_ne (by dsimp only [id]; linarith only [hδ, hx])
  exact h1.mul h2

/-- Material derivative `chart_material` on `Ioo 0 (σ tb)` for `physicalChart`. -/
theorem neck_chart_material {L₁ ε tb S_per a b' r c CF : ℝ}
    (hL₁ : 0 < L₁) (hε : 0 < ε) (htb : 0 ≤ tb) (hS_pos : 0 < S_per)
    (hb_gap : b' - a < S_per / 4) (hr : 0 < r) (hrS : r < S_per / 8)
    {T : WithTop ℝ} {h : ℝ → AddCircle (L₁ / ε) → ℝ} {u' : ℝ → Velocity (L₁ / ε)}
    {π : ℝ → Pressure (L₁ / ε)} {Z : ℝ → ℝ → ℝ}
    (htb_life : tb ∈ lifespan T)
    (center : ℝ → ℝ)
    (hmC_life : ContinuousOn (minimumHeight h Z center) (lifespan T))
    (hmPos_life : ∀ t ∈ lifespan T, 0 < minimumHeight h Z center t)
    (hm_eq : ∀ t ∈ Icc 0 tb, minimumHeight h Z center t = labelHeight h Z t (center t))
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t))
    (hE_jets : AppF.JointSpatialJets 8 (fun t : Icc (0 : ℝ) tb => labelError 1 1 h u' π Z t))
    (hPos : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, 0 < labelHeight h Z t s)
    (hMin : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t s)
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
        ∀ t ∈ lifespan T, HasDerivWithinAt f (g t) (lifespan T) t) :
    let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
    ∀ u ∈ Ioo 0 (TerminalMass.logarithmicTime (minimumHeight h Z center) tb),
      ∀ y ∈ Icc (phys.left u) (phys.right u),
        HasFDerivAt (fun z : ℝ × ℝ => phys.S z.1 z.2)
          ((((responseRate deltaZero + phys.tension u) * phys.S u y - phys.W u y -
              phys.signedVelocity u y * phys.slope u y) : ℝ) •
              ContinuousLinearMap.fst ℝ ℝ ℝ +
            phys.slope u y • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, y) := by
  have : Fact (0 < L₁ / ε) := ⟨div_pos hL₁ hε⟩
  let H := labelHeight h Z
  let E := labelError 1 1 h u' π Z
  let Tc := tension 1 1 h u' π
  let m := minimumHeight h Z center
  let ℓ := curvatureLength deltaZero two_lt_deltaZero H center m
  let τ := inverseMinimumClock T m
  let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
  have hCol := collar_neck_identities htb hS_pos hb_gap hr hrS hH_jets hPos hMin hm_eq hReg hReg_col
  have hClock := inverseMinimumClock_deriv_on_prefix htb_life hmC_life hmPos_life
  have hScalarLaws := neck_scalar_time_laws (c := c) (CF := CF) hL₁ hε htb hS_pos hb_gap hr hrS
    htb_life center hmC_life hmPos_life hm_eq hH_jets hE_jets hPos hMin hReg hReg_col hHeightTime
  dsimp only
  intro u hu y hy
  obtain ⟨ht_Ioo, hCenter_cd, hm_cd, hℓ_cd, hPhys_m_law, hPhys_centre_law, hPhys_scale_law, _, _⟩ :=
    hScalarLaws u hu
  obtain ⟨_, hτ_deriv⟩ := hClock.2.2.2.2.2.2.2.2 u hu
  have ht_Icc : τ u ∈ Icc 0 tb := Ioo_subset_Icc_self ht_Ioo
  let t := τ u
  have hτ_d : HasDerivAt τ (6 * m t) u := hτ_deriv
  have hτ_cont : ContinuousAt τ u := hτ_deriv.continuousAt
  have hm_pos_t : 0 < m t := (hCol.2.2.2.1 t ht_Icc).1
  have hℓ_pos_t : 0 < ℓ t := (hCol.2.2.2.1 t ht_Icc).2
  have hIoo_nh : Icc 0 tb ∈ 𝓝 t := Icc_mem_nhds ht_Ioo.1 ht_Ioo.2
  let S_raw := AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero H center m (a - r) (b' + r)
  let S_norm := AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero H center m ℓ (a - r) (b' + r)
  let S_ab := AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero H center m ℓ a b'
  let Z_ab := AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero H center m a b'
  have hOrd := hCol.2.2.2.2.2.2.2.2.1 t ht_Icc
  have hNorm0 := hCol.2.2.2.2.2.2.2.2.2.2 t ht_Icc
  by_cases hy0 : y = 0
  · subst hy0
    have hS0 : phys.S u 0 = 0 := hNorm0.1
    have hSlope0 : phys.slope u 0 = 1 := hNorm0.2
    have hVel0 : phys.signedVelocity u 0 = 0 := by
      simp [Chart.signedVelocity]
    have hW0 : phys.W u 0 = 0 := by
      have hS_agree : ∀ᶠ w in 𝓝 (0 : ℝ), S_norm t w = S_ab t w := by
        filter_upwards [Icc_mem_nhds hOrd.2.1 hOrd.2.2.1] with w hw
        have hRaw : S_raw t w = Z_ab t w := (hCol.2.2.2.2.2.2.2.2.2.1 t ht_Icc w hw).2.2.2.1
        change (S_raw t w - center t) / ℓ t = (Z_ab t w - center t) / ℓ t
        rw [hRaw]
      have hZ_agree : ∀ᶠ w in 𝓝 (0 : ℝ), S_raw t w = Z_ab t w := by
        filter_upwards [Icc_mem_nhds hOrd.2.1 hOrd.2.2.1] with w hw
        exact (hCol.2.2.2.2.2.2.2.2.2.1 t ht_Icc w hw).2.2.2.1
      have hMod_slope := AppF.Lemma05BootstrapModulation.modulation_at_zero_of_slope two_lt_deltaZero
        (E := E) (Z := Z_ab) (S := S_ab) (m := m) t (Filter.EventuallyEq.deriv hS_agree)
      have hU_deriv : deriv (S04.Prop02ForcingCoordinates.chartForcingInput phys u) 0 =
          deriv (AppF.Lemma05BootstrapModulation.forcingInput E m Z_ab t) 0 := by
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [hZ_agree] with w hw
        dsimp only [S04.Prop02ForcingCoordinates.chartForcingInput, Chart.coordinate,
          AppF.Lemma05BootstrapModulation.forcingInput, phys, physicalChart]
        change E t (center t + ℓ t * S_norm t w) / m t = E t (Z_ab t w) / m t
        have hEq : center t + ℓ t * S_norm t w = S_raw t w := by
          change center t + ℓ t * ((S_raw t w - center t) / ℓ t) = S_raw t w
          field_simp [hℓ_pos_t.ne']; ring
        rw [hEq, hw]
      have hProd0 : S06.Prop01.modulationProduct phys u 0 = phys.M₀ u := by
        dsimp only [S06.Prop01.modulationProduct, phys, physicalChart]
        change S04.Prop02ForcingCoordinates.chartSignedForcing phys u 0 * deriv (S_norm t) 0 =
          AppF.Lemma05BootstrapModulation.modulationZero deltaZero two_lt_deltaZero E m Z_ab S_ab t
        rw [← hMod_slope.1]
        congr 1
        dsimp only [S04.Prop02ForcingCoordinates.chartSignedForcing,
          S04.Prop02ForcingCoordinates.signedForcing]
        rw [dslope_same, dslope_same, hU_deriv]
      change S06.Prop01.modulationProduct phys u 0 - phys.M₀ u - phys.M₁ u * phys.S u 0 = 0
      rw [hProd0, hS0, mul_zero, sub_self, sub_zero]
    rw [hS0, hW0, hVel0, hSlope0, mul_zero, sub_zero, zero_mul, sub_zero]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε' hε'
    have hJets_col := hCol.2.2.2.2.2.2.2.1
    let Lf' := AppF.Lemma05BootstrapNeck.signedLeft deltaZero H center m (a - r)
    let Rf' := AppF.Lemma05BootstrapNeck.signedRight deltaZero H center m (b' + r)
    have hOrdPts := hCol.2.2.2.2.2.2.2.2.1
    have hSlope_cont_t : ContinuousAt (fun p : ℝ × ℝ => phys.slope p.1 p.2) (u, 0) := by
      have hJoint := hJets_col.normalizedJetsContinuous 1 (by norm_num)
      have hLf'_c : ContinuousOn (fun v => Lf' (τ v)) (Icc 0 (TerminalMass.logarithmicTime m tb)) :=
        hJets_col.leftContinuous.comp hClock.2.2.1 (fun _ hv => hClock.2.2.2.2.1 hv)
      have hRf'_c : ContinuousOn (fun v => Rf' (τ v)) (Icc 0 (TerminalMass.logarithmicTime m tb)) :=
        hJets_col.rightContinuous.comp hClock.2.2.1 (fun _ hv => hClock.2.2.2.2.1 hv)
      have hNear_box : ∀ᶠ p : ℝ × ℝ in 𝓝 (u, (0 : ℝ)),
          p.1 ∈ Ioo 0 (TerminalMass.logarithmicTime m tb) ∧ p.2 ∈ Ioo (Lf' (τ p.1)) (Rf' (τ p.1)) := by
        have hLu : Lf' (τ u) < 0 := (hOrd.1.trans hOrd.2.1)
        have hRu : 0 < Rf' (τ u) := (hOrd.2.2.1.trans hOrd.2.2.2)
        have hL_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (u, (0 : ℝ)), Lf' (τ p.1) < p.2 :=
          ((hLf'_c.continuousAt (Icc_mem_nhds hu.1 hu.2)).comp (x := (u, (0 : ℝ))) (g := fun v => Lf' (τ v))
            (f := Prod.fst) continuousAt_fst).eventually_lt continuousAt_snd hLu
        have hR_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (u, (0 : ℝ)), p.2 < Rf' (τ p.1) :=
          continuousAt_snd.eventually_lt
            ((hRf'_c.continuousAt (Icc_mem_nhds hu.1 hu.2)).comp (x := (u, (0 : ℝ))) (g := fun v => Rf' (τ v))
              (f := Prod.fst) continuousAt_fst) hRu
        exact (continuousAt_fst.eventually (Ioo_mem_nhds hu.1 hu.2)).and (hL_ev.and hR_ev)
      have hComp_c : ContinuousAt (fun p : ℝ × ℝ =>
          AppF.Lemma05BootstrapNeck.signedInverseJet deltaZero H center m ℓ (a - r) (b' + r) 1
            (τ p.1, p.2)) (u, 0) := by
        have hAt : ContinuousWithinAt
            (AppF.Lemma05BootstrapNeck.signedInverseJet deltaZero H center m ℓ (a - r) (b' + r) 1)
            (S08.BootstrapContinuationChart.chartGraph (Icc 0 tb) Lf' Rf') (t, 0) :=
          hJoint (t, 0) ⟨ht_Icc, (hOrd.1.trans hOrd.2.1).le, (hOrd.2.2.1.trans hOrd.2.2.2).le⟩
        have hMap_cont : ContinuousAt (fun p : ℝ × ℝ => (τ p.1, p.2)) (u, 0) :=
          (hτ_cont.comp continuousAt_fst).prodMk continuousAt_snd
        have hMap_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (u, (0 : ℝ)),
            (τ p.1, p.2) ∈ S08.BootstrapContinuationChart.chartGraph (Icc 0 tb) Lf' Rf' := by
          filter_upwards [hNear_box] with p hp
          exact ⟨hClock.2.2.2.2.1 (Ioo_subset_Icc_self hp.1), hp.2.1.le, hp.2.2.le⟩
        exact hAt.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hMap_cont.tendsto, hMap_ev⟩)
      refine hComp_c.congr ?_
      filter_upwards [hNear_box] with p hp
      have hp_t : τ p.1 ∈ Icc 0 tb := hClock.2.2.2.2.1 (Ioo_subset_Icc_self hp.1)
      have hp_ord := hOrdPts (τ p.1) hp_t
      have hUniq : UniqueDiffOn ℝ (Icc (Lf' (τ p.1)) (Rf' (τ p.1))) :=
        uniqueDiffOn_Icc ((hp_ord.1.trans hp_ord.2.1).trans (hp_ord.2.2.1.trans hp_ord.2.2.2))
      have hNH_p : Icc (Lf' (τ p.1)) (Rf' (τ p.1)) ∈ 𝓝 p.2 := Icc_mem_nhds hp.2.1 hp.2.2
      dsimp only [AppF.Lemma05BootstrapNeck.signedInverseJet, phys, physicalChart]
      rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds hNH_p]
    have hLu_neg : phys.left u < 0 := hOrd.2.1
    have hRu_pos : 0 < phys.right u := hOrd.2.2.1
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp
      ((hSlope_cont_t.eventually (Metric.ball_mem_nhds (phys.slope u 0) hε')).and
        (eventually_nhds_iff.mpr ⟨Ioo 0 (TerminalMass.logarithmicTime m tb) ×ˢ
          Ioo (phys.left u / 2) (phys.right u / 2), fun p hp => hp,
          (isOpen_Ioo.prod isOpen_Ioo), ⟨hu, by linarith only [hLu_neg], by linarith only [hRu_pos]⟩⟩))
    have hNear_lr : ∀ᶠ v in 𝓝 u, phys.left v < phys.left u / 2 ∧ phys.right u / 2 < phys.right v := by
      have hLc : ContinuousAt phys.left u :=
        (ContinuousAt.comp (g := AppF.Lemma05BootstrapNeck.signedLeft deltaZero H center m a)
          (f := τ) (x := u) (hCol.2.2.2.2.1.continuousAt hIoo_nh) hτ_cont)
      have hRc : ContinuousAt phys.right u :=
        (ContinuousAt.comp (g := AppF.Lemma05BootstrapNeck.signedRight deltaZero H center m b')
          (f := τ) (x := u) (hCol.2.2.2.2.2.1.continuousAt hIoo_nh) hτ_cont)
      exact (hLc.eventually (Iio_mem_nhds (by linarith only [hLu_neg]))).and
        (hRc.eventually (Ioi_mem_nhds (by linarith only [hRu_pos])))
    obtain ⟨δ₁, hδ₁, hδ₁_lr⟩ := Metric.mem_nhds_iff.mp hNear_lr
    let ρ := min δ δ₁
    have hρ : 0 < ρ := lt_min hδ hδ₁
    refine (Metric.mem_nhds_iff.mpr ⟨ρ, hρ, fun d hd => ?_⟩)
    rw [Metric.mem_ball, dist_zero_right] at hd
    let v := u + d.1
    let w := d.2
    have hvd1 : |d.1| < ρ := (le_max_left |d.1| |d.2|).trans_lt (by simpa only [Prod.norm_def, Real.norm_eq_abs] using hd)
    have hwd2 : |w| < ρ := (le_max_right |d.1| |d.2|).trans_lt (by simpa only [Prod.norm_def, Real.norm_eq_abs] using hd)
    have hv_ball : v ∈ Metric.ball u δ₁ := by
      dsimp only [v]
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
      exact hvd1.trans_le (min_le_right _ _)
    have hLR_v := hδ₁_lr hv_ball
    have hvw_ball : (v, w) ∈ Metric.ball (u, (0 : ℝ)) δ := by
      dsimp only [v, w]
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left, sub_zero]
      exact (max_lt hvd1 hwd2).trans_le (min_le_left _ _)
    have hv_Ioo : v ∈ Ioo 0 (TerminalMass.logarithmicTime m tb) := (hδ_ball hvw_ball).2.1
    have hv_Icc : τ v ∈ Icc 0 tb := hClock.2.2.2.2.1 (Ioo_subset_Icc_self hv_Ioo)
    have hMVT : ‖(phys.S v w - w) - (phys.S v 0 - 0)‖ ≤ ε' * ‖w - 0‖ := by
      have h0_mem : (0 : ℝ) ∈ Icc (min 0 w) (max 0 w) := ⟨min_le_left _ _, le_max_left _ _⟩
      have hw_mem : w ∈ Icc (min 0 w) (max 0 w) := ⟨min_le_right _ _, le_max_right _ _⟩
      refine (convex_Icc (min 0 w) (max 0 w)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun z => phys.S v z - z) (f' := fun z => phys.slope v z - 1) ?_ ?_ h0_mem hw_mem
      · intro z hz
        have hz_abs : |z| ≤ |w| := by
          rcases le_total 0 w with hw0 | hw0
          · rw [min_eq_left hw0, max_eq_right hw0] at hz
            rw [abs_of_nonneg hz.1, abs_of_nonneg hw0]; exact hz.2
          · rw [min_eq_right hw0, max_eq_left hw0] at hz
            rw [abs_of_nonpos hz.2, abs_of_nonpos hw0]; linarith only [hz.1]
        have hz_dom : z ∈ Icc (AppF.Lemma05BootstrapNeck.signedLeft deltaZero H center m a (τ v))
            (AppF.Lemma05BootstrapNeck.signedRight deltaZero H center m b' (τ v)) := by
          have hw_half : w ∈ Ioo (phys.left u / 2) (phys.right u / 2) := (hδ_ball hvw_ball).2.2
          have hLv_pos : 0 < phys.right v := (hOrdPts (τ v) hv_Icc).2.2.1
          rcases le_total 0 w with hw0 | hw0
          · rw [min_eq_left hw0, max_eq_right hw0] at hz
            exact ⟨(hLR_v.1.trans (by linarith only [hLu_neg])).le.trans hz.1,
              hz.2.trans (hw_half.2.le.trans hLR_v.2.le)⟩
          · rw [min_eq_right hw0, max_eq_left hw0] at hz
            exact ⟨hLR_v.1.le.trans (hw_half.1.le.trans hz.1),
              hz.2.trans hLv_pos.le⟩
        have hCD := (hCol.2.2.2.2.2.2.2.2.2.1 (τ v) hv_Icc z hz_dom).2.1
        have hDiff : HasDerivAt (phys.S v) (phys.slope v z) z :=
          (hCD.differentiableAt (by norm_num)).hasDerivAt
        exact (hDiff.sub (hasDerivAt_id z)).hasDerivWithinAt
      · intro z hz
        have hz_abs : |z| ≤ |w| := by
          rcases le_total 0 w with hw0 | hw0
          · rw [min_eq_left hw0, max_eq_right hw0] at hz
            rw [abs_of_nonneg hz.1, abs_of_nonneg hw0]; exact hz.2
          · rw [min_eq_right hw0, max_eq_left hw0] at hz
            rw [abs_of_nonpos hz.2, abs_of_nonpos hw0]; linarith only [hz.1]
        have hIn : (v, z) ∈ Metric.ball (u, (0 : ℝ)) δ := by
          dsimp only [v]
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left, sub_zero]
          exact (max_lt_iff.mpr ⟨hvd1.trans_le (min_le_left _ _),
            hz_abs.trans_lt (hwd2.trans_le (min_le_left _ _))⟩)
        have hBall := (hδ_ball hIn).1
        dsimp only at hBall
        rw [Real.dist_eq, hSlope0] at hBall
        simpa only [Real.norm_eq_abs] using hBall.le
    have hSv0 : phys.S v 0 = 0 := (hCol.2.2.2.2.2.2.2.2.2.2 (τ v) hv_Icc).1
    rw [hSv0, sub_zero, sub_zero, sub_zero] at hMVT
    have hCLM : (((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) d) = w := by
      simp [w]
    change ‖phys.S (u + d.1) (0 + d.2) - phys.S u 0 -
      (((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) d)‖ ≤ ε' * ‖d‖
    rw [zero_add, hS0, hCLM, sub_zero]
    change ‖phys.S v w - w‖ ≤ ε' * ‖d‖
    refine hMVT.trans (mul_le_mul_of_nonneg_left ?_ hε'.le)
    simpa only [Real.norm_eq_abs, Prod.norm_def] using le_max_right |d.1| |d.2|
  · -- Case `y ≠ 0`
    let x₀ := S_raw t y
    have hJets_col := hCol.2.2.2.2.2.2.2.1
    let Lf' := AppF.Lemma05BootstrapNeck.signedLeft deltaZero H center m (a - r)
    let Rf' := AppF.Lemma05BootstrapNeck.signedRight deltaZero H center m (b' + r)
    have hOrdPts := hCol.2.2.2.2.2.2.2.2.1
    have hy_col : y ∈ Icc (Lf' t) (Rf' t) := ⟨hOrd.1.le.trans hy.1, hy.2.trans hOrd.2.2.2.le⟩
    have hx₀_col : x₀ ∈ Icc (a - r) (b' + r) := hJets_col.rawMapsTo t ht_Icc hy_col
    have hx₀_fwd : AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m t x₀ = y :=
      hJets_col.rawRightInverse t ht_Icc hy_col
    have hC0 : AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m t (center t) = 0 := by
      dsimp only [AppF.Lemma05BootstrapNeck.signedForward, AppF.Lemma06ChartLimit.signedChart]
      have hm_val : m t = H t (center t) := hm_eq t ht_Icc
      rw [ite_eq_right (lt_irrefl _), hm_val, div_self (hPos t ht_Icc (center t)).ne',
        heightCoordinate_one]
    have hx₀_ne : x₀ ≠ center t := fun heq => hy0 (by rw [← hx₀_fwd, heq, hC0])
    have hx₀_Ioo : x₀ ∈ Ioo (a - r) (b' + r) := by
      have hOrd1 : Lf' t < phys.left u := hOrd.1
      have hOrd4 : phys.right u < Rf' t := hOrd.2.2.2
      refine ⟨lt_of_le_of_ne hx₀_col.1 (fun heq => ?_), lt_of_le_of_ne hx₀_col.2 (fun heq => ?_)⟩
      · have hL : Lf' t = y := by
          dsimp only [Lf', AppF.Lemma05BootstrapNeck.signedLeft]
          rw [heq]; exact hx₀_fwd
        linarith only [hOrd1, hy.1, hL]
      · have hR : Rf' t = y := by
          dsimp only [Rf', AppF.Lemma05BootstrapNeck.signedRight]
          rw [← heq, hx₀_fwd]
        linarith only [hOrd4, hy.2, hR]
    have hIoo_nh' : Ioo 0 tb ∈ 𝓝 t := Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2
    have hJoint0_x := labelHeight_joint_contDiffAt_on_prefix htb htb_life hH_jets hHeightTime (n := 0) (by omega)
      (x₀ := x₀) ht_Ioo
    have hGt1 : 1 < H t x₀ / m t := (lt_div_iff₀ hm_pos_t).mpr (by
      rw [one_mul]; exact hCol.2.2.2.2.2.2.1.strictNeckMinimum t ht_Icc x₀ hx₀_col hx₀_ne)
    have hCenter_fst : ContinuousAt (fun p : ℝ × ℝ => center p.1) (t, x₀) :=
      ContinuousAt.comp (x := (t, x₀)) (g := center) (f := Prod.fst)
        (hCol.1.continuousAt hIoo_nh) continuousAt_fst
    have hFwd_cd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ =>
        AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m p.1 p.2) (t, x₀) := by
      have hRatio_cd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => H p.1 p.2 / m p.1) (t, x₀) := by
        have hH0 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => H p.1 p.2) (t, x₀) := by
          simpa only [iteratedDeriv_zero] using hJoint0_x.1
        exact hH0.div (hm_cd.comp (t, x₀) contDiffAt_fst) hm_pos_t.ne'
      have hHC_cd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ =>
          heightCoordinate deltaZero (H p.1 p.2 / m p.1)) (t, x₀) :=
        (heightCoordinate_contDiffAt_one two_lt_deltaZero hGt1).comp (x := (t, x₀))
          (g := heightCoordinate deltaZero) hRatio_cd
      rcases lt_or_gt_of_ne hx₀_ne with hlt | hgt
      · have hNear_lt : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, x₀), p.2 < center p.1 :=
          continuousAt_snd.eventually_lt hCenter_fst hlt
        refine (hHC_cd.neg).congr_of_eventuallyEq ?_
        filter_upwards [hNear_lt] with p hp
        dsimp only [AppF.Lemma05BootstrapNeck.signedForward, AppF.Lemma06ChartLimit.signedChart]
        exact ite_eq_left hp
      · have hNear_gt : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, x₀), center p.1 < p.2 :=
          hCenter_fst.eventually_lt continuousAt_snd hgt
        refine hHC_cd.congr_of_eventuallyEq ?_
        filter_upwards [hNear_gt] with p hp
        dsimp only [AppF.Lemma05BootstrapNeck.signedForward, AppF.Lemma06ChartLimit.signedChart]
        exact ite_eq_right (not_lt.mpr hp.le)
    let F (q : (ℝ × ℝ) × ℝ) : ℝ :=
      AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m q.1.1 q.2 - q.1.2
    have hF_cd : ContDiffAt ℝ 1 F ((t, y), x₀) := by
      have h1 : ContDiffAt ℝ 1 (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)) ((t, y), x₀) :=
        (contDiffAt_fst.comp ((t, y), x₀) contDiffAt_fst).prodMk contDiffAt_snd
      have h2 : ContDiffAt ℝ 1 (fun q : (ℝ × ℝ) × ℝ => q.1.2) ((t, y), x₀) :=
        contDiffAt_snd.comp ((t, y), x₀) contDiffAt_fst
      exact (hFwd_cd.comp ((t, y), x₀) h1).sub h2
    have hPt_y := hCol.2.2.2.2.2.2.2.2.2.1 t ht_Icc y hy
    have hSy_pos : 0 < phys.slope u y := hPt_y.2.2.1
    have hFwd_x_deriv : HasDerivAt (AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m t)
        (phys.l u * phys.slope u y)⁻¹ x₀ := by
      have hx₀_eq : center t + ℓ t * phys.S u y = x₀ := by
        change center t + ℓ t * ((S_raw t y - center t) / ℓ t) = S_raw t y
        field_simp [hℓ_pos_t.ne']; ring
      have hS_d : HasDerivAt (fun w => center t + ℓ t * phys.S u w) (phys.l u * phys.slope u y) y := by
        have hSn : HasDerivAt (phys.S u) (phys.slope u y) y :=
          (hPt_y.2.1.differentiableAt (by norm_num)).hasDerivAt
        exact ((hSn.const_mul (ℓ t)).const_add (center t)).congr_deriv (by rfl)
      have hInv_w : (fun w => AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m t
          (center t + ℓ t * phys.S u w)) =ᶠ[𝓝 y] id := by
        filter_upwards [Icc_mem_nhds (hOrd.1.trans_le hy.1) (hy.2.trans_lt hOrd.2.2.2)] with w hw
        have hw_eq : center t + ℓ t * phys.S u w = S_raw t w := by
          change center t + ℓ t * ((S_raw t w - center t) / ℓ t) = S_raw t w
          field_simp [hℓ_pos_t.ne']; ring
        rw [hw_eq]
        exact hJets_col.rawRightInverse t ht_Icc hw
      have hDF := (hFwd_cd.differentiableAt one_ne_zero).hasFDerivAt
      have hDF_x : DifferentiableAt ℝ (AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m t) x₀ :=
        (hDF.comp_hasDerivAt_of_eq x₀ ((hasDerivAt_const x₀ t).prodMk (hasDerivAt_id x₀)) rfl).differentiableAt
      rw [← hx₀_eq] at hDF_x ⊢
      have hComp := (hDF_x.hasDerivAt.comp y hS_d).unique
        ((hasDerivAt_id y).congr_of_eventuallyEq (by simpa only [Function.comp_def] using hInv_w))
      have hDeriv_eq : deriv (AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m t)
          (center t + ℓ t * phys.S u y) * (phys.l u * phys.slope u y) = 1 := hComp
      have hEq_val : deriv (AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m t)
          (center t + ℓ t * phys.S u y) = (phys.l u * phys.slope u y)⁻¹ := by
        exact eq_inv_of_mul_eq_one_left (by linarith only [hDeriv_eq])
      rw [← hEq_val]
      exact hDF_x.hasDerivAt
    have hB_inv : ((fderiv ℝ F ((t, y), x₀)) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
      have hDF := (hF_cd.differentiableAt one_ne_zero).hasFDerivAt
      have hPath : HasDerivAt (fun x => F ((t, y), x))
          ((fderiv ℝ F ((t, y), x₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) 1) x₀ :=
        hDF.comp_hasDerivAt x₀ ((hasDerivAt_const x₀ (t, y)).prodMk (hasDerivAt_id x₀))
      have hB1 : ((fderiv ℝ F ((t, y), x₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) 1) =
          (phys.l u * phys.slope u y)⁻¹ :=
        hPath.unique (hFwd_x_deriv.sub_const y)
      have hB_ne : ((fderiv ℝ F ((t, y), x₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) 1) ≠ 0 := by
        rw [hB1]
        exact inv_ne_zero (mul_pos hℓ_pos_t hSy_pos).ne'
      let B := fderiv ℝ F ((t, y), x₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ
      have hReal : ∀ a : ℝ, B a = a * B 1 := fun a => by
        simpa only [smul_eq_mul, mul_one] using B.map_smul a 1
      refine ContinuousLinearMap.IsInvertible.of_inverse
        (g := ContinuousLinearMap.toSpanSingleton ℝ (B 1)⁻¹)
        (ContinuousLinearMap.ext fun a => by
          change B (a * (B 1)⁻¹) = a
          rw [hReal, mul_assoc, inv_mul_cancel₀ hB_ne, mul_one])
        (ContinuousLinearMap.ext fun a => by
          change B a * (B 1)⁻¹ = a
          rw [hReal, mul_assoc, mul_inv_cancel₀ hB_ne, mul_one])
    let impl := hF_cd.implicitFunction one_ne_zero hB_inv
    have himpl_cd : ContDiffAt ℝ 1 impl (t, y) := hF_cd.contDiffAt_implicitFunction one_ne_zero hB_inv
    have hLf'_fst : ContinuousAt (fun p : ℝ × ℝ => Lf' p.1) (t, y) :=
      ContinuousAt.comp (x := (t, y)) (g := Lf') (f := Prod.fst)
        (hJets_col.leftContinuous.continuousAt hIoo_nh) continuousAt_fst
    have hRf'_fst : ContinuousAt (fun p : ℝ × ℝ => Rf' p.1) (t, y) :=
      ContinuousAt.comp (x := (t, y)) (g := Rf') (f := Prod.fst)
        (hJets_col.rightContinuous.continuousAt hIoo_nh) continuousAt_fst
    have hRaw_cont_at : ContinuousAt (fun p : ℝ × ℝ => S_raw p.1 p.2) (t, y) := by
      have hJ0 := hJets_col.rawJetsContinuous 0 (by norm_num)
      have hAt : ContinuousWithinAt (fun p : ℝ × ℝ => S_raw p.1 p.2)
          (S08.BootstrapContinuationChart.chartGraph (Icc 0 tb) Lf' Rf') (t, y) := by
        simpa only [iteratedDerivWithin_zero] using hJ0 (t, y) ⟨ht_Icc, hy_col⟩
      have hNear_mem : S08.BootstrapContinuationChart.chartGraph (Icc 0 tb) Lf' Rf' ∈ 𝓝 (t, y) := by
        have hL_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, y), Lf' p.1 < p.2 :=
          hLf'_fst.eventually_lt continuousAt_snd (hOrd.1.trans_le hy.1)
        have hR_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, y), p.2 < Rf' p.1 :=
          continuousAt_snd.eventually_lt hRf'_fst (hy.2.trans_lt hOrd.2.2.2)
        have hT_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, y), p.1 ∈ Icc 0 tb :=
          (continuousAt_fst : ContinuousAt Prod.fst (t, y)).tendsto.eventually hIoo_nh
        filter_upwards [hT_ev, hL_ev, hR_ev] with p hp1 hp2 hp3
        exact ⟨hp1, hp2.le, hp3.le⟩
      exact hAt.continuousAt hNear_mem
    have hRaw_eq_impl : (fun p : ℝ × ℝ => S_raw p.1 p.2) =ᶠ[𝓝 (t, y)] impl := by
      have hNear_box : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, y),
          p.1 ∈ Icc 0 tb ∧ p.2 ∈ Icc (Lf' p.1) (Rf' p.1) := by
        have hL_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, y), Lf' p.1 < p.2 :=
          hLf'_fst.eventually_lt continuousAt_snd (hOrd.1.trans_le hy.1)
        have hR_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, y), p.2 < Rf' p.1 :=
          continuousAt_snd.eventually_lt hRf'_fst (hy.2.trans_lt hOrd.2.2.2)
        have hT_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, y), p.1 ∈ Icc 0 tb :=
          (continuousAt_fst : ContinuousAt Prod.fst (t, y)).tendsto.eventually hIoo_nh
        filter_upwards [hT_ev, hL_ev, hR_ev] with p hp1 hp2 hp3
        exact ⟨hp1, hp2.le, hp3.le⟩
      have hF0_base : F ((t, y), x₀) = 0 := sub_eq_zero.mpr hx₀_fwd
      have hUniq : ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((t, y), x₀), F q = 0 ↔ impl q.1 = q.2 := by
        simpa only [hF0_base] using hF_cd.eventually_apply_eq_iff_implicitFunction one_ne_zero hB_inv
      filter_upwards [hNear_box, (continuousAt_id.prodMk hRaw_cont_at).eventually hUniq] with p hp hEq
      have hF0 : F (p, S_raw p.1 p.2) = 0 := by
        dsimp only [F]
        rw [hJets_col.rawRightInverse p.1 hp.1 hp.2, sub_self]
      exact (hEq.mp hF0).symm
    have hRaw_diff_u : DifferentiableAt ℝ (fun z : ℝ × ℝ => S_raw (τ z.1) z.2) (u, y) := by
      have hRaw_cd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => S_raw p.1 p.2) (t, y) :=
        himpl_cd.congr_of_eventuallyEq hRaw_eq_impl
      have hMap_d : DifferentiableAt ℝ (fun z : ℝ × ℝ => (τ z.1, z.2)) (u, y) :=
        (hτ_d.differentiableAt.comp (x := (u, y)) (g := τ) differentiableAt_fst).prodMk differentiableAt_snd
      exact (hRaw_cd.differentiableAt one_ne_zero).comp (x := (u, y)) hMap_d
    have hS_diff_u : DifferentiableAt ℝ (fun z : ℝ × ℝ => phys.S z.1 z.2) (u, y) := by
      have hC_d : DifferentiableAt ℝ (fun z : ℝ × ℝ => phys.centre z.1) (u, y) :=
        (hPhys_centre_law.differentiableAt).comp (x := (u, y)) (g := phys.centre) differentiableAt_fst
      have hL_d : DifferentiableAt ℝ (fun z : ℝ × ℝ => phys.l z.1) (u, y) :=
        (hPhys_scale_law.differentiableAt).comp (x := (u, y)) (g := phys.l) differentiableAt_fst
      have hSub : DifferentiableAt ℝ (fun z : ℝ × ℝ => S_raw (τ z.1) z.2 - phys.centre z.1) (u, y) :=
        hRaw_diff_u.sub hC_d
      have hMul : DifferentiableAt ℝ
          (fun z : ℝ × ℝ => (S_raw (τ z.1) z.2 - phys.centre z.1) * (phys.l z.1)⁻¹) (u, y) :=
        hSub.mul (hL_d.inv hℓ_pos_t.ne')
      convert hMul using 1
      ext z
      change AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero H center m ℓ (a - r) (b' + r)
          (τ z.1) z.2 =
        (S_raw (τ z.1) z.2 - center (τ z.1)) * (ℓ (τ z.1))⁻¹
      simp only [AppF.Lemma05BootstrapNeck.normalizedNeckInverse, div_eq_mul_inv]
      rfl
    have hx₀_eq : phys.centre u + phys.l u * phys.S u y = x₀ := by
      change center t + ℓ t * ((S_raw t y - center t) / ℓ t) = S_raw t y
      field_simp [hℓ_pos_t.ne']; ring
    have hL_time : HasDerivAt (fun v => AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m (τ v) x₀)
        (phys.signedVelocity u y + S04.Prop02ForcingCoordinates.chartSignedForcing phys u y) u := by
      let Lfun (v : ℝ) := AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m (τ v) x₀
      have hL_diff : HasDerivAt Lfun (deriv Lfun u) u := by
        have hPath : DifferentiableAt ℝ (fun v => (τ v, x₀)) u :=
          hτ_d.differentiableAt.prodMk (differentiableAt_const x₀)
        have hd : DifferentiableAt ℝ Lfun u :=
          (hFwd_cd.differentiableAt one_ne_zero).comp (x := u)
            (g := fun p : ℝ × ℝ => AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m p.1 p.2) hPath
        exact hd.hasDerivAt
      have hProf_deriv : HasDerivAt (fun v => profile deltaZero two_lt_deltaZero (Lfun v))
          ((qOfDelta deltaZero + phys.tension u - 1) * profile deltaZero two_lt_deltaZero (Lfun u) + 1 -
            (qOfDelta deltaZero + phys.tension u) / profile deltaZero two_lt_deltaZero (Lfun u) +
            (E t x₀ - E t (center t)) / (m t * profile deltaZero two_lt_deltaZero (Lfun u))) u := by
        have hEq_prof : (fun v => profile deltaZero two_lt_deltaZero (Lfun v)) =ᶠ[𝓝 u]
            fun v => H (τ v) x₀ / m (τ v) := by
          have hNear_v : ∀ᶠ v in 𝓝 u, τ v ∈ Icc 0 tb ∧
              x₀ ∈ Icc (a - r) (b' + r) ∧ x₀ ≠ center (τ v) := by
            have hT_ev := (hτ_cont.eventually hIoo_nh)
            have hNe_ev : ∀ᶠ v in 𝓝 u, x₀ ≠ center (τ v) :=
              ((ContinuousAt.comp (x := u) (g := center) (f := τ)
                (hCol.1.continuousAt hIoo_nh) hτ_cont).eventually
                (isClosed_singleton.isOpen_compl.mem_nhds hx₀_ne.symm)).mono fun v hv he => hv he.symm
            exact hT_ev.and (Eventually.of_forall (fun _ => hx₀_col) |>.and hNe_ev)
          filter_upwards [hNear_v] with v ⟨hv_t, _, hv_ne⟩
          have hv_m : 0 < m (τ v) := (hCol.2.2.2.1 (τ v) hv_t).1
          have hGt_v : 1 < H (τ v) x₀ / m (τ v) := (lt_div_iff₀ hv_m).mpr (by
            rw [one_mul]; exact hCol.2.2.2.2.2.2.1.strictNeckMinimum (τ v) hv_t x₀ hx₀_col hv_ne)
          rcases lt_or_gt_of_ne hv_ne with hlt | hgt
          · dsimp only [Lfun, AppF.Lemma05BootstrapNeck.signedForward, AppF.Lemma06ChartLimit.signedChart]
            rw [ite_eq_left hlt, profile_even deltaZero two_lt_deltaZero _]
            exact (eq_profile_of_heightCoordinate_eq two_lt_deltaZero hGt_v.le
              (abs_of_nonneg (heightCoordinate_nonneg two_lt_deltaZero hGt_v.le)).symm).symm
          · dsimp only [Lfun, AppF.Lemma05BootstrapNeck.signedForward, AppF.Lemma06ChartLimit.signedChart]
            rw [ite_eq_right (not_lt.mpr hgt.le)]
            exact (eq_profile_of_heightCoordinate_eq two_lt_deltaZero hGt_v.le
              (abs_of_nonneg (heightCoordinate_nonneg two_lt_deltaZero hGt_v.le)).symm).symm
        have hH_d : HasDerivAt (fun v => H (τ v) x₀)
            ((1 / 6 : ℝ) * (1 - (Tc t - E t x₀) / H t x₀) * (6 * m t)) u := by
          have h0 : HasDerivAt (fun τ' => H τ' x₀)
              ((1 / 6 : ℝ) * (1 - (Tc t - E t x₀) / H t x₀)) t := by
            simpa only [iteratedDeriv_zero] using hJoint0_x.2
          exact h0.comp u hτ_d
        have hm_d : HasDerivAt (fun v => m (τ v))
            ((-(qOfDelta deltaZero - 1) - phys.tension u) * m t) u := hPhys_m_law
        have hQuot := (hH_d.div hm_d hm_pos_t.ne').congr_of_eventuallyEq hEq_prof
        refine hQuot.congr_deriv ?_
        have hLu_eq : Lfun u = y := hx₀_fwd
        have hProf_val : profile deltaZero two_lt_deltaZero (Lfun u) = H t x₀ / m t := by
          rw [hLu_eq]
          have hP : H t (phys.centre u + phys.l u * phys.S u y) / m t = profile deltaZero two_lt_deltaZero y :=
            hPt_y.2.2.2.2
          rw [hx₀_eq] at hP
          exact hP.symm
        rw [hProf_val]
        have hH_pos : 0 < H t x₀ := hPos t ht_Icc x₀
        have hTc_eq : phys.tension u = (Tc t - E t (center t)) / m t - qOfDelta deltaZero := rfl
        show (1 / 6 * (1 - (Tc t - E t x₀) / H t x₀) * (6 * m t) * m t -
            H t x₀ * ((-(qOfDelta deltaZero - 1) - phys.tension u) * m t)) / m t ^ 2 = _
        rw [hTc_eq]
        field_simp [hm_pos_t.ne', hH_pos.ne']
        ring
      have hLaw := S04.Prop02SignedLaw.signedLabel_derivative_eq_velocity two_lt_deltaZero hm_pos_t
        (by rw [show Lfun u = y from hx₀_fwd]; exact hy0) hL_diff (by simpa only using hProf_deriv)
      have hLu_eq : Lfun u = y := hx₀_fwd
      rw [hLu_eq] at hLaw
      have hVel_eq : responseRate deltaZero * y + phys.tension u * y * (1 + responseModulation deltaZero two_lt_deltaZero y) =
          phys.signedVelocity u y := by
        unfold Chart.signedVelocity
        ring
      have hForc_eq : (E t x₀ - E t (center t)) /
          (m t * profile deltaZero two_lt_deltaZero y * deriv (profile deltaZero two_lt_deltaZero) y) =
          S04.Prop02ForcingCoordinates.chartSignedForcing phys u y := by
        rw [S04.Prop02ForcingCoordinates.chartSignedForcing,
          S04.Prop02ForcingCoordinates.signedForcing_eq_quotient two_lt_deltaZero _ hy0]
        dsimp only [S04.Prop02ForcingCoordinates.chartForcingInput, Chart.coordinate, phys, physicalChart]
        have hSu0 : phys.S u 0 = 0 := hNorm0.1
        have hx₀_eq' : center t + ℓ t * phys.S u y = x₀ := hx₀_eq
        show (E t x₀ - E t (center t)) /
            (m t * profile deltaZero two_lt_deltaZero y * deriv (profile deltaZero two_lt_deltaZero) y) =
          (E t (center t + ℓ t * phys.S u y) / m t - E t (center t + ℓ t * phys.S u 0) / m t) /
            (profile deltaZero two_lt_deltaZero y * deriv (profile deltaZero two_lt_deltaZero) y)
        rw [hSu0, mul_zero, add_zero, hx₀_eq', ← sub_div, div_div]
        congr 1; ring
      rw [hVel_eq, hForc_eq] at hLaw
      exact hL_diff.congr_deriv hLaw
    have hL_fderiv : HasFDerivAt
        (fun z : ℝ × ℝ => AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m (τ z.1) z.2)
        ((phys.signedVelocity u y + S04.Prop02ForcingCoordinates.chartSignedForcing phys u y) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          (phys.l u * phys.slope u y)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, x₀) := by
      have hL_diff : DifferentiableAt ℝ
          (fun z : ℝ × ℝ => AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m (τ z.1) z.2) (u, x₀) := by
        have hMap_d : DifferentiableAt ℝ (fun z : ℝ × ℝ => (τ z.1, z.2)) (u, x₀) :=
          (hτ_d.differentiableAt.comp (x := (u, x₀)) (g := τ) differentiableAt_fst).prodMk differentiableAt_snd
        exact (hFwd_cd.differentiableAt one_ne_zero).comp (x := (u, x₀)) hMap_d
      exact S04.Prop02PhysicalDynamics.hasFDerivAt_chart_of_partials hL_diff hL_time hFwd_x_deriv
    have hInv_ev : ∀ᶠ v in 𝓝 u,
        AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m (τ v)
          (phys.centre v + phys.l v * phys.S v y) = y := by
      have hCol_L : ∀ᶠ v in 𝓝 u, Lf' (τ v) < y :=
        (ContinuousAt.comp (x := u) (g := Lf') (f := τ)
          (hJets_col.leftContinuous.continuousAt hIoo_nh) hτ_cont).eventually
          (Iio_mem_nhds (show Lf' (τ u) < y from hOrd.1.trans_le hy.1))
      have hCol_R : ∀ᶠ v in 𝓝 u, y < Rf' (τ v) :=
        (ContinuousAt.comp (x := u) (g := Rf') (f := τ)
          (hJets_col.rightContinuous.continuousAt hIoo_nh) hτ_cont).eventually
          (Ioi_mem_nhds (show y < Rf' (τ u) from hy.2.trans_lt hOrd.2.2.2))
      filter_upwards [hτ_cont.eventually hIoo_nh, hCol_L, hCol_R] with v hv1 hv2 hv3
      have hℓ_v : 0 < ℓ (τ v) := (hCol.2.2.2.1 (τ v) hv1).2
      have hArg : phys.centre v + phys.l v * phys.S v y = S_raw (τ v) y := by
        change center (τ v) + ℓ (τ v) * ((S_raw (τ v) y - center (τ v)) / ℓ (τ v)) = S_raw (τ v) y
        field_simp [hℓ_v.ne']; ring
      rw [hArg]
      exact hJets_col.rawRightInverse (τ v) hv1 ⟨hv2.le, hv3.le⟩
    rw [← hx₀_eq] at hL_fderiv
    exact S04.Prop02PhysicalDynamics.hasFDerivAt_chart_of_signedLabel hℓ_pos_t.ne' hSy_pos.ne'
      hL_fderiv hS_diff_u (hPt_y.2.1.differentiableAt (by norm_num)).hasDerivAt
      hInv_ev (hPhys_centre_law.congr_deriv (by dsimp only [phys, physicalChart]; ring))
      (hPhys_scale_law.congr_deriv (by dsimp only [phys, physicalChart]; ring)) rfl

private theorem profile_le_of_abs_le {δ u v : ℝ} (hδ : 2 < δ) (h : |u| ≤ |v|) :
    profile δ hδ u ≤ profile δ hδ v := by
  have hFu : 1 ≤ profile δ hδ u := one_le_profile δ hδ u
  have hFv : 1 ≤ profile δ hδ v := one_le_profile δ hδ v
  by_contra hlt
  have hLt : profile δ hδ v < profile δ hδ u := lt_of_not_ge hlt
  have hHC_lt : heightCoordinate δ (profile δ hδ v) < heightCoordinate δ (profile δ hδ u) := by
    dsimp only [heightCoordinate]
    have hSqrt : Real.sqrt (profile δ hδ v - 1) < Real.sqrt (profile δ hδ u - 1) :=
      Real.sqrt_lt_sqrt (sub_nonneg.mpr hFv) (sub_lt_sub_right hLt 1)
    have hBase : 0 ≤ profile δ hδ v + (2 * δ - 1) := by linarith only [hFv, hδ]
    have hPow : (profile δ hδ v + (2 * δ - 1)) ^ ((2 * δ - 1) / 2) ≤
        (profile δ hδ u + (2 * δ - 1)) ^ ((2 * δ - 1) / 2) :=
      Real.rpow_le_rpow hBase (by linarith only [hLt]) (by linarith only [hδ])
    have hPosPow : 0 < (profile δ hδ u + (2 * δ - 1)) ^ ((2 * δ - 1) / 2) :=
      Real.rpow_pos_of_pos (by linarith only [hFu, hδ]) _
    exact (mul_le_mul_of_nonneg_left hPow (Real.sqrt_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hSqrt hPosPow)
  rw [heightCoordinate_profile δ hδ v, heightCoordinate_profile δ hδ u] at hHC_lt
  linarith only [h, hHC_lt]

private theorem continuousOn_prod_univ_of_subtype {tb : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : Continuous (fun p : Icc (0 : ℝ) tb × ℝ => F p.1.1 p.2)) :
    ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Icc 0 tb ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hMap : Continuous (fun q : (Icc (0 : ℝ) tb ×ˢ (univ : Set ℝ)) =>
      ((⟨q.1.1, q.2.1⟩ : Icc (0 : ℝ) tb), q.1.2)) :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk fun q => q.2.1).prodMk
      (continuous_snd.comp continuous_subtype_val)
  exact hF.comp hMap

private theorem integral_fiber_continuousOn {σ : ℝ} {L R : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hσ : 0 ≤ σ) (hL : ContinuousOn L (Icc 0 σ)) (hR : ContinuousOn R (Icc 0 σ))
    (hL0 : ∀ u ∈ Icc 0 σ, L u ≤ 0) (hR0 : ∀ u ∈ Icc 0 σ, 0 ≤ R u)
    (hf : ContinuousOn f {z : ℝ × ℝ | z.1 ∈ Icc 0 σ ∧ z.2 ∈ Icc (L z.1) (R z.1)}) :
    ContinuousOn (fun z : ℝ × ℝ => ∫ θ in (0 : ℝ)..1, f (z.1, θ * z.2))
      {z : ℝ × ℝ | z.1 ∈ Icc 0 σ ∧ z.2 ∈ Icc (L z.1) (R z.1)} := by
  let D := {z : ℝ × ℝ | z.1 ∈ Icc 0 σ ∧ z.2 ∈ Icc (L z.1) (R z.1)}
  have hD_compact : IsCompact D := by
    obtain ⟨mL, hmL⟩ := (isCompact_Icc.image_of_continuousOn hL).bddBelow
    obtain ⟨MR, hMR⟩ := (isCompact_Icc.image_of_continuousOn hR).bddAbove
    let B := max (-mL) MR + 1
    have hSub : D ⊆ Icc 0 σ ×ˢ Icc (-B) B := fun z hz => by
      have hL_le : mL ≤ L z.1 := hmL (mem_image_of_mem _ hz.1)
      have hR_le : R z.1 ≤ MR := hMR (mem_image_of_mem _ hz.1)
      exact ⟨hz.1, ⟨by linarith only [hL_le, hz.2.1, le_max_left (-mL) MR],
        by linarith only [hR_le, hz.2.2, le_max_right (-mL) MR]⟩⟩
    have hD_closed : IsClosed D := by
      let S1 := (Icc 0 σ ×ˢ univ) ∩ (fun z : ℝ × ℝ => z.2 - L z.1) ⁻¹' Ici 0
      let S2 := (Icc 0 σ ×ˢ univ) ∩ (fun z : ℝ × ℝ => R z.1 - z.2) ⁻¹' Ici 0
      have hS1 : IsClosed S1 :=
        (continuousOn_snd.sub (hL.comp continuousOn_fst (fun _ hz => hz.1))).preimage_isClosed_of_isClosed
          (isClosed_Icc.prod isClosed_univ) isClosed_Ici
      have hS2 : IsClosed S2 :=
        ((hR.comp continuousOn_fst (fun _ hz => hz.1)).sub continuousOn_snd).preimage_isClosed_of_isClosed
          (isClosed_Icc.prod isClosed_univ) isClosed_Ici
      have hEq : D = S1 ∩ S2 := by
        ext z
        simp only [D, S1, S2, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_univ, and_true,
          mem_preimage, mem_Ici, sub_nonneg, mem_Icc]
        tauto
      rw [hEq]
      exact hS1.inter hS2
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hD_closed hSub
  have hD_ne : D.Nonempty := ⟨(0, 0), ⟨le_rfl, hσ⟩, hL0 0 ⟨le_rfl, hσ⟩, hR0 0 ⟨le_rfl, hσ⟩⟩
  obtain ⟨pMax, _, hpMax⟩ := hD_compact.exists_isMaxOn hD_ne hf.abs
  let Cg : ℝ := |f pMax|
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hDom_fib : ∀ (p : D) (θ : ℝ), θ ∈ Icc (0 : ℝ) 1 → (p.1.1, θ * p.1.2) ∈ D := fun p θ hθ => by
    have hp := p.2
    have h0_dom : (0 : ℝ) ∈ Icc (L p.1.1) (R p.1.1) := ⟨hL0 p.1.1 hp.1, hR0 p.1.1 hp.1⟩
    have hConv := (convex_Icc (L p.1.1) (R p.1.1)).add_smul_sub_mem h0_dom hp.2 hθ
    exact ⟨hp.1, by simpa only [zero_add, sub_zero, add_zero, smul_eq_mul] using hConv⟩
  have hCont_theta : ∀ p : D, ContinuousOn (fun θ : ℝ => f (p.1.1, θ * p.1.2)) (Icc 0 1) := fun p =>
    hf.comp (continuousOn_const.prodMk (continuousOn_id.mul continuousOn_const))
      (fun θ hθ => hDom_fib p θ hθ)
  have hMain : ContinuousAt (fun p : D => ∫ θ in Ioc (0 : ℝ) 1, f (p.1.1, θ * p.1.2)) x := by
    refine MeasureTheory.continuousAt_of_dominated
      (F := fun p : D => fun θ : ℝ => f (p.1.1, θ * p.1.2))
      (bound := fun _ : ℝ => Cg) (x₀ := x) (μ := volume.restrict (Ioc (0 : ℝ) 1)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun p => (hCont_theta p).mono Ioc_subset_Icc_self
        |>.aestronglyMeasurable measurableSet_Ioc
    · refine Eventually.of_forall fun p => (ae_restrict_iff' measurableSet_Ioc).mpr ?_
      exact Eventually.of_forall fun θ hθ =>
        show |f (p.1.1, θ * p.1.2)| ≤ Cg from hpMax (hDom_fib p θ (Ioc_subset_Icc_self hθ))
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun θ hθ => ?_)
      have hMap : Continuous (fun p : D => (p.1.1, θ * p.1.2)) :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_const.mul (continuous_snd.comp continuous_subtype_val))
      have hSub := (continuousOn_iff_continuous_domRestrict.mp hf).comp
        (show Continuous fun p : D => (⟨(p.1.1, θ * p.1.2), hDom_fib p θ (Ioc_subset_Icc_self hθ)⟩ : D) from
          hMap.subtype_mk _)
      exact hSub.continuousAt
  have hDom_eq : (fun p : D => ∫ θ in Ioc (0 : ℝ) 1, f (p.1.1, θ * p.1.2)) =
      D.domRestrict (fun z : ℝ × ℝ => ∫ θ in (0 : ℝ)..1, f (z.1, θ * z.2)) :=
    funext fun _ => (intervalIntegral.integral_of_le zero_le_one).symm
  rw [← hDom_eq]
  exact hMain

private theorem physicalChart_W_continuousOn {L₁ ε tb S_per a b' r c CF : ℝ}
    (hL₁ : 0 < L₁) (hε : 0 < ε) (htb : 0 ≤ tb)
    (hS_pos : 0 < S_per) (hb_gap : b' - a < S_per / 4) (hr : 0 < r) (hrS : r < S_per / 8)
    {T : WithTop ℝ} {h : ℝ → AddCircle (L₁ / ε) → ℝ} {u' : ℝ → Velocity (L₁ / ε)}
    {π : ℝ → Pressure (L₁ / ε)} {Z : ℝ → ℝ → ℝ}
    (htb_life : tb ∈ lifespan T) (center : ℝ → ℝ)
    (hmC_life : ContinuousOn (minimumHeight h Z center) (lifespan T))
    (hmPos_life : ∀ t ∈ lifespan T, 0 < minimumHeight h Z center t)
    (hm_eq : ∀ t ∈ Icc 0 tb, minimumHeight h Z center t = labelHeight h Z t (center t))
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t))
    (hE_jets : AppF.JointSpatialJets 8 (fun t : Icc (0 : ℝ) tb => labelError 1 1 h u' π Z t))
    (hPos : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, 0 < labelHeight h Z t s)
    (hMin : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t s)
    (hReg : RegularNeck (Icc 0 tb) (labelHeight h Z) center a b')
    (hReg_col : RegularNeck (Icc 0 tb) (labelHeight h Z) center (a - r) (b' + r))
    (hJointS : ContinuousOn (fun z : ℝ × ℝ =>
        (physicalChart T h u' π Z center S_per a b' r c ε CF).S z.1 z.2)
      {z : ℝ × ℝ | z.1 ∈ Icc 0 (TerminalMass.logarithmicTime (minimumHeight h Z center) tb) ∧
        z.2 ∈ (physicalChart T h u' π Z center S_per a b' r c ε CF).domain z.1})
    (hJointSlope : ContinuousOn (fun z : ℝ × ℝ =>
        (physicalChart T h u' π Z center S_per a b' r c ε CF).slope z.1 z.2)
      {z : ℝ × ℝ | z.1 ∈ Icc 0 (TerminalMass.logarithmicTime (minimumHeight h Z center) tb) ∧
        z.2 ∈ (physicalChart T h u' π Z center S_per a b' r c ε CF).domain z.1})
    (hM₀_cont : ContinuousOn (physicalChart T h u' π Z center S_per a b' r c ε CF).M₀
      (Icc 0 (TerminalMass.logarithmicTime (minimumHeight h Z center) tb)))
    (hM₁_cont : ContinuousOn (physicalChart T h u' π Z center S_per a b' r c ε CF).M₁
      (Icc 0 (TerminalMass.logarithmicTime (minimumHeight h Z center) tb))) :
    let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
    let σ := TerminalMass.logarithmicTime (minimumHeight h Z center) tb
    ContinuousOn (fun z : ℝ × ℝ => phys.W z.1 z.2)
      {z : ℝ × ℝ | z.1 ∈ Icc 0 σ ∧ z.2 ∈ phys.domain z.1} := by
  have : Fact (0 < L₁ / ε) := ⟨div_pos hL₁ hε⟩
  let H := labelHeight h Z
  let E := labelError 1 1 h u' π Z
  let m := minimumHeight h Z center
  let ℓ := curvatureLength deltaZero two_lt_deltaZero H center m
  let τ := inverseMinimumClock T m
  let σ := TerminalMass.logarithmicTime m tb
  let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
  have hCol := collar_neck_identities htb hS_pos hb_gap hr hrS hH_jets hPos hMin hm_eq hReg hReg_col
  have hClock := inverseMinimumClock_deriv_on_prefix htb_life hmC_life hmPos_life
  let S_norm := AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero H center m ℓ (a - r) (b' + r)
  have hOrdPts := hCol.2.2.2.2.2.2.2.2.1
  let D := {z : ℝ × ℝ | z.1 ∈ Icc 0 σ ∧ z.2 ∈ phys.domain z.1}
  let g (u w : ℝ) : ℝ :=
    (deriv (E (τ u)) (center (τ u) + ℓ (τ u) * S_norm (τ u) w) * (ℓ (τ u) * phys.slope u w)) / m (τ u)
  have hg_cont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) D := by
    have hTau : ContinuousOn (fun p : ℝ × ℝ => τ p.1) D :=
      hClock.2.2.1.comp continuousOn_fst (fun _ hp => hp.1)
    have hC_p : ContinuousOn (fun p : ℝ × ℝ => center (τ p.1)) D :=
      hCol.1.comp hTau (fun _ hp => hClock.2.2.2.2.1 hp.1)
    have hL_p : ContinuousOn (fun p : ℝ × ℝ => ℓ (τ p.1)) D :=
      hCol.2.2.1.comp hTau (fun _ hp => hClock.2.2.2.2.1 hp.1)
    have hm_p : ContinuousOn (fun p : ℝ × ℝ => m (τ p.1)) D :=
      hCol.2.1.comp hTau (fun _ hp => hClock.2.2.2.2.1 hp.1)
    have hCoord : ContinuousOn (fun p : ℝ × ℝ => (τ p.1, center (τ p.1) + ℓ (τ p.1) * phys.S p.1 p.2)) D :=
      hTau.prodMk (hC_p.add (hL_p.mul hJointS))
    have hE1 : ContinuousOn (fun q : ℝ × ℝ => deriv (E q.1) q.2) (Icc 0 tb ×ˢ univ) :=
      continuousOn_prod_univ_of_subtype (F := fun t s => deriv (E t) s)
        (by simpa only [iteratedDeriv_one] using hE_jets.joint 1 (by norm_num))
    have hE1_comp : ContinuousOn (fun p : ℝ × ℝ =>
        deriv (E (τ p.1)) (center (τ p.1) + ℓ (τ p.1) * phys.S p.1 p.2)) D := by
      have hMap : MapsTo (fun p : ℝ × ℝ => (τ p.1, center (τ p.1) + ℓ (τ p.1) * phys.S p.1 p.2)) D
          (Icc 0 tb ×ˢ univ) := fun _ hp => ⟨hClock.2.2.2.2.1 hp.1, mem_univ _⟩
      simpa only [Function.comp_def] using hE1.comp hCoord hMap
    exact (hE1_comp.mul (hL_p.mul hJointSlope)).div hm_p
      (fun _ hp => (hCol.2.2.2.1 _ (hClock.2.2.2.2.1 hp.1)).1.ne')
  have hdslope_eq : ∀ p ∈ D,
      dslope (S04.Prop02ForcingCoordinates.chartForcingInput phys p.1) 0 p.2 =
        ∫ θ in (0 : ℝ)..1, g p.1 (θ * p.2) := by
    intro p hp
    obtain ⟨hu_Icc, hy_dom⟩ := hp
    let u := p.1
    let y := p.2
    change dslope (S04.Prop02ForcingCoordinates.chartForcingInput phys u) 0 y =
      ∫ θ in (0 : ℝ)..1, g u (θ * y)
    have ht_Icc : τ u ∈ Icc 0 tb := hClock.2.2.2.2.1 hu_Icc
    have h0_dom : (0 : ℝ) ∈ phys.domain u :=
      ⟨(hOrdPts (τ u) ht_Icc).2.1.le, (hOrdPts (τ u) ht_Icc).2.2.1.le⟩
    have hFiber : ∀ θ ∈ Icc (0 : ℝ) 1, θ * y ∈ phys.domain u := fun θ hθ => by
      have hConv := (convex_Icc (phys.left u) (phys.right u)).add_smul_sub_mem h0_dom
        (show y ∈ Icc (phys.left u) (phys.right u) from hy_dom) hθ
      change 0 + θ * (y - 0) ∈ Icc (phys.left u) (phys.right u) at hConv
      simp only [zero_add, sub_zero] at hConv
      exact hConv
    have hU_deriv : ∀ w ∈ phys.domain u,
        HasDerivAt (S04.Prop02ForcingCoordinates.chartForcingInput phys u) (g u w) w := by
      intro w hw
      have hPt_w := hCol.2.2.2.2.2.2.2.2.2.1 (τ u) ht_Icc w hw
      have hS_d : HasDerivAt (fun x => center (τ u) + ℓ (τ u) * S_norm (τ u) x)
          (ℓ (τ u) * phys.slope u w) w := by
        have hs := (hPt_w.2.1.differentiableAt (by norm_num)).hasDerivAt
        exact ((hs.const_mul (ℓ (τ u))).const_add (center (τ u)))
      have hE_d : HasDerivAt (E (τ u)) (deriv (E (τ u)) (center (τ u) + ℓ (τ u) * S_norm (τ u) w))
          (center (τ u) + ℓ (τ u) * S_norm (τ u) w) :=
        ((hE_jets.slices ⟨τ u, ht_Icc⟩).differentiable (by norm_num) _).hasDerivAt
      have hComp := hE_d.comp w hS_d
      exact (hComp.div_const (m (τ u))).congr_deriv (by rfl)
    by_cases hy0 : y = 0
    · rw [hy0, dslope_same, (hU_deriv 0 h0_dom).deriv]
      simp [mul_zero]
    · have hPhi : ∀ θ ∈ Icc (0 : ℝ) 1,
          HasDerivAt (fun r => S04.Prop02ForcingCoordinates.chartForcingInput phys u (r * y))
            (y * g u (θ * y)) θ := fun θ hθ => by
        have hLin : HasDerivAt (fun r : ℝ => r * y) y θ := by
          simpa only [one_mul] using (hasDerivAt_id' θ).mul_const y
        simpa only [Function.comp_def, mul_comm] using
          (hU_deriv (θ * y) (hFiber θ hθ)).comp θ hLin
      have hIntCont : ContinuousOn (fun θ : ℝ => y * g u (θ * y)) (Icc 0 1) := by
        have hPath : ContinuousOn (fun θ : ℝ => (u, θ * y)) (Icc 0 1) :=
          continuousOn_const.prodMk (continuousOn_id.mul continuousOn_const)
        exact continuousOn_const.mul (hg_cont.comp hPath (fun θ hθ => ⟨hu_Icc, hFiber θ hθ⟩))
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ hθ =>
        hPhi θ (by rwa [uIcc_of_le zero_le_one] at hθ))
        (hIntCont.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      rw [one_mul, zero_mul, intervalIntegral.integral_const_mul] at hFTC
      rw [dslope_of_ne _ hy0, slope_def_field, sub_zero, ← hFTC]
      field_simp [hy0]
  have hIntCont : ContinuousOn (fun p : ℝ × ℝ => ∫ θ in (0 : ℝ)..1, g p.1 (θ * p.2)) D :=
    integral_fiber_continuousOn hClock.1
      (hCol.2.2.2.2.1.comp hClock.2.2.1 (fun _ hu => hClock.2.2.2.2.1 hu))
      (hCol.2.2.2.2.2.1.comp hClock.2.2.1 (fun _ hu => hClock.2.2.2.2.1 hu))
      (fun u hu => (hOrdPts (τ u) (hClock.2.2.2.2.1 hu)).2.1.le)
      (fun u hu => (hOrdPts (τ u) (hClock.2.2.2.2.1 hu)).2.2.1.le)
      hg_cont
  have hForcing_cont : ContinuousOn
      (fun z : ℝ × ℝ => S04.Prop02ForcingCoordinates.chartSignedForcing phys z.1 z.2) D := by
    have hFac : Continuous (S04.Prop02ForcingCoordinates.forcingFactor deltaZero two_lt_deltaZero) :=
      continuous_iff_continuousAt.mpr fun y =>
        S04.Prop02ForcingCoordinates.forcingFactor_continuousAt deltaZero two_lt_deltaZero y
    have hMul := ((hFac.comp continuous_snd).continuousOn).mul hIntCont
    refine hMul.congr (fun z hz => ?_)
    dsimp only [Function.comp_def, Pi.mul_apply, S04.Prop02ForcingCoordinates.chartSignedForcing,
      S04.Prop02ForcingCoordinates.signedForcing]
    rw [hdslope_eq z hz]
  have hProd_cont : ContinuousOn (fun z : ℝ × ℝ => S06.Prop01.modulationProduct phys z.1 z.2) D :=
    hForcing_cont.mul hJointSlope
  have hM0_p : ContinuousOn (fun z : ℝ × ℝ => phys.M₀ z.1) D :=
    hM₀_cont.comp continuousOn_fst (fun _ hz => hz.1)
  have hM1_p : ContinuousOn (fun z : ℝ × ℝ => phys.M₁ z.1) D :=
    hM₁_cont.comp continuousOn_fst (fun _ hz => hz.1)
  exact ((hProd_cont.sub hM0_p).sub (hM1_p.mul hJointS)).congr (fun _ _ => rfl)

private theorem physicalChart_range_and_edges {L₁ ε tb S_per a b' r c CF : ℝ}
    (hL₁ : 0 < L₁) (hε : 0 < ε) (htb : 0 ≤ tb)
    (hS_pos : 0 < S_per) (hb_gap : b' - a < S_per / 4) (hr : 0 < r) (hrS : r < S_per / 8)
    {T : WithTop ℝ} {h : ℝ → AddCircle (L₁ / ε) → ℝ} {u' : ℝ → Velocity (L₁ / ε)}
    {π : ℝ → Pressure (L₁ / ε)} {Z : ℝ → ℝ → ℝ}
    (htb_life : tb ∈ lifespan T) (center : ℝ → ℝ)
    (hmC_life : ContinuousOn (minimumHeight h Z center) (lifespan T))
    (hmPos_life : ∀ t ∈ lifespan T, 0 < minimumHeight h Z center t)
    (hm_eq : ∀ t ∈ Icc 0 tb, minimumHeight h Z center t = labelHeight h Z t (center t))
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t))
    (hPos : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, 0 < labelHeight h Z t s)
    (hMin : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t s)
    (hReg : RegularNeck (Icc 0 tb) (labelHeight h Z) center a b')
    (hReg_col : RegularNeck (Icc 0 tb) (labelHeight h Z) center (a - r) (b' + r)) :
    let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
    let σ := TerminalMass.logarithmicTime (minimumHeight h Z center) tb
    (∀ u ∈ Icc 0 σ, phys.coordinate u '' phys.domain u = phys.neck) ∧
      (∀ u ∈ Icc 0 σ, phys.coordinate u (phys.left u) = phys.neckStart) ∧
      (∀ u ∈ Icc 0 σ, phys.coordinate u (phys.right u) = phys.neckEnd) := by
  have : Fact (0 < L₁ / ε) := ⟨div_pos hL₁ hε⟩
  let H := labelHeight h Z
  let m := minimumHeight h Z center
  let ℓ := curvatureLength deltaZero two_lt_deltaZero H center m
  let τ := inverseMinimumClock T m
  let σ := TerminalMass.logarithmicTime m tb
  let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
  have hCol := collar_neck_identities htb hS_pos hb_gap hr hrS hH_jets hPos hMin hm_eq hReg hReg_col
  have hClock := inverseMinimumClock_deriv_on_prefix htb_life hmC_life hmPos_life
  let Lf := AppF.Lemma05BootstrapNeck.signedLeft deltaZero H center m a
  let Rf := AppF.Lemma05BootstrapNeck.signedRight deltaZero H center m b'
  let S_raw := AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero H center m (a - r) (b' + r)
  let S_norm := AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero H center m ℓ (a - r) (b' + r)
  have hOrdPts := hCol.2.2.2.2.2.2.2.2.1
  have hGeo_col := hCol.2.2.2.2.2.2.1
  have hGeo_ab : PhysicalNeckGeometry (Icc 0 tb) a b' H center m ℓ :=
    ⟨hGeo_col.heightJets, hGeo_col.centerContinuous, hGeo_col.lengthContinuous, hReg.interior,
      hGeo_col.mass_eq, hGeo_col.massPositive, hGeo_col.lengthPositive, hGeo_col.globalMinimum,
      fun t ht s hs hne => hGeo_col.strictNeckMinimum t ht s ⟨by linarith only [hs.1, hr], by linarith only [hs.2, hr]⟩ hne,
      hGeo_col.stationary, hGeo_col.curvaturePositive,
      fun t ht s hs hne => hGeo_col.noncritical t ht s ⟨by linarith only [hs.1, hr], by linarith only [hs.2, hr]⟩ hne⟩
  have hJets_ab : PhysicalNeckJets (Icc 0 tb) deltaZero a b' H center m ℓ :=
    AppF.Lemma05BootstrapNeck.continuous_physicalNeckJets isCompact_Icc two_lt_deltaZero
      ((hReg.interior 0 ⟨le_rfl, htb⟩).1.trans (hReg.interior 0 ⟨le_rfl, htb⟩).2) hGeo_ab
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    have ht : τ u ∈ Icc 0 tb := hClock.2.2.2.2.1 hu
    have hℓ_pos := (hCol.2.2.2.1 (τ u) ht).2
    ext s
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hPt := hCol.2.2.2.2.2.2.2.2.2.1 (τ u) ht y hy
      have hCoord : phys.coordinate u y = AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero H center m a b' (τ u) y := by
        dsimp only [Chart.coordinate, phys, physicalChart]
        change center (τ u) + ℓ (τ u) * S_norm (τ u) y = _
        have hArg : center (τ u) + ℓ (τ u) * S_norm (τ u) y = S_raw (τ u) y := by
          dsimp only [S_norm, AppF.Lemma05BootstrapNeck.normalizedNeckInverse]
          rw [mul_div_cancel₀ _ hℓ_pos.ne']; ring
        rw [hArg]
        exact hPt.2.2.2.1
      rw [hCoord]
      exact hJets_ab.rawMapsTo (τ u) ht hy
    · intro hs
      let y := AppF.Lemma05BootstrapNeck.signedForward deltaZero H center m (τ u) s
      have hy : y ∈ phys.domain u := by
        change y ∈ Icc (Lf (τ u)) (Rf (τ u))
        rw [← hJets_ab.signedImage (τ u) ht]
        exact mem_image_of_mem _ hs
      have hPt := hCol.2.2.2.2.2.2.2.2.2.1 (τ u) ht y hy
      refine ⟨y, hy, ?_⟩
      dsimp only [Chart.coordinate, phys, physicalChart]
      change center (τ u) + ℓ (τ u) * S_norm (τ u) y = s
      have hArg : center (τ u) + ℓ (τ u) * S_norm (τ u) y = S_raw (τ u) y := by
        dsimp only [S_norm, AppF.Lemma05BootstrapNeck.normalizedNeckInverse]
        rw [mul_div_cancel₀ _ hℓ_pos.ne']; ring
      rw [hArg]
      rw [show S_raw (τ u) y = AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero H center m a b' (τ u) y
        from hPt.2.2.2.1]
      exact hJets_ab.rawLeftInverse (τ u) ht hs
  · intro u hu
    have ht : τ u ∈ Icc 0 tb := hClock.2.2.2.2.1 hu
    have hℓ_pos := (hCol.2.2.2.1 (τ u) ht).2
    have hOrd := hOrdPts (τ u) ht
    have hL_dom : phys.left u ∈ phys.domain u := ⟨le_rfl, (hOrd.2.1.trans hOrd.2.2.1).le⟩
    have hPt := hCol.2.2.2.2.2.2.2.2.2.1 (τ u) ht (phys.left u) hL_dom
    dsimp only [Chart.coordinate, phys, physicalChart]
    change center (τ u) + ℓ (τ u) * S_norm (τ u) (Lf (τ u)) = a
    have hArg : center (τ u) + ℓ (τ u) * S_norm (τ u) (Lf (τ u)) = S_raw (τ u) (Lf (τ u)) := by
      dsimp only [S_norm, AppF.Lemma05BootstrapNeck.normalizedNeckInverse]
      rw [mul_div_cancel₀ _ hℓ_pos.ne']; ring
    rw [hArg]
    rw [show S_raw (τ u) (Lf (τ u)) =
      AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero H center m a b' (τ u) (Lf (τ u)) from hPt.2.2.2.1]
    have hab_le : a ≤ b' := (hReg.interior (τ u) ht).1.le.trans (hReg.interior (τ u) ht).2.le
    exact hJets_ab.rawLeftInverse (τ u) ht ⟨le_rfl, hab_le⟩
  · intro u hu
    have ht : τ u ∈ Icc 0 tb := hClock.2.2.2.2.1 hu
    have hℓ_pos := (hCol.2.2.2.1 (τ u) ht).2
    have hOrd := hOrdPts (τ u) ht
    have hR_dom : phys.right u ∈ phys.domain u := ⟨(hOrd.2.1.trans hOrd.2.2.1).le, le_rfl⟩
    have hPt := hCol.2.2.2.2.2.2.2.2.2.1 (τ u) ht (phys.right u) hR_dom
    dsimp only [Chart.coordinate, phys, physicalChart]
    change center (τ u) + ℓ (τ u) * S_norm (τ u) (Rf (τ u)) = b'
    have hArg : center (τ u) + ℓ (τ u) * S_norm (τ u) (Rf (τ u)) = S_raw (τ u) (Rf (τ u)) := by
      dsimp only [S_norm, AppF.Lemma05BootstrapNeck.normalizedNeckInverse]
      rw [mul_div_cancel₀ _ hℓ_pos.ne']; ring
    rw [hArg]
    rw [show S_raw (τ u) (Rf (τ u)) =
      AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero H center m a b' (τ u) (Rf (τ u)) from hPt.2.2.2.1]
    have hab_le : a ≤ b' := (hReg.interior (τ u) ht).1.le.trans (hReg.interior (τ u) ht).2.le
    exact hJets_ab.rawLeftInverse (τ u) ht ⟨hab_le, le_rfl⟩

private theorem physicalChart_regularity {L₁ ε tb S_per a b' r c CF : ℝ}
    (hL₁ : 0 < L₁) (hε : 0 < ε) (htb : 0 ≤ tb)
    (hS_pos : 0 < S_per) (hb_gap : b' - a < S_per / 4) (hr : 0 < r) (hrS : r < S_per / 8)
    {T : WithTop ℝ} {h : ℝ → AddCircle (L₁ / ε) → ℝ} {u' : ℝ → Velocity (L₁ / ε)}
    {π : ℝ → Pressure (L₁ / ε)} {Z : ℝ → ℝ → ℝ}
    (htb_life : tb ∈ lifespan T) (center : ℝ → ℝ)
    (hmC_life : ContinuousOn (minimumHeight h Z center) (lifespan T))
    (hmPos_life : ∀ t ∈ lifespan T, 0 < minimumHeight h Z center t)
    (hm_eq : ∀ t ∈ Icc 0 tb, minimumHeight h Z center t = labelHeight h Z t (center t))
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t))
    (hE_jets : AppF.JointSpatialJets 8 (fun t : Icc (0 : ℝ) tb => labelError 1 1 h u' π Z t))
    (hTc_cont : ContinuousOn (tension 1 1 h u' π) (Icc 0 tb))
    (hPos : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, 0 < labelHeight h Z t s)
    (hMin : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t s)
    (hReg : RegularNeck (Icc 0 tb) (labelHeight h Z) center a b')
    (hReg_col : RegularNeck (Icc 0 tb) (labelHeight h Z) center (a - r) (b' + r)) :
    let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
    let σ := TerminalMass.logarithmicTime (minimumHeight h Z center) tb
    let D := {z : ℝ × ℝ | z.1 ∈ Icc 0 σ ∧ z.2 ∈ phys.domain z.1}
    ContinuousOn phys.tension (Icc 0 σ) ∧
      ContinuousOn phys.M₀ (Icc 0 σ) ∧
      ContinuousOn phys.M₁ (Icc 0 σ) ∧
      ContinuousOn (fun z : ℝ × ℝ => phys.S z.1 z.2) D ∧
      ContinuousOn (fun z : ℝ × ℝ => phys.slope z.1 z.2) D ∧
      ContinuousOn (fun z : ℝ × ℝ => phys.W z.1 z.2) D := by
  have : Fact (0 < L₁ / ε) := ⟨div_pos hL₁ hε⟩
  let H := labelHeight h Z
  let E := labelError 1 1 h u' π Z
  let Tc := tension 1 1 h u' π
  let m := minimumHeight h Z center
  let ℓ := curvatureLength deltaZero two_lt_deltaZero H center m
  let τ := inverseMinimumClock T m
  let σ := TerminalMass.logarithmicTime m tb
  let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
  let D := {z : ℝ × ℝ | z.1 ∈ Icc 0 σ ∧ z.2 ∈ phys.domain z.1}
  have hCol := collar_neck_identities htb hS_pos hb_gap hr hrS hH_jets hPos hMin hm_eq hReg hReg_col
  have hClock := inverseMinimumClock_deriv_on_prefix htb_life hmC_life hmPos_life
  let Lf' := AppF.Lemma05BootstrapNeck.signedLeft deltaZero H center m (a - r)
  let Rf' := AppF.Lemma05BootstrapNeck.signedRight deltaZero H center m (b' + r)
  have hJets_col := hCol.2.2.2.2.2.2.2.1
  have hOrdPts := hCol.2.2.2.2.2.2.2.2.1
  have hGeo_col := hCol.2.2.2.2.2.2.1
  have hGeo_ab : PhysicalNeckGeometry (Icc 0 tb) a b' H center m ℓ :=
    ⟨hGeo_col.heightJets, hGeo_col.centerContinuous, hGeo_col.lengthContinuous, hReg.interior,
      hGeo_col.mass_eq, hGeo_col.massPositive, hGeo_col.lengthPositive, hGeo_col.globalMinimum,
      fun t ht s hs hne => hGeo_col.strictNeckMinimum t ht s ⟨by linarith only [hs.1, hr], by linarith only [hs.2, hr]⟩ hne,
      hGeo_col.stationary, hGeo_col.curvaturePositive,
      fun t ht s hs hne => hGeo_col.noncritical t ht s ⟨by linarith only [hs.1, hr], by linarith only [hs.2, hr]⟩ hne⟩
  have hJets_ab : PhysicalNeckJets (Icc 0 tb) deltaZero a b' H center m ℓ :=
    AppF.Lemma05BootstrapNeck.continuous_physicalNeckJets isCompact_Icc two_lt_deltaZero
      ((hReg.interior 0 ⟨le_rfl, htb⟩).1.trans (hReg.interior 0 ⟨le_rfl, htb⟩).2) hGeo_ab
  have hE2 : AppF.JointSpatialJets 2 (fun t : Icc (0 : ℝ) tb => E t) :=
    ⟨fun t => (hE_jets.slices t).of_le (by norm_num : (2 : ℕ∞ω) ≤ 8), fun j hj => hE_jets.joint j (by omega)⟩
  have hMod_cont := continuousOn_modulation_of_neck two_lt_deltaZero hGeo_ab hJets_ab hE2 hCol.2.1
  have hDom_sub_col : ∀ p : ℝ × ℝ, p ∈ D →
      (τ p.1, p.2) ∈ S08.BootstrapContinuationChart.chartGraph (Icc 0 tb) Lf' Rf' := by
    intro p hp
    have hpt : τ p.1 ∈ Icc 0 tb := hClock.2.2.2.2.1 hp.1
    have hOrd := hOrdPts (τ p.1) hpt
    exact ⟨hpt, hOrd.1.le.trans hp.2.1, hp.2.2.trans hOrd.2.2.2.le⟩
  have hMap_cont : ContinuousOn (fun p : ℝ × ℝ => (τ p.1, p.2)) D :=
    (hClock.2.2.1.comp continuousOn_fst (fun _ hp => hp.1)).prodMk continuousOn_snd
  have hJointS : ContinuousOn (fun z : ℝ × ℝ => phys.S z.1 z.2) D := by
    have hJ0 := (hJets_col.normalizedJetsContinuous 0 (by norm_num)).comp hMap_cont hDom_sub_col
    refine hJ0.congr ?_
    intro p hp
    dsimp only [Function.comp_def, AppF.Lemma05BootstrapNeck.signedInverseJet, phys, physicalChart]
    rw [iteratedDerivWithin_zero]
  have hJointSlope : ContinuousOn (fun z : ℝ × ℝ => phys.slope z.1 z.2) D := by
    have hJ1 := (hJets_col.normalizedJetsContinuous 1 (by norm_num)).comp hMap_cont hDom_sub_col
    refine hJ1.congr ?_
    intro p hp
    have hpt : τ p.1 ∈ Icc 0 tb := hClock.2.2.2.2.1 hp.1
    have hOrd := hOrdPts (τ p.1) hpt
    have hyIoo : p.2 ∈ Ioo (Lf' (τ p.1)) (Rf' (τ p.1)) := ⟨hOrd.1.trans_le hp.2.1, hp.2.2.trans_lt hOrd.2.2.2⟩
    have hNH : Icc (Lf' (τ p.1)) (Rf' (τ p.1)) ∈ 𝓝 p.2 := Icc_mem_nhds hyIoo.1 hyIoo.2
    dsimp only [Function.comp_def, AppF.Lemma05BootstrapNeck.signedInverseJet, phys, physicalChart]
    rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds hNH]
  have hTension_cont : ContinuousOn phys.tension (Icc 0 σ) := by
    have hTc_u : ContinuousOn (fun u => Tc (τ u)) (Icc 0 σ) :=
      hTc_cont.comp hClock.2.2.1 (fun _ hu => hClock.2.2.2.2.1 hu)
    have hEc_u : ContinuousOn (fun u => E (τ u) (center (τ u))) (Icc 0 σ) := by
      have hE0 : ContinuousOn (fun q : ℝ × ℝ => E q.1 q.2) (Icc 0 tb ×ˢ univ) :=
        continuousOn_prod_univ_of_subtype (by simpa only [iteratedDeriv_zero] using hE_jets.joint 0 (by norm_num))
      have hCenter_u : ContinuousOn (fun u => center (τ u)) (Icc 0 σ) :=
        hCol.1.comp hClock.2.2.1 (fun _ hu => hClock.2.2.2.2.1 hu)
      have hPair : ContinuousOn (fun u => (τ u, center (τ u))) (Icc 0 σ) :=
        hClock.2.2.1.prodMk hCenter_u
      have hMap : MapsTo (fun u => (τ u, center (τ u))) (Icc 0 σ) (Icc 0 tb ×ˢ univ) :=
        fun u hu => ⟨hClock.2.2.2.2.1 hu, mem_univ _⟩
      simpa only [Function.comp_def] using hE0.comp hPair hMap
    have hm_u : ContinuousOn (fun u => m (τ u)) (Icc 0 σ) :=
      hCol.2.1.comp hClock.2.2.1 (fun _ hu => hClock.2.2.2.2.1 hu)
    change ContinuousOn (fun u => (Tc (τ u) - E (τ u) (center (τ u))) / m (τ u) - qOfDelta deltaZero) (Icc 0 σ)
    exact ((hTc_u.sub hEc_u).div hm_u (fun u hu => (hCol.2.2.2.1 _ (hClock.2.2.2.2.1 hu)).1.ne')).sub
      continuousOn_const
  have hM₀_cont : ContinuousOn phys.M₀ (Icc 0 σ) :=
    hMod_cont.1.comp hClock.2.2.1 (fun _ hu => hClock.2.2.2.2.1 hu)
  have hM₁_cont : ContinuousOn phys.M₁ (Icc 0 σ) :=
    hMod_cont.2.comp hClock.2.2.1 (fun _ hu => hClock.2.2.2.2.1 hu)
  have hW_cont : ContinuousOn (fun z : ℝ × ℝ => phys.W z.1 z.2) D :=
    physicalChart_W_continuousOn hL₁ hε htb hS_pos hb_gap hr hrS htb_life center
      hmC_life hmPos_life hm_eq hH_jets hE_jets hPos hMin hReg hReg_col hJointS hJointSlope hM₀_cont hM₁_cont
  exact ⟨hTension_cont, hM₀_cont, hM₁_cont, hJointS, hJointSlope, hW_cont⟩

/-- Assembling `S04.Prop02.ChartHypotheses` on `[0, σ tb]` for `physicalChart`, parameterized by
the three decaying forcing bounds required by `BootstrapScalarImprovement.result`. -/
theorem chartHypotheses_physicalChart {L₁ ε tb S_per a b' r c CF : ℝ}
    (hL₁ : 0 < L₁) (hε : 0 < ε) (htb : 0 ≤ tb) (_hc : 0 < c)
    (hS_pos : 0 < S_per) (hb_gap : b' - a < S_per / 4) (hr : 0 < r) (hrS : r < S_per / 8)
    {T : WithTop ℝ} {h : ℝ → AddCircle (L₁ / ε) → ℝ} {u' : ℝ → Velocity (L₁ / ε)}
    {π : ℝ → Pressure (L₁ / ε)} {A_red Z : ℝ → ℝ → ℝ}
    (hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u' π A_red Z)
    (hFixed : AppF.Lemma05BootstrapFields.FixedCylinderData (lifespan T) h u' π)
    (htb_life : tb ∈ lifespan T)
    (hS : S_per = volumePeriod h 0)
    (center : ℝ → ℝ)
    (hmC_life : ContinuousOn (minimumHeight h Z center) (lifespan T))
    (hmPos_life : ∀ t ∈ lifespan T, 0 < minimumHeight h Z center t)
    (hm_eq : ∀ t ∈ Icc 0 tb, minimumHeight h Z center t = labelHeight h Z t (center t))
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t))
    (hE_jets : AppF.JointSpatialJets 8 (fun t : Icc (0 : ℝ) tb => labelError 1 1 h u' π Z t))
    (hTc_cont : ContinuousOn (tension 1 1 h u' π) (Icc 0 tb))
    (hPos : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, 0 < labelHeight h Z t s)
    (hMin : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t s)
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
    (hSlope_bd : ∀ t ∈ Icc 0 tb, ∀ y ∈ Icc
      (AppF.Lemma05BootstrapNeck.signedLeft deltaZero (labelHeight h Z) center (minimumHeight h Z center) a t)
      (AppF.Lemma05BootstrapNeck.signedRight deltaZero (labelHeight h Z) center (minimumHeight h Z center) b' t),
      (1 / 4 : ℝ) ≤ deriv (AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero (labelHeight h Z) center
        (minimumHeight h Z center)
        (curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center (minimumHeight h Z center))
        (a - r) (b' + r) t) y ∧
      deriv (AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero (labelHeight h Z) center
        (minimumHeight h Z center)
        (curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center (minimumHeight h Z center))
        (a - r) (b' + r) t) y ≤ 4)
    (hExt_lower : ∀ t ∈ Icc 0 tb, ∀ s ∈ Icc (a - S_per / 4) (a - S_per / 4 + S_per) \ Icc a b',
      c ≤ labelHeight h Z t s) :
    let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
    let σ := TerminalMass.logarithmicTime (minimumHeight h Z center) tb
    (∀ u ∈ Icc 0 σ, |phys.M₀ u| + |phys.M₁ u| ≤ phys.εM * Real.exp (-parameters.κ * u)) →
    (∀ u ∈ Icc 0 σ, |phys.forceMoment u| / phys.l u ≤ phys.εI * Real.exp (-parameters.κI * u)) →
    (∀ u ∈ Icc 0 σ, ∀ y ∈ phys.domain u, |phys.W u y| ≤ phys.εW * Real.exp (-parameters.κ * u) *
      |y| * (min |y| 1) ^ parameters.α * (Real.sqrt (1 + y ^ 2)) ^ parameters.θ) →
    ChartHypotheses phys parameters (Icc 0 σ) := by
  have : Fact (0 < L₁ / ε) := ⟨div_pos hL₁ hε⟩
  let m := minimumHeight h Z center
  let ℓ := curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center m
  let τ := inverseMinimumClock T m
  let σ := TerminalMass.logarithmicTime m tb
  let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
  have hCol := collar_neck_identities htb hS_pos hb_gap hr hrS hH_jets hPos hMin hm_eq hReg hReg_col
  have hClock := inverseMinimumClock_deriv_on_prefix htb_life hmC_life hmPos_life
  have hOrdPts := hCol.2.2.2.2.2.2.2.2.1
  have hRegPack := physicalChart_regularity (c := c) (CF := CF) hL₁ hε htb hS_pos hb_gap hr hrS
    htb_life center hmC_life hmPos_life hm_eq hH_jets hE_jets hTc_cont hPos hMin hReg hReg_col
  have hEdges := physicalChart_range_and_edges (u' := u') (π := π) (c := c) (CF := CF)
    hL₁ hε htb hS_pos hb_gap hr hrS htb_life center hmC_life hmPos_life hm_eq hH_jets hPos hMin hReg hReg_col
  have hPeriod := physicalChart_period_relations (a := a) (b' := b') (r := r) (c := c) (CF := CF)
    hL₁ hε htb hS_pos hRed hFixed htb_life hS center hmC_life hmPos_life hH_jets hE_jets hPos
  have hLaws := neck_scalar_time_laws (c := c) (CF := CF) hL₁ hε htb hS_pos hb_gap hr hrS htb_life
    center hmC_life hmPos_life hm_eq hH_jets hE_jets hPos hMin hReg hReg_col hHeightTime
  have hMat := neck_chart_material (c := c) (CF := CF) hL₁ hε htb hS_pos hb_gap hr hrS htb_life
    center hmC_life hmPos_life hm_eq hH_jets hE_jets hPos hMin hReg hReg_col hHeightTime
  change (∀ u ∈ Icc 0 σ, |phys.M₀ u| + |phys.M₁ u| ≤ phys.εM * Real.exp (-parameters.κ * u)) →
    (∀ u ∈ Icc 0 σ, |phys.forceMoment u| / phys.l u ≤ phys.εI * Real.exp (-parameters.κI * u)) →
    (∀ u ∈ Icc 0 σ, ∀ y ∈ phys.domain u, |phys.W u y| ≤ phys.εW * Real.exp (-parameters.κ * u) *
      |y| * (min |y| 1) ^ parameters.α * (Real.sqrt (1 + y ^ 2)) ^ parameters.θ) →
    ChartHypotheses phys parameters (Icc 0 σ)
  intro hMod hMom hForc
  constructor
  · exact ⟨le_rfl, hClock.1⟩
  · exact fun _ hx => hx.1
  · exact fun _ hx _ hy => ⟨hy.1, hy.2.trans hx.2⟩
  · exact fun _ hu => (hCol.2.2.2.1 _ (hClock.2.2.2.2.1 hu)).1
  · exact fun _ hu => (hCol.2.2.2.1 _ (hClock.2.2.2.2.1 hu)).2
  · exact hCol.2.1.comp hClock.2.2.1 (fun _ hu => hClock.2.2.2.2.1 hu)
  · exact hCol.2.2.1.comp hClock.2.2.1 (fun _ hu => hClock.2.2.2.2.1 hu)
  · exact hCol.1.comp hClock.2.2.1 (fun _ hu => hClock.2.2.2.2.1 hu)
  · exact hRegPack.1
  · exact hCol.2.2.2.2.1.comp hClock.2.2.1 (fun _ hu => hClock.2.2.2.2.1 hu)
  · exact hCol.2.2.2.2.2.1.comp hClock.2.2.1 (fun _ hu => hClock.2.2.2.2.1 hu)
  · exact hRegPack.2.1
  · exact hRegPack.2.2.1
  · exact fun u hu => (hOrdPts (τ u) (hClock.2.2.2.2.1 hu)).2.1
  · exact fun u hu => (hOrdPts (τ u) (hClock.2.2.2.2.1 hu)).2.2.1
  · exact fun u hu => (hCol.2.2.2.2.2.2.2.2.2.2 (τ u) (hClock.2.2.2.2.1 hu)).1
  · exact fun u hu => (hCol.2.2.2.2.2.2.2.2.2.2 (τ u) (hClock.2.2.2.2.1 hu)).2
  · exact fun u hu y hy => hSlope_bd (τ u) (hClock.2.2.2.2.1 hu) y hy
  · exact fun u hu y hy =>
      ((hCol.2.2.2.2.2.2.2.2.2.1 (τ u) (hClock.2.2.2.2.1 hu) y hy).2.1.differentiableAt
        (by norm_num)).hasDerivAt
  · intro u hu
    have hPath : ContinuousOn (fun y : ℝ => (u, y)) (phys.domain u) :=
      continuousOn_const.prodMk continuousOn_id
    have hMap : MapsTo (fun y : ℝ => (u, y)) (phys.domain u)
        {z : ℝ × ℝ | z.1 ∈ Icc 0 σ ∧ z.2 ∈ phys.domain z.1} := fun _ hy => ⟨hu, hy⟩
    simpa only [Function.comp_def] using hRegPack.2.2.2.2.1.comp hPath hMap
  · exact hRegPack.2.2.2.1
  · exact hRegPack.2.2.2.2.2
  · exact hRegPack.2.2.2.2.1
  · exact hEdges.1
  · exact fun u hu y hy =>
      (hCol.2.2.2.2.2.2.2.2.2.1 (τ u) (hClock.2.2.2.2.1 hu) y hy).2.2.2.2
  · exact fun u hu y hy => hMat u (by rwa [interior_Icc] at hu) y hy
  · exact fun u hu => (hLaws u (by rwa [interior_Icc] at hu)).2.2.2.2.2.2.2.1
  · exact fun u hu => (hLaws u (by rwa [interior_Icc] at hu)).2.2.2.2.2.2.2.2
  · exact hEdges.2.1
  · exact hEdges.2.2
  · exact fun u hu => (hLaws u (by rwa [interior_Icc] at hu)).2.2.2.2.1
  · exact fun u hu => (hLaws u (by rwa [interior_Icc] at hu)).2.2.2.2.2.2.1
  · exact fun u hu => ((hLaws u (by rwa [interior_Icc] at hu)).2.2.2.2.2.1).congr_deriv (by ring)
  · exact fun u hu => (hPeriod.2 u hu).1.continuousOn
  · exact fun u hu => (hPeriod.2 u hu).1.aemeasurable
  · intro u hu
    have hH_c : ContinuousOn (phys.H u) phys.periodSet := (hPeriod.2 u hu).1.continuousOn
    have hE_c : ContinuousOn (phys.E u) phys.periodSet := (hPeriod.2 u hu).2.1.continuousOn
    have hHt := hClock.2.2.2.2.1 hu
    exact (hE_c.mul ((hH_c.pow 4).inv₀ fun x _ => pow_ne_zero 4 (hPos (τ u) hHt x).ne')).integrableOn_Icc
  · exact fun u hu s hs => hExt_lower (τ u) (hClock.2.2.2.2.1 hu) s hs
  · exact fun u hu => (hPeriod.2 u hu).2.2
  · exact hMod
  · exact hMom
  · exact hForc

/-- Translation of `BootstrapContinuationAssembly.Bounds (· ≤ ·)` on `[0, tb]` into
`BootstrapForcingPrefix.ProvisionalPrefix` on `[0, σ tb]` for `physicalChart`. -/
theorem provisionalPrefix_physicalChart {L₁ ε tb S_per a b' r c CF ηp ζc V xStar B K : ℝ}
    (hL₁ : 0 < L₁) (hε : 0 < ε) (htb : 0 ≤ tb)
    (hS_pos : 0 < S_per) (hb_gap : b' - a < S_per / 4) (hr : 0 < r) (hrS : r < S_per / 8)
    {T : WithTop ℝ} {h : ℝ → AddCircle (L₁ / ε) → ℝ} {u' : ℝ → Velocity (L₁ / ε)}
    {π : ℝ → Pressure (L₁ / ε)} {A_red Z : ℝ → ℝ → ℝ}
    (hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u' π A_red Z)
    (htb_life : tb ∈ lifespan T) (center : ℝ → ℝ)
    (hmC_life : ContinuousOn (minimumHeight h Z center) (lifespan T))
    (hmPos_life : ∀ t ∈ lifespan T, 0 < minimumHeight h Z center t)
    (hm_eq : ∀ t ∈ Icc 0 tb, minimumHeight h Z center t = labelHeight h Z t (center t))
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t))
    (hE_jets : AppF.JointSpatialJets 8 (fun t : Icc (0 : ℝ) tb => labelError 1 1 h u' π Z t))
    (hTc_cont : ContinuousOn (tension 1 1 h u' π) (Icc 0 tb))
    (hPos : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, 0 < labelHeight h Z t s)
    (hMin : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t s)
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
    (_hS_per_pos : Fact (0 < volumePeriod h 0))
    (hBounds : ∀ t ∈ Icc 0 tb,
      let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
      let P := targets ηp phys.εM phys.Lb ζc V xStar ε B K
      let C := physicalFields hRed P two_lt_deltaZero a b' center
      Bounds (· ≤ ·) P C.toFields t) :
    let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
    ProvisionalPrefix phys (TerminalMass.logarithmicTime (minimumHeight h Z center) tb) weight ηp := by
  have : Fact (0 < L₁ / ε) := ⟨div_pos hL₁ hε⟩
  let m := minimumHeight h Z center
  let ℓ := curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center m
  let τ := inverseMinimumClock T m
  let σ := TerminalMass.logarithmicTime m tb
  let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
  let P := targets ηp phys.εM phys.Lb ζc V xStar ε B K
  let C := physicalFields hRed P two_lt_deltaZero a b' center
  have hCol := collar_neck_identities htb hS_pos hb_gap hr hrS hH_jets hPos hMin hm_eq hReg hReg_col
  have hClock := inverseMinimumClock_deriv_on_prefix htb_life hmC_life hmPos_life
  have hRegPack := physicalChart_regularity (c := c) (CF := CF) hL₁ hε htb hS_pos hb_gap hr hrS
    htb_life center hmC_life hmPos_life hm_eq hH_jets hE_jets hTc_cont hPos hMin hReg hReg_col
  have hLaws := neck_scalar_time_laws (c := c) (CF := CF) hL₁ hε htb hS_pos hb_gap hr hrS htb_life
    center hmC_life hmPos_life hm_eq hH_jets hE_jets hPos hMin hReg hReg_col hHeightTime
  refine
    { time_nonnegative := hClock.1
      mass_continuous := hCol.2.1.comp hClock.2.2.1 (fun _ hu => hClock.2.2.2.2.1 hu)
      scale_continuous := hCol.2.2.1.comp hClock.2.2.1 (fun _ hu => hClock.2.2.2.2.1 hu)
      tension_continuous := hRegPack.1
      modulation_continuous := hRegPack.2.2.1
      mass_law := fun u hu => (hLaws u hu).2.2.2.2.1
      scale_law := fun u hu => (hLaws u hu).2.2.2.2.2.2.1
      tension_bound := ?_
      modulation_integral_bound := ?_
      endpoint_bound := ?_ }
  · intro u hu
    have ht : τ u ∈ Icc 0 tb := hClock.2.2.2.2.1 hu
    have hB := (hBounds (τ u) ht).1.1
    change |C.toFields.p (τ u)| ≤ P.ηp * Real.exp (-P.μ * C.toFields.σ (τ u)) at hB
    have hClock_eq : C.toFields.σ (τ u) = u := hClock.2.2.2.2.2.2.1 u hu
    have hP_eq : C.toFields.p (τ u) = phys.tension u := by
      dsimp only [C, physicalFields, phys, physicalChart, Chart.tension]
      rfl
    rw [hClock_eq, hP_eq] at hB
    exact hB
  · intro u hu
    have ht : τ u ∈ Icc 0 tb := hClock.2.2.2.2.1 hu
    have hB := (hBounds (τ u) ht).1.2.2.1
    change BootstrapContinuationScalar.modulationIntegral C.toFields.M₁ (C.toFields.σ (τ u)) ≤
      P.εM / P.κT at hB
    have hClock_eq : C.toFields.σ (τ u) = u := hClock.2.2.2.2.2.2.1 u hu
    have hM_eq : C.toFields.M₁ = phys.M₁ := rfl
    rw [hClock_eq, hM_eq] at hB
    exact hB
  · intro u hu
    have ht : τ u ∈ Icc 0 tb := hClock.2.2.2.2.1 hu
    have hB := (hBounds (τ u) ht).1.2.2.2
    change C.toFields.Λhat (τ u) ≤ Real.exp (P.γ₀ * C.toFields.σ (τ u) + P.a₀ + 1) * P.Λbar at hB
    have hClock_eq : C.toFields.σ (τ u) = u := hClock.2.2.2.2.2.2.1 u hu
    have hΛ_eq : C.toFields.Λhat (τ u) = signedRadius phys u := by
      dsimp only [BootstrapContinuationAssembly.Fields.Λhat, signedRadius, C, physicalFields, phys, physicalChart]
      rfl
    rw [hClock_eq, hΛ_eq] at hB
    exact hB

/-- Lower bound `exp (-1) * cLambda * ε ≤ m(u) ^ δ₀ / l(u)` on `[0, σ]`,
via `(δ₀ - 1) ∫ |p| + ∫ |M₁| ≤ 1` from `ProvisionalPrefix`. -/
theorem scale_ratio_lower_on_prefix {C : Chart} {σ η cLambda ε : ℝ}
    (hP : ProvisionalPrefix C σ weight η) (hη : η ≤ 3 * weight / 20)
    (hSmall : C.εM ≤ (2 * gammaC) / 2)
    (hm : ∀ u ∈ Icc 0 σ, 0 < C.m u) (hl : ∀ u ∈ Icc 0 σ, 0 < C.l u)
    (hInit : cLambda * ε ≤ C.m 0 ^ deltaZero / C.l 0) :
    ∀ u ∈ Icc 0 σ, Real.exp (-1) * cLambda * ε ≤ C.m u ^ deltaZero / C.l u := by
  intro u hu
  have hSub : Icc 0 u ⊆ Icc 0 σ := Icc_subset_Icc_right hu.2
  have hp := hP.tension_continuous.mono hSub
  have hM := hP.modulation_continuous.mono hSub
  have hTension : (∫ r in (0 : ℝ)..u, |C.tension r|) ≤ 3 / 20 :=
    BootstrapNeckDecay.integral_abs_tension_le_three_twentieths hu.1 weight_spec.1 hη hp
      (fun r hr => hP.tension_bound r (hSub hr))
  have hκT : 0 < 2 * gammaC := mul_pos (by norm_num) gammaC_pos
  have hMod : (∫ r in (0 : ℝ)..u, |C.M₁ r|) ≤ 1 / 2 :=
    (hP.modulation_integral_bound u hu).trans ((div_le_iff₀ hκT).2 (by linarith only [hSmall]))
  let ψ (r : ℝ) : ℝ := deltaZero * Real.log (C.m r) - Real.log (C.l r) +
    ∫ s in (0 : ℝ)..r, ((deltaZero - 1) * |C.tension s| + |C.M₁ s|)
  have hIntegrandCont : ContinuousOn (fun s => (deltaZero - 1) * |C.tension s| + |C.M₁ s|) (Icc 0 u) :=
    (continuousOn_const.mul hp.abs).add hM.abs
  have hψCont : ContinuousOn ψ (Icc 0 u) := by
    have hmLog : ContinuousOn (fun r => deltaZero * Real.log (C.m r)) (Icc 0 u) :=
      continuousOn_const.mul ((hP.mass_continuous.mono hSub).log fun r hr => (hm r (hSub hr)).ne')
    have hlLog : ContinuousOn (fun r => Real.log (C.l r)) (Icc 0 u) :=
      (hP.scale_continuous.mono hSub).log fun r hr => (hl r (hSub hr)).ne'
    have hInt : ContinuousOn (fun r => ∫ s in (0 : ℝ)..r, ((deltaZero - 1) * |C.tension s| + |C.M₁ s|))
        (Icc 0 u) := by
      have hII : IntervalIntegrable (fun s => (deltaZero - 1) * |C.tension s| + |C.M₁ s|) volume 0 u :=
        hIntegrandCont.intervalIntegrable_of_Icc hu.1
      have hCont := intervalIntegral.continuousOn_primitive_interval' hII
        (by rw [uIcc_of_le hu.1]; exact ⟨le_rfl, hu.1⟩)
      rwa [uIcc_of_le hu.1] at hCont
    exact (hmLog.sub hlLog).add hInt
  have hψDeriv : ∀ r ∈ interior (Icc 0 u), 0 ≤ deriv ψ r := by
    intro r hr
    rw [interior_Icc] at hr
    have hr' : r ∈ Ioo 0 σ := ⟨hr.1, hr.2.trans_le hu.2⟩
    have hm_r : 0 < C.m r := hm r ⟨hr.1.le, hr'.2.le⟩
    have hl_r : 0 < C.l r := hl r ⟨hr.1.le, hr'.2.le⟩
    have hMassLog : HasDerivAt (fun t => deltaZero * Real.log (C.m t))
        (deltaZero * (-(qOfDelta deltaZero - 1) - C.tension r)) r :=
      ((hP.mass_law r hr').log hm_r.ne').congr_deriv (mul_div_cancel_right₀ _ hm_r.ne') |>.const_mul deltaZero
    have hScaleLog : HasDerivAt (fun t => Real.log (C.l t))
        (-responseRate deltaZero - C.tension r - C.M₁ r) r :=
      ((hP.scale_law r hr').log hl_r.ne').congr_deriv (mul_div_cancel_right₀ _ hl_r.ne')
    have hIntDeriv : HasDerivAt
        (fun t => ∫ s in (0 : ℝ)..t, ((deltaZero - 1) * |C.tension s| + |C.M₁ s|))
        ((deltaZero - 1) * |C.tension r| + |C.M₁ r|) r := by
      have hNH : Icc 0 u ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
      have hMeas : StronglyMeasurableAtFilter
          (fun s => (deltaZero - 1) * |C.tension s| + |C.M₁ s|) (𝓝 r) volume :=
        ⟨Icc 0 u, hNH, hIntegrandCont.aestronglyMeasurable measurableSet_Icc⟩
      have hContAt : ContinuousAt (fun s => (deltaZero - 1) * |C.tension s| + |C.M₁ s|) r :=
        hIntegrandCont.continuousAt hNH
      have hIab : IntervalIntegrable (fun s => (deltaZero - 1) * |C.tension s| + |C.M₁ s|) volume 0 r :=
        (hIntegrandCont.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le
      exact intervalIntegral.integral_hasDerivAt_right hIab hMeas hContAt
    have hTotal : HasDerivAt ψ
        (deltaZero * (-(qOfDelta deltaZero - 1) - C.tension r) -
          (-responseRate deltaZero - C.tension r - C.M₁ r) +
          ((deltaZero - 1) * |C.tension r| + |C.M₁ r|)) r :=
      (hMassLog.sub hScaleLog).add hIntDeriv
    rw [hTotal.deriv]
    have hRate_eq : responseRate deltaZero = deltaZero * (qOfDelta deltaZero - 1) := rfl
    have hδ_gt : 0 ≤ deltaZero - 1 := by linarith only [deltaZero_bounds.1]
    have hId : deltaZero * (-(qOfDelta deltaZero - 1) - C.tension r) -
          (-responseRate deltaZero - C.tension r - C.M₁ r) +
          ((deltaZero - 1) * |C.tension r| + |C.M₁ r|) =
        (deltaZero - 1) * (|C.tension r| - C.tension r) + (|C.M₁ r| + C.M₁ r) := by
      rw [hRate_eq]; ring
    rw [hId]
    exact add_nonneg (mul_nonneg hδ_gt (sub_nonneg.mpr (le_abs_self _))) (by linarith only [neg_le_abs (C.M₁ r)])
  have hDiffOn : DifferentiableOn ℝ ψ (interior (Icc 0 u)) := by
    intro r hr
    rw [interior_Icc] at hr
    have hr' : r ∈ Ioo 0 σ := ⟨hr.1, hr.2.trans_le hu.2⟩
    have hm_r : 0 < C.m r := hm r ⟨hr.1.le, hr'.2.le⟩
    have hl_r : 0 < C.l r := hl r ⟨hr.1.le, hr'.2.le⟩
    have hMassLog := ((hP.mass_law r hr').log hm_r.ne').const_mul deltaZero
    have hScaleLog := (hP.scale_law r hr').log hl_r.ne'
    have hNH : Icc 0 u ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
    have hMeas : StronglyMeasurableAtFilter
        (fun s => (deltaZero - 1) * |C.tension s| + |C.M₁ s|) (𝓝 r) volume :=
      ⟨Icc 0 u, hNH, hIntegrandCont.aestronglyMeasurable measurableSet_Icc⟩
    have hContAt : ContinuousAt (fun s => (deltaZero - 1) * |C.tension s| + |C.M₁ s|) r :=
      hIntegrandCont.continuousAt hNH
    have hIntDeriv := intervalIntegral.integral_hasDerivAt_right
      ((hIntegrandCont.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
      hMeas hContAt
    exact ((hMassLog.sub hScaleLog).add hIntDeriv).differentiableAt.differentiableWithinAt
  have hMono := monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hψCont hDiffOn hψDeriv
  have hLe := hMono ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩ hu.1
  dsimp only [ψ] at hLe
  rw [intervalIntegral.integral_same (a := (0 : ℝ)) (μ := volume), add_zero] at hLe
  have hInt_le : (∫ s in (0 : ℝ)..u, ((deltaZero - 1) * |C.tension s| + |C.M₁ s|)) ≤ 1 := by
    have hAdd := intervalIntegral.integral_add (μ := volume)
      ((hp.abs.const_mul (deltaZero - 1)).intervalIntegrable_of_Icc hu.1)
      (hM.abs.intervalIntegrable_of_Icc hu.1)
    rw [hAdd, intervalIntegral.integral_const_mul]
    have hδ_le : deltaZero - 1 ≤ 3 / 2 := by linarith only [deltaZero_bounds.2]
    have hδ_nn : 0 ≤ deltaZero - 1 := by linarith only [deltaZero_bounds.1]
    nlinarith [hTension, hMod]
  have hLogLe : deltaZero * Real.log (C.m 0) - Real.log (C.l 0) - 1 ≤
      deltaZero * Real.log (C.m u) - Real.log (C.l u) := by linarith only [hLe, hInt_le]
  have hExp := Real.exp_le_exp.mpr hLogLe
  have hm0 : 0 < C.m 0 := hm 0 ⟨le_rfl, hP.time_nonnegative⟩
  have hl0 : 0 < C.l 0 := hl 0 ⟨le_rfl, hP.time_nonnegative⟩
  have hmu : 0 < C.m u := hm u hu
  have hlu : 0 < C.l u := hl u hu
  have hLHS : Real.exp (deltaZero * Real.log (C.m 0) - Real.log (C.l 0) - 1) =
      Real.exp (-1) * (C.m 0 ^ deltaZero / C.l 0) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_sub, mul_comm deltaZero (Real.log (C.m 0)),
      ← Real.rpow_def_of_pos hm0, Real.exp_log hl0]
    ring
  have hRHS : Real.exp (deltaZero * Real.log (C.m u) - Real.log (C.l u)) =
      C.m u ^ deltaZero / C.l u := by
    rw [Real.exp_sub, mul_comm deltaZero (Real.log (C.m u)), ← Real.rpow_def_of_pos hmu,
      Real.exp_log hlu]
  rw [hLHS, hRHS] at hExp
  calc Real.exp (-1) * cLambda * ε
      = Real.exp (-1) * (cLambda * ε) := by ring
    _ ≤ Real.exp (-1) * (C.m 0 ^ deltaZero / C.l 0) :=
        mul_le_mul_of_nonneg_left hInit (Real.exp_pos _).le
    _ ≤ C.m u ^ deltaZero / C.l u := hExp

end TimeLawsAndScalar

section ScalarImprovementBridge

private theorem localScale_le_of_scale_ratio {Cσ ε m l cLowEff X : ℝ}
    (hCσ : 0 ≤ Cσ) (hm : 0 < m) (hl : 0 < l)
    (hcLow : 0 < cLowEff) (hX : 1 ≤ X)
    (hInit : cLowEff * ε ≤ m ^ deltaZero / l) :
    AppF.Lemma04Statement.localScale Cσ ε (m * X) ≤
      Cσ / cLowEff * ((m ^ (3 : ℕ) / l) * X ^ AppF.Lemma04Statement.omega) := by
  have hX_pos : 0 < X := zero_lt_one.trans_le hX
  have hmX_pos : 0 < m * X := mul_pos hm hX_pos
  have hω : 0 < AppF.Lemma04Statement.omega := by
    change 0 < 3 - deltaZero
    linarith only [deltaZero_bounds.2]
  have hMin_pos : 0 < min 1 (m * X) := lt_min zero_lt_one hmX_pos
  have hRpow_le : min 1 (m * X) ^ AppF.Lemma04Statement.omega ≤
      (m * X) ^ AppF.Lemma04Statement.omega :=
    Real.rpow_le_rpow hMin_pos.le (min_le_right 1 (m * X)) hω.le
  have hMul_rpow : (m * X) ^ AppF.Lemma04Statement.omega =
      m ^ AppF.Lemma04Statement.omega * X ^ AppF.Lemma04Statement.omega :=
    Real.mul_rpow hm.le hX_pos.le
  have hε_le : ε ≤ (m ^ deltaZero / l) / cLowEff :=
    (le_div_iff₀ hcLow).2 (by linarith only [hInit])
  have hPow3 : m ^ deltaZero * m ^ AppF.Lemma04Statement.omega = m ^ (3 : ℕ) := by
    rw [← Real.rpow_add hm]
    have hExp : deltaZero + AppF.Lemma04Statement.omega = ((3 : ℕ) : ℝ) := by
      change deltaZero + (3 - deltaZero) = 3
      ring
    rw [hExp, Real.rpow_natCast]
  calc
    AppF.Lemma04Statement.localScale Cσ ε (m * X)
        = Cσ * ε * min 1 (m * X) ^ AppF.Lemma04Statement.omega := rfl
    _ ≤ Cσ * ((m ^ deltaZero / l) / cLowEff) * ((m * X) ^ AppF.Lemma04Statement.omega) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hε_le hCσ) hRpow_le
          (Real.rpow_nonneg hMin_pos.le _) (by positivity)
    _ = Cσ / cLowEff * (((m ^ deltaZero * m ^ AppF.Lemma04Statement.omega) / l) *
          X ^ AppF.Lemma04Statement.omega) := by
        rw [hMul_rpow]
        ring
    _ = Cσ / cLowEff * ((m ^ (3 : ℕ) / l) * X ^ AppF.Lemma04Statement.omega) := by
        rw [hPow3]

/-- Bulk whole-period forcing bound `|E / H| ≤ (3 * CR0 * Cσ^2) * ε^2` from `PointClosure`
and the tension ratio bound `0 < Tc / H < 3 / 2`. -/
theorem exterior_forcing_budget_of_pointClosure {CR0 Cσ ε Tc : ℝ} {H E : ℝ → ℝ}
    (hCR0 : 0 ≤ CR0) (hCσ : 0 ≤ Cσ) (hε : 0 ≤ ε)
    (hPos : ∀ s : ℝ, 0 < H s)
    (hPoint : AppF.Lemma04Statement.PointClosure CR0 Cσ ε Tc H E)
    (hTens : ∀ s : ℝ, 0 < Tc / H s ∧ Tc / H s < 3 / 2) :
    ∀ s : ℝ, |E s / H s| ≤ (3 * CR0 * Cσ ^ 2) * ε ^ 2 := by
  intro s
  have hSup_le : sSup (Set.range fun s' => |Tc / H s'|) ≤ 3 / 2 := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨s', rfl⟩
    exact (abs_of_pos (hTens s').1).le.trans (hTens s').2.le
  have hSup_nn : 0 ≤ sSup (Set.range fun s' => |Tc / H s'|) :=
    le_csSup_of_le (⟨3 / 2, by rintro _ ⟨s', rfl⟩; exact (abs_of_pos (hTens s').1).le.trans (hTens s').2.le⟩)
      ⟨0, rfl⟩ (abs_nonneg _)
  have hLS_le : AppF.Lemma04Statement.localScale Cσ ε (H s) ≤ Cσ * ε := by
    have hω : 0 ≤ AppF.Lemma04Statement.omega := by
      change 0 ≤ 3 - deltaZero
      linarith only [deltaZero_bounds.2]
    have hMin_nn : 0 ≤ min 1 (H s) := le_min zero_le_one (hPos s).le
    have hMin_le : min 1 (H s) ^ AppF.Lemma04Statement.omega ≤ 1 := by
      calc min 1 (H s) ^ AppF.Lemma04Statement.omega
          ≤ (1 : ℝ) ^ AppF.Lemma04Statement.omega := Real.rpow_le_rpow hMin_nn (min_le_left 1 _) hω
        _ = 1 := Real.one_rpow _
    calc AppF.Lemma04Statement.localScale Cσ ε (H s)
        = Cσ * ε * min 1 (H s) ^ AppF.Lemma04Statement.omega := rfl
      _ ≤ (Cσ * ε) * 1 := mul_le_mul_of_nonneg_left hMin_le (mul_nonneg hCσ hε)
      _ = Cσ * ε := mul_one _
  have hLS_nn : 0 ≤ AppF.Lemma04Statement.localScale Cσ ε (H s) := by
    change 0 ≤ Cσ * ε * min 1 (H s) ^ AppF.Lemma04Statement.omega
    exact mul_nonneg (mul_nonneg hCσ hε) (Real.rpow_nonneg (le_min zero_le_one (hPos s).le) _)
  have hP := (hPoint s).1
  calc |E s / H s|
      ≤ CR0 * (1 + sSup (Set.range fun s' => |Tc / H s'|)) *
          AppF.Lemma04Statement.localScale Cσ ε (H s) ^ 2 := hP
    _ ≤ CR0 * (1 + 3 / 2) * (Cσ * ε) ^ 2 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hSup_le]) hCR0)
          (pow_le_pow_left₀ hLS_nn hLS_le 2) (sq_nonneg _)
          (mul_nonneg hCR0 (by linarith only [hSup_nn]))
    _ ≤ (3 * CR0 * Cσ ^ 2) * ε ^ 2 := by
        have : 0 ≤ CR0 * (Cσ * ε) ^ 2 := mul_nonneg hCR0 (sq_nonneg _)
        linarith only [this]

/-- Existence of a uniform `S06.Prop01.Hypotheses` constant `B_s06 ≥ 0` depending only
on `(C₅, CR0, ΨR, Cσ, cLowEff, K_pair)` — independent of `CF`, `ε`, `T`, `h`, and `u`. -/
theorem exists_s06_uniform_constants {C₅ CR0 ΨR Cσ cLowEff K_pair : ℝ}
    (hC₅ : 0 ≤ C₅) (_hCR0 : 0 ≤ CR0) (_hΨR : 0 ≤ ΨR) (hCσ : 0 ≤ Cσ)
    (hcLow : 0 < cLowEff) (hK : 0 ≤ K_pair) :
    ∃ B_s06 ≥ (0 : ℝ),
      let M_X := profile deltaZero two_lt_deltaZero 1
      let C_a := C₅ * (Cσ / cLowEff) * M_X ^ AppF.Lemma04Statement.omega
      let C_pair := 2 * K_pair * cLowEff⁻¹ ^ (4 + 1 / 2 : ℝ) * M_X ^ Prop01Bootstrap.pairExponent
      let B_pt := Prop01Conversion.shapePointwiseBound M_X C_a
      1 ≤ M_X ∧
        3 * CR0 * (Cσ / cLowEff) ^ 2 ≤ B_s06 ∧
        ΨR * max 1 (Cσ / cLowEff * M_X ^ AppF.Lemma04Statement.omega) ^ (4 + 1 / 2 : ℝ) ≤ B_s06 ∧
        B_pt ≤ B_s06 ∧
        (∀ {K : Set ℝ} {X : ℝ → ℝ},
          Convex ℝ K → K ⊆ Icc (-1) 1 → ContDiff ℝ 4 X →
          (∀ ζ ∈ K, 1 ≤ X ζ) →
          (∀ j ≤ 4, ∀ ζ ∈ K, |iteratedDeriv j X ζ| ≤ B_pt) →
          (∀ ζ ∈ K, |AppF.Lemma02NeckAlgebra.jetPolynomial 4 (X ζ)
            (fun i => iteratedDeriv (i.val + 1) X ζ)| ≤ C_a ^ 4) →
          (∀ x ∈ K, ∀ y ∈ K,
            |AppF.Lemma02NeckAlgebra.jetPolynomial 4 (X y) (fun i => iteratedDeriv (i.val + 1) X y) -
              AppF.Lemma02NeckAlgebra.jetPolynomial 4 (X x) (fun i => iteratedDeriv (i.val + 1) X x)| ≤
              C_pair * |y - x| ^ (1 / 2 : ℝ)) →
          ∀ x ∈ K, ∀ y ∈ K, |iteratedDeriv 4 X y - iteratedDeriv 4 X x| ≤ B_s06 * |y - x| ^ (1 / 2 : ℝ)) := by
  let M_X := profile deltaZero two_lt_deltaZero 1
  have hMX : 1 ≤ M_X := by
    simpa only [profile_zero] using profile_le_of_abs_le two_lt_deltaZero (by norm_num : |(0 : ℝ)| ≤ |(1 : ℝ)|)
  let C_a := C₅ * (Cσ / cLowEff) * M_X ^ AppF.Lemma04Statement.omega
  let C_pair := 2 * K_pair * cLowEff⁻¹ ^ (4 + 1 / 2 : ℝ) * M_X ^ Prop01Bootstrap.pairExponent
  have hCa : 0 ≤ C_a :=
    mul_nonneg (mul_nonneg hC₅ (div_nonneg hCσ hcLow.le))
      (Real.rpow_nonneg (zero_le_one.trans hMX) _)
  have hCp : 0 ≤ C_pair :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK) (Real.rpow_nonneg (inv_nonneg.mpr hcLow.le) _))
      (Real.rpow_nonneg (zero_le_one.trans hMX) _)
  have hBpt_ge : 1 ≤ Prop01Conversion.shapePointwiseBound M_X C_a :=
    (Prop01Conversion.uniform_shape_pointwise_of_jetPolynomial hMX hCa).1
  obtain ⟨B_H, hBH_nn, hHold⟩ := Prop01Conversion.uniform_fourth_holder_of_jetPolynomial hBpt_ge hCa hCp
  let B_pt := Prop01Conversion.shapePointwiseBound M_X C_a
  let B_rem := ΨR * max 1 (Cσ / cLowEff * M_X ^ AppF.Lemma04Statement.omega) ^ (4 + 1 / 2 : ℝ)
  let B_forc := 3 * CR0 * (Cσ / cLowEff) ^ 2
  let B_s06 := max B_pt (max B_H (max B_rem B_forc))
  have hBpt_le : B_pt ≤ B_s06 := le_max_left _ _
  have hBH_le : B_H ≤ B_s06 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hBrem_le : B_rem ≤ B_s06 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hBforc_le : B_forc ≤ B_s06 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  refine ⟨B_s06, (zero_le_one.trans hBpt_ge).trans hBpt_le, hMX, hBforc_le, hBrem_le, hBpt_le, ?_⟩
  intro K X hKc hKsub hXcd hXge hXpt hPoly4 hPolyHold x hx y hy
  exact (hHold hKc hKsub hXcd hXge hXpt hPoly4 hPolyHold x hx y hy).trans
    (mul_le_mul_of_nonneg_right hBH_le (Real.rpow_nonneg (abs_nonneg _) _))

private theorem modulation_identities_physicalChart {L₁ ε tb S_per a b' r c CF : ℝ}
    (htb : 0 ≤ tb)
    (hS_pos : 0 < S_per) (hb_gap : b' - a < S_per / 4) (hr : 0 < r) (hrS : r < S_per / 8)
    {T : WithTop ℝ} {h : ℝ → AddCircle (L₁ / ε) → ℝ} {u' : ℝ → Velocity (L₁ / ε)}
    {π : ℝ → Pressure (L₁ / ε)} {Z : ℝ → ℝ → ℝ}
    (htb_life : tb ∈ lifespan T) (center : ℝ → ℝ)
    (hmC_life : ContinuousOn (minimumHeight h Z center) (lifespan T))
    (hmPos_life : ∀ t ∈ lifespan T, 0 < minimumHeight h Z center t)
    (hm_eq : ∀ t ∈ Icc 0 tb, minimumHeight h Z center t = labelHeight h Z t (center t))
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t))
    (hPos : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, 0 < labelHeight h Z t s)
    (hMin : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t s)
    (hReg : RegularNeck (Icc 0 tb) (labelHeight h Z) center a b')
    (hReg_col : RegularNeck (Icc 0 tb) (labelHeight h Z) center (a - r) (b' + r)) :
    let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
    let σ := TerminalMass.logarithmicTime (minimumHeight h Z center) tb
    ∀ u ∈ Icc 0 σ,
      phys.M₀ u = S06.Prop01.modulationProduct phys u 0 ∧
        phys.M₁ u = deriv (S06.Prop01.modulationProduct phys u) 0 ∧
        (∀ y ∈ phys.domain u,
          phys.W u y = S06.Prop01.modulationProduct phys u y - phys.M₀ u - phys.M₁ u * phys.S u y) := by
  let H := labelHeight h Z
  let E := labelError 1 1 h u' π Z
  let m := minimumHeight h Z center
  let ℓ := curvatureLength deltaZero two_lt_deltaZero H center m
  let τ := inverseMinimumClock T m
  let S_ab := AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero H center m ℓ a b'
  let Zneck_ab := AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero H center m a b'
  let S_inv := AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero H center m ℓ (a - r) (b' + r)
  let Z_inv := AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero H center m (a - r) (b' + r)
  let Lf := AppF.Lemma05BootstrapNeck.signedLeft deltaZero H center m a
  let Rf := AppF.Lemma05BootstrapNeck.signedRight deltaZero H center m b'
  let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
  have hCol := collar_neck_identities htb hS_pos hb_gap hr hrS hH_jets hPos hMin hm_eq hReg hReg_col
  have hClock := inverseMinimumClock_deriv_on_prefix htb_life hmC_life hmPos_life
  dsimp only
  intro u hu
  have ht : τ u ∈ Icc 0 tb := hClock.2.2.2.2.1 hu
  have hl_pos : 0 < ℓ (τ u) := (hCol.2.2.2.1 (τ u) ht).2
  have hEnds := hCol.2.2.2.2.2.2.2.2.1 (τ u) ht
  have h0_mem : (0 : ℝ) ∈ Ioo (Lf (τ u)) (Rf (τ u)) := ⟨hEnds.2.1, hEnds.2.2.1⟩
  have hIoo_sub : Ioo (Lf (τ u)) (Rf (τ u)) ⊆ Icc (Lf (τ u)) (Rf (τ u)) := Ioo_subset_Icc_self
  have hS_eq : ∀ y ∈ Ioo (Lf (τ u)) (Rf (τ u)), S_inv (τ u) y = S_ab (τ u) y := by
    intro y hy
    have hRaw := (hCol.2.2.2.2.2.2.2.2.2.1 (τ u) ht y (hIoo_sub hy)).2.2.2.1
    dsimp only [S_inv, S_ab, AppF.Lemma05BootstrapNeck.normalizedNeckInverse]
    rw [hRaw]
  have hCoord_eq : ∀ y ∈ Ioo (Lf (τ u)) (Rf (τ u)), phys.coordinate u y = Zneck_ab (τ u) y := by
    intro y hy
    have hS_y : phys.S u y = (Zneck_ab (τ u) y - center (τ u)) / ℓ (τ u) := hS_eq y hy
    change center (τ u) + ℓ (τ u) * phys.S u y = Zneck_ab (τ u) y
    rw [hS_y]
    have hl0 : ℓ (τ u) ≠ 0 := hl_pos.ne'
    field_simp [hl0]
    ring
  have hIn_eq : ∀ y ∈ Ioo (Lf (τ u)) (Rf (τ u)),
      S04.Prop02ForcingCoordinates.chartForcingInput phys u y =
        AppF.Lemma05BootstrapModulation.forcingInput E m Zneck_ab (τ u) y := by
    intro y hy
    change phys.E u (phys.coordinate u y) / phys.m u = E (τ u) (Zneck_ab (τ u) y) / m (τ u)
    rw [hCoord_eq y hy]
    rfl
  have hNH : Ioo (Lf (τ u)) (Rf (τ u)) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds hEnds.2.1 hEnds.2.2.1
  have hIn_ev : S04.Prop02ForcingCoordinates.chartForcingInput phys u =ᶠ[𝓝 (0 : ℝ)]
      AppF.Lemma05BootstrapModulation.forcingInput E m Zneck_ab (τ u) :=
    Filter.eventuallyEq_of_mem hNH hIn_eq
  have hProd_eq : ∀ y ∈ Ioo (Lf (τ u)) (Rf (τ u)),
      S06.Prop01.modulationProduct phys u y =
        S04.Prop02ForcingCoordinates.signedForcing deltaZero two_lt_deltaZero
            (AppF.Lemma05BootstrapModulation.forcingInput E m Zneck_ab (τ u)) y *
          deriv (S_ab (τ u)) y := by
    intro y hy
    have hy_nh : Ioo (Lf (τ u)) (Rf (τ u)) ∈ 𝓝 y := Ioo_mem_nhds hy.1 hy.2
    have hS_ev : S_inv (τ u) =ᶠ[𝓝 y] S_ab (τ u) := Filter.eventuallyEq_of_mem hy_nh hS_eq
    have hDerivS : phys.slope u y = deriv (S_ab (τ u)) y := hS_ev.deriv_eq
    have hDslope : dslope (S04.Prop02ForcingCoordinates.chartForcingInput phys u) 0 y =
        dslope (AppF.Lemma05BootstrapModulation.forcingInput E m Zneck_ab (τ u)) 0 y := by
      by_cases hy0 : y = 0
      · subst hy0
        rw [dslope_same, dslope_same]
        exact hIn_ev.deriv_eq
      · rw [dslope_of_ne _ hy0, dslope_of_ne _ hy0, slope_def_field, slope_def_field,
          hIn_eq y hy, hIn_eq 0 h0_mem]
    change S04.Prop02ForcingCoordinates.forcingFactor deltaZero two_lt_deltaZero y *
        dslope (S04.Prop02ForcingCoordinates.chartForcingInput phys u) 0 y * phys.slope u y = _
    rw [hDslope, hDerivS]
    rfl
  have hProd_ev : S06.Prop01.modulationProduct phys u =ᶠ[𝓝 (0 : ℝ)] fun y =>
      S04.Prop02ForcingCoordinates.signedForcing deltaZero two_lt_deltaZero
          (AppF.Lemma05BootstrapModulation.forcingInput E m Zneck_ab (τ u)) y *
        deriv (S_ab (τ u)) y :=
    Filter.eventuallyEq_of_mem hNH hProd_eq
  refine ⟨?_, ?_, fun _ _ => rfl⟩
  · simpa only [phys, physicalChart, AppF.Lemma05BootstrapModulation.modulationZero] using
      (hProd_eq 0 h0_mem).symm
  · simpa only [phys, physicalChart, AppF.Lemma05BootstrapModulation.modulationOne] using
      hProd_ev.deriv_eq.symm

/-- On `[0, σ]`, the collar domain `phys.domain u` always contains `[-1, 1]`, because
`H t a ≥ c`, `H t b' ≥ c`, `m t ≤ m 0`, and `phys.Lh ≥ exp (a₀ + 1) ≥ 1`. -/
theorem physicalChart_core_in_domain {L₁ ε tb S_per a b' r c CF : ℝ}
    (hL₁ : 0 < L₁) (hε : 0 < ε) (htb : 0 ≤ tb)
    (hS_pos : 0 < S_per) (hb_gap : b' - a < S_per / 4)
    {T : WithTop ℝ} {h : ℝ → AddCircle (L₁ / ε) → ℝ} {u' : ℝ → Velocity (L₁ / ε)}
    {π : ℝ → Pressure (L₁ / ε)} {Z : ℝ → ℝ → ℝ}
    (htb_life : tb ∈ lifespan T) (center : ℝ → ℝ)
    (hmC_life : ContinuousOn (minimumHeight h Z center) (lifespan T))
    (hmPos_life : ∀ t ∈ lifespan T, 0 < minimumHeight h Z center t)
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t))
    (hPos : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, 0 < labelHeight h Z t s)
    (hReg : RegularNeck (Icc 0 tb) (labelHeight h Z) center a b')
    (hExt_lower : ∀ t ∈ Icc 0 tb, ∀ s ∈ Icc (a - S_per / 4) (a - S_per / 4 + S_per) \ Icc a b',
      c ≤ labelHeight h Z t s)
    (hm_anti : AntitoneOn (minimumHeight h Z center) (Icc 0 tb))
    (hm0_lt_c : minimumHeight h Z center 0 < c)
    (hLh_ge : 1 ≤ heightCoordinate deltaZero (c / minimumHeight h Z center 0)) :
    let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
    let σ := TerminalMass.logarithmicTime (minimumHeight h Z center) tb
    ∀ u ∈ Icc 0 σ, Icc (-1 : ℝ) 1 ⊆ phys.domain u := by
  have : Fact (0 < L₁ / ε) := ⟨div_pos hL₁ hε⟩
  let H := labelHeight h Z
  let m := minimumHeight h Z center
  let ℓ := curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center m
  let τ := inverseMinimumClock T m
  let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
  have hClock := inverseMinimumClock_deriv_on_prefix htb_life hmC_life hmPos_life
  dsimp only
  intro u hu
  have ht : τ u ∈ Icc 0 tb := hClock.2.2.2.2.1 hu
  have h0 : (0 : ℝ) ∈ Icc 0 tb := ⟨le_rfl, htb⟩
  have hm0_pos : 0 < m 0 := hmPos_life 0 ⟨le_rfl, (WithTop.coe_le_coe.mpr htb).trans_lt htb_life.2⟩
  have hmt_pos : 0 < m (τ u) := hmPos_life (τ u) ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt htb_life.2⟩
  have hmt_le : m (τ u) ≤ m 0 := hm_anti h0 ht ht.1
  have hH_cont : Continuous (H (τ u)) := (hH_jets.slices ⟨τ u, ht⟩).continuous
  have hc_le_a : c ≤ H (τ u) a := by
    have hSeq : Tendsto (fun n : ℕ => a - (S_per / 8) / (n + 1 : ℝ)) atTop (𝓝 a) := by
      have hNat : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h0_lim : Tendsto (fun n : ℕ => (S_per / 8) / (n + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hNat
      simpa using tendsto_const_nhds.sub h0_lim
    have hEv : ∀ n : ℕ, c ≤ H (τ u) (a - (S_per / 8) / (n + 1 : ℝ)) := fun n => by
      have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hStep_pos : 0 < (S_per / 8) / (n + 1 : ℝ) := div_pos (by linarith only [hS_pos]) hn
      have hStep_le : (S_per / 8) / (n + 1 : ℝ) ≤ S_per / 8 :=
        div_le_self (by linarith only [hS_pos]) hn1
      refine hExt_lower (τ u) ht _ ⟨⟨by linarith only [hStep_le, hS_pos], ?_⟩,
        fun hmem => by linarith only [hmem.1, hStep_pos]⟩
      linarith only [hS_pos, hStep_pos]
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (hH_cont.continuousAt.tendsto.comp hSeq)
      (Eventually.of_forall hEv)
  have hc_le_b : c ≤ H (τ u) b' := by
    have hSeq : Tendsto (fun n : ℕ => b' + (S_per / 8) / (n + 1 : ℝ)) atTop (𝓝 b') := by
      have hNat : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h0_lim : Tendsto (fun n : ℕ => (S_per / 8) / (n + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hNat
      simpa using tendsto_const_nhds.add h0_lim
    have hEv : ∀ n : ℕ, c ≤ H (τ u) (b' + (S_per / 8) / (n + 1 : ℝ)) := fun n => by
      have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hStep_pos : 0 < (S_per / 8) / (n + 1 : ℝ) := div_pos (by linarith only [hS_pos]) hn
      have hStep_le : (S_per / 8) / (n + 1 : ℝ) ≤ S_per / 8 :=
        div_le_self (by linarith only [hS_pos]) hn1
      refine hExt_lower (τ u) ht _ ⟨⟨?_, ?_⟩, fun hmem => by linarith only [hmem.2, hStep_pos]⟩
      · linarith only [hReg.interior (τ u) ht |>.1, hReg.interior (τ u) ht |>.2, hStep_pos, hS_pos]
      · linarith only [hb_gap, hStep_le, hS_pos]
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (hH_cont.continuousAt.tendsto.comp hSeq)
      (Eventually.of_forall hEv)
  have hRatio0 : 1 ≤ c / m 0 := (one_le_div hm0_pos).2 hm0_lt_c.le
  have hRatio_a : c / m 0 ≤ H (τ u) a / m (τ u) :=
    div_le_div₀ (hPos (τ u) ht a).le hc_le_a hmt_pos hmt_le
  have hRatio_b : c / m 0 ≤ H (τ u) b' / m (τ u) :=
    div_le_div₀ (hPos (τ u) ht b').le hc_le_b hmt_pos hmt_le
  have hMono := heightCoordinate_monoOn two_lt_deltaZero
  have hLeft_eq : phys.left u = -heightCoordinate deltaZero (H (τ u) a / m (τ u)) := by
    change AppF.Lemma05BootstrapNeck.signedLeft deltaZero H center m a (τ u) = _
    simp only [AppF.Lemma05BootstrapNeck.signedLeft, AppF.Lemma05BootstrapNeck.signedForward,
      AppF.Lemma06ChartLimit.signedChart]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (hReg.interior (τ u) ht).1)]
  have hRight_eq : phys.right u = heightCoordinate deltaZero (H (τ u) b' / m (τ u)) := by
    change AppF.Lemma05BootstrapNeck.signedRight deltaZero H center m b' (τ u) = _
    simp only [AppF.Lemma05BootstrapNeck.signedRight, AppF.Lemma05BootstrapNeck.signedForward,
      AppF.Lemma06ChartLimit.signedChart]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt_of_gt (hReg.interior (τ u) ht).2))]
  have hL_le : phys.left u ≤ -1 := by
    rw [hLeft_eq]
    have := hMono hRatio0 (hRatio0.trans hRatio_a) hRatio_a
    linarith only [hLh_ge, this]
  have hR_ge : 1 ≤ phys.right u := by
    rw [hRight_eq]
    have := hMono hRatio0 (hRatio0.trans hRatio_b) hRatio_b
    linarith only [hLh_ge, this]
  exact fun y hy => ⟨hL_le.trans hy.1, hy.2.trans hR_ge⟩

/-- Translates `AppF.Lemma04Statement.ClosureEstimates`, `whole_period_jets_and_pair`,
and `scale_ratio_lower_on_prefix` into `S06.Prop01.Hypotheses phys u B_s06 (1 / 2) (1 / 4) 4`. -/
theorem s06Hypotheses_of_closure {L₁ ε tb S_per a b' r c CF C₅ CR0 ΨR Cσ cLowEff K_pair B_s06 : ℝ}
    (hL₁ : 0 < L₁) (hε : 0 < ε) (htb : 0 ≤ tb) (hc : 0 < c)
    (hS_pos : 0 < S_per) (hb_gap : b' - a < S_per / 4) (hr : 0 < r) (hrS : r < S_per / 8)
    (hC₅ : 0 ≤ C₅) (hCR0 : 0 ≤ CR0) (hΨR : 0 ≤ ΨR) (hCσ : 0 ≤ Cσ) (hcLow : 0 < cLowEff) (hK : 0 ≤ K_pair)
    (hB_forc : 3 * CR0 * (Cσ / cLowEff) ^ 2 ≤ B_s06)
    (hB_rem : ΨR * max 1 (Cσ / cLowEff *
      (profile deltaZero two_lt_deltaZero 1) ^ AppF.Lemma04Statement.omega) ^ (4 + 1 / 2 : ℝ) ≤ B_s06)
    (hB_pt : Prop01Conversion.shapePointwiseBound (profile deltaZero two_lt_deltaZero 1)
      (C₅ * (Cσ / cLowEff) * (profile deltaZero two_lt_deltaZero 1) ^ AppF.Lemma04Statement.omega) ≤ B_s06)
    (hHold_unif : ∀ {K : Set ℝ} {X : ℝ → ℝ},
      Convex ℝ K → K ⊆ Icc (-1) 1 → ContDiff ℝ 4 X →
      (∀ ζ ∈ K, 1 ≤ X ζ) →
      (∀ j ≤ 4, ∀ ζ ∈ K, |iteratedDeriv j X ζ| ≤
        Prop01Conversion.shapePointwiseBound (profile deltaZero two_lt_deltaZero 1)
          (C₅ * (Cσ / cLowEff) * (profile deltaZero two_lt_deltaZero 1) ^ AppF.Lemma04Statement.omega)) →
      (∀ ζ ∈ K, |AppF.Lemma02NeckAlgebra.jetPolynomial 4 (X ζ)
        (fun i => iteratedDeriv (i.val + 1) X ζ)| ≤
        (C₅ * (Cσ / cLowEff) * (profile deltaZero two_lt_deltaZero 1) ^ AppF.Lemma04Statement.omega) ^ 4) →
      (∀ x ∈ K, ∀ y ∈ K,
        |AppF.Lemma02NeckAlgebra.jetPolynomial 4 (X y) (fun i => iteratedDeriv (i.val + 1) X y) -
          AppF.Lemma02NeckAlgebra.jetPolynomial 4 (X x) (fun i => iteratedDeriv (i.val + 1) X x)| ≤
          (2 * K_pair * cLowEff⁻¹ ^ (4 + 1 / 2 : ℝ) *
            (profile deltaZero two_lt_deltaZero 1) ^ Prop01Bootstrap.pairExponent) * |y - x| ^ (1 / 2 : ℝ)) →
      ∀ x ∈ K, ∀ y ∈ K, |iteratedDeriv 4 X y - iteratedDeriv 4 X x| ≤ B_s06 * |y - x| ^ (1 / 2 : ℝ))
    {T : WithTop ℝ} {h : ℝ → AddCircle (L₁ / ε) → ℝ} {u' : ℝ → Velocity (L₁ / ε)}
    {π : ℝ → Pressure (L₁ / ε)} {A_red Z : ℝ → ℝ → ℝ}
    (hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u' π A_red Z)
    (hFixed : AppF.Lemma05BootstrapFields.FixedCylinderData (lifespan T) h u' π)
    (htb_life : tb ∈ lifespan T) (hS : S_per = volumePeriod h 0)
    (center : ℝ → ℝ)
    (hmC_life : ContinuousOn (minimumHeight h Z center) (lifespan T))
    (hmPos_life : ∀ t ∈ lifespan T, 0 < minimumHeight h Z center t)
    (hm_eq : ∀ t ∈ Icc 0 tb, minimumHeight h Z center t = labelHeight h Z t (center t))
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t))
    (hE_jets : AppF.JointSpatialJets 8 (fun t : Icc (0 : ℝ) tb => labelError 1 1 h u' π Z t))
    (hR_jets : AppF.JointSpatialJets 8 (fun t : Icc (0 : ℝ) tb => labelRemainder h u' π Z t))
    (hPos : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, 0 < labelHeight h Z t s)
    (hMin : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t s)
    (hReg : RegularNeck (Icc 0 tb) (labelHeight h Z) center a b')
    (hReg_col : RegularNeck (Icc 0 tb) (labelHeight h Z) center (a - r) (b' + r))
    (hSlope_bd : ∀ t ∈ Icc 0 tb, ∀ y ∈ Icc
      (AppF.Lemma05BootstrapNeck.signedLeft deltaZero (labelHeight h Z) center
        (minimumHeight h Z center) a t)
      (AppF.Lemma05BootstrapNeck.signedRight deltaZero (labelHeight h Z) center
        (minimumHeight h Z center) b' t),
      1 / 4 ≤ deriv (AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero (labelHeight h Z) center
        (minimumHeight h Z center)
        (curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center (minimumHeight h Z center))
        (a - r) (b' + r) t) y ∧
      deriv (AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero (labelHeight h Z) center
        (minimumHeight h Z center)
        (curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center (minimumHeight h Z center))
        (a - r) (b' + r) t) y ≤ 4)
    (hExt_lower : ∀ t ∈ Icc 0 tb, ∀ s ∈ Icc (a - S_per / 4) (a - S_per / 4 + S_per) \ Icc a b',
      c ≤ labelHeight h Z t s)
    (hCore_dom : ∀ u ∈ Icc 0 (TerminalMass.logarithmicTime (minimumHeight h Z center) tb),
      Icc (-1 : ℝ) 1 ⊆ (physicalChart T h u' π Z center S_per a b' r c ε CF).domain u)
    (hTens_bd : ∀ t ∈ Icc 0 tb,
      (∀ s : ℝ, 0 < tension 1 1 h u' π t / labelHeight h Z t s ∧
        tension 1 1 h u' π t / labelHeight h Z t s < 3 / 2) ∧
      tension 1 1 h u' π t / minimumHeight h Z center t ∈ Icc 1 2)
    (hClos : ∀ t ∈ Icc 0 tb,
      AppF.Lemma04Statement.ClosureEstimates C₅ CR0 ΨR Cσ ε (tension 1 1 h u' π t)
        (labelHeight h Z t) (labelError 1 1 h u' π Z t) (labelRemainder h u' π Z t)
        (fun j => labelJet h Z t j))
    (hPair_bd : ∀ t ∈ Icc 0 tb, ∀ x y : ℝ,
      |labelJet h Z t 4 x - labelJet h Z t 4 y| ≤
        2 * K_pair * AppE.Lemma01PairQuotient.pairScale ε (9 / 2)
          Prop01Bootstrap.pairExponent (1 / 2) (labelHeight h Z t x) (labelHeight h Z t y)
          (dist (x : AddCircle S_per) (y : AddCircle S_per)))
    (hNeck_le_one : ∀ u ∈ Icc 0 (TerminalMass.logarithmicTime (minimumHeight h Z center) tb),
      neckParameter (physicalChart T h u' π Z center S_per a b' r c ε CF) u ≤ 1)
    (hScaleLow : ∀ u ∈ Icc 0 (TerminalMass.logarithmicTime (minimumHeight h Z center) tb),
      cLowEff * ε ≤
        (physicalChart T h u' π Z center S_per a b' r c ε CF).m u ^ deltaZero /
          (physicalChart T h u' π Z center S_per a b' r c ε CF).l u) :
    let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
    let σ := TerminalMass.logarithmicTime (minimumHeight h Z center) tb
    ∀ u ∈ Icc 0 σ, S06.Prop01.Hypotheses phys u B_s06 (1 / 2) (1 / 4) 4 := by
  have : Fact (0 < L₁ / ε) := ⟨div_pos hL₁ hε⟩
  let H := labelHeight h Z
  let E := labelError 1 1 h u' π Z
  let m := minimumHeight h Z center
  let ℓ := curvatureLength deltaZero two_lt_deltaZero H center m
  let τ := inverseMinimumClock T m
  let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
  have hCol := collar_neck_identities htb hS_pos hb_gap hr hrS hH_jets hPos hMin hm_eq hReg hReg_col
  have hClock := inverseMinimumClock_deriv_on_prefix htb_life hmC_life hmPos_life
  have hEdges := physicalChart_range_and_edges (u' := u') (π := π) (c := c) (CF := CF)
    hL₁ hε htb hS_pos hb_gap hr hrS htb_life center hmC_life hmPos_life hm_eq hH_jets
    hPos hMin hReg hReg_col
  have hPeriod := physicalChart_period_relations (a := a) (b' := b') (r := r) (c := c) (CF := CF)
    hL₁ hε htb hS_pos hRed hFixed htb_life hS center hmC_life hmPos_life hH_jets hE_jets hPos
  have hMod := modulation_identities_physicalChart (u' := u') (π := π) (c := c) (CF := CF)
    htb hS_pos hb_gap hr hrS htb_life
    center hmC_life hmPos_life hm_eq hH_jets hPos hMin hReg hReg_col
  let M_X := profile deltaZero two_lt_deltaZero 1
  have hMX : 1 ≤ M_X := by
    simpa only [profile_zero] using profile_le_of_abs_le two_lt_deltaZero (by norm_num : |(0 : ℝ)| ≤ |(1 : ℝ)|)
  let C_a := C₅ * (Cσ / cLowEff) * M_X ^ AppF.Lemma04Statement.omega
  have hCa : 0 ≤ C_a :=
    mul_nonneg (mul_nonneg hC₅ (div_nonneg hCσ hcLow.le))
      (Real.rpow_nonneg (zero_le_one.trans hMX) _)
  dsimp only
  intro u hu
  have ht : τ u ∈ Icc 0 tb := hClock.2.2.2.2.1 hu
  have ht_life : τ u ∈ lifespan T := ⟨ht.1, (WithTop.coe_le_coe.mpr ht.2).trans_lt htb_life.2⟩
  have hm_pos : 0 < phys.m u := (hCol.2.2.2.1 (τ u) ht).1
  have hl_pos : 0 < phys.l u := (hCol.2.2.2.1 (τ u) ht).2
  have hNeck_in_per : phys.neck ⊆ phys.periodSet := by
    intro s hs
    dsimp only [Chart.neck, Chart.periodSet, phys, physicalChart] at hs ⊢
    exact ⟨by linarith only [hs.1, hS_pos], by linarith only [hs.2, hb_gap, hS_pos]⟩
  have hRelForc : ∀ y ∈ phys.domain u,
      |phys.E u (phys.coordinate u y) / phys.H u (phys.coordinate u y)| ≤
        B_s06 * neckParameter phys u ^ 2 *
          profile deltaZero two_lt_deltaZero y ^ (2 * (3 - deltaZero)) := by
    intro y hy
    have hProf_eq : H (τ u) (phys.coordinate u y) / phys.m u = profile deltaZero two_lt_deltaZero y :=
      (hCol.2.2.2.2.2.2.2.2.2.1 (τ u) ht y hy).2.2.2.2
    have hH_eq : H (τ u) (phys.coordinate u y) = phys.m u * profile deltaZero two_lt_deltaZero y := by
      have hm0 : phys.m u ≠ 0 := hm_pos.ne'
      field_simp [hm0] at hProf_eq ⊢
      exact hProf_eq
    have hProf_ge : 1 ≤ profile deltaZero two_lt_deltaZero y := by
      have h0y : |(0 : ℝ)| ≤ |y| := by rw [abs_zero]; exact abs_nonneg y
      simpa only [profile_zero] using profile_le_of_abs_le two_lt_deltaZero h0y
    have hLS := localScale_le_of_scale_ratio hCσ hm_pos hl_pos hcLow hProf_ge (hScaleLow u hu)
    have hLS_nn : 0 ≤ AppF.Lemma04Statement.localScale Cσ ε (H (τ u) (phys.coordinate u y)) := by
      change 0 ≤ Cσ * ε * min 1 (H (τ u) (phys.coordinate u y)) ^ AppF.Lemma04Statement.omega
      exact mul_nonneg (mul_nonneg hCσ hε.le)
        (Real.rpow_nonneg (le_min zero_le_one (hPos (τ u) ht _).le) _)
    have hPoint := ((hClos (τ u) ht).2.1 (phys.coordinate u y)).1
    have hSup_le : sSup (Set.range fun s' => |tension 1 1 h u' π (τ u) / H (τ u) s'|) ≤ 3 / 2 := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨s', rfl⟩
      exact (abs_of_pos ((hTens_bd (τ u) ht).1 s').1).le.trans ((hTens_bd (τ u) ht).1 s').2.le
    have hSup_nn : 0 ≤ sSup (Set.range fun s' => |tension 1 1 h u' π (τ u) / H (τ u) s'|) :=
      le_csSup_of_le
        ⟨3 / 2, fun _ ⟨s', hs'⟩ => hs' ▸ (abs_of_pos ((hTens_bd (τ u) ht).1 s').1).le.trans
          ((hTens_bd (τ u) ht).1 s').2.le⟩
        ⟨0, rfl⟩ (abs_nonneg _)
    have hPow_eq : (profile deltaZero two_lt_deltaZero y ^ AppF.Lemma04Statement.omega) ^ 2 =
        profile deltaZero two_lt_deltaZero y ^ (2 * (3 - deltaZero)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hProf_ge)]
      congr 1
      change (3 - deltaZero) * (2 : ℝ) = 2 * (3 - deltaZero)
      ring
    have hSq_le : AppF.Lemma04Statement.localScale Cσ ε (H (τ u) (phys.coordinate u y)) ^ 2 ≤
        (Cσ / cLowEff) ^ 2 * neckParameter phys u ^ 2 *
          profile deltaZero two_lt_deltaZero y ^ (2 * (3 - deltaZero)) := by
      calc AppF.Lemma04Statement.localScale Cσ ε (H (τ u) (phys.coordinate u y)) ^ 2
          = AppF.Lemma04Statement.localScale Cσ ε (phys.m u * profile deltaZero two_lt_deltaZero y) ^ 2 := by
              rw [hH_eq]
        _ ≤ (Cσ / cLowEff * (neckParameter phys u *
              profile deltaZero two_lt_deltaZero y ^ AppF.Lemma04Statement.omega)) ^ 2 :=
            pow_le_pow_left₀ (by rw [← hH_eq]; exact hLS_nn) hLS 2
        _ = (Cσ / cLowEff) ^ 2 * neckParameter phys u ^ 2 *
              (profile deltaZero two_lt_deltaZero y ^ AppF.Lemma04Statement.omega) ^ 2 := by ring
        _ = (Cσ / cLowEff) ^ 2 * neckParameter phys u ^ 2 *
              profile deltaZero two_lt_deltaZero y ^ (2 * (3 - deltaZero)) := by rw [hPow_eq]
    calc |phys.E u (phys.coordinate u y) / phys.H u (phys.coordinate u y)|
        = |E (τ u) (phys.coordinate u y) / H (τ u) (phys.coordinate u y)| := rfl
      _ ≤ CR0 * (1 + sSup (Set.range fun s' => |tension 1 1 h u' π (τ u) / H (τ u) s'|)) *
            AppF.Lemma04Statement.localScale Cσ ε (H (τ u) (phys.coordinate u y)) ^ 2 := hPoint
      _ ≤ CR0 * 3 * ((Cσ / cLowEff) ^ 2 * neckParameter phys u ^ 2 *
            profile deltaZero two_lt_deltaZero y ^ (2 * (3 - deltaZero))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hSup_le]) hCR0)
            hSq_le (sq_nonneg _) (mul_nonneg hCR0 (by linarith only [hSup_nn]))
      _ = (3 * CR0 * (Cσ / cLowEff) ^ 2) * neckParameter phys u ^ 2 *
            profile deltaZero two_lt_deltaZero y ^ (2 * (3 - deltaZero)) := by ring
      _ ≤ B_s06 * neckParameter phys u ^ 2 *
            profile deltaZero two_lt_deltaZero y ^ (2 * (3 - deltaZero)) := by
          gcongr
  have hFix : S06.Prop01.FixedHypotheses phys u B_s06 (1 / 4) 4 :=
    { mass_pos := hm_pos
      scale_pos := hl_pos
      period_pos := hS_pos
      exterior_height_pos := hc
      core_in_domain := hCore_dom u hu
      centre_value := (hCol.2.2.2.2.2.2.2.2.2.2 (τ u) ht).1
      centre_slope := (hCol.2.2.2.2.2.2.2.2.2.2 (τ u) ht).2
      chart_derivative := fun y hy =>
        (((hCol.2.2.2.2.2.2.2.2.2.1 (τ u) ht y hy).2.1.differentiableAt (by norm_num)).hasDerivAt)
      chart_slope := fun y hy => hSlope_bd (τ u) ht y hy
      chart_range := hEdges.1 u hu
      neck_in_period := hNeck_in_per
      chart_height := fun y hy => (hCol.2.2.2.2.2.2.2.2.2.1 (τ u) ht y hy).2.2.2.2
      min_tension := (hTens_bd (τ u) ht).2
      height_continuous := (hPeriod.2 u hu).1.continuousOn
      error_continuous := (hPeriod.2 u hu).2.1.continuousOn
      height_pos := fun s _ => hPos (τ u) ht s
      exterior_height := fun s hs => hExt_lower (τ u) ht s hs
      relative_forcing := hRelForc
      modulation_value := (hMod u hu).1
      modulation_slope := (hMod u hu).2.1
      modulation_remainder := (hMod u hu).2.2 }
  -- Local `ContDiff` and core-interval identification on `K := S06.Prop01.positionCore phys u 4`
  let K : Set ℝ := S06.Prop01.positionCore phys u 4
  let X : ℝ → ℝ := S06.Prop01.normalizedPositionProfile phys u
  have hCore_sub_dom : Icc (-1 / 4 : ℝ) (1 / 4) ⊆ phys.domain u :=
    (Icc_subset_Icc (by norm_num) (by norm_num)).trans (hCore_dom u hu)
  have hS_deriv : ∀ y ∈ Icc (-1 / 4 : ℝ) (1 / 4), HasDerivAt (phys.S u) (phys.slope u y) y :=
    fun y hy => hFix.chart_derivative y (hCore_sub_dom hy)
  have hS_cont : ContinuousOn (phys.S u) (Icc (-1 / 4 : ℝ) (1 / 4)) :=
    fun y hy => (hS_deriv y hy).continuousAt.continuousWithinAt
  have hS_strict : StrictMonoOn (phys.S u) (Icc (-1 / 4 : ℝ) (1 / 4)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hS_cont fun y hy => ?_
    rw [interior_Icc] at hy
    have hy' : y ∈ Icc (-1 / 4 : ℝ) (1 / 4) := Ioo_subset_Icc_self hy
    rw [(hS_deriv y hy').deriv]
    exact lt_of_lt_of_le (by norm_num) (hFix.chart_slope y (hCore_sub_dom hy')).1
  have hK_eq : K = Icc (phys.S u (-1 / 4)) (phys.S u (1 / 4)) := by
    refine Subset.antisymm ?_ ?_
    · rintro ζ ⟨y, hy, rfl⟩
      have hy' : y ∈ Icc (-1 / 4 : ℝ) (1 / 4) := by
        dsimp only [S06.Prop01.localCore] at hy
        norm_num at hy ⊢
        exact hy
      exact ⟨hS_strict.monotoneOn ⟨by norm_num, by norm_num⟩ hy' hy'.1,
        hS_strict.monotoneOn hy' ⟨by norm_num, by norm_num⟩ hy'.2⟩
    · intro ζ hζ
      obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4) hS_cont hζ
      refine ⟨y, ?_, rfl⟩
      dsimp only [S06.Prop01.localCore]
      norm_num at hy ⊢
      exact hy
  have hK_lt : phys.S u (-1 / 4) < phys.S u (1 / 4) :=
    hS_strict ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hK_udiff : UniqueDiffOn ℝ K := by
    rw [hK_eq]
    exact uniqueDiffOn_Icc hK_lt
  have hK_conv : Convex ℝ K := by
    rw [hK_eq]
    exact convex_Icc _ _
  have hK_sub : K ⊆ Icc (-1 : ℝ) 1 := by
    rintro ζ ⟨y, hy, rfl⟩
    have hy' : y ∈ Icc (-1 / 4 : ℝ) (1 / 4) := by
      dsimp only [S06.Prop01.localCore] at hy
      norm_num at hy ⊢
      exact hy
    have hMV : |phys.S u y| ≤ 1 := by
      rcases lt_trichotomy y 0 with hy_lt | rfl | hy_gt
      · obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope (phys.S u) (phys.slope u) hy_lt
          (hS_cont.mono (Icc_subset_Icc hy'.1 (by norm_num)))
          fun z hz => hS_deriv z ⟨hy'.1.trans hz.1.le, hz.2.le.trans (by norm_num)⟩
        have hξ_mem : ξ ∈ Icc (-1 / 4 : ℝ) (1 / 4) := ⟨hy'.1.trans hξ.1.le, hξ.2.le.trans (by norm_num)⟩
        have hSlope := hFix.chart_slope ξ (hCore_sub_dom hξ_mem)
        have h0_sub : phys.S u 0 - phys.S u y = (0 - y) * phys.slope u ξ := by
          rw [hEq, mul_div_cancel₀ _ (sub_ne_zero.mpr hy_lt.ne')]
        rw [hFix.centre_value, zero_sub] at h0_sub
        have : phys.S u y = y * phys.slope u ξ := by linarith only [h0_sub]
        rw [this, abs_mul, abs_of_pos (lt_of_lt_of_le (by norm_num) hSlope.1)]
        have hy_abs : |y| ≤ 1 / 4 := abs_le.mpr ⟨by linarith only [hy'.1], by linarith only [hy'.2]⟩
        nlinarith [hy_abs, hSlope.2]
      · simp [hFix.centre_value]
      · obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope (phys.S u) (phys.slope u) hy_gt
          (hS_cont.mono (Icc_subset_Icc (by norm_num) hy'.2))
          fun z hz => hS_deriv z ⟨(by norm_num : (-1 / 4 : ℝ) ≤ 0).trans hz.1.le, hz.2.le.trans hy'.2⟩
        have hξ_mem : ξ ∈ Icc (-1 / 4 : ℝ) (1 / 4) := ⟨(by norm_num : (-1 / 4 : ℝ) ≤ 0).trans hξ.1.le, hξ.2.le.trans hy'.2⟩
        have hSlope := hFix.chart_slope ξ (hCore_sub_dom hξ_mem)
        have hSub : phys.S u y - phys.S u 0 = (y - 0) * phys.slope u ξ := by
          rw [hEq, mul_div_cancel₀ _ (sub_ne_zero.mpr hy_gt.ne')]
        rw [hFix.centre_value, sub_zero, sub_zero] at hSub
        rw [hSub, abs_mul, abs_of_pos (lt_of_lt_of_le (by norm_num) hSlope.1)]
        have hy_abs : |y| ≤ 1 / 4 := abs_le.mpr ⟨by linarith only [hy'.1], by linarith only [hy'.2]⟩
        nlinarith [hy_abs, hSlope.2]
    exact abs_le.mp hMV
  have hX_cd : ContDiff ℝ 4 X := by
    have hH_cd : ContDiff ℝ 4 (H (τ u)) := (hH_jets.slices ⟨τ u, ht⟩).of_le (by norm_num)
    exact (hH_cd.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const (phys.m u)
  have hX_bounds : ∀ ζ ∈ K, 1 ≤ X ζ ∧ X ζ ≤ M_X := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ Icc (-1 / 4 : ℝ) (1 / 4) := by
      dsimp only [S06.Prop01.localCore] at hy
      norm_num at hy ⊢
      exact hy
    have hProf : X (phys.S u y) = profile deltaZero two_lt_deltaZero y :=
      hFix.chart_height y (hCore_sub_dom hy')
    rw [hProf]
    refine ⟨?_, profile_le_of_abs_le two_lt_deltaZero ?_⟩
    · have h0y : |(0 : ℝ)| ≤ |y| := by rw [abs_zero]; exact abs_nonneg y
      simpa only [profile_zero] using profile_le_of_abs_le two_lt_deltaZero h0y
    · have hy_abs : |y| ≤ 1 / 4 := abs_le.mpr ⟨by linarith only [hy'.1], by linarith only [hy'.2]⟩
      linarith only [hy_abs, (by norm_num : |(1 : ℝ)| = 1)]
  let g := liftCircle (L₁ / ε) (h (τ u))
  have hg_cd : ContDiff ℝ 4 g := (hFixed.heightJets.slices ⟨τ u, ht_life⟩).of_le (by norm_num)
  have hLS_K : ∀ ζ ∈ K, AppF.Lemma04Statement.localScale Cσ ε (phys.H u (S06.Prop01.position phys u ζ)) ≤
      Cσ / cLowEff * (neckParameter phys u * X ζ ^ AppF.Lemma04Statement.omega) := by
    intro ζ hζ
    have hH_eq : phys.H u (S06.Prop01.position phys u ζ) = phys.m u * X ζ := by
      have hm0 : phys.m u ≠ 0 := hm_pos.ne'
      change phys.H u (phys.centre u + phys.l u * ζ) = phys.m u * (phys.H u (phys.centre u + phys.l u * ζ) / phys.m u)
      field_simp [hm0]
    rw [hH_eq]
    exact localScale_le_of_scale_ratio hCσ hm_pos hl_pos hcLow (hX_bounds ζ hζ).1 (hScaleLow u hu)
  have hPoly := Prop01Conversion.jetPolynomial_bounds_of_labelData
    (S := S_per) (K := K) (g := g) (Z := fun s => Z s (τ u)) (H := phys.H u) (X := X)
    (a := labelJet h Z (τ u)) (C₅ := C₅) (Cσ := Cσ) (ε := ε)
    (m := phys.m u) (l := phys.l u) (c := phys.centre u) (cLowEff := cLowEff) (M_X := M_X)
    (K_pair := K_pair) hX_cd hg_cd hm_pos hl_pos hε hcLow hMX hC₅ hCσ hK
    (fun ζ => div_pos (hPos (τ u) ht _) hm_pos)
    (fun s => hPos (τ u) ht s)
    hX_bounds
    (fun _ => rfl)
    (fun s => hRed.inverseAxial s (τ u) ht_life)
    (fun ζ => by
      have hm0 : phys.m u ≠ 0 := hm_pos.ne'
      change phys.H u (phys.centre u + phys.l u * ζ) = phys.m u * (phys.H u (phys.centre u + phys.l u * ζ) / phys.m u)
      field_simp [hm0])
    (fun _ _ _ => rfl)
    (hScaleLow u hu)
    hLS_K
    (hClos (τ u) ht).1
    (fun x y => by
      change |labelJet h Z (τ u) 4 x - labelJet h Z (τ u) 4 y| ≤
        2 * K_pair * AppE.Lemma01PairQuotient.pairScale ε (4 + 1 / 2)
          Prop01Bootstrap.pairExponent (1 / 2) (labelHeight h Z (τ u) x)
          (labelHeight h Z (τ u) y) (dist (x : AddCircle S_per) (y : AddCircle S_per))
      rw [show (4 + 1 / 2 : ℝ) = 9 / 2 by norm_num]
      exact hPair_bd (τ u) ht x y)
  have hPt_unif := (Prop01Conversion.uniform_shape_pointwise_of_jetPolynomial hMX hCa).2
    hX_bounds hPoly.1
  have hHold_K := hHold_unif hK_conv hK_sub hX_cd (fun ζ hζ => (hX_bounds ζ hζ).1)
    hPt_unif (hPoly.1 4 (by norm_num)) hPoly.2
  have hR_cd : ContDiff ℝ 4 (labelRemainder h u' π Z (τ u)) :=
    (hR_jets.slices ⟨τ u, ht⟩).of_le (by norm_num)
  have hRem_bd := Prop01Conversion.residual_bounds_of_remainderClosure
    (C := phys) (σ := u) (g := g) (Z := fun s => Z s (τ u)) (E := E (τ u))
    (R := labelRemainder h u' π Z (τ u)) (ΨR := ΨR) (Cσ := Cσ) (ε := ε)
    (cLowEff := cLowEff) (M_X := M_X) hK_udiff hm_pos hl_pos (hNeck_le_one u hu)
    hε.le hcLow hCσ hΨR hMX (hg_cd.of_le (by norm_num))
    ((hH_jets.slices ⟨τ u, ht⟩).of_le (by norm_num)) hR_cd
    (fun s => hPos (τ u) ht s) (fun _ => rfl) (fun s => hRed.inverseAxial s (τ u) ht_life)
    (fun _ => rfl) (fun s => by
      simp only [labelRemainder, g, phys, physicalChart, E, τ, iteratedDeriv_succ]; rfl)
    hX_bounds hLS_K (hClos (τ u) ht).2.2
  refine
    { toFixedHypotheses := hFix
      height_local_smooth := hX_cd.contDiffOn
      height_local_pointwise := fun j hj x hx => ?_
      height_local_increment := fun x hx y hy => ?_
      residual_derivative := hRem_bd.2.1
      residual_pointwise := fun j hj x hx => ?_ }
  · have hCd_j : ContDiffAt ℝ (j : ℕ∞) X x := hX_cd.contDiffAt.of_le (Nat.cast_le.mpr hj)
    rw [iteratedDerivWithin_eq_iteratedDeriv hK_udiff hCd_j hx]
    exact (hPt_unif j hj x hx).trans hB_pt
  · have hCd_4x : ContDiffAt ℝ 4 X x := hX_cd.contDiffAt
    have hCd_4y : ContDiffAt ℝ 4 X y := hX_cd.contDiffAt
    rw [iteratedDerivWithin_eq_iteratedDeriv hK_udiff hCd_4y hy,
      iteratedDerivWithin_eq_iteratedDeriv hK_udiff hCd_4x hx]
    exact hHold_K x hx y hy
  · have hPow_nn : 0 ≤ min 1 (neckParameter phys u) ^ min 4 (4 + 1 / 2 - (j : ℝ)) := by
      refine Real.rpow_nonneg (le_min zero_le_one ?_) _
      exact div_nonneg (pow_nonneg hm_pos.le 3) hl_pos.le
    exact (hRem_bd.2.2 j hj x hx).trans (mul_le_mul_of_nonneg_right hB_rem hPow_nn)

/-- Combines `BootstrapForcingPrefix.ForcingBounds` at `CF_min ≤ CF`, `chartHypotheses_physicalChart`,
and `BootstrapScalarImprovement.result` into `ChartHypotheses`, `ForcingBounds` at `CF`,
and `Prop01Bootstrap.ScalarImprovement` for `physicalFields` on `[0, tb]`. -/
theorem scalar_improvement_physicalFields {L₁ ε tb S_per a b' r c CF_min CF ηp ζc V xStar B K : ℝ}
    {T : WithTop ℝ} {h : ℝ → AddCircle (L₁ / ε) → ℝ} {u' : ℝ → Velocity (L₁ / ε)}
    {π : ℝ → Pressure (L₁ / ε)} {A_red Z : ℝ → ℝ → ℝ}
    (hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u' π A_red Z)
    (htb_life : tb ∈ lifespan T) (center : ℝ → ℝ)
    (hmC_life : ContinuousOn (minimumHeight h Z center) (lifespan T))
    (hmPos_life : ∀ t ∈ lifespan T, 0 < minimumHeight h Z center t)
    (hm_eq : ∀ t ∈ Icc 0 tb, minimumHeight h Z center t = labelHeight h Z t (center t))
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t))
    (hPos : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, 0 < labelHeight h Z t s)
    (hMin : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t s)
    (hReg : RegularNeck (Icc 0 tb) (labelHeight h Z) center a b')
    (htb : 0 ≤ tb) (hS_pos : 0 < S_per) (hb_gap : b' - a < S_per / 4) (hr : 0 < r) (hrS : r < S_per / 8)
    (hReg_col : RegularNeck (Icc 0 tb) (labelHeight h Z) center (a - r) (b' + r))
    (hε : 0 ≤ ε) (hCF_le : CF_min ≤ CF)
    (hEnd_lt : (physicalChart T h u' π Z center S_per a b' r c ε CF).endpointBudget parameters < 1)
    (hForcMin : ∀ u ∈ Icc 0 (TerminalMass.logarithmicTime (minimumHeight h Z center) tb),
      ForcingBounds (physicalChart T h u' π Z center S_per a b' r c ε CF) CF_min ε u)
    (hChartImp :
      let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
      let σ := TerminalMass.logarithmicTime (minimumHeight h Z center) tb
      (∀ u ∈ Icc 0 σ, |phys.M₀ u| + |phys.M₁ u| ≤ phys.εM * Real.exp (-parameters.κ * u)) →
      (∀ u ∈ Icc 0 σ, |phys.forceMoment u| / phys.l u ≤ phys.εI * Real.exp (-parameters.κI * u)) →
      (∀ u ∈ Icc 0 σ, ∀ y ∈ phys.domain u, |phys.W u y| ≤ phys.εW * Real.exp (-parameters.κ * u) *
        |y| * (min |y| 1) ^ parameters.α * (Real.sqrt (1 + y ^ 2)) ^ parameters.θ) →
      ChartHypotheses phys parameters (Icc 0 σ))
    (hScalarStep :
      let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
      let σ := TerminalMass.logarithmicTime (minimumHeight h Z center) tb
      (∀ t ∈ Icc 0 σ, ForcingBounds phys CF ε t) →
      ((∀ t ∈ Icc 0 σ, |phys.M₀ t| + |phys.M₁ t| ≤ phys.εM * Real.exp (-(2 * gammaC) * t)) →
       (∀ t ∈ Icc 0 σ, |phys.forceMoment t| / phys.l t ≤ phys.εI * Real.exp (-gammaC * t)) →
       (∀ t ∈ Icc 0 σ, ∀ y ∈ phys.domain t,
         |phys.W t y| ≤ phys.εW * Real.exp (-(2 * gammaC) * t) *
           |y| * min |y| 1 ^ (1 / 2 : ℝ) * labelBracket y ^ thetaW) →
       ChartHypotheses phys parameters (Icc 0 σ)) →
      (∀ t ∈ Icc 0 σ, |phys.tension t| ≤ ((1 + gain) / 2) * ηp * Real.exp (-weight * t)) ∧
        (∀ t ∈ Icc 0 σ, |phys.M₀ t| + |phys.M₁ t| ≤ phys.εM * Real.exp (-(2 * gammaC) * t)) ∧
        (∀ t ∈ Icc 0 σ, ∫ r in 0..t, |phys.M₁ r| ≤
          (1 - Real.exp (-(2 * gammaC) * t)) * (phys.εM / (2 * gammaC))) ∧
        (∀ t ∈ Icc 0 σ, signedRadius phys t ≤
          Real.exp (phys.endpointBudget parameters - 1) *
            (Real.exp (responseRate deltaZero * t + 3 * deltaZero / 20 + 1) * phys.Lb))) :
    let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
    let σ := TerminalMass.logarithmicTime (minimumHeight h Z center) tb
    let P := targets ηp phys.εM phys.Lb ζc V xStar ε B K
    let C := physicalFields hRed P two_lt_deltaZero a b' center
    ChartHypotheses phys parameters (Icc 0 σ) ∧
      (∀ u ∈ Icc 0 σ, ForcingBounds phys CF ε u) ∧
      (∀ t ∈ Icc 0 tb, ScalarImprovement P C.toFields C.M₀ C.physicalM₁ t) := by
  let m := minimumHeight h Z center
  let ℓ := curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center m
  let τ := inverseMinimumClock T m
  let σ := TerminalMass.logarithmicTime m tb
  let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
  let P := targets ηp phys.εM phys.Lb ζc V xStar ε B K
  let C := physicalFields hRed P two_lt_deltaZero a b' center
  have hCol := collar_neck_identities htb hS_pos hb_gap hr hrS hH_jets hPos hMin hm_eq hReg hReg_col
  have hClock := inverseMinimumClock_deriv_on_prefix htb_life hmC_life hmPos_life
  have hNeck0_nn : 0 ≤ neckParameter phys 0 := by
    have ht0 : τ 0 ∈ Icc 0 tb := hClock.2.2.2.2.1 ⟨le_rfl, hClock.1⟩
    have hm0 := (hCol.2.2.2.1 (τ 0) ht0).1
    have hl0 := (hCol.2.2.2.1 (τ 0) ht0).2
    exact div_nonneg (pow_nonneg hm0.le 3) hl0.le
  have hForc : ∀ u ∈ Icc 0 σ, ForcingBounds phys CF ε u :=
    fun u hu => BootstrapForcingBudgetMonotone.forcingBounds_mono hCF_le hε hNeck0_nn (hForcMin u hu)
  have hτ0 : τ 0 = 0 := hClock.2.2.2.2.2.2.2.1
  have hNeck0_eq : CF * neckParameter phys 0 ^ 2 = phys.εM := by
    change CF * (m (τ 0) ^ 3 / ℓ (τ 0)) ^ 2 = CF * (m 0 ^ (3 : ℕ) / ℓ 0) ^ (2 : ℕ)
    rw [hτ0]
  have hNeck0_I : CF * ε * neckParameter phys 0 = phys.εI := by
    change CF * ε * (m (τ 0) ^ 3 / ℓ (τ 0)) = CF * ε * (m 0 ^ (3 : ℕ) / ℓ 0)
    rw [hτ0]
  have hChart : ChartHypotheses phys parameters (Icc 0 σ) := by
    refine hChartImp ?_ ?_ ?_
    · intro u hu
      simpa only [hNeck0_eq, parameters] using (hForc u hu).1
    · intro u hu
      simpa only [hNeck0_I, parameters] using (hForc u hu).2.2
    · intro u hu y hy
      have hεW : phys.εM = phys.εW := rfl
      simpa only [hNeck0_eq, hεW, parameters, thetaW, labelBracket] using (hForc u hu).2.1 y hy
  obtain ⟨hTens, hMod, hInt, hRad⟩ := hScalarStep hForc hChartImp
  refine ⟨hChart, hForc, fun t ht => ?_⟩
  let u := C.toFields.σ t
  have hu : u ∈ Icc 0 σ := hClock.2.2.2.1 ht
  have hτu : τ u = t := hClock.2.2.2.2.2.1 t ht
  have hp_eq : C.toFields.p t = phys.tension u := by
    change (tension 1 1 h u' π t - labelError 1 1 h u' π Z t (center t)) / m t - qOfDelta deltaZero =
      (tension 1 1 h u' π (τ u) - labelError 1 1 h u' π Z (τ u) (center (τ u))) / m (τ u) - qOfDelta deltaZero
    rw [hτu]
  have hM₀_eq : C.M₀ t = phys.M₀ u := by
    change AppF.Lemma05BootstrapModulation.modulationZero deltaZero two_lt_deltaZero
        (labelError 1 1 h u' π Z) m
        (AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero (labelHeight h Z) center m a b')
        (AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero (labelHeight h Z) center m
          (curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center m) a b') t =
      AppF.Lemma05BootstrapModulation.modulationZero deltaZero two_lt_deltaZero
        (labelError 1 1 h u' π Z) m
        (AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero (labelHeight h Z) center m a b')
        (AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero (labelHeight h Z) center m
          (curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center m) a b') (τ u)
    rw [hτu]
  have hM₁_eq : C.physicalM₁ t = phys.M₁ u := by
    change AppF.Lemma05BootstrapModulation.modulationOne deltaZero two_lt_deltaZero
        (labelError 1 1 h u' π Z) m
        (AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero (labelHeight h Z) center m a b')
        (AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero (labelHeight h Z) center m
          (curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center m) a b') t =
      AppF.Lemma05BootstrapModulation.modulationOne deltaZero two_lt_deltaZero
        (labelError 1 1 h u' π Z) m
        (AppF.Lemma05BootstrapNeck.rawNeckInverse deltaZero (labelHeight h Z) center m a b')
        (AppF.Lemma05BootstrapNeck.normalizedNeckInverse deltaZero (labelHeight h Z) center m
          (curvatureLength deltaZero two_lt_deltaZero (labelHeight h Z) center m) a b') (τ u)
    rw [hτu]
  have hΛ_eq : C.toFields.Λhat t = signedRadius phys u := by
    change max |AppF.Lemma05BootstrapNeck.signedLeft deltaZero (labelHeight h Z) center m a t|
        |AppF.Lemma05BootstrapNeck.signedRight deltaZero (labelHeight h Z) center m b' t| =
      max |AppF.Lemma05BootstrapNeck.signedLeft deltaZero (labelHeight h Z) center m a (τ u)|
        |AppF.Lemma05BootstrapNeck.signedRight deltaZero (labelHeight h Z) center m b' (τ u)|
    rw [hτu]
  have hEnd : endpointBudget P.εM P.Λbar = phys.endpointBudget parameters := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change |C.toFields.p t| ≤ theta * (ηp * Real.exp (-weight * u))
    rw [hp_eq, ← mul_assoc]
    exact hTens u hu
  · change ∫ r in (0 : ℝ)..u, |phys.M₁ r| ≤ (1 - Real.exp (-(2 * gammaC) * u)) * (phys.εM / (2 * gammaC))
    exact hInt u hu
  · rw [hEnd]
    exact hEnd_lt
  · change C.toFields.Λhat t ≤ Real.exp (endpointBudget P.εM P.Λbar - 1) *
        (Real.exp (responseRate deltaZero * u + 3 * deltaZero / 20 + 1) * phys.Lb)
    rw [hΛ_eq, hEnd]
    exact hRad u hu
  · change |C.M₀ t| + |C.physicalM₁ t| ≤ phys.εM * Real.exp (-(2 * gammaC) * u)
    rw [hM₀_eq, hM₁_eq]
    exact hMod u hu

end ScalarImprovementBridge

end DropFormation.Manuscript.S08.Prop01ChartBridge

