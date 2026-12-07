import DropFormation.Definitions.PinchOff
import DropFormation.Manuscript.AppF.Prop01InitialScalesOpen
import DropFormation.Manuscript.AppF.Prop01InitialCoordinateContinuity
import DropFormation.Manuscript.AppF.Lemma06ChartLimit
import Mathlib.Order.Interval.Set.OrderIso

/-!
# The moving initial volume-label neck

On the common neck class the label period, centre, and crossings depend
continuously on the data. This gives the strict closed-neck margin and
the jointly continuous jets of the height normalized at its minimum.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF

open Filter MeasureTheory Set
open Prop01Model
open scoped Topology

/-- A neck-class datum which is positive over the whole axial circle. -/
abbrev PositiveInitialNeckClass (L s c κ A a l r b B : ℝ) [Fact (0 < L)] :=
  {f : InitialNeckClass L s c κ A a l r b B //
    ∀ z : AddCircle L, 0 < f.val.continuousProfile z}

private theorem reparam_jointSpatialJets {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    {n : ℕ} {v : P → ℝ → ℝ} (hV : JointSpatialJets n v) {e : Q → P}
    (he : Continuous e) : JointSpatialJets n (fun q x => v (e q) x) :=
  ⟨fun q => hV.slices (e q), fun j hj =>
    (hV.joint j hj).comp ((he.comp continuous_fst).prodMk continuous_snd)⟩

namespace PositiveInitialNeckClass

variable {L s c κ A a l r b B : ℝ} [Fact (0 < L)]

/-- Forget the neck localization, retaining the positive Sobolev datum. -/
def toPositiveProfile (f : PositiveInitialNeckClass L s c κ A a l r b B) :
    PositiveInitialProfiles L s :=
  ⟨f.val.val, f.property⟩

private theorem continuous_toPositiveProfile :
    Continuous (toPositiveProfile :
      PositiveInitialNeckClass L s c κ A a l r b B → PositiveInitialProfiles L s) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The physical axial lift at the initial time. -/
def axialHeight (f : PositiveInitialNeckClass L s c κ A a l r b B) : ℝ → ℝ :=
  liftCircle L f.val.val.continuousProfile

/-- The exact volume of one axial period. -/
def volumePeriod (f : PositiveInitialNeckClass L s c κ A a l r b B) : ℝ :=
  initialLabelPeriod f.val.val.continuousProfile

theorem volumePeriod_pos (f : PositiveInitialNeckClass L s c κ A a l r b B) :
    0 < f.volumePeriod :=
  initialLabelPeriod_pos Fact.out _ f.property

/-- The volume-label order isomorphism anchored at physical position zero. -/
def labelIso (f : PositiveInitialNeckClass L s c κ A a l r b B) : ℝ ≃o ℝ :=
  initialLabelIso Fact.out f.val.val.continuousProfile f.property

/-- The same coordinate with period normalized to one. -/
def unitLabelIso (f : PositiveInitialNeckClass L s c κ A a l r b B) : ℝ ≃o ℝ :=
  sobolevNormalizedLabel f.toPositiveProfile

theorem labelIso_eq_period_mul_unit (f : PositiveInitialNeckClass L s c κ A a l r b B)
    (x : ℝ) : f.labelIso x = f.volumePeriod * f.unitLabelIso x := by
  have h := initialNormalizedLabelIso_apply Fact.out f.val.val.continuousProfile f.property x
  change f.unitLabelIso x = f.labelIso x / f.volumePeriod at h
  rw [h, ← mul_div_assoc, mul_div_cancel_left₀ _ f.volumePeriod_pos.ne']

/-- The height as a function of the physical volume label. -/
def labelHeight (f : PositiveInitialNeckClass L s c κ A a l r b B) : ℝ → ℝ :=
  f.axialHeight ∘ f.labelIso.symm

/-- The left endpoint, centre, and right endpoint in the physical volume label. -/
def labelLeft (f : PositiveInitialNeckClass L s c κ A a l r b B) : ℝ :=
  f.labelIso f.val.leftCrossing

def labelCentre (f : PositiveInitialNeckClass L s c κ A a l r b B) : ℝ :=
  f.labelIso f.val.minPoint

def labelRight (f : PositiveInitialNeckClass L s c κ A a l r b B) : ℝ :=
  f.labelIso f.val.rightCrossing

/-- The left endpoint, centre, and right endpoint in the unit-period label. -/
def unitLeft (f : PositiveInitialNeckClass L s c κ A a l r b B) : ℝ :=
  f.unitLabelIso f.val.leftCrossing

def unitCentre (f : PositiveInitialNeckClass L s c κ A a l r b B) : ℝ :=
  f.unitLabelIso f.val.minPoint

def unitRight (f : PositiveInitialNeckClass L s c κ A a l r b B) : ℝ :=
  f.unitLabelIso f.val.rightCrossing

theorem labelLeft_eq_period_mul_unit (f : PositiveInitialNeckClass L s c κ A a l r b B) :
    f.labelLeft = f.volumePeriod * f.unitLeft :=
  f.labelIso_eq_period_mul_unit _

theorem labelCentre_eq_period_mul_unit (f : PositiveInitialNeckClass L s c κ A a l r b B) :
    f.labelCentre = f.volumePeriod * f.unitCentre :=
  f.labelIso_eq_period_mul_unit _

theorem labelRight_eq_period_mul_unit (f : PositiveInitialNeckClass L s c κ A a l r b B) :
    f.labelRight = f.volumePeriod * f.unitRight :=
  f.labelIso_eq_period_mul_unit _

private theorem eleven_threshold (hs : 23 / 2 < s) : ((11 : ℕ) : ℝ) + 1 / 2 < s := by
  norm_num
  exact hs

theorem continuous_volumePeriod (hs : 23 / 2 < s) :
    Continuous (volumePeriod : PositiveInitialNeckClass L s c κ A a l r b B → ℝ) := by
  have hAx := reparam_jointSpatialJets (jointSpatialJets_sobolev (L := L) 11 (eleven_threshold hs))
    (continuous_subtype_val.comp continuous_subtype_val :
      Continuous (fun f : PositiveInitialNeckClass L s c κ A a l r b B => f.val.val))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (hAx.continuous.pow 2) 0 L

theorem continuous_unitCoordinate_at (hs : 23 / 2 < s)
    {x : PositiveInitialNeckClass L s c κ A a l r b B → ℝ} (hx : Continuous x) :
    Continuous (fun (f : PositiveInitialNeckClass L s c κ A a l r b B) =>
      f.unitLabelIso (x f)) := by
  have hLabel : Continuous (fun p : PositiveInitialProfiles L s × ℝ =>
      sobolevNormalizedLabel p.1 p.2) :=
    (jointSpatialJets_sobolevNormalizedLabel (L := L) 11 (eleven_threshold hs)).continuous
  have hPair : Continuous (fun (f : PositiveInitialNeckClass L s c κ A a l r b B) =>
      (f.toPositiveProfile, x f)) :=
    continuous_toPositiveProfile.prodMk hx
  change Continuous ((fun p : PositiveInitialProfiles L s × ℝ =>
    sobolevNormalizedLabel p.1 p.2) ∘ fun (f : PositiveInitialNeckClass L s c κ A a l r b B) =>
      (f.toPositiveProfile, x f))
  exact hLabel.comp hPair

theorem continuous_labelCoordinate_at (hs : 23 / 2 < s)
    {x : PositiveInitialNeckClass L s c κ A a l r b B → ℝ} (hx : Continuous x) :
    Continuous (fun (f : PositiveInitialNeckClass L s c κ A a l r b B) =>
      f.labelIso (x f)) := by
  have h := (continuous_volumePeriod hs).mul (continuous_unitCoordinate_at hs hx)
  change Continuous (fun (f : PositiveInitialNeckClass L s c κ A a l r b B) =>
    f.volumePeriod * f.unitLabelIso (x f)) at h
  have hEq : (fun (f : PositiveInitialNeckClass L s c κ A a l r b B) => f.labelIso (x f)) =
      fun f => f.volumePeriod * f.unitLabelIso (x f) :=
    funext fun f => f.labelIso_eq_period_mul_unit (x f)
  rw [hEq]
  exact h

/-- Joint continuity of the six physical and normalized neck coordinates. -/
theorem continuous_neckCoordinates (hs : 23 / 2 < s) (hκ : 0 < κ) :
    Continuous (labelLeft : PositiveInitialNeckClass L s c κ A a l r b B → ℝ) ∧
    Continuous (labelCentre : PositiveInitialNeckClass L s c κ A a l r b B → ℝ) ∧
    Continuous (labelRight : PositiveInitialNeckClass L s c κ A a l r b B → ℝ) ∧
    Continuous (unitLeft : PositiveInitialNeckClass L s c κ A a l r b B → ℝ) ∧
    Continuous (unitCentre : PositiveInitialNeckClass L s c κ A a l r b B → ℝ) ∧
    Continuous (unitRight : PositiveInitialNeckClass L s c κ A a l r b B → ℝ) := by
  have hL := (InitialNeckClass.lipschitzWith_leftCrossing hs hκ).continuous.comp
    (continuous_subtype_val :
      Continuous (fun f : PositiveInitialNeckClass L s c κ A a l r b B => f.val))
  have hM := (InitialNeckClass.lipschitzWith_minPoint hs hκ).continuous.comp
    (continuous_subtype_val :
      Continuous (fun f : PositiveInitialNeckClass L s c κ A a l r b B => f.val))
  have hR := (InitialNeckClass.lipschitzWith_rightCrossing hs hκ).continuous.comp
    (continuous_subtype_val :
      Continuous (fun f : PositiveInitialNeckClass L s c κ A a l r b B => f.val))
  exact ⟨continuous_labelCoordinate_at hs hL, continuous_labelCoordinate_at hs hM,
    continuous_labelCoordinate_at hs hR, continuous_unitCoordinate_at hs hL,
    continuous_unitCoordinate_at hs hM, continuous_unitCoordinate_at hs hR⟩

theorem labelLeft_lt_centre (f : PositiveInitialNeckClass L s c κ A a l r b B) :
    f.labelLeft < f.labelCentre :=
  f.labelIso.strictMono (f.val.singleNeck.left_window.2.trans f.val.singleNeck.min_window.1)

theorem labelCentre_lt_right (f : PositiveInitialNeckClass L s c κ A a l r b B) :
    f.labelCentre < f.labelRight :=
  f.labelIso.strictMono (f.val.singleNeck.min_window.2.trans f.val.singleNeck.right_window.1)

theorem labelHeight_left (f : PositiveInitialNeckClass L s c κ A a l r b B) :
    f.labelHeight f.labelLeft = c := by
  simpa only [labelHeight, Function.comp_apply, labelLeft, OrderIso.symm_apply_apply, axialHeight]
    using f.val.singleNeck.left_level

theorem labelHeight_right (f : PositiveInitialNeckClass L s c κ A a l r b B) :
    f.labelHeight f.labelRight = c := by
  simpa only [labelHeight, Function.comp_apply, labelRight, OrderIso.symm_apply_apply, axialHeight]
    using f.val.singleNeck.right_level

theorem labelHeight_centre (f : PositiveInitialNeckClass L s c κ A a l r b B) :
    f.labelHeight f.labelCentre = f.val.minHeight := by
  simp only [labelHeight, Function.comp_apply, labelCentre, OrderIso.symm_apply_apply,
    axialHeight, InitialNeckClass.minHeight]

/-- On a full fundamental interval, the chosen minimum is the global periodic minimum. -/
theorem minHeight_le_axialHeight (f : PositiveInitialNeckClass L s c κ A a l r b B)
    (hPeriod : B = A + L) (x : ℝ) : f.val.minHeight ≤ f.axialHeight x := by
  let u := AddCircle.equivIco L A (x : AddCircle L)
  have hu : (u : ℝ) ∈ Icc A B := by
    rw [hPeriod]
    exact ⟨u.property.1, u.property.2.le⟩
  have huCircle : ((u : ℝ) : AddCircle L) = (x : AddCircle L) :=
    AddCircle.coe_equivIco
  have hValue : f.axialHeight u = f.axialHeight x := by
    change f.val.val.continuousProfile ((u : ℝ) : AddCircle L) =
      f.val.val.continuousProfile (x : AddCircle L)
    rw [huCircle]
  rw [← hValue]
  by_cases h : (u : ℝ) = f.val.minPoint
  · rw [h]
    exact le_rfl
  · exact (f.val.singleNeck.min_strict _ hu h).le

theorem minHeight_eq_minimumRadius (f : PositiveInitialNeckClass L s c κ A a l r b B)
    (hPeriod : B = A + L) :
    f.val.minHeight = minimumRadius f.val.val.continuousProfile := by
  have hMin := isLeast_minimumRadius f.val.val.continuousProfile.continuous
  apply le_antisymm
  · obtain ⟨z, hz⟩ := hMin.1
    let u := AddCircle.equivIco L A z
    have hu : ((u : ℝ) : AddCircle L) = z := AddCircle.coe_equivIco
    calc
      _ ≤ f.axialHeight u := f.minHeight_le_axialHeight hPeriod u
      _ = _ := by
        change f.val.val.continuousProfile ((u : ℝ) : AddCircle L) = _
        rw [hu, hz]
  · exact hMin.2 (mem_range_self (f.val.minPoint : AddCircle L))

/-- The physical volume-label image of the exact sublevel arc. -/
def movingLabelNeck (f : PositiveInitialNeckClass L s c κ A a l r b B) : Set ℝ :=
  f.labelIso '' {x | x ∈ Icc A B ∧ f.axialHeight x < c}

theorem image_fundamental_eq_label_period (f : PositiveInitialNeckClass L s c κ A a l r b B)
    (hPeriod : B = A + L) :
    f.labelIso '' Icc A B = Icc (f.labelIso A) (f.labelIso A + f.volumePeriod) := by
  have hRight : f.labelIso B = f.labelIso A + f.volumePeriod := by
    calc
      _ = f.labelIso (A + L) := congrArg f.labelIso hPeriod
      _ = _ := initialLabelIso_add_period Fact.out _ f.property A
  rw [f.labelIso.image_Icc, hRight]

/-- In the realized period, the moving neck is exactly the sublevel set of the label height. -/
theorem movingLabelNeck_eq_period_sublevel (f : PositiveInitialNeckClass L s c κ A a l r b B)
    (hPeriod : B = A + L) :
    f.movingLabelNeck = {v |
      v ∈ Icc (f.labelIso A) (f.labelIso A + f.volumePeriod) ∧ f.labelHeight v < c} := by
  ext v
  change v ∈ f.labelIso '' {x | x ∈ Icc A B ∧ f.axialHeight x < c} ↔
    v ∈ Icc (f.labelIso A) (f.labelIso A + f.volumePeriod) ∧ f.labelHeight v < c
  rw [← f.image_fundamental_eq_label_period hPeriod]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    simpa only [labelHeight, Function.comp_apply, OrderIso.symm_apply_apply] using hx.2
  · rintro ⟨⟨x, hx, rfl⟩, hv⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    simpa only [labelHeight, Function.comp_apply, OrderIso.symm_apply_apply] using hv

theorem movingLabelNeck_subset_label_period (f : PositiveInitialNeckClass L s c κ A a l r b B)
    (hPeriod : B = A + L) :
    f.movingLabelNeck ⊆ Icc (f.labelIso A) (f.labelIso A + f.volumePeriod) := by
  rw [f.movingLabelNeck_eq_period_sublevel hPeriod]
  exact fun _ hv => hv.1

theorem labelHeight_ge_level_off_movingLabelNeck
    (f : PositiveInitialNeckClass L s c κ A a l r b B) (hPeriod : B = A + L)
    {v : ℝ} (hv : v ∈ Icc (f.labelIso A) (f.labelIso A + f.volumePeriod))
    (hOutside : v ∉ f.movingLabelNeck) : c ≤ f.labelHeight v := by
  refine le_of_not_gt fun h => hOutside ?_
  rw [f.movingLabelNeck_eq_period_sublevel hPeriod]
  exact ⟨hv, h⟩

theorem closure_movingLabelNeck (f : PositiveInitialNeckClass L s c κ A a l r b B) :
    closure f.movingLabelNeck = Icc f.labelLeft f.labelRight := by
  change closure (f.labelIso '' {x | x ∈ Icc A B ∧
    liftCircle L f.val.val.continuousProfile x < c}) = _
  rw [f.val.singleNeck.sublevel, f.labelIso.image_Ioo]
  exact closure_Ioo (f.labelLeft_lt_centre.trans f.labelCentre_lt_right).ne

/-- The strict \(S/8\) enclosure of the closed initial neck. -/
def LabelNeckMargin (f : PositiveInitialNeckClass L s c κ A a l r b B) : Prop :=
  f.labelCentre - f.volumePeriod / 8 < f.labelLeft ∧
    f.labelRight < f.labelCentre + f.volumePeriod / 8

theorem labelNeckMargin_iff (f : PositiveInitialNeckClass L s c κ A a l r b B) :
    f.LabelNeckMargin ↔
      closure f.movingLabelNeck ⊆ {v : ℝ | |v - f.labelCentre| < f.volumePeriod / 8} := by
  rw [closure_movingLabelNeck]
  have hOrder := f.labelLeft_lt_centre.trans f.labelCentre_lt_right
  constructor
  · intro h v hv
    change |v - f.labelCentre| < f.volumePeriod / 8
    rw [abs_lt]
    constructor <;> linarith [h.1, h.2, hv.1, hv.2]
  · intro h
    have hl : |f.labelLeft - f.labelCentre| < f.volumePeriod / 8 :=
      h ⟨le_rfl, hOrder.le⟩
    have hr : |f.labelRight - f.labelCentre| < f.volumePeriod / 8 :=
      h ⟨hOrder.le, le_rfl⟩
    exact ⟨by linarith [(abs_lt.mp hl).1], by linarith [(abs_lt.mp hr).2]⟩

theorem isOpen_labelNeckMargin (hs : 23 / 2 < s) (hκ : 0 < κ) :
    IsOpen {f : PositiveInitialNeckClass L s c κ A a l r b B | f.LabelNeckMargin} := by
  obtain ⟨hl, hCentre, hr, _, _, _⟩ :=
    continuous_neckCoordinates (L := L) (s := s)
      (c := c) (κ := κ) (A := A) (a := a) (l := l) (r := r) (b := b) (B := B) hs hκ
  have hPeriod := (continuous_volumePeriod (L := L) (s := s)
    (c := c) (κ := κ) (A := A) (a := a) (l := l) (r := r) (b := b) (B := B) hs).div_const 8
  exact (isOpen_lt (hCentre.sub hPeriod) hl).inter
    (isOpen_lt hr (hCentre.add hPeriod))

/-- The model's \(1/16\) bound in unit labels puts the datum strictly
inside the open \(S/8\) neck margin. -/
theorem labelNeckMargin_of_unit_bounds (f : PositiveInitialNeckClass L s c κ A a l r b B)
    (hl : |f.unitLeft - f.unitCentre| ≤ 1 / 16)
    (hr : |f.unitRight - f.unitCentre| ≤ 1 / 16) :
    f.LabelNeckMargin := by
  have hLeft : f.unitCentre - 1 / 8 < f.unitLeft := by
    linarith only [(abs_le.mp hl).1]
  have hRight : f.unitRight < f.unitCentre + 1 / 8 := by
    linarith only [(abs_le.mp hr).2]
  have hS := f.volumePeriod_pos
  have hEighth : f.volumePeriod * (1 / 8 : ℝ) = f.volumePeriod / 8 := by ring
  have hLeft' := mul_lt_mul_of_pos_left hLeft hS
  have hRight' := mul_lt_mul_of_pos_left hRight hS
  rw [mul_sub, hEighth, ← f.labelCentre_eq_period_mul_unit, ← f.labelLeft_eq_period_mul_unit]
    at hLeft'
  rw [mul_add, hEighth, ← f.labelCentre_eq_period_mul_unit, ← f.labelRight_eq_period_mul_unit]
    at hRight'
  exact ⟨hLeft', hRight'⟩

theorem labelNeckMargin_mem_nhds_of_unit_bounds
    (f : PositiveInitialNeckClass L s c κ A a l r b B) (hs : 23 / 2 < s) (hκ : 0 < κ)
    (hl : |f.unitLeft - f.unitCentre| ≤ 1 / 16)
    (hr : |f.unitRight - f.unitCentre| ≤ 1 / 16) :
    {g : PositiveInitialNeckClass L s c κ A a l r b B | g.LabelNeckMargin} ∈ 𝓝 f :=
  (isOpen_labelNeckMargin hs hκ).mem_nhds (f.labelNeckMargin_of_unit_bounds hl hr)

/-- Rescaling by the moving minimum and curvature scale, as in Proposition F.1. -/
def normalizedHeight (f : PositiveInitialNeckClass L s c κ A a l r b B)
    (δ : ℝ) (hδ : 2 < δ) (ζ : ℝ) : ℝ :=
  f.labelHeight (f.labelCentre + f.val.curvatureScale δ hδ * ζ) / f.val.minHeight

private theorem unitLabelIso_symm_div_period
    (f : PositiveInitialNeckClass L s c κ A a l r b B) (u : ℝ) :
    f.unitLabelIso.symm (u / f.volumePeriod) = f.labelIso.symm u := by
  apply f.unitLabelIso.injective
  rw [f.unitLabelIso.apply_symm_apply]
  have h := initialNormalizedLabelIso_apply Fact.out f.val.val.continuousProfile f.property
    (f.labelIso.symm u)
  change f.unitLabelIso (f.labelIso.symm u) = f.labelIso (f.labelIso.symm u) / f.volumePeriod at h
  rw [h, f.labelIso.apply_symm_apply]

theorem jointSpatialJets_labelHeight (hs : 23 / 2 < s) :
    JointSpatialJets 11 (labelHeight : PositiveInitialNeckClass L s c κ A a l r b B → ℝ → ℝ) := by
  let e : PositiveInitialNeckClass L s c κ A a l r b B → PositiveInitialProfiles L s :=
    toPositiveProfile
  have he : Continuous e := continuous_toPositiveProfile
  have hUnit := reparam_jointSpatialJets (e := e)
    (jointSpatialJets_sobolevNormalizedHeight (L := L) 11 (eleven_threshold hs)) he
  have hInv : Continuous (fun f : PositiveInitialNeckClass L s c κ A a l r b B =>
      f.volumePeriod⁻¹) := (continuous_volumePeriod hs).inv₀
    fun f => f.volumePeriod_pos.ne'
  have hArg : JointSpatialJets 11
      (fun (f : PositiveInitialNeckClass L s c κ A a l r b B) u => u * f.volumePeriod⁻¹) :=
    JointSpatialJets.spatial_id.mul (JointSpatialJets.constant_in_space hInv)
  have h := hUnit.comp hArg
  change JointSpatialJets 11 (fun (f : PositiveInitialNeckClass L s c κ A a l r b B) u =>
    f.axialHeight (f.unitLabelIso.symm (u * f.volumePeriod⁻¹))) at h
  change JointSpatialJets 11 (fun (f : PositiveInitialNeckClass L s c κ A a l r b B) u =>
    f.axialHeight (f.labelIso.symm u))
  simpa only [← div_eq_mul_inv, unitLabelIso_symm_div_period] using h

/-- The profile in the moving curvature scale has joint spatial jets through order eleven. -/
theorem jointSpatialJets_normalizedHeight (hs : 23 / 2 < s) (hκ : 0 < κ)
    (δ : ℝ) (hδ : 2 < δ) :
    JointSpatialJets 11 (fun (f : PositiveInitialNeckClass L s c κ A a l r b B) =>
      f.normalizedHeight δ hδ) := by
  have hc := (continuous_neckCoordinates (L := L) (s := s)
    (c := c) (κ := κ) (A := A) (a := a) (l := l) (r := r) (b := b) (B := B) hs hκ).2.1
  have hScale :=
    (InitialNeckClass.continuous_curvatureScale hs hκ δ hδ).comp
      (continuous_subtype_val :
        Continuous (fun f : PositiveInitialNeckClass L s c κ A a l r b B => f.val))
  have hm := (InitialNeckClass.continuous_minHeight hs hκ).comp
    (continuous_subtype_val :
      Continuous (fun f : PositiveInitialNeckClass L s c κ A a l r b B => f.val))
  have hInv : Continuous (fun (f : PositiveInitialNeckClass L s c κ A a l r b B) =>
      (f.val.minHeight)⁻¹) :=
    hm.inv₀ fun f => f.val.minHeight_pos.ne'
  have hArg : JointSpatialJets 11 (fun (f : PositiveInitialNeckClass L s c κ A a l r b B) ζ =>
      f.labelCentre + f.val.curvatureScale δ hδ * ζ) :=
    (JointSpatialJets.constant_in_space hc).add
      ((JointSpatialJets.constant_in_space hScale).mul JointSpatialJets.spatial_id)
  change JointSpatialJets 11 (fun (f : PositiveInitialNeckClass L s c κ A a l r b B) ζ =>
    f.labelHeight (f.labelCentre + f.val.curvatureScale δ hδ * ζ) / f.val.minHeight)
  simpa only [div_eq_mul_inv] using
    ((jointSpatialJets_labelHeight hs).comp hArg).mul (JointSpatialJets.constant_in_space hInv)

theorem normalizedHeight_zero (f : PositiveInitialNeckClass L s c κ A a l r b B)
    (δ : ℝ) (hδ : 2 < δ) : f.normalizedHeight δ hδ 0 = 1 := by
  rw [normalizedHeight, mul_zero, add_zero, f.labelHeight_centre, div_self f.val.minHeight_pos.ne']

theorem normalizedHeight_one_le (f : PositiveInitialNeckClass L s c κ A a l r b B)
    (hPeriod : B = A + L) (δ : ℝ) (hδ : 2 < δ) (ζ : ℝ) :
    1 ≤ f.normalizedHeight δ hδ ζ := by
  unfold normalizedHeight
  apply (le_div_iff₀ f.val.minHeight_pos).mpr
  rw [one_mul]
  exact f.minHeight_le_axialHeight hPeriod
    (f.labelIso.symm (f.labelCentre + f.val.curvatureScale δ hδ * ζ))

private theorem hasDerivAt_labelHeight_centre
    (f : PositiveInitialNeckClass L s c κ A a l r b B) (hs : 23 / 2 < s) :
    HasDerivAt f.labelHeight 0 f.labelCentre := by
  have hx : f.labelIso.symm f.labelCentre = f.val.minPoint :=
    OrderIso.symm_apply_apply f.labelIso _
  have hAx : Differentiable ℝ f.axialHeight :=
    (f.val.val.contDiff_continuousProfile_lift 1 (by norm_num; linarith)).differentiable (by norm_num)
  have hZ : HasDerivAt f.labelIso.symm
      ((f.axialHeight (f.labelIso.symm f.labelCentre) ^ (2 : ℕ))⁻¹) f.labelCentre :=
    hasDerivAt_initialLabelIso_symm Fact.out f.val.val.continuousProfile f.property f.labelCentre
  have h := (hAx (f.labelIso.symm f.labelCentre)).hasDerivAt.comp f.labelCentre hZ
  change HasDerivAt f.labelHeight _ f.labelCentre at h
  rw [hx, show deriv f.axialHeight f.val.minPoint = 0 from f.val.singleNeck.min_critical,
    zero_mul] at h
  exact h

theorem normalizedHeight_deriv_zero (f : PositiveInitialNeckClass L s c κ A a l r b B)
    (hs : 23 / 2 < s) (δ : ℝ) (hδ : 2 < δ) :
    deriv (f.normalizedHeight δ hδ) 0 = 0 := by
  have hArg : HasDerivAt (fun ζ : ℝ => f.labelCentre + f.val.curvatureScale δ hδ * ζ)
      (f.val.curvatureScale δ hδ) 0 := by
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id (0 : ℝ)).const_mul (f.val.curvatureScale δ hδ)).const_add f.labelCentre)
  have hH : HasDerivAt f.labelHeight 0 (f.labelCentre + f.val.curvatureScale δ hδ * 0) := by
    simpa only [mul_zero, add_zero] using f.hasDerivAt_labelHeight_centre hs
  change deriv (fun ζ => f.labelHeight (f.labelCentre + f.val.curvatureScale δ hδ * ζ) /
    f.val.minHeight) 0 = 0
  simpa only [Function.comp_apply, zero_mul, zero_div] using
    (((hH.comp 0 hArg).div_const f.val.minHeight).deriv)

private theorem iteratedDeriv_two_eq (H : ℝ → ℝ) : iteratedDeriv 2 H = deriv (deriv H) := by
  rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]

theorem normalizedHeight_deriv_two_zero (f : PositiveInitialNeckClass L s c κ A a l r b B)
    (hs : 23 / 2 < s) (hκ : 0 < κ) (δ : ℝ) (hδ : 2 < δ) :
    deriv (deriv (f.normalizedHeight δ hδ)) 0 =
      deriv (deriv (Similarity.profile δ hδ)) 0 := by
  let H := f.labelHeight
  let m := f.val.minHeight
  let ell := f.val.curvatureScale δ hδ
  let s₀ := f.labelCentre
  let F : ℝ → ℝ := fun x => H (x + s₀)
  have hH : ContDiff ℝ 2 H :=
    ((jointSpatialJets_labelHeight hs).slices f).of_le (by norm_num)
  have hF : ContDiff ℝ 2 F := hH.comp (contDiff_id.add contDiff_const)
  have hX : f.normalizedHeight δ hδ = fun ζ => F (ell * ζ) / m := by
    funext ζ
    change H (s₀ + ell * ζ) / m = H (ell * ζ + s₀) / m
    rw [add_comm s₀]
  have hDiff : deriv (deriv (f.normalizedHeight δ hδ)) 0 =
      ell ^ 2 * deriv (deriv H) s₀ / m := by
    rw [← iteratedDeriv_two_eq, hX, iteratedDeriv_div_const, iteratedDeriv_comp_const_mul hF]
    change ell ^ 2 * iteratedDeriv 2 F (ell * 0) / m = _
    rw [mul_zero]
    change ell ^ 2 * iteratedDeriv 2 (fun x => H (x + s₀)) 0 / m = _
    rw [iteratedDeriv_comp_add_const]
    change ell ^ 2 * iteratedDeriv 2 H (0 + s₀) / m = _
    rw [zero_add, iteratedDeriv_two_eq]
  have hZ (v : ℝ) : HasDerivAt f.labelIso.symm ((f.axialHeight (f.labelIso.symm v) ^ (2 : ℕ))⁻¹) v :=
    hasDerivAt_initialLabelIso_symm Fact.out f.val.val.continuousProfile f.property v
  have hAt : f.labelIso.symm s₀ = f.val.minPoint :=
    OrderIso.symm_apply_apply f.labelIso _
  have hScale : ell ^ 2 = m * deriv (deriv (Similarity.profile δ hδ)) 0 /
      deriv (deriv H) s₀ :=
    f.val.curvatureScale_sq_eq_label hs hκ δ hδ hZ hAt
  have hPos : 0 < deriv (deriv H) s₀ := by
    have hAx : ContDiff ℝ 2 f.axialHeight :=
      f.val.val.contDiff_continuousProfile_lift 2 (by norm_num; linarith)
    have hCrit : deriv f.axialHeight (f.labelIso.symm s₀) = 0 := by
      rw [hAt]
      exact f.val.singleNeck.min_critical
    have hp : 0 < f.axialHeight (f.labelIso.symm s₀) :=
      f.property ((f.labelIso.symm s₀) : AddCircle L)
    rw [show deriv (deriv H) s₀ =
      deriv (deriv f.axialHeight) (f.labelIso.symm s₀) / f.axialHeight (f.labelIso.symm s₀) ^ 4
      from labelCurvature_at_critical_of_inverseArea hAx hZ hp hCrit, hAt]
    exact div_pos f.val.singleNeck.min_nondegenerate (pow_pos f.val.minHeight_pos 4)
  rw [hDiff, hScale, div_mul_cancel₀ _ hPos.ne', mul_div_cancel_left₀ _ f.val.minHeight_pos.ne']

/-- The left and right crossings in the rescaled volume coordinate. -/
def rescaledLeft (f : PositiveInitialNeckClass L s c κ A a l r b B)
    (δ : ℝ) (hδ : 2 < δ) : ℝ :=
  (f.labelLeft - f.labelCentre) / f.val.curvatureScale δ hδ

def rescaledRight (f : PositiveInitialNeckClass L s c κ A a l r b B)
    (δ : ℝ) (hδ : 2 < δ) : ℝ :=
  (f.labelRight - f.labelCentre) / f.val.curvatureScale δ hδ

private theorem normalizedHeight_at_rescaled (f : PositiveInitialNeckClass L s c κ A a l r b B)
    (hκ : 0 < κ) (δ : ℝ) (hδ : 2 < δ) (u : ℝ) :
    f.normalizedHeight δ hδ ((u - f.labelCentre) / f.val.curvatureScale δ hδ) =
      f.labelHeight u / f.val.minHeight := by
  have hScale := f.val.curvatureScale_pos hκ δ hδ
  have hArg : f.labelCentre + f.val.curvatureScale δ hδ *
      ((u - f.labelCentre) / f.val.curvatureScale δ hδ) = u := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hScale.ne']
    ring
  rw [normalizedHeight, hArg]

/-- The moving endpoint modulus, expressed as the height coordinate of the crossing level. -/
theorem continuous_signedEndpointModulus (hs : 23 / 2 < s) (hκ : 0 < κ)
    (δ : ℝ) (hδ : 2 < δ) :
    Continuous (fun f : PositiveInitialNeckClass L s c κ A a l r b B =>
      Similarity.heightCoordinate δ (c / f.val.minHeight)) := by
  have hm := (InitialNeckClass.continuous_minHeight hs hκ).comp
    (continuous_subtype_val :
      Continuous (fun f : PositiveInitialNeckClass L s c κ A a l r b B => f.val))
  exact (Similarity.continuous_heightCoordinate hδ).comp
    (continuous_const.div hm (fun f => f.val.minHeight_pos.ne'))

/-- The original volume-label chart takes the exact opposite values at its endpoints. -/
theorem signed_label_endpoints (f : PositiveInitialNeckClass L s c κ A a l r b B)
    (δ : ℝ) :
    Lemma06ChartLimit.signedChart δ f.labelCentre (f.labelHeight f.labelLeft / f.val.minHeight)
      f.labelLeft = -Similarity.heightCoordinate δ (c / f.val.minHeight) ∧
    Lemma06ChartLimit.signedChart δ f.labelCentre (f.labelHeight f.labelRight / f.val.minHeight)
      f.labelRight = Similarity.heightCoordinate δ (c / f.val.minHeight) := by
  simp only [Lemma06ChartLimit.signedChart, f.labelHeight_left, f.labelHeight_right,
    f.labelLeft_lt_centre, not_lt.mpr f.labelCentre_lt_right.le, ite_true, ite_false, true_and]

/-- Equal heights at the moving crossings give the exact opposite signed endpoints. -/
theorem signed_endpoints (f : PositiveInitialNeckClass L s c κ A a l r b B)
    (hκ : 0 < κ) (δ : ℝ) (hδ : 2 < δ) :
    let X := f.normalizedHeight δ hδ
    let left := f.rescaledLeft δ hδ
    let right := f.rescaledRight δ hδ
    Lemma06ChartLimit.signedChart δ 0 (X left) left =
      -Similarity.heightCoordinate δ (c / f.val.minHeight) ∧
    Lemma06ChartLimit.signedChart δ 0 (X right) right =
      Similarity.heightCoordinate δ (c / f.val.minHeight) := by
  have hScale := f.val.curvatureScale_pos hκ δ hδ
  have hLeft : f.rescaledLeft δ hδ < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr f.labelLeft_lt_centre) hScale
  have hRight : 0 < f.rescaledRight δ hδ :=
    div_pos (sub_pos.mpr f.labelCentre_lt_right) hScale
  have hLHeight : f.normalizedHeight δ hδ (f.rescaledLeft δ hδ) = c / f.val.minHeight := by
    rw [rescaledLeft, f.normalizedHeight_at_rescaled hκ δ hδ, f.labelHeight_left]
  have hRHeight : f.normalizedHeight δ hδ (f.rescaledRight δ hδ) = c / f.val.minHeight := by
    rw [rescaledRight, f.normalizedHeight_at_rescaled hκ δ hδ, f.labelHeight_right]
  dsimp only
  simp only [Lemma06ChartLimit.signedChart, hLHeight, hRHeight, hLeft,
    not_lt.mpr hRight.le, ite_true, ite_false, true_and]

end PositiveInitialNeckClass

end DropFormation.Manuscript.AppF
