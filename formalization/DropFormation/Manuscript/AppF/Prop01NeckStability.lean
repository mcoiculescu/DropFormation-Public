import DropFormation.Definitions.PeriodicSobolevContinuity
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Stability of the neck in Proposition F.1

Strict slope margins on the two sides of the model neck, a positive
curvature margin on the central interval, and the exterior height gap
control the neck after perturbation. Only the first two derivatives are
needed for this part of the argument.
-/

namespace DropFormation.Manuscript.AppF

open Set

/-- The height, slope, and curvature margins on a model fundamental interval.
The intervals from left to right are the left exterior, the descending side,
the central interval, the ascending side, and the right exterior. -/
structure NeckMargins (f : ℝ → ℝ) (c η A a l r b B : ℝ) : Prop where
  margin_pos : 0 < η
  left_exterior_order : A ≤ a
  left_side_order : a < l
  center_order : l < r
  right_side_order : r < b
  right_exterior_order : b ≤ B
  left_inside : f l ≤ c - η
  right_inside : f r ≤ c - η
  exterior : ∀ x ∈ Icc A B, x ≤ a ∨ b ≤ x → c + η ≤ f x
  descending : ∀ x ∈ Icc a l, deriv f x ≤ -η
  ascending : ∀ x ∈ Icc r b, η ≤ deriv f x
  convex_center : ∀ x ∈ Icc l r, η ≤ deriv (deriv f) x

/-- A single neck on the fundamental interval, with two crossings and
one nondegenerate minimum. The slope signs also give transversality
at the two crossing points. -/
structure SingleNeck (g : ℝ → ℝ) (c A a l r b B xLeft xMin xRight : ℝ) : Prop where
  left_window : xLeft ∈ Ioo a l
  min_window : xMin ∈ Ioo l r
  right_window : xRight ∈ Ioo r b
  min_mem : xMin ∈ Icc A B
  left_level : g xLeft = c
  right_level : g xRight = c
  min_critical : deriv g xMin = 0
  min_nondegenerate : 0 < deriv (deriv g) xMin
  min_strict : ∀ x ∈ Icc A B, x ≠ xMin → g xMin < g x
  descending : ∀ x ∈ Ico xLeft xMin, deriv g x < 0
  ascending : ∀ x ∈ Ioc xMin xRight, 0 < deriv g x
  sublevel : {x | x ∈ Icc A B ∧ g x < c} = Ioo xLeft xRight

namespace SingleNeck

variable {g : ℝ → ℝ} {c A a l r b B xLeft xMin xRight : ℝ}

theorem left_transverse (h : SingleNeck g c A a l r b B xLeft xMin xRight) :
    deriv g xLeft < 0 :=
  h.descending _ ⟨le_rfl, h.left_window.2.trans h.min_window.1⟩

theorem right_transverse (h : SingleNeck g c A a l r b B xLeft xMin xRight) :
    0 < deriv g xRight :=
  h.ascending _ ⟨h.min_window.2.trans h.right_window.1, le_rfl⟩

theorem closure_sublevel (h : SingleNeck g c A a l r b B xLeft xMin xRight) :
    closure {x | x ∈ Icc A B ∧ g x < c} = Icc xLeft xRight := by
  have horder : xLeft < xRight :=
    h.left_window.2.trans (h.min_window.1.trans (h.min_window.2.trans h.right_window.1))
  rw [h.sublevel, closure_Ioo horder.ne]

/-- The closed neck stays within the model window width of its minimum. -/
theorem closure_inside_distance (h : SingleNeck g c A a l r b B xLeft xMin xRight)
    {R : ℝ} (hR : b - a ≤ R) :
    closure {x | x ∈ Icc A B ∧ g x < c} ⊆ {x | |x - xMin| < R} := by
  rw [h.closure_sublevel]
  intro x hx
  have hxa : a < x := h.left_window.1.trans_le hx.1
  have hxb : x < b := hx.2.trans_lt h.right_window.2
  have hma : a < xMin := h.left_window.1.trans (h.left_window.2.trans h.min_window.1)
  have hmb : xMin < b := h.min_window.2.trans (h.right_window.1.trans h.right_window.2)
  change |x - xMin| < R
  rw [abs_lt]
  constructor <;> linarith

/-- The model window \((-1/16,1/16)\) gives the \(1/8\) margin in normalized
label coordinates. -/
theorem closure_inside_unit_label_window
    (h : SingleNeck g c (-(1 / 2 : ℝ)) (-(1 / 16 : ℝ)) l r (1 / 16) (1 / 2)
      xLeft xMin xRight) :
    closure {x | x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ g x < c} ⊆
      {x | |x - xMin| < 1 / 8} :=
  h.closure_inside_distance (by norm_num)

/-- On a full fundamental interval, the sublevel set descends to one circle arc. -/
theorem circle_sublevel {L : ℝ} [Fact (0 < L)] {f : AddCircle L → ℝ}
    (h : SingleNeck (liftCircle L f) c A a l r b (A + L) xLeft xMin xRight) :
    {z : AddCircle L | f z < c} = (fun x : ℝ => (x : AddCircle L)) '' Ioo xLeft xRight := by
  ext z
  change f z < c ↔ z ∈ (fun x : ℝ => (x : AddCircle L)) '' Ioo xLeft xRight
  constructor
  · intro hz
    let x := AddCircle.equivIco L A z
    have hcoe : ((x : ℝ) : AddCircle L) = z := AddCircle.coe_equivIco
    refine ⟨(x : ℝ), ?_, hcoe⟩
    rw [← h.sublevel]
    refine ⟨⟨x.property.1, x.property.2.le⟩, ?_⟩
    change f ((x : ℝ) : AddCircle L) < c
    rwa [hcoe]
  · rintro ⟨x, hx, rfl⟩
    rw [← h.sublevel] at hx
    exact hx.2

/-- The unique minimum on a fundamental interval gives a unique circle minimum. -/
theorem circle_min_strict {L : ℝ} [Fact (0 < L)] {f : AddCircle L → ℝ}
    (h : SingleNeck (liftCircle L f) c A a l r b (A + L) xLeft xMin xRight)
    {z : AddCircle L} (hz : z ≠ (xMin : AddCircle L)) :
    f (xMin : AddCircle L) < f z := by
  let x := AddCircle.equivIco L A z
  have hcoe : ((x : ℝ) : AddCircle L) = z := AddCircle.coe_equivIco
  have hx : (x : ℝ) ≠ xMin := by
    intro heq
    apply hz
    rw [← hcoe, heq]
  have hmin := h.min_strict (x : ℝ) ⟨x.property.1, x.property.2.le⟩ hx
  change f (xMin : AddCircle L) < f ((x : ℝ) : AddCircle L) at hmin
  rwa [hcoe] at hmin

end SingleNeck

private theorem mem_open_of_level {g : ℝ → ℝ} {a b c x : ℝ}
    (hx : x ∈ Icc a b) (hvalue : g x = c) (ha : g a ≠ c) (hb : g b ≠ c) :
    x ∈ Ioo a b := by
  refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
  · intro heq
    exact ha (heq.symm ▸ hvalue)
  · intro heq
    exact hb (heq ▸ hvalue)

private theorem singleNeck_of_signs {g : ℝ → ℝ} {c A a l r b B : ℝ}
    (hAa : A ≤ a) (hal : a < l) (hlr : l < r) (hrb : r < b) (hbB : b ≤ B)
    (hg : ContDiff ℝ 2 g)
    (hl : g l < c) (hr : g r < c)
    (hout : ∀ x ∈ Icc A B, x ≤ a ∨ b ≤ x → c < g x)
    (hleft : ∀ x ∈ Icc a l, deriv g x < 0)
    (hright : ∀ x ∈ Icc r b, 0 < deriv g x)
    (hcenter : ∀ x ∈ Icc l r, 0 < deriv (deriv g) x) :
    ∃ xLeft xMin xRight, SingleNeck g c A a l r b B xLeft xMin xRight := by
  have hab := hal.trans (hlr.trans hrb)
  have hga : c < g a := hout a ⟨hAa, hab.le.trans hbB⟩ (Or.inl le_rfl)
  have hgb : c < g b := hout b ⟨hAa.trans hab.le, hbB⟩ (Or.inr le_rfl)
  have hdl : deriv g l < 0 := hleft l (right_mem_Icc.mpr hal.le)
  have hdr : 0 < deriv g r := hright r (left_mem_Icc.mpr hrb.le)
  have hdcont : Continuous (deriv g) := hg.continuous_deriv (by decide)
  obtain ⟨xMin, hxMin, hxMinZero⟩ :=
    intermediate_value_Icc hlr.le hdcont.continuousOn ⟨hdl.le, hdr.le⟩
  have hxMin' : xMin ∈ Ioo l r := mem_open_of_level hxMin hxMinZero hdl.ne hdr.ne'
  obtain ⟨xLeft, hxLeft, hxLeftLevel⟩ :=
    intermediate_value_Icc' hal.le hg.continuous.continuousOn ⟨hl.le, hga.le⟩
  have hxLeft' : xLeft ∈ Ioo a l := mem_open_of_level hxLeft hxLeftLevel hga.ne' hl.ne
  obtain ⟨xRight, hxRight, hxRightLevel⟩ :=
    intermediate_value_Icc hrb.le hg.continuous.continuousOn ⟨hr.le, hgb.le⟩
  have hxRight' : xRight ∈ Ioo r b := mem_open_of_level hxRight hxRightLevel hr.ne hgb.ne'
  have hderiv_mono : StrictMonoOn (deriv g) (Icc l r) :=
    strictMonoOn_of_deriv_pos (convex_Icc l r) hdcont.continuousOn
      (fun x hx => hcenter x (interior_subset hx))
  have hleft_sign (x : ℝ) (hx : x ∈ Ico a xMin) : deriv g x < 0 := by
    by_cases hxl : x ≤ l
    · exact hleft x ⟨hx.1, hxl⟩
    · have hx' : x ∈ Icc l r := ⟨(lt_of_not_ge hxl).le, (hx.2.trans hxMin'.2).le⟩
      simpa only [hxMinZero] using hderiv_mono hx' hxMin hx.2
  have hright_sign (x : ℝ) (hx : x ∈ Ioc xMin b) : 0 < deriv g x := by
    by_cases hrx : r ≤ x
    · exact hright x ⟨hrx, hx.2⟩
    · have hx' : x ∈ Icc l r := ⟨(hxMin'.1.trans hx.1).le, (lt_of_not_ge hrx).le⟩
      simpa only [hxMinZero] using hderiv_mono hxMin hx' hx.1
  have hanti : StrictAntiOn g (Icc a xMin) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc a xMin) hg.continuous.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    exact hleft_sign x ⟨hx.1.le, hx.2⟩
  have hmono : StrictMonoOn g (Icc xMin b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc xMin b) hg.continuous.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    exact hright_sign x ⟨hx.1, hx.2.le⟩
  have ham : a < xMin := hal.trans hxMin'.1
  have hmb : xMin < b := hxMin'.2.trans hrb
  have hxm_left : xMin ∈ Icc a xMin := right_mem_Icc.mpr ham.le
  have hxm_right : xMin ∈ Icc xMin b := left_mem_Icc.mpr hmb.le
  have hxlm : xLeft < xMin := hxLeft'.2.trans hxMin'.1
  have hxmr : xMin < xRight := hxMin'.2.trans hxRight'.1
  have hxl_left : xLeft ∈ Icc a xMin := ⟨hxLeft.1, hxlm.le⟩
  have hxr_right : xRight ∈ Icc xMin b := ⟨hxmr.le, hxRight.2⟩
  have hmin_below : g xMin < c := by
    rw [← hxLeftLevel]
    exact hanti hxl_left hxm_left hxlm
  refine ⟨xLeft, xMin, xRight, ⟨hxLeft', hxMin', hxRight',
    ⟨hAa.trans ham.le, hmb.le.trans hbB⟩, hxLeftLevel, hxRightLevel, hxMinZero,
    hcenter xMin hxMin, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx hne
    by_cases hxa : x ≤ a
    · exact hmin_below.trans (hout x hx (Or.inl hxa))
    by_cases hbx : b ≤ x
    · exact hmin_below.trans (hout x hx (Or.inr hbx))
    rcases lt_or_gt_of_ne hne with hxm | hmx
    · exact hanti ⟨(lt_of_not_ge hxa).le, hxm.le⟩ hxm_left hxm
    · exact hmono hxm_right ⟨hmx.le, (lt_of_not_ge hbx).le⟩ hmx
  · intro x hx
    exact hleft_sign x ⟨hxLeft.1.trans hx.1, hx.2⟩
  · intro x hx
    exact hright_sign x ⟨hx.1, hx.2.trans hxRight.2⟩
  · ext x
    change (x ∈ Icc A B ∧ g x < c) ↔ x ∈ Ioo xLeft xRight
    constructor
    · rintro ⟨hx, hxvalue⟩
      have hax : a < x := lt_of_not_ge fun h => (lt_asymm hxvalue) (hout x hx (Or.inl h))
      have hxb : x < b := lt_of_not_ge fun h => (lt_asymm hxvalue) (hout x hx (Or.inr h))
      constructor
      · by_contra! hxl
        have hx_left : x ∈ Icc a xMin := ⟨hax.le, hxl.trans hxlm.le⟩
        have hcomparison := hanti.antitoneOn hx_left hxl_left hxl
        rw [hxLeftLevel] at hcomparison
        exact (not_le_of_gt hxvalue) hcomparison
      · by_contra! hxr
        have hx_right : x ∈ Icc xMin b := ⟨hxmr.le.trans hxr, hxb.le⟩
        have hcomparison := hmono.monotoneOn hxr_right hx_right hxr
        rw [hxRightLevel] at hcomparison
        exact (not_le_of_gt hxvalue) hcomparison
    · intro hx
      have hax : a < x := hxLeft'.1.trans hx.1
      have hxb : x < b := hx.2.trans hxRight'.2
      refine ⟨⟨hAa.trans hax.le, hxb.le.trans hbB⟩, ?_⟩
      by_cases hxm : x ≤ xMin
      · rw [← hxLeftLevel]
        exact hanti hxl_left ⟨hax.le, hxm⟩ hx.1
      · rw [← hxRightLevel]
        exact hmono ⟨(lt_of_not_ge hxm).le, hxb.le⟩ hxr_right hx.2

private theorem iteratedDeriv_two_eq (g : ℝ → ℝ) : iteratedDeriv 2 g = deriv (deriv g) := by
  rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]

/-- The model's single neck persists when all three jet differences
through order two are strictly below the given margin. -/
theorem singleNeck_of_jet_closeness {f g : ℝ → ℝ} {c η A a l r b B : ℝ}
    (hm : NeckMargins f c η A a l r b B) (hg : ContDiff ℝ 2 g)
    (hclose : ∀ j ≤ 2, ∀ x ∈ Icc A B,
      |iteratedDeriv j g x - iteratedDeriv j f x| < η) :
    ∃ xLeft xMin xRight, SingleNeck g c A a l r b B xLeft xMin xRight := by
  have hal : a ≤ l := hm.left_side_order.le
  have har : a ≤ r := hal.trans hm.center_order.le
  have hlB : l ≤ B := (hm.center_order.trans hm.right_side_order).le.trans hm.right_exterior_order
  have hrB : r ≤ B := hm.right_side_order.le.trans hm.right_exterior_order
  have h0 (x : ℝ) (hx : x ∈ Icc A B) : -η < g x - f x ∧ g x - f x < η :=
    abs_lt.mp (by simpa only [iteratedDeriv_zero] using hclose 0 (by decide) x hx)
  have h1 (x : ℝ) (hx : x ∈ Icc A B) :
      -η < deriv g x - deriv f x ∧ deriv g x - deriv f x < η :=
    abs_lt.mp (by simpa only [iteratedDeriv_one] using hclose 1 (by decide) x hx)
  have h2 (x : ℝ) (hx : x ∈ Icc A B) :
      -η < deriv (deriv g) x - deriv (deriv f) x ∧
        deriv (deriv g) x - deriv (deriv f) x < η :=
    abs_lt.mp (by simpa only [iteratedDeriv_two_eq] using hclose 2 (by decide) x hx)
  apply singleNeck_of_signs hm.left_exterior_order hm.left_side_order hm.center_order
    hm.right_side_order hm.right_exterior_order hg
  · linarith [(h0 l ⟨hm.left_exterior_order.trans hal, hlB⟩).2, hm.left_inside]
  · linarith [(h0 r ⟨hm.left_exterior_order.trans har, hrB⟩).2, hm.right_inside]
  · intro x hx hside
    linarith [(h0 x hx).1, hm.exterior x hx hside]
  · intro x hx
    have hin : x ∈ Icc A B := ⟨hm.left_exterior_order.trans hx.1, hx.2.trans hlB⟩
    linarith [(h1 x hin).2, hm.descending x hx]
  · intro x hx
    have hin : x ∈ Icc A B :=
      ⟨hm.left_exterior_order.trans (har.trans hx.1), hx.2.trans hm.right_exterior_order⟩
    linarith [(h1 x hin).1, hm.ascending x hx]
  · intro x hx
    have hin : x ∈ Icc A B := ⟨hm.left_exterior_order.trans (hal.trans hx.1), hx.2.trans hrB⟩
    linarith [(h2 x hin).1, hm.convex_center x hx]

/-- The Sobolev ball supplied by the eleven-jet estimate preserves the
single neck. The same radius keeps all eleven jet differences below
the model margin. -/
theorem exists_sobolev_neck_ball {L s c η A a l r b B : ℝ} [Fact (0 < L)]
    (hs : 23 / 2 < s) (f : PeriodicSobolev L s)
    (hm : NeckMargins (liftCircle L f.continuousProfile) c η A a l r b B) :
    ∃ ρ > 0, ∀ g ∈ Metric.ball f ρ,
      (∀ j ≤ 11, ∀ x : ℝ, |circleJet L j g.continuousProfile x -
        circleJet L j f.continuousProfile x| < η) ∧
      ∃ xLeft xMin xRight,
        SingleNeck (liftCircle L g.continuousProfile) c A a l r b B xLeft xMin xRight := by
  have hs11 : ((11 : ℕ) : ℝ) + 1 / 2 < s := calc
    ((11 : ℕ) : ℝ) + 1 / 2 = 23 / 2 := by norm_num
    _ < s := hs
  let C := PeriodicSobolev.uniformJetConstant L s 11 hs11
  have hC : 0 ≤ C := norm_nonneg _
  have hden : 0 < C + 1 := by linarith
  refine ⟨η / (C + 1), div_pos hm.margin_pos hden, ?_⟩
  intro g hg
  have hdist : dist g f * (C + 1) < η := (lt_div_iff₀ hden).mp (Metric.mem_ball.mp hg)
  have hweighted : C * dist g f < η := calc
    _ ≤ (C + 1) * dist g f := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < η := by rwa [mul_comm]
  have hclose (j : ℕ) (hj : j ≤ 11) (x : ℝ) :
      |circleJet L j g.continuousProfile x - circleJet L j f.continuousProfile x| < η :=
    (PeriodicSobolev.abs_jet_profile_sub_le g f j 11 hj hs11 x).trans_lt hweighted
  have hg2 : ContDiff ℝ 2 (liftCircle L g.continuousProfile) := by
    exact g.contDiff_continuousProfile_lift 2 (by norm_num; linarith)
  refine ⟨hclose, singleNeck_of_jet_closeness hm hg2 ?_⟩
  intro j hj x _
  exact hclose j (hj.trans (by decide)) x

end DropFormation.Manuscript.AppF
