import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed parameters for the moving intervals

The affine parameter takes a fixed unit interval onto each moving signed
interval. The full interval and the two outer intervals then inherit the
continuity and pointwise constraints of a field on the signed chart.
-/

noncomputable section

namespace DropFormation.Manuscript.S08.BootstrapContinuationChart

open Set

/-- A signed label in the interval with endpoints `left` and `right`. -/
def affineLabel (left right u : ℝ) : ℝ := left + u * (right - left)

@[simp] theorem affineLabel_zero (left right : ℝ) : affineLabel left right 0 = left := by
  simp [affineLabel]

@[simp] theorem affineLabel_one (left right : ℝ) : affineLabel left right 1 = right := by
  unfold affineLabel
  ring

theorem affineLabel_mapsTo {left right : ℝ} (hOrder : left ≤ right) :
    MapsTo (affineLabel left right) (Icc 0 1) (Icc left right) := by
  intro u hu
  have hWidth : 0 ≤ right - left := sub_nonneg.mpr hOrder
  have hUpper := mul_le_mul_of_nonneg_right hu.2 hWidth
  exact ⟨le_add_of_nonneg_right (mul_nonneg hu.1 hWidth),
    by unfold affineLabel; linarith only [hUpper]⟩

theorem affineLabel_surjOn {left right : ℝ} (hOrder : left ≤ right) :
    SurjOn (affineLabel left right) (Icc 0 1) (Icc left right) := by
  intro x hx
  rcases hOrder.eq_or_lt with hSame | hGap
  · subst right
    have hx' : x = left := le_antisymm hx.2 hx.1
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [affineLabel_zero, hx']⟩
  · have hWidth : 0 < right - left := sub_pos.mpr hGap
    refine ⟨(x - left) / (right - left), ⟨div_nonneg (sub_nonneg.mpr hx.1) hWidth.le, ?_⟩, ?_⟩
    · apply (div_le_iff₀ hWidth).mpr
      simpa only [one_mul] using sub_le_sub_right hx.2 left
    · rw [affineLabel, div_mul_cancel₀ _ hWidth.ne']
      ring

theorem image_affineLabel_Icc {left right : ℝ} (hOrder : left ≤ right) :
    affineLabel left right '' Icc 0 1 = Icc left right := by
  exact subset_antisymm (affineLabel_mapsTo hOrder).image_subset (affineLabel_surjOn hOrder)

theorem forall_affineLabel_iff {left right : ℝ} (hOrder : left ≤ right) {P : ℝ → Prop} :
    (∀ x ∈ Icc left right, P x) ↔ ∀ u ∈ Icc 0 1, P (affineLabel left right u) := by
  constructor
  · intro h u hu
    exact h _ (affineLabel_mapsTo hOrder hu)
  · intro h x hx
    obtain ⟨u, hu, rfl⟩ := affineLabel_surjOn hOrder hx
    exact h u hu

/-- The time and label points in the moving signed interval. -/
def chartGraph (times : Set ℝ) (left right : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ times ∧ p.2 ∈ Icc (left p.1) (right p.1)}

/-- The affine chart keeps time fixed and replaces the unit interval parameter
with the signed label. -/
def affineChart (left right : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, affineLabel (left p.1) (right p.1) p.2)

theorem affineChart_mapsTo {times : Set ℝ} {left right : ℝ → ℝ}
    (hOrder : ∀ t ∈ times, left t ≤ right t) :
    MapsTo (affineChart left right) (times ×ˢ Icc 0 1) (chartGraph times left right) := by
  intro p hp
  exact ⟨hp.1, affineLabel_mapsTo (hOrder p.1 hp.1) hp.2⟩

theorem affineChart_surjOn {times : Set ℝ} {left right : ℝ → ℝ}
    (hOrder : ∀ t ∈ times, left t ≤ right t) :
    SurjOn (affineChart left right) (times ×ˢ Icc 0 1) (chartGraph times left right) := by
  intro p hp
  obtain ⟨u, hu, heq⟩ := affineLabel_surjOn (hOrder p.1 hp.1) hp.2
  exact ⟨(p.1, u), ⟨hp.1, hu⟩, Prod.ext rfl heq⟩

theorem image_affineChart_eq_graph {times : Set ℝ} {left right : ℝ → ℝ}
    (hOrder : ∀ t ∈ times, left t ≤ right t) :
    affineChart left right '' (times ×ˢ Icc 0 1) = chartGraph times left right := by
  exact subset_antisymm (affineChart_mapsTo hOrder).image_subset (affineChart_surjOn hOrder)

/-- The affine map is jointly continuous in time and the unit interval parameter. -/
theorem continuousOn_affineChart {times : Set ℝ} {left right : ℝ → ℝ}
    (hLeft : ContinuousOn left times) (hRight : ContinuousOn right times) :
    ContinuousOn (affineChart left right) (times ×ˢ Icc 0 1) := by
  have hFst : ContinuousOn (Prod.fst : ℝ × ℝ → ℝ) (times ×ˢ Icc 0 1) :=
    continuous_fst.continuousOn
  have hSnd : ContinuousOn (Prod.snd : ℝ × ℝ → ℝ) (times ×ˢ Icc 0 1) :=
    continuous_snd.continuousOn
  have hTimes : MapsTo (Prod.fst : ℝ × ℝ → ℝ) (times ×ˢ Icc 0 1) times := fun _ hp => hp.1
  have hL : ContinuousOn (fun p : ℝ × ℝ => left p.1) (times ×ˢ Icc 0 1) :=
    hLeft.comp hFst hTimes
  have hR : ContinuousOn (fun p : ℝ × ℝ => right p.1) (times ×ˢ Icc 0 1) :=
    hRight.comp hFst hTimes
  exact hFst.prodMk (hL.add (hSnd.mul (hR.sub hL)))

/-- A field continuous on the actual signed chart becomes jointly continuous
on the fixed product. -/
theorem continuousOn_comp_affineChart {β : Type*} [TopologicalSpace β]
    {times : Set ℝ} {left right : ℝ → ℝ} {F : ℝ × ℝ → β}
    (hLeft : ContinuousOn left times) (hRight : ContinuousOn right times)
    (hOrder : ∀ t ∈ times, left t ≤ right t)
    (hF : ContinuousOn F (chartGraph times left right)) :
    ContinuousOn (F ∘ affineChart left right) (times ×ˢ Icc 0 1) :=
  hF.comp (continuousOn_affineChart hLeft hRight) (affineChart_mapsTo hOrder)

theorem forall_affineChart_iff {times : Set ℝ} {left right : ℝ → ℝ}
    (hOrder : ∀ t ∈ times, left t ≤ right t) {P : ℝ × ℝ → Prop} :
    (∀ p ∈ chartGraph times left right, P p) ↔
      ∀ p ∈ times ×ˢ Icc 0 1, P (affineChart left right p) := by
  constructor
  · intro h p hp
    exact h _ (affineChart_mapsTo hOrder hp)
  · intro h p hp
    obtain ⟨u, hu, rfl⟩ := affineChart_surjOn hOrder hp
    exact h u hu

/-- Weak and strict field constraints are equivalent on the moving and fixed domains. -/
theorem comparison_affineChart_iff {β : Type*} [Preorder β]
    {times : Set ℝ} {left right : ℝ → ℝ} {F G : ℝ × ℝ → β}
    (hOrder : ∀ t ∈ times, left t ≤ right t) :
    ((∀ p ∈ chartGraph times left right, F p ≤ G p) ↔
      ∀ p ∈ times ×ˢ Icc 0 1, F (affineChart left right p) ≤ G (affineChart left right p)) ∧
    ((∀ p ∈ chartGraph times left right, F p < G p) ↔
      ∀ p ∈ times ×ˢ Icc 0 1, F (affineChart left right p) < G (affineChart left right p)) :=
  ⟨forall_affineChart_iff hOrder (P := fun p => F p ≤ G p),
    forall_affineChart_iff hOrder (P := fun p => F p < G p)⟩

/-- The two closed outer intervals give exactly the signed labels with
absolute value at least the cutoff. -/
theorem outer_signed_ranges {left right cutoff : ℝ}
    (hLeft : left ≤ -cutoff) (hCutoff : -cutoff ≤ cutoff) (hRight : cutoff ≤ right) :
    Icc left (-cutoff) ∪ Icc cutoff right = Icc left right ∩ {x | cutoff ≤ |x|} := by
  ext x
  have hCutoff₀ : 0 ≤ cutoff := by linarith only [hCutoff]
  constructor
  · rintro (hx | hx)
    · have hx₀ : x ≤ 0 := hx.2.trans (neg_nonpos.mpr hCutoff₀)
      refine ⟨⟨hx.1, hx.2.trans (hCutoff.trans hRight)⟩, ?_⟩
      change cutoff ≤ |x|
      rw [abs_of_nonpos hx₀]
      linarith only [hx.2]
    · have hx₀ : 0 ≤ x := hCutoff₀.trans hx.1
      refine ⟨⟨(hLeft.trans hCutoff).trans hx.1, hx.2⟩, ?_⟩
      change cutoff ≤ |x|
      simpa only [abs_of_nonneg hx₀] using hx.1
  · rintro ⟨hx, hAbs⟩
    change cutoff ≤ |x| at hAbs
    by_cases hx₀ : x ≤ 0
    · rw [abs_of_nonpos hx₀] at hAbs
      exact Or.inl ⟨hx.1, by linarith only [hAbs]⟩
    · rw [abs_of_nonneg (le_of_not_ge hx₀)] at hAbs
      exact Or.inr ⟨hAbs, hx.2⟩

/-- The outer affine charts parametrize both outer signed ranges exactly. -/
theorem image_outer_affineCharts {times : Set ℝ} {left right : ℝ → ℝ} {cutoff : ℝ}
    (hOrder : ∀ t ∈ times, left t ≤ -cutoff ∧ -cutoff ≤ cutoff ∧ cutoff ≤ right t) :
    affineChart left (fun _ => -cutoff) '' (times ×ˢ Icc 0 1) ∪
      affineChart (fun _ => cutoff) right '' (times ×ˢ Icc 0 1) =
      chartGraph times left right ∩ {p | cutoff ≤ |p.2|} := by
  rw [image_affineChart_eq_graph (left := left) (right := fun _ => -cutoff)
      (fun t ht => (hOrder t ht).1),
    image_affineChart_eq_graph (left := fun _ => cutoff) (right := right)
      (fun t ht => (hOrder t ht).2.2)]
  ext p
  constructor
  · intro hp
    have ht : p.1 ∈ times := hp.elim (fun h => h.1) (fun h => h.1)
    have hPiece : p.2 ∈ Icc (left p.1) (-cutoff) ∪ Icc cutoff (right p.1) :=
      hp.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
    rw [outer_signed_ranges (hOrder p.1 ht).1 (hOrder p.1 ht).2.1 (hOrder p.1 ht).2.2] at hPiece
    exact ⟨⟨ht, hPiece.1⟩, hPiece.2⟩
  · rintro ⟨⟨ht, hx⟩, hAbs⟩
    have hPiece : p.2 ∈ Icc (left p.1) (right p.1) ∩ {x | cutoff ≤ |x|} := ⟨hx, hAbs⟩
    rw [← outer_signed_ranges (hOrder p.1 ht).1 (hOrder p.1 ht).2.1 (hOrder p.1 ht).2.2] at hPiece
    exact hPiece.elim (fun h => Or.inl ⟨ht, h⟩) (fun h => Or.inr ⟨ht, h⟩)

/-- A constraint on the outer neck is equivalent to the two constraints
on the fixed product. -/
theorem forall_outer_affineCharts_iff {times : Set ℝ} {left right : ℝ → ℝ}
    {cutoff : ℝ} {P : ℝ × ℝ → Prop}
    (hOrder : ∀ t ∈ times, left t ≤ -cutoff ∧ -cutoff ≤ cutoff ∧ cutoff ≤ right t) :
    (∀ p ∈ chartGraph times left right ∩ {p | cutoff ≤ |p.2|}, P p) ↔
      (∀ p ∈ times ×ˢ Icc 0 1, P (affineChart left (fun _ => -cutoff) p)) ∧
      (∀ p ∈ times ×ˢ Icc 0 1, P (affineChart (fun _ => cutoff) right p)) := by
  rw [← image_outer_affineCharts hOrder]
  constructor
  · intro h
    exact ⟨fun p hp => h _ (Or.inl ⟨p, hp, rfl⟩), fun p hp => h _ (Or.inr ⟨p, hp, rfl⟩)⟩
  · rintro ⟨hLeft, hRight⟩ p (hp | hp)
    · obtain ⟨u, hu, rfl⟩ := hp
      exact hLeft u hu
    · obtain ⟨u, hu, rfl⟩ := hp
      exact hRight u hu

/-- A field continuous on the neck graph is continuous in both outer
parametrizations. -/
theorem continuousOn_comp_outer_affineCharts {β : Type*} [TopologicalSpace β]
    {times : Set ℝ} {left right : ℝ → ℝ} {cutoff : ℝ} {F : ℝ × ℝ → β}
    (hLeft : ContinuousOn left times) (hRight : ContinuousOn right times)
    (hOrder : ∀ t ∈ times, left t ≤ -cutoff ∧ -cutoff ≤ cutoff ∧ cutoff ≤ right t)
    (hF : ContinuousOn F (chartGraph times left right)) :
    ContinuousOn (F ∘ affineChart left (fun _ => -cutoff)) (times ×ˢ Icc 0 1) ∧
      ContinuousOn (F ∘ affineChart (fun _ => cutoff) right) (times ×ˢ Icc 0 1) := by
  have hL : chartGraph times left (fun _ => -cutoff) ⊆ chartGraph times left right := by
    intro p hp
    exact ⟨hp.1, hp.2.1, hp.2.2.trans ((hOrder p.1 hp.1).2.1.trans (hOrder p.1 hp.1).2.2)⟩
  have hR : chartGraph times (fun _ => cutoff) right ⊆ chartGraph times left right := by
    intro p hp
    exact ⟨hp.1, ((hOrder p.1 hp.1).1.trans (hOrder p.1 hp.1).2.1).trans hp.2.1, hp.2.2⟩
  exact ⟨continuousOn_comp_affineChart hLeft continuousOn_const
      (fun t ht => (hOrder t ht).1) (hF.mono hL),
    continuousOn_comp_affineChart continuousOn_const hRight
      (fun t ht => (hOrder t ht).2.2) (hF.mono hR)⟩

/-- The maximum absolute signed label on a closed interval is attained
at one of its endpoints. -/
theorem isGreatest_abs_image_Icc {left right : ℝ} (hOrder : left ≤ right) :
    IsGreatest (abs '' Icc left right) (max |left| |right|) := by
  have hAbs (x : ℝ) (hx : x ∈ Icc left right) : |x| ≤ max |left| |right| :=
    abs_le.mpr ⟨(neg_le_neg (le_max_left |left| |right|)).trans ((neg_abs_le left).trans hx.1),
      hx.2.trans ((le_abs_self right).trans (le_max_right |left| |right|))⟩
  constructor
  · rcases le_total |left| |right| with h | h
    · rw [max_eq_right h]
      exact ⟨right, ⟨hOrder, le_rfl⟩, rfl⟩
    · rw [max_eq_left h]
      exact ⟨left, ⟨le_rfl, hOrder⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hAbs x hx

theorem abs_le_max_abs_endpoints {left right x : ℝ} (hx : x ∈ Icc left right) :
    |x| ≤ max |left| |right| :=
  (isGreatest_abs_image_Icc (hx.1.trans hx.2)).2 ⟨x, hx, rfl⟩

end DropFormation.Manuscript.S08.BootstrapContinuationChart
