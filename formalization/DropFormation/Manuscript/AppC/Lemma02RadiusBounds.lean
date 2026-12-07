import DropFormation.Manuscript.AppC.Lemma02RadiusSlab
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Order.DenselyOrdered

open MeasureTheory Set
open scoped ENNReal

namespace DropFormation.Manuscript.AppC.Lemma02RadiusSlab

open AppB.ScreenedPressureSlab Lemma02EnergyGeometry Lemma02RampCancellation

/-- The radius slabs have a common translated radius and measure bound. -/
theorem exists_uniform_radiusSlab_bounds : ∃ R : ℝ, 0 ≤ R ∧ ∃ V : ℝ≥0∞, V < ∞ ∧
    ∀ (h : ℝ → ℝ) (c : ℝ), h c ≤ 3 / 2 →
      (∀ z ∈ Ioo (c - h c) (c + h c), h z ≤ 11 / 10) →
      (∀ x ∈ radiusSlab h c, ‖x - axialShift c‖ ≤ R) ∧ volume (radiusSlab h c) ≤ V := by
  let T : Set Cartesian := unitSlab (fun _ => 11 / 10) (3 / 2)
  have hT : MeasurableSet T := (isOpen_unitSlab fun _ _ => continuousAt_const).measurableSet
  have hTbounded : Bornology.IsBounded T := isBounded_unitSlab le_rfl (fun _ _ => le_rfl)
  obtain ⟨R, hR⟩ := hTbounded.exists_norm_le
  refine ⟨max R 0, le_max_right _ _, volume T, hTbounded.measure_lt_top, fun h c hc hh => ?_⟩
  let S (x : Cartesian) := axialShift (-c) + x
  have hSub : radiusSlab h c ⊆ S ⁻¹' T := by
    rw [radiusSlab_eq_unitSlab_preimage]
    intro x hx
    change S x ∈ unitSlab (fun z => h (c + z)) (h c) at hx
    have hAxial := abs_lt.mp hx.1
    have hZ : c + (S x) 2 ∈ Ioo (c - h c) (c + h c) :=
      ⟨by linarith only [hAxial.1], by linarith only [hAxial.2]⟩
    exact ⟨hx.1.trans_le hc, hx.2.trans_le (hh _ hZ)⟩
  have hS (x : Cartesian) : S x = x - axialShift c := by
    change axialShift (-c) + x = x - axialShift c
    simp [axialShift, sub_eq_add_neg, add_comm]
  have hMeasure : MeasurePreserving S volume volume := measurePreserving_add_left volume _
  refine ⟨fun x hx => ?_, (measure_mono hSub).trans_eq (hMeasure.measure_preimage hT.nullMeasurableSet)⟩
  rw [← hS x]
  exact (hR (S x) (hSub hx)).trans (le_max_left _ _)

end DropFormation.Manuscript.AppC.Lemma02RadiusSlab

open Set

namespace DropFormation.Manuscript.AppC.Lemma02RadiusSlab

open AppB.ScreenedPressureSlab Lemma02EnergyGeometry Lemma02RampCancellation

/-- The local physical graph slabs have common inradius and diameter data for the divergence lift. -/
theorem exists_uniform_radiusSlab_starBall : ∃ D : ℝ, 0 ≤ D ∧ ∀ (h : ℝ → ℝ) (c : ℝ),
    Differentiable ℝ h → (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
    (∀ z, |deriv h z| ≤ 1 / 40) →
    IsOpen (radiusSlab h c) ∧ Bornology.IsBounded (radiusSlab h c) ∧ (radiusSlab h c).Nonempty ∧
      Metric.diam (radiusSlab h c) ≤ D ∧
      (∀ x ∈ Metric.ball (axialShift c) (1 / 4), StarConvex ℝ x (radiusSlab h c)) := by
  obtain ⟨R, hR, _, _, hU⟩ := exists_uniform_radiusSlab_bounds
  refine ⟨2 * R, by positivity, ?_⟩
  intro h c hh hBounds hD
  let H := fun z : ℝ => h (c + z)
  let S := radiusSlab h c
  let T (x : Cartesian) := axialShift (-c) + x
  have hT (x : Cartesian) : T x = x - axialShift c := by
    simp [T, axialShift, sub_eq_add_neg, add_comm]
  have hShift (x : Cartesian) (r : ℝ) (hx : x ∈ Metric.closedBall (axialShift c) r) :
      T x ∈ Metric.closedBall (0 : Cartesian) r := by
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero, hT] using hx
  have hSopen : IsOpen S := by
    change IsOpen (radiusSlab h c)
    rw [radiusSlab_eq_unitSlab_preimage]
    apply (isOpen_unitSlab (h := H) (a := h c) (fun _ _ =>
      (hh.continuous.comp (continuous_const.add continuous_id)).continuousAt)).preimage
    exact continuous_const.add continuous_id
  have hcMin : (1 / 2 : ℝ) ≤ h c := (by norm_num : (1 / 2 : ℝ) ≤ 9 / 10).trans (hBounds c).1
  have hcMax : h c ≤ 3 / 2 := (hBounds c).2.trans (by norm_num)
  have hSmall : Metric.closedBall (axialShift c) (1 / 4) ⊆ S := by
    change Metric.closedBall (axialShift c) (1 / 4) ⊆ radiusSlab h c
    rw [radiusSlab_eq_unitSlab_preimage]
    intro x hx
    exact closedBall_subset_unitSlab hcMin (fun z _ => (hBounds (c + z)).1) (hShift x _ hx)
  have hSNonempty : S.Nonempty := ⟨axialShift c, hSmall (by norm_num [Metric.mem_closedBall])⟩
  have hNorm := (hU h c hcMax (fun z _ => (hBounds z).2)).1
  have hLarge : S ⊆ Metric.closedBall (axialShift c) R := by
    intro x hx
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hNorm x hx
  refine ⟨hSopen, (Metric.isBounded_closedBall (x := axialShift c) (r := R)).subset hLarge,
    hSNonempty, Metric.diam_le_of_subset_closedBall hR hLarge, fun x hx => ?_⟩
  exact starConvex_radiusSlab hcMin hcMax (fun z _ => (hBounds z).1) (fun z _ => hh z)
    (fun z _ => hD z) (hShift x _ (Metric.ball_subset_closedBall hx))

/-- A radius slab contained in the finite tube stays inside the axial end planes. -/
theorem axialInterior_of_radiusSlab_subset {h : ℝ → ℝ} (hPos : ∀ z, 0 < h z)
    {a b c : ℝ} (hSub : radiusSlab h c ⊆ rampSlab h (Icc a b)) :
    Ioo (c - h c) (c + h c) ⊆ Ioo a b := by
  rw [← interior_Icc (a := a) (b := b)]
  apply interior_maximal _ isOpen_Ioo
  intro z hz
  let x := S02.Prop01Balance.sectionPoint (0 : Transverse) z
  have hx : x ∈ radiusSlab h c := by
    change z ∈ Ioo (c - h c) (c + h c) ∧
      ‖(WithLp.toLp 2 ![(0 : Transverse) 0, (0 : Transverse) 1] : Transverse)‖ < h z
    have hZero : (WithLp.toLp 2 ![(0 : Transverse) 0, (0 : Transverse) 1] : Transverse) = 0 := by
      ext i
      fin_cases i <;> rfl
    exact ⟨hz, by rw [hZero, norm_zero]; exact hPos z⟩
  exact (hSub hx).1

end DropFormation.Manuscript.AppC.Lemma02RadiusSlab
