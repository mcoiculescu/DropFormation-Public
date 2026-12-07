import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Tactic.Linarith

/-!
# The axial ramp cutoff in Lemma C.2

The cutoff rises linearly on the left unit ramp, is one between the
ramps, and falls linearly on the right unit ramp.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace DropFormation.Manuscript.AppC.Lemma02Ramp

noncomputable def cutoff (u v z : ℝ) : ℝ :=
  min 1 (max 0 (min (z - u) (v - z)))

noncomputable def cutoffSlope (u v z : ℝ) : ℝ :=
  if z ∈ Ioo u (u + 1) then 1 else if z ∈ Ioo (v - 1) v then -1 else 0

theorem continuous_cutoff (u v : ℝ) : Continuous (cutoff u v) :=
  continuous_const.min (continuous_const.max
    ((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id)))

theorem cutoff_nonneg (u v z : ℝ) : 0 ≤ cutoff u v z :=
  le_min zero_le_one (le_max_left ..)

theorem cutoff_le_one (u v z : ℝ) : cutoff u v z ≤ 1 := min_le_left ..

theorem cutoff_eq_zero_of_le {u v z : ℝ} (hz : z ≤ u) : cutoff u v z = 0 := by
  unfold cutoff
  rw [max_eq_left ((min_le_left ..).trans (sub_nonpos.mpr hz)), min_eq_right zero_le_one]

theorem cutoff_eq_zero_of_ge {u v z : ℝ} (hz : v ≤ z) : cutoff u v z = 0 := by
  unfold cutoff
  rw [max_eq_left ((min_le_right ..).trans (sub_nonpos.mpr hz)), min_eq_right zero_le_one]

theorem cutoff_eq_one {u v z : ℝ} (h₁ : u + 1 ≤ z) (h₂ : z ≤ v - 1) : cutoff u v z = 1 := by
  unfold cutoff
  exact min_eq_left ((le_min (by linarith only [h₁]) (by linarith only [h₂])).trans
    (le_max_right ..))

theorem cutoff_eq_leftRamp {u v z : ℝ} (h : u + 2 ≤ v) (h₁ : u ≤ z) (h₂ : z ≤ u + 1) :
    cutoff u v z = z - u := by
  unfold cutoff
  rw [min_eq_left (show z - u ≤ v - z by linarith only [h, h₂]),
    max_eq_right (sub_nonneg.mpr h₁), min_eq_right (show z - u ≤ 1 by linarith only [h₂])]

theorem cutoff_eq_rightRamp {u v z : ℝ} (h : u + 2 ≤ v) (h₁ : v - 1 ≤ z) (h₂ : z ≤ v) :
    cutoff u v z = v - z := by
  unfold cutoff
  rw [min_eq_right (show v - z ≤ z - u by linarith only [h, h₁]),
    max_eq_right (sub_nonneg.mpr h₂), min_eq_right (show v - z ≤ 1 by linarith only [h₁])]

theorem cutoffSlope_eq_zero {u v z : ℝ} (h₁ : z ∉ Ioo u (u + 1)) (h₂ : z ∉ Ioo (v - 1) v) :
    cutoffSlope u v z = 0 := by simp only [cutoffSlope, ite_eq_right h₁, ite_eq_right h₂]

theorem abs_cutoffSlope_le_one (u v z : ℝ) : |cutoffSlope u v z| ≤ 1 := by
  unfold cutoffSlope
  split_ifs <;> norm_num

theorem hasDerivAt_cutoff {u v z : ℝ} (h : u + 2 ≤ v)
    (hu : z ≠ u) (hu₁ : z ≠ u + 1) (hv₁ : z ≠ v - 1) (hv : z ≠ v) :
    HasDerivAt (cutoff u v) (cutoffSlope u v z) z := by
  rcases lt_or_gt_of_ne hu with hleft | hafter
  · have h₁ : z ∉ Ioo u (u + 1) := fun hz => (not_lt_of_ge hleft.le) hz.1
    have h₂ : z ∉ Ioo (v - 1) v := fun hz => by linarith only [hleft, hz.1, h]
    rw [cutoffSlope_eq_zero h₁ h₂]
    have hNear : ∀ᶠ x in 𝓝 z, x ∈ Iio u := Iio_mem_nhds hleft
    exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq <|
      hNear.mono fun _ hx => cutoff_eq_zero_of_le (le_of_lt hx)
  rcases lt_or_gt_of_ne hu₁ with hramp | hafterRamp
  · rw [cutoffSlope, ite_eq_left (show z ∈ Ioo u (u + 1) from ⟨hafter, hramp⟩)]
    have hNear : ∀ᶠ x in 𝓝 z, x ∈ Ioo u (u + 1) := Ioo_mem_nhds hafter hramp
    exact ((hasDerivAt_id z).sub_const u).congr_of_eventuallyEq <|
      hNear.mono fun _ hx => cutoff_eq_leftRamp h hx.1.le hx.2.le
  rcases lt_or_gt_of_ne hv₁ with hmiddle | hafterMiddle
  · have h₁ : z ∉ Ioo u (u + 1) := fun hz => (not_lt_of_ge hafterRamp.le) hz.2
    have h₂ : z ∉ Ioo (v - 1) v := fun hz => (not_lt_of_ge hmiddle.le) hz.1
    rw [cutoffSlope_eq_zero h₁ h₂]
    have hNear : ∀ᶠ x in 𝓝 z, x ∈ Ioo (u + 1) (v - 1) := Ioo_mem_nhds hafterRamp hmiddle
    exact (hasDerivAt_const z (1 : ℝ)).congr_of_eventuallyEq <|
      hNear.mono fun _ hx => cutoff_eq_one hx.1.le hx.2.le
  have h₁ : z ∉ Ioo u (u + 1) := fun hz => (not_lt_of_ge hafterRamp.le) hz.2
  rcases lt_or_gt_of_ne hv with hbefore | hright
  · rw [cutoffSlope, ite_eq_right h₁, ite_eq_left (show z ∈ Ioo (v - 1) v from ⟨hafterMiddle, hbefore⟩)]
    have hNear : ∀ᶠ x in 𝓝 z, x ∈ Ioo (v - 1) v := Ioo_mem_nhds hafterMiddle hbefore
    exact ((hasDerivAt_id z).const_sub v).congr_of_eventuallyEq <|
      hNear.mono fun _ hx => cutoff_eq_rightRamp h hx.1.le hx.2.le
  · have h₂ : z ∉ Ioo (v - 1) v := fun hz => (not_lt_of_ge hright.le) hz.2
    rw [cutoffSlope_eq_zero h₁ h₂]
    have hNear : ∀ᶠ x in 𝓝 z, x ∈ Ioi v := Ioi_mem_nhds hright
    exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq <|
      hNear.mono fun _ hx => cutoff_eq_zero_of_ge (le_of_lt hx)

theorem ae_hasDerivAt_cutoff {u v : ℝ} (h : u + 2 ≤ v) :
    ∀ᵐ z : ℝ, HasDerivAt (cutoff u v) (cutoffSlope u v z) z := by
  filter_upwards [volume.ae_ne u, volume.ae_ne (u + 1), volume.ae_ne (v - 1), volume.ae_ne v]
    with _ hu hu₁ hv₁ hv using hasDerivAt_cutoff h hu hu₁ hv₁ hv

end DropFormation.Manuscript.AppC.Lemma02Ramp
