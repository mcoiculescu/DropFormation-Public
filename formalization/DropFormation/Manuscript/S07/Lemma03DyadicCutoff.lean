import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth dyadic cutoffs used in Lemma 7.3

The low block equals one on `[-1, 1]` and vanishes outside `[-2, 2]`.
Successive dilates give the high blocks and their telescoping partition.
The enlarged high cutoff equals one on the full rescaled support of a high
block and vanishes on a neighborhood of the origin.
-/

open Set
open scoped BigOperators ContDiff

namespace DropFormation.Manuscript.S07.Lemma03DyadicCutoff

/-- Smooth low cutoff with a unit plateau. -/
noncomputable def low (x : ℝ) : ℝ :=
  Real.smoothTransition (2 - x) * Real.smoothTransition (2 + x)

theorem contDiff_low : ContDiff ℝ ∞ low := by
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

theorem low_eq_one {x : ℝ} (hx : |x| ≤ 1) : low x = 1 := by
  have hx' := abs_le.mp hx
  simp [low, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 - x by linarith [hx'.2]),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 2 + x by linarith [hx'.1])]

theorem low_eq_zero {x : ℝ} (hx : 2 ≤ |x|) : low x = 0 := by
  rcases le_abs.mp hx with h | h
  · simp [low, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)]
  · simp [low, Real.smoothTransition.zero_of_nonpos (show 2 + x ≤ 0 by linarith)]

/-- The first high block, in rescaled frequency. -/
noncomputable def high (x : ℝ) : ℝ := low (x / 2) - low x

theorem contDiff_high : ContDiff ℝ ∞ high := by
  exact (contDiff_low.comp (contDiff_id.div_const 2)).sub contDiff_low

theorem high_eq_zero_of_le {x : ℝ} (hx : |x| ≤ 1) : high x = 0 := by
  have hhalf : |x / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  rw [high, low_eq_one hhalf, low_eq_one hx, sub_self]

theorem high_eq_zero_of_ge {x : ℝ} (hx : 4 ≤ |x|) : high x = 0 := by
  have hhalf : 2 ≤ |x / 2| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  rw [high, low_eq_zero hhalf, low_eq_zero (by linarith : 2 ≤ |x|), sub_self]

/-- Dyadic cutoff `Δ₀` followed by the high cutoffs `Δⱼ₊₁`. -/
noncomputable def block : ℕ → ℝ → ℝ
  | 0 => low
  | n + 1 => fun x => low (x / (2 : ℝ) ^ (n + 1)) - low (x / (2 : ℝ) ^ n)

theorem block_succ_eq_high (n : ℕ) (x : ℝ) :
    block (n + 1) x = high (x / (2 : ℝ) ^ n) := by
  rw [block, high, div_div, pow_succ]

theorem contDiff_block (n : ℕ) : ContDiff ℝ ∞ (block n) := by
  cases n with
  | zero => exact contDiff_low
  | succ n =>
    simp only [show block (n + 1) = (fun x => high (x / (2 : ℝ) ^ n)) from
      funext (block_succ_eq_high n)]
    exact contDiff_high.comp (contDiff_id.div_const (2 ^ n))

/-- The finite partition telescopes to the corresponding low cutoff. -/
theorem sum_block (n : ℕ) (x : ℝ) :
    (∑ j ∈ Finset.range (n + 1), block j x) = low (x / (2 : ℝ) ^ n) := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, block]
    ring

theorem sum_block_eq_one {n : ℕ} {x : ℝ} (hx : |x| ≤ (2 : ℝ) ^ n) :
    (∑ j ∈ Finset.range (n + 1), block j x) = 1 := by
  rw [sum_block]
  apply low_eq_one
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
  exact (div_le_one (by positivity)).mpr hx

/-- The positive part of the enlarged cutoff, equal to one on `[1, 4]`. -/
noncomputable def positiveCutoff (x : ℝ) : ℝ :=
  Real.smoothTransition (2 * x - 1) * Real.smoothTransition (5 - x)

theorem contDiff_positiveCutoff : ContDiff ℝ ∞ positiveCutoff := by
  exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem positiveCutoff_eq_zero_of_le {x : ℝ} (hx : x ≤ 1 / 2) : positiveCutoff x = 0 := by
  simp [positiveCutoff, Real.smoothTransition.zero_of_nonpos (show 2 * x - 1 ≤ 0 by linarith)]

theorem positiveCutoff_eq_zero_of_ge {x : ℝ} (hx : 5 ≤ x) : positiveCutoff x = 0 := by
  simp [positiveCutoff, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)]

theorem positiveCutoff_eq_one {x : ℝ} (hx : x ∈ Icc 1 4) : positiveCutoff x = 1 := by
  simp [positiveCutoff,
    Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * x - 1 by linarith [hx.1]),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 5 - x by linarith [hx.2])]

theorem hasCompactSupport_positiveCutoff : HasCompactSupport positiveCutoff := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (1 / 2) 5) isCompact_Icc
  intro x hx
  exact ⟨le_of_not_gt (fun h => hx (positiveCutoff_eq_zero_of_le h.le)),
    le_of_not_gt (fun h => hx (positiveCutoff_eq_zero_of_ge h.le))⟩

/-- A smooth enlarged cutoff for the rescaled high block. -/
noncomputable def enlarged (x : ℝ) : ℝ := positiveCutoff x + positiveCutoff (-x)

theorem enlarged_eq_one {x : ℝ} (hx : |x| ∈ Icc 1 4) : enlarged x = 1 := by
  by_cases hx0 : 0 ≤ x
  · rw [abs_of_nonneg hx0] at hx
    rw [enlarged, positiveCutoff_eq_one hx, positiveCutoff_eq_zero_of_le (by linarith), add_zero]
  · have hxn : x ≤ 0 := le_of_not_ge hx0
    rw [abs_of_nonpos hxn] at hx
    rw [enlarged, positiveCutoff_eq_one hx, positiveCutoff_eq_zero_of_le (by linarith), zero_add]

/-- Multiplication by the enlarged cutoff leaves the high block unchanged. -/
theorem enlarged_mul_high (x : ℝ) : enlarged x * high x = high x := by
  by_cases hx : |x| ∈ Icc 1 4
  · rw [enlarged_eq_one hx, one_mul]
  · by_cases hleft : |x| ≤ 1
    · rw [high_eq_zero_of_le hleft, mul_zero]
    · have hright : 4 ≤ |x| := by
        exact le_of_not_ge (fun h => hx ⟨le_of_not_ge hleft, h⟩)
      rw [high_eq_zero_of_ge hright, mul_zero]

end DropFormation.Manuscript.S07.Lemma03DyadicCutoff
