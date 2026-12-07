import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Rescaling the comparison symbol in Lemma D.1

The comparison symbol is quadratic below unit frequency and linear above it.
These inequalities are the pointwise bounds integrated to control the rescaled
frequency function in the proof of Lemma D.1.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppD.Lemma01FrequencyScale

noncomputable def phi (x : ℝ) : ℝ := min (x ^ 2) x

theorem phi_mul_bounds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min y (y ^ 2) * phi x ≤ phi (x * y) ∧
      phi (x * y) ≤ max y (y ^ 2) * phi x := by
  have hlo : 0 ≤ min y (y ^ 2) := le_min hy (sq_nonneg y)
  have hhi : 0 ≤ max y (y ^ 2) := hy.trans (le_max_left _ _)
  unfold phi
  rw [mul_min_of_nonneg _ _ hhi]
  constructor
  · apply le_min
    · calc
        min y (y ^ 2) * min (x ^ 2) x
            ≤ min y (y ^ 2) * x ^ 2 := mul_le_mul_of_nonneg_left (min_le_left _ _) hlo
        _ ≤ y ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg x)
        _ = (x * y) ^ 2 := by ring
    · calc
        min y (y ^ 2) * min (x ^ 2) x
            ≤ min y (y ^ 2) * x := mul_le_mul_of_nonneg_left (min_le_right _ _) hlo
        _ ≤ y * x := mul_le_mul_of_nonneg_right (min_le_left _ _) hx
        _ = x * y := mul_comm y x
  · apply le_min
    · calc
        min ((x * y) ^ 2) (x * y) ≤ (x * y) ^ 2 := min_le_left _ _
        _ = y ^ 2 * x ^ 2 := by ring
        _ ≤ max y (y ^ 2) * x ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg x)
    · calc
        min ((x * y) ^ 2) (x * y) ≤ x * y := min_le_right _ _
        _ = y * x := mul_comm x y
        _ ≤ max y (y ^ 2) * x := mul_le_mul_of_nonneg_right (le_max_left _ _) hx

end DropFormation.Manuscript.AppD.Lemma01FrequencyScale
