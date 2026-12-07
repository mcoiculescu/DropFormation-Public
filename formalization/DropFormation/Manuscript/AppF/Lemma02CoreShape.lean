import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The regular core part of the bootstrap shape estimate
-/

namespace DropFormation.Manuscript.AppF.Lemma02CoreShape

open Set

private theorem hasDerivAt_shape_derivative {Y : ℝ → ℝ} (hY : ContDiff ℝ 4 Y)
    {j : ℕ} (hj : j < 4) (s : ℝ) :
    HasDerivAt (iteratedDeriv j Y) (iteratedDeriv (j+1) Y s) s := by
  rw [iteratedDeriv_succ]
  exact (hY.differentiable_iteratedDeriv j (by exact_mod_cast hj) s).hasDerivAt

/-- The third and fourth derivative bounds on the core, together with the
initial slope and curvature normalization, bound all four core derivatives. -/
theorem core_shape_derivatives {Y : ℝ → ℝ} {ζc D N : ℝ}
    (hY : ContDiff ℝ 4 Y) (hζ : 0 ≤ ζc) (hζ₁ : ζc ≤ 1)
    (hD : 0 ≤ D) (hN : |iteratedDeriv 2 Y 0| + D ≤ N)
    (hFirst : iteratedDeriv 1 Y 0 = 0)
    (hCore : ∀ y, |y| ≤ ζc → |iteratedDeriv 3 Y y| ≤ D ∧ |iteratedDeriv 4 Y y| ≤ D) :
    ∀ z : ℝ, |z| ≤ ζc → 1 ≤ Y z → ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
      |iteratedDeriv j Y z| ≤ (16*N) * Y z / (Real.sqrt (1+z^2))^j := by
  have hz0 : (0 : ℝ) ∈ Icc (-ζc) ζc := ⟨by linarith, hζ⟩
  have hN₀ : 0 ≤ N := (add_nonneg (abs_nonneg _) hD).trans hN
  have hSecond (s : ℝ) (hs : |s| ≤ ζc) : |iteratedDeriv 2 Y s| ≤ N := by
    have hS : s ∈ Icc (-ζc) ζc := abs_le.mp hs
    have hL := (convex_Icc (-ζc) ζc).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hasDerivAt_shape_derivative hY (j := 2) (by norm_num) y).hasDerivWithinAt)
      (fun y hy => by rw [Real.norm_eq_abs]; exact (hCore y (abs_le.mpr hy)).1)
      hz0 hS
    have hSub : |iteratedDeriv 2 Y s - iteratedDeriv 2 Y 0| ≤ D * |s| := by
      simpa only [Real.norm_eq_abs, sub_zero] using hL
    calc
      |iteratedDeriv 2 Y s| ≤ |iteratedDeriv 2 Y s - iteratedDeriv 2 Y 0| +
          |iteratedDeriv 2 Y 0| := by
        simpa only [sub_add_cancel] using abs_add_le
          (iteratedDeriv 2 Y s - iteratedDeriv 2 Y 0) (iteratedDeriv 2 Y 0)
      _ ≤ D * |s| + |iteratedDeriv 2 Y 0| := add_le_add hSub le_rfl
      _ ≤ N := by linarith [mul_le_mul_of_nonneg_left (hs.trans hζ₁) hD]
  have hFirst' (s : ℝ) (hs : |s| ≤ ζc) : |iteratedDeriv 1 Y s| ≤ N := by
    have hS : s ∈ Icc (-ζc) ζc := abs_le.mp hs
    have hL := (convex_Icc (-ζc) ζc).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hasDerivAt_shape_derivative hY (j := 1) (by norm_num) y).hasDerivWithinAt)
      (fun y hy => by rw [Real.norm_eq_abs]; exact hSecond y (abs_le.mpr hy))
      hz0 hS
    have hSub : |iteratedDeriv 1 Y s| ≤ N * |s| := by
      simpa only [Real.norm_eq_abs, hFirst, sub_zero] using hL
    exact hSub.trans (mul_le_of_le_one_right hN₀ (hs.trans hζ₁))
  intro z hz hHeight j hj hj₄
  have hRaw : |iteratedDeriv j Y z| ≤ N := by
    have hDle : D ≤ N := by linarith [abs_nonneg (iteratedDeriv 2 Y 0)]
    interval_cases j
    · exact hFirst' z hz
    · exact hSecond z hz
    · exact (hCore z hz).1.trans hDle
    · exact (hCore z hz).2.trans hDle
  let W := Real.sqrt (1+z^2)
  have hW : 0 < W := Real.sqrt_pos.mpr (by positivity)
  have hw₂ : W ≤ 2 := by
    have hZsq : z^2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg z) (hz.trans hζ₁) 2
    calc
      W ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := by
        rw [show (4 : ℝ)=2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  have hWpow : W^j ≤ 16 := (pow_le_pow_left₀ hW.le hw₂ j).trans
    ((pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hj₄).trans_eq (by norm_num))
  have hYN : 16*N ≤ 16*N*Y z := le_mul_of_one_le_right (by positivity) hHeight
  apply (le_div_iff₀ (pow_pos hW _)).2
  exact (mul_le_mul hRaw hWpow (pow_nonneg hW.le _) hN₀).trans
    (by simpa only [mul_comm] using hYN)

end DropFormation.Manuscript.AppF.Lemma02CoreShape
