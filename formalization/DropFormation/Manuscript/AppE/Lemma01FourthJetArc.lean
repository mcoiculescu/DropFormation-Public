import DropFormation.Manuscript.AppE.Lemma01PairArcBounds
import Mathlib.Tactic.GCongr

/-!
# The fourth-jet increment on a short label arc
-/

namespace DropFormation.Manuscript.AppE.Lemma01FourthJetArc

open Set

/-- The homogeneous derivative of `a₄` has the common weight supplied by
the fourth and fifth pointwise jet estimates. -/
theorem abs_fourthJetDerivative_num_le {a₁ a₄ a₅ b ν U₁ U₄ U₅ : ℝ}
    (hb : 0 < b) (hb₁ : b ≤ 1) (hν : ν ≤ 5) (hU₁ : 0 ≤ U₁) (hU₄ : 0 ≤ U₄)
    (h₁ : |a₁| ≤ U₁ * b) (h₄ : |a₄| ≤ U₄ * b ^ (4 : ℕ)) (h₅ : |a₅| ≤ U₅ * b ^ ν) :
    |3 * a₁ * a₄ + a₅| ≤ (3 * U₁ * U₄ + U₅) * b ^ ν := by
  have hPower : b ^ (5 : ℕ) ≤ b ^ ν := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hb hb₁ hν
  have hProduct : |3 * a₁ * a₄| ≤ (3 * U₁ * U₄) * b ^ (5 : ℕ) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num)]
    calc
      _ ≤ (3 * (U₁ * b)) * (U₄ * b ^ (4 : ℕ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₄ (abs_nonneg _)
          (by positivity)
      _ = _ := by ring
  calc
    _ ≤ |3 * a₁ * a₄| + |a₅| := abs_add_le _ _
    _ ≤ (3 * U₁ * U₄) * b ^ ν + U₅ * b ^ ν :=
      add_le_add (hProduct.trans (mul_le_mul_of_nonneg_left hPower (by positivity))) h₅
    _ = _ := by ring

/-- Radius comparability transports the homogeneous derivative bound to
the shorter lift's fixed first-label scale. The choices `ν=κ` and `ν=5`
give the first-contact and initial-trace estimates, respectively. -/
theorem fourthJet_increment_on_shortArc {H a₁ a₄ a₅ : ℝ → ℝ}
    {x y ε ω ν U₁ U₄ U₅ : ℝ}
    (hε : 0 < ε) (hω : ω ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (0 : ℝ) 5)
    (hU₁ : 0 ≤ U₁) (hU₄ : 0 ≤ U₄) (hU₅ : 0 ≤ U₅)
    (hH : ∀ u ∈ uIcc x y, 0 < H u) (hRatio : ∀ u ∈ uIcc x y, |H u / H x - 1| ≤ 0.01)
    (hSmall : ∀ u ∈ uIcc x y, ε * H u ^ ω ≤ 1)
    (ha₁ : ∀ u ∈ uIcc x y, |a₁ u| ≤ U₁ * (ε * H u ^ ω))
    (ha₄ : ∀ u ∈ uIcc x y, |a₄ u| ≤ U₄ * (ε * H u ^ ω) ^ (4 : ℕ))
    (ha₅ : ∀ u ∈ uIcc x y, |a₅ u| ≤ U₅ * (ε * H u ^ ω) ^ ν)
    (hDeriv : ∀ u ∈ uIcc x y,
      HasDerivAt a₄ ((3 * a₁ u * a₄ u + a₅ u) / H u ^ (3 : ℕ)) u) :
    |a₄ x - a₄ y| ≤
      (256 * (3 * U₁ * U₄ + U₅)) * (ε * H x ^ ω) ^ ν * (|y - x| / H x ^ (3 : ℕ)) := by
  let b (u : ℝ) := ε * H u ^ ω
  let C := 3 * U₁ * U₄ + U₅
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hHx := hH x left_mem_uIcc
  have hb (u : ℝ) (hu : u ∈ uIcc x y) : 0 < b u :=
    mul_pos hε (Real.rpow_pos_of_pos (hH u hu) ω)
  have hDerivative (u : ℝ) (hu : u ∈ uIcc x y) :
      |(3 * a₁ u * a₄ u + a₅ u) / H u ^ (3 : ℕ)| ≤ (256 * C) * b x ^ ν / H x ^ (3 : ℕ) := by
    have hHu := hH u hu
    have ⟨hLo, hHi⟩ := abs_le.mp (hRatio u hu)
    have hRlo : H x / 2 ≤ H u := by
      have hHalf := (le_div_iff₀ hHx).mp (show (1 / 2 : ℝ) ≤ H u / H x by linarith only [hLo])
      linarith only [hHalf]
    have hRhi : H u / H x ≤ 2 := by linarith only [hHi]
    have hPower : (H u / H x) ^ ω ≤ 2 :=
      (Real.rpow_le_rpow (div_nonneg hHu.le hHx.le) hRhi hω.1).trans
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hω.2).trans_eq (Real.rpow_one _))
    have hbR : b u ≤ 2 * b x := by
      have hDiv : b u / b x = (H u / H x) ^ ω := by
        dsimp only [b]
        rw [mul_div_mul_left _ _ hε.ne', Real.div_rpow hHu.le hHx.le]
      rw [← hDiv] at hPower
      exact (div_le_iff₀ (hb x left_mem_uIcc)).mp hPower
    have hbν : b u ^ ν ≤ 32 * b x ^ ν := by
      calc
        _ ≤ (2 * b x) ^ ν := Real.rpow_le_rpow (hb u hu).le hbR hν.1
        _ = (2 : ℝ) ^ ν * b x ^ ν := Real.mul_rpow (by norm_num) (hb x left_mem_uIcc).le
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hb x left_mem_uIcc).le _)
          apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hν.2).trans
          rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num
    have hPowerH : (H x / 2) ^ (3 : ℕ) ≤ H u ^ (3 : ℕ) := by gcongr
    rw [abs_div, abs_of_pos (pow_pos hHu 3)]
    calc
      _ ≤ (C * b u ^ ν) / H u ^ (3 : ℕ) := div_le_div_of_nonneg_right
        (abs_fourthJetDerivative_num_le (hb u hu) (hSmall u hu) hν.2 hU₁ hU₄
          (ha₁ u hu) (ha₄ u hu) (ha₅ u hu)) (pow_nonneg hHu.le _)
      _ ≤ (C * (32 * b x ^ ν)) / H u ^ (3 : ℕ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbν hC) (pow_nonneg hHu.le _)
      _ ≤ (C * (32 * b x ^ ν)) / (H x / 2) ^ (3 : ℕ) :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos (half_pos hHx) 3) hPowerH
      _ = _ := by rw [div_pow]; norm_num; ring
  have hMean := (convex_uIcc (𝕜 := ℝ) x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hDeriv u hu).hasDerivWithinAt)
    (fun u hu => by simpa only [Real.norm_eq_abs] using hDerivative u hu) right_mem_uIcc left_mem_uIcc
  change |a₄ x - a₄ y| ≤ (256 * C) * b x ^ ν * (|y - x| / H x ^ (3 : ℕ))
  have hBound : |a₄ x - a₄ y| ≤ ((256 * C) * b x ^ ν / H x ^ (3 : ℕ)) * |y - x| := by
    simpa only [Real.norm_eq_abs, abs_sub_comm x y] using hMean
  exact hBound.trans_eq (by ring)

end DropFormation.Manuscript.AppE.Lemma01FourthJetArc
