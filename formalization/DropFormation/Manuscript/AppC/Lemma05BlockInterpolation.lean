import DropFormation.Manuscript.S07.Lemma03LineDyadicHolder
import DropFormation.Manuscript.S07.Lemma03DyadicSum

/-!
# Interpolating the line blocks in the moving-window argument

After Taylor subtraction and localization, the order-four and order-ten
Hölder estimates give the weighted high-block bounds at the five
intermediate orders.
-/

namespace DropFormation.Manuscript.AppC.Lemma05BlockInterpolation

open scoped ContDiff
open S07.Lemma03DyadicHolder S07.Lemma03LineDyadicHolder S07.Lemma03DyadicSum

private theorem scaled_lineHighBlock_le_holder {f : ℝ → ℝ} {N σ H : ℝ} {k : ℕ}
    (hN : 0 < N) (hσ : 0 ≤ σ) (hH : 0 ≤ H) (hf : ContDiff ℝ k f)
    (hbounded : ∀ x, |f x| ≤ H)
    (hholder : ∀ x y, |iteratedDeriv k f x - iteratedDeriv k f y| ≤ H * |x - y| ^ σ)
    (x : ℝ) :
    N ^ ((k : ℝ) + σ) * ‖lineHighBlock N f x‖ ≤ highKernelMoment ((k : ℝ) + σ) * H := by
  let s : ℝ := (k : ℝ) + σ
  have h := norm_lineHighBlock_le_holder hN hσ hH hf hbounded hholder x
  change N ^ s * ‖lineHighBlock N f x‖ ≤ highKernelMoment s * H
  calc
    _ ≤ N ^ s * (N ^ (-s) * highKernelMoment s * H) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hN.le _)
    _ = (N ^ s * N ^ (-s)) * (highKernelMoment s * H) := by ring
    _ = _ := by rw [← Real.rpow_add hN, add_neg_cancel, Real.rpow_zero, one_mul]

/-- The interpolation step at dyadic frequency, including the 5/6
exponent used for the ninth derivative in the moving-window commutator. -/
theorem scaled_lineHighBlock_le_interpolated {f : ℝ → ℝ} {N σ H₄ H₁₀ : ℝ} {k : ℕ}
    (hN : 0 < N) (hσ : 0 ≤ σ) (hk₀ : 1 ≤ k) (hk₁ : k ≤ 5)
    (hH₄ : 0 ≤ H₄) (hH₁₀ : 0 ≤ H₁₀) (hf : ContDiff ℝ 10 f)
    (hbounded₄ : ∀ x, |f x| ≤ H₄)
    (hbounded₁₀ : ∀ x, |f x| ≤ H₁₀)
    (hholder₄ : ∀ x y, |iteratedDeriv 4 f x - iteratedDeriv 4 f y| ≤ H₄ * |x - y| ^ σ)
    (hholder₁₀ : ∀ x y, |iteratedDeriv 10 f x - iteratedDeriv 10 f y| ≤ H₁₀ * |x - y| ^ σ)
    (x : ℝ) :
    N ^ (4 + σ + (k : ℝ)) * ‖lineHighBlock N f x‖ ≤
      (highKernelMoment (4 + σ) * H₄) ^ (1 - (k : ℝ) / 6) *
      (highKernelMoment (10 + σ) * H₁₀) ^ ((k : ℝ) / 6) := by
  let θ := (k : ℝ) / 6
  have hkpos : 0 < k := by omega
  have hθ₀ : 0 < θ := div_pos (by exact_mod_cast hkpos) (by norm_num)
  have hkR : (k : ℝ) ≤ 5 := by exact_mod_cast hk₁
  have hθ₁ : θ < 1 := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 6)).mpr (by linarith only [hkR])
  have h₄ : N ^ (4 + σ) * ‖lineHighBlock N f x‖ ≤ highKernelMoment (4 + σ) * H₄ := by
    simpa only [Nat.cast_ofNat] using scaled_lineHighBlock_le_holder hN hσ hH₄
      (hf.of_le (show (4 : ℕ∞ω) ≤ 10 by norm_num)) hbounded₄ hholder₄ x
  have h₁₀ : N ^ (10 + σ) * ‖lineHighBlock N f x‖ ≤ highKernelMoment (10 + σ) * H₁₀ := by
    simpa only [Nat.cast_ofNat] using
      scaled_lineHighBlock_le_holder hN hσ hH₁₀ hf hbounded₁₀ hholder₁₀ x
  have h := weighted_block_le_geometric hN (norm_nonneg (lineHighBlock N f x)) hθ₀ hθ₁ h₄ h₁₀
  have hExp : (1 - θ) * (4 + σ) + θ * (10 + σ) = 4 + σ + (k : ℝ) := by
    dsimp [θ]
    ring
  rw [hExp] at h
  exact h

/-- The sublinear ninth-derivative contribution can be absorbed by the
moving-window bootstrap threshold. -/
theorem exists_movingWindow_threshold {C B_D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ B_D)
    (B₀ : ℝ) : ∃ B : ℝ, B₀ ≤ B ∧ 0 < B ∧
      C * (1 + B_D + (1 + B) ^ (5 / 6 : ℝ)) < B / 2 := by
  let R := 1 + 8 * C + 8 * C * (1 + B_D) + max 0 B₀
  let B := R ^ (6 : ℕ)
  have hCD : 0 ≤ 8 * C * (1 + B_D) := by positivity
  have hMax : 0 ≤ max 0 B₀ := le_max_left _ _
  have hR : 1 ≤ R := by dsimp only [R]; linarith
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hRB : R ≤ B := le_self_pow₀ hR (by decide)
  have hB : 0 < B := hR₀.trans_le hRB
  have hB₀ : B₀ ≤ R := by dsimp only [R]; linarith only [hC, hCD, le_max_right (0 : ℝ) B₀]
  have hBR : 8 * C * (1 + B_D) ≤ B := (show _ ≤ R by dsimp only [R]; linarith).trans hRB
  have hCR : 8 * C ≤ R := by dsimp only [R]; linarith
  have hRpow : B ^ (5 / 6 : ℝ) = R ^ (5 : ℕ) := by
    dsimp only [B]
    rw [← Real.rpow_natCast_mul hR₀.le, show ((6 : ℕ) : ℝ) * (5 / 6) = (5 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hTwo : (2 : ℝ) ^ (5 / 6 : ℝ) ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  have hBpow : (1 + B) ^ (5 / 6 : ℝ) ≤ 2 * R ^ (5 : ℕ) := by
    calc
      _ ≤ (2 * B) ^ (5 / 6 : ℝ) := Real.rpow_le_rpow (by positivity)
        (by linarith only [hR.trans hRB]) (by norm_num)
      _ = (2 : ℝ) ^ (5 / 6 : ℝ) * R ^ (5 : ℕ) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hB.le, hRpow]
      _ ≤ _ := mul_le_mul_of_nonneg_right hTwo (pow_nonneg hR₀.le 5)
  have hProd : 8 * C * R ^ (5 : ℕ) ≤ B := by
    calc
      _ ≤ R * R ^ (5 : ℕ) := mul_le_mul_of_nonneg_right hCR (pow_nonneg hR₀.le 5)
      _ = B := (pow_succ' R 5).symm
  refine ⟨B, hB₀.trans hRB, hB, ?_⟩
  nlinarith only [hBR, hProd, hB, mul_le_mul_of_nonneg_left hBpow hC]

end DropFormation.Manuscript.AppC.Lemma05BlockInterpolation
