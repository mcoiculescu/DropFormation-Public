import DropFormation.Manuscript.AppF.Lemma03

/-!
# Derivative order in a radius frame
-/

namespace DropFormation.Manuscript.AppF.FrameJet

open Lemma03

/-- The radius-frame identity for a jet of arbitrary positive order. -/
theorem frame_jet_of_contDiff {h : ℝ → ℝ} {Z ρ : ℝ} {j : ℕ}
    (hhj : ContDiff ℝ j h) (hρ : 0 < ρ) (hj : 1 ≤ j) (x : ℝ) :
    jet (radiusFrame h Z ρ) j x = jet h j (Z + ρ * x) := by
  have hhshift : ContDiff ℝ j (fun z => h (Z + z)) :=
    hhj.comp (contDiff_const.add contDiff_id)
  have hscale : iteratedDeriv j (radiusFrame h Z ρ) x =
      ρ ^ (j - 1) * iteratedDeriv j h (Z + ρ * x) := by
    unfold radiusFrame
    rw [iteratedDeriv_div_const]
    have heq := congrFun (iteratedDeriv_comp_const_mul hhshift ρ) x
    change iteratedDeriv j (fun t => h (Z + ρ * t)) x =
      ρ ^ j * iteratedDeriv j (fun t => h (Z + t)) (ρ * x) at heq
    rw [heq, iteratedDeriv_comp_const_add]
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    change ρ ^ (k + 1) * iteratedDeriv (k + 1) h (Z + ρ * x) / ρ =
      ρ ^ k * iteratedDeriv (k + 1) h (Z + ρ * x)
    rw [pow_succ, mul_right_comm (ρ ^ k) ρ, mul_div_cancel_right₀ _ hρ.ne']
  unfold jet
  rw [hscale]
  unfold radiusFrame
  rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hρ.ne')]

/-- A lower radius bound converts a dimensionless jet bound to an ordinary derivative bound. -/
theorem frameDerivative_le_of_jet {h : ℝ → ℝ} {x A : ℝ} {j : ℕ}
    (hHeight : (1 / 2 : ℝ) ≤ h x) (hJet : |jet h j x| ≤ A) :
    |iteratedDeriv j h x| ≤ (2 : ℝ) ^ (j - 1) * A := by
  have hh : 0 ≤ h x := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hHeight
  have hp : 0 < (1 / 2 : ℝ) ^ (j - 1) := pow_pos (by norm_num) _
  unfold jet at hJet
  rw [abs_mul, abs_of_nonneg (pow_nonneg hh _)] at hJet
  have hPower := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hHeight (j - 1)
  have hBound := (mul_le_mul_of_nonneg_right hPower (abs_nonneg _)).trans hJet
  calc
    _ ≤ A / (1 / 2 : ℝ) ^ (j - 1) :=
      (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hBound)
    _ = _ := by rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]

end DropFormation.Manuscript.AppF.FrameJet
