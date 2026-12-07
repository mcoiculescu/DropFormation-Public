import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Rational inequalities in the gain estimate of Lemma 4.1

These are the inequalities for the first moment of \(U\) and the
constant multiplying the covariance estimate. The measure and the
covariance identities belong to the analytic part of the proof.
-/

namespace DropFormation.Manuscript.S04.Lemma01GainArithmetic

noncomputable section

def profileMean (c : ℝ) : ℝ := 4 * c / (3 * (c - 1))

def ratioMean (c : ℝ) : ℝ := 4 * (c + 3) * (c - 2) / (3 * c * (c - 1) * (c + 1))

theorem one_third_le_ratioMean {c : ℝ} (hl : 10 / 3 < c) (hu : c < 67 / 20) :
    1 / 3 ≤ ratioMean c := by
  have hc₀ : 0 < c := by linarith
  have hc₁ : 0 < c - 1 := by linarith
  have hc₂ : 0 < c + 1 := by linarith
  have hden : 0 < 3 * c * (c - 1) * (c + 1) := by positivity
  have hc : 0 ≤ c := by linarith
  have hsq := (sq_lt_sq₀ hc (by norm_num : 0 ≤ (67 / 20 : ℝ))).mpr hu
  have hprod : 0 ≤ (c - 3) * (8 + c - c ^ 2) :=
    mul_nonneg (by linarith) (by linarith)
  unfold ratioMean
  exact (le_div_iff₀ hden).mpr (by nlinarith only [hprod])

theorem profileMean_le {c : ℝ} (hl : 10 / 3 < c) :
    profileMean c ≤ 40 / 21 := by
  unfold profileMean
  exact (div_le_iff₀ (show 0 < 3 * (c - 1) by linarith)).mpr (by linarith)

theorem jensenRemainder_le {c z : ℝ} (hl : 10 / 3 < c) (hz : 1 / 3 ≤ z) :
    profileMean c - c * z - (c + 1) * z ^ 2 ≤ 59 / 189 := by
  have hcz : 10 / 9 ≤ c * z :=
    (show (10 / 3 : ℝ) * (1 / 3) ≤ c * z from
      mul_le_mul hl.le hz (by norm_num) (by linarith)).trans_eq' (by norm_num)
  have hzsq : (1 / 3 : ℝ) ^ 2 ≤ z ^ 2 :=
    (sq_le_sq₀ (by norm_num) (by linarith : 0 ≤ z)).mpr hz
  have hsq : 13 / 27 ≤ (c + 1) * z ^ 2 :=
    (show (13 / 3 : ℝ) * (1 / 3) ^ 2 ≤ (c + 1) * z ^ 2 from
      mul_le_mul (by linarith) hzsq (by norm_num) (by linarith)).trans_eq' (by norm_num)
  linarith only [profileMean_le hl, hcz, hsq]

theorem covarianceFactor_lt {c : ℝ} (hl : 10 / 3 < c) (hu : c < 67 / 20) :
    3 * ((c - 1) ^ 2 / 2) / (4 * ((5 - c) / 2)) < 8 / 3 := by
  have hden : 0 < 4 * ((5 - c) / 2) := by linarith
  have hsq : (c - 1) ^ 2 < (47 / 20 : ℝ) ^ 2 :=
    (sq_lt_sq₀ (by linarith) (by norm_num)).mpr (by linarith)
  exact (div_lt_iff₀ hden).mpr (by linarith only [hsq, hu])

end

end DropFormation.Manuscript.S04.Lemma01GainArithmetic
