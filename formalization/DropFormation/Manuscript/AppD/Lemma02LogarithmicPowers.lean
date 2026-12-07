import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Absorbing polynomial factors on the logarithmic D.2 window
-/

namespace DropFormation.Manuscript.AppD.Lemma02LogarithmicPowers

open Filter Set
open scoped Topology

/-- Every fixed polynomial factor in the window width is absorbed by
an arbitrarily small positive power of the frame parameter. -/
theorem exists_logarithmic_power_threshold {M₂ A p r ε : ℝ}
    (hM₂ : 0 < M₂) (hA : 0 ≤ A) (hp : 0 ≤ p) (hr : 0 < r) (hε : 0 < ε) :
    ∃ u₀ > (0 : ℝ), ∀ {u M : ℝ}, 0 < u → u ≤ u₀ → 1 ≤ M →
      M ≤ 2 * M₂ * Real.log (1 / u) → A * (1 + M) ^ p * u ^ r ≤ ε := by
  let C := A * (4 * M₂) ^ p
  have hAsym := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero p (neg_lt_zero.mpr hr)).tendsto_div_nhds_zero
  have hPow : Tendsto (fun u : ℝ => |Real.log u| ^ p * u ^ r) (𝓝[>] 0) (𝓝 0) := by
    apply hAsym.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    change |Real.log u| ^ p / u ^ (-r) = |Real.log u| ^ p * u ^ r
    change 0 < u at hu
    rw [Real.rpow_neg hu.le, div_inv_eq_mul]
  have hT : Tendsto (fun u : ℝ => C * (|Real.log u| ^ p * u ^ r)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hPow.const_mul C
  obtain ⟨b, hb, hSmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hT.eventually_lt_const hε)
  refine ⟨b / 2, half_pos hb, ?_⟩
  intro u M hu hu₀ hM hUpper
  have huB : u < b := hu₀.trans_lt (half_lt_self hb)
  have hBound : 1 + M ≤ (4 * M₂) * |Real.log u| := by
    have hl : Real.log (1 / u) ≤ |Real.log u| := by
      rw [one_div, Real.log_inv]
      exact neg_le_abs _
    have hWidth := hUpper.trans (mul_le_mul_of_nonneg_left hl (by positivity))
    linarith only [hM, hWidth, show (4 * M₂) * |Real.log u| = 2 * ((2 * M₂) * |Real.log u|) by ring]
  calc
    _ ≤ A * (((4 * M₂) * |Real.log u|) ^ p) * u ^ r := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (by linarith only [hM]) hBound hp) hA) (Real.rpow_nonneg hu.le _)
    _ = C * (|Real.log u| ^ p * u ^ r) := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 4 * M₂) (abs_nonneg _)]
      dsimp only [C]
      ring
    _ ≤ _ := (hSmall (show u ∈ Ioo (0 : ℝ) b from ⟨hu, huB⟩)).le

/-- The discarded power in the remote term absorbs its polynomial
coefficient before the order-eight estimate is used. -/
theorem exists_logarithmic_remote_eighthPower_threshold {M₂ A p : ℝ}
    (hM₂ : 0 < M₂) (hA : 0 ≤ A) (hp : 0 ≤ p) :
    ∃ u₀ > (0 : ℝ), ∀ {u M : ℝ}, 0 < u → u ≤ u₀ → 1 ≤ M →
      M ≤ 2 * M₂ * Real.log (1 / u) →
      A * (1 + M) ^ p * u ^ (10 : ℕ) ≤ u ^ (8 : ℕ) := by
  obtain ⟨u₀, hu₀, hSmall⟩ := exists_logarithmic_power_threshold hM₂ hA hp
    (show (0 : ℝ) < 2 by norm_num) (show (0 : ℝ) < 1 by norm_num)
  refine ⟨u₀, hu₀, ?_⟩
  intro u M hu hv hM hWidth
  have h := hSmall hu hv hM hWidth
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  calc
    _ = (A * (1 + M) ^ p * u ^ (2 : ℕ)) * u ^ (8 : ℕ) := by ring
    _ ≤ 1 * u ^ (8 : ℕ) := mul_le_mul_of_nonneg_right h (pow_nonneg hu.le _)
    _ = _ := one_mul _

end DropFormation.Manuscript.AppD.Lemma02LogarithmicPowers
