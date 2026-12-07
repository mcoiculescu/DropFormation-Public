import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The logarithmic window width in Lemma F.4
-/

namespace DropFormation.Manuscript.AppF.Lemma04LogWidth

open Filter Set
open scoped Topology

/-- A threshold depending only on `M₂` gives the required range and smallness
for the logarithmic window simultaneously for all `C_D ≥ 3`. -/
theorem exists_log_width_threshold {M₂ : ℝ} (hM₂ : 0 < M₂) :
    ∃ u₀ > (0 : ℝ), ∀ {u C_D wρ : ℝ}, 0 < u → u ≤ u₀ → 3 ≤ C_D →
      u = C_D * wρ →
      let M := 2 * M₂ * Real.log (1 / u)
      M₂ * Real.log (1 / u) ≤ M ∧ M ≤ 2 * M₂ * Real.log (1 / u) ∧
        2 ≤ M ∧ (M + 3) * wρ ≤ 1 / 8 := by
  have hLogId : Tendsto (fun u : ℝ => Real.log u * u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have hId : Tendsto (fun u : ℝ => u) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hSum : Tendsto (fun u : ℝ => -(2 * M₂) * (Real.log u * u) + 3 * u)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hLogId.const_mul (-(2 * M₂))).add (hId.const_mul (3 : ℝ))
  have hWidth : Tendsto (fun u : ℝ => (2 * M₂ * Real.log (1 / u) + 3) * u)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    exact hSum.congr' (Eventually.of_forall fun u => by
      change -(2 * M₂) * (Real.log u * u) + 3 * u = (2 * M₂ * Real.log (1 / u) + 3) * u
      rw [one_div, Real.log_inv]
      ring)
  have hEventually : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      (2 * M₂ * Real.log (1 / u) + 3) * u < 1 / 8 :=
    hWidth.eventually_lt_const (by norm_num)
  obtain ⟨b, hb, hBound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hEventually
  have hbPos : 0 < b := hb
  refine ⟨min (b / 2) (Real.exp (-(1 / M₂))),
    lt_min (half_pos hbPos) (Real.exp_pos _), ?_⟩
  intro u C_D wρ hu hu₀ hCD hScale
  dsimp only
  have huB : u < b := (hu₀.trans (min_le_left _ _)).trans_lt (half_lt_self hbPos)
  have hLogLe := Real.log_le_log hu (hu₀.trans (min_le_right _ _))
  rw [Real.log_exp] at hLogLe
  have hLogLower : 1 / M₂ ≤ Real.log (1 / u) := by
    calc
      1 / M₂ ≤ -Real.log u := by linarith only [hLogLe]
      _ = Real.log (1 / u) := by rw [one_div, Real.log_inv]
  have hUnit : 1 ≤ M₂ * Real.log (1 / u) := by
    simpa only [mul_one_div_cancel hM₂.ne'] using
      mul_le_mul_of_nonneg_left hLogLower hM₂.le
  have hLo : M₂ * Real.log (1 / u) ≤ 2 * M₂ * Real.log (1 / u) := by
    rw [mul_assoc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2)
      (zero_le_one.trans hUnit)
  have hTwo : 2 ≤ 2 * M₂ * Real.log (1 / u) := by
    rw [mul_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hUnit (by norm_num : (0 : ℝ) ≤ 2)
  have hCDPos : 0 < C_D := (by norm_num : (0 : ℝ) < 3).trans_le hCD
  have hwρ : 0 ≤ wρ := (mul_nonneg_iff_right_nonneg_of_pos hCDPos).mp (hScale ▸ hu.le)
  have hwρu : wρ ≤ u := by
    rw [hScale]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right ((by norm_num : (1 : ℝ) ≤ 3).trans hCD) hwρ
  have hWidthAtU : (2 * M₂ * Real.log (1 / u) + 3) * u < 1 / 8 :=
    hBound (show u ∈ Ioo (0 : ℝ) b from ⟨hu, huB⟩)
  have hWidthNonneg : 0 ≤ 2 * M₂ * Real.log (1 / u) + 3 :=
    add_nonneg ((by norm_num : (0 : ℝ) ≤ 2).trans hTwo) (by norm_num)
  exact ⟨hLo, le_rfl, hTwo, (mul_le_mul_of_nonneg_left hwρu hWidthNonneg).trans hWidthAtU.le⟩

end DropFormation.Manuscript.AppF.Lemma04LogWidth
