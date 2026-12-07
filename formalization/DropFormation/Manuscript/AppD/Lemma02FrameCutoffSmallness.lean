import DropFormation.Manuscript.AppC.Prop01Perturbation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The perturbation radius on the logarithmic frame in Lemma D.2

The upper logarithmic bound supplies the small graph perturbation required
by Proposition C.1. The lower logarithmic bound ensures that the inner
cutoff has scale at least one.
-/

namespace DropFormation.Manuscript.AppD.Lemma02FrameCutoff

open Filter Metric Set AppC.Prop01Perturbation
open scoped Topology

private theorem tendsto_log_cube_mul_self_nhdsGT_zero :
    Tendsto (fun u : ℝ => |Real.log u| ^ (3 : ℕ) * u) (𝓝[>] 0) (𝓝 0) := by
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (3 : ℝ)
    (show (-1 : ℝ) < 0 by norm_num)).tendsto_div_nhds_zero
  apply h.congr'
  exact Eventually.of_forall fun u => by
    change |Real.log u| ^ (3 : ℝ) / u ^ (-1 : ℝ) = |Real.log u| ^ (3 : ℕ) * u
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.rpow_neg_one, div_inv_eq_mul]

/-- The logarithmic frame eventually satisfies the precise cutoff-dependent
quarter-ball bound in Proposition C.1. -/
theorem exists_logarithmic_frame_threshold {C c₀ M₂ : ℝ}
    (hC : 0 ≤ C) (hc₀ : 0 < c₀) (hM₂ : 0 < M₂) :
    ∃ u₀ > (0 : ℝ), ∀ {u M : ℝ}, 0 < u → u ≤ u₀ →
      M₂ * Real.log (1 / u) ≤ M → M ≤ 2 * M₂ * Real.log (1 / u) →
      16 ≤ M ∧ C * (M * u) ≤ perturbationRadius c₀ M / 4 := by
  let A := 4 * C * (2 * M₂) ^ (3 : ℕ)
  have hTendsto : Tendsto (fun u : ℝ => A * (|Real.log u| ^ (3 : ℕ) * u))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_log_cube_mul_self_nhdsGT_zero.const_mul A
  have hEventually : ∀ᶠ u in 𝓝[>] (0 : ℝ), A * (|Real.log u| ^ (3 : ℕ) * u) < c₀ / 4 :=
    hTendsto.eventually_lt_const (by positivity)
  obtain ⟨b, hb, hBound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hEventually
  refine ⟨min (b / 2) (Real.exp (-(16 / M₂))), lt_min (half_pos hb) (Real.exp_pos _), ?_⟩
  intro u M hu hu₀ hLower hUpper
  have huB : u < b := (hu₀.trans (min_le_left _ _)).trans_lt (half_lt_self hb)
  have hLog := Real.log_le_log hu (hu₀.trans (min_le_right _ _))
  rw [Real.log_exp] at hLog
  have hWidth : 16 ≤ M := by
    have hLogLower : 16 / M₂ ≤ Real.log (1 / u) := by
      rw [one_div, Real.log_inv]
      linarith only [hLog]
    have hProduct : 16 ≤ M₂ * Real.log (1 / u) := by
      simpa only [mul_div_cancel₀ _ hM₂.ne'] using
        mul_le_mul_of_nonneg_left hLogLower hM₂.le
    exact hProduct.trans hLower
  refine ⟨hWidth, ?_⟩
  have hM₀ : 0 ≤ M := by linarith only [hWidth]
  have hOne : 1 ≤ 1 + M := le_add_of_nonneg_right hM₀
  have hPos : 0 < (1 + M) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hOne) _
  have hPow : (1 + M) ^ (3 / 2 : ℝ) ≤ (2 * M) ^ (2 : ℕ) := by
    calc
      _ ≤ (1 + M) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOne (by norm_num)
      _ = (1 + M) ^ (2 : ℕ) := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith only [hWidth]) 2
  have hMLog : M ≤ (2 * M₂) * |Real.log u| := by
    refine hUpper.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [one_div, Real.log_inv]
    exact neg_le_abs _
  have hMCubed := pow_le_pow_left₀ hM₀ hMLog 3
  have hScale : C * (M * u) * (1 + M) ^ (3 / 2 : ℝ) < c₀ / 4 := by
    calc
      _ ≤ C * (M * u) * (2 * M) ^ (2 : ℕ) := mul_le_mul_of_nonneg_left hPow (by positivity)
      _ = (4 * C * u) * M ^ (3 : ℕ) := by ring
      _ ≤ (4 * C * u) * ((2 * M₂) * |Real.log u|) ^ (3 : ℕ) :=
        mul_le_mul_of_nonneg_left hMCubed (by positivity)
      _ = A * (|Real.log u| ^ (3 : ℕ) * u) := by dsimp only [A]; ring
      _ < _ := hBound (show u ∈ Ioo (0 : ℝ) b from ⟨hu, huB⟩)
  calc
    _ ≤ (c₀ / 4) / (1 + M) ^ (3 / 2 : ℝ) := (le_div_iff₀ hPos).mpr hScale.le
    _ = _ := by
      simp only [perturbationRadius, Real.rpow_neg (zero_le_one.trans hOne), div_eq_mul_inv]
      ring

/-- A single threshold also absorbs the coefficient of the higher graded
jets, as required for the inner directions. -/
theorem exists_logarithmic_frame_graded_threshold {C D c₀ M₂ α : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hc₀ : 0 < c₀) (hM₂ : 0 < M₂) (hα : 0 < α) :
    ∃ u₀ > (0 : ℝ), ∀ {u M : ℝ}, 0 < u → u ≤ u₀ →
      M₂ * Real.log (1 / u) ≤ M → M ≤ 2 * M₂ * Real.log (1 / u) →
      u ≤ 1 ∧ D * u ^ α ≤ 1 ∧ 16 ≤ M ∧ C * (M * u) ≤ perturbationRadius c₀ M / 4 := by
  obtain ⟨v₀, hv₀, hThreshold⟩ := exists_logarithmic_frame_threshold hC hc₀ hM₂
  let q := 1 / (D + 1)
  have hD₁ : 0 < D + 1 := by linarith only [hD]
  have hq : 0 < q := div_pos zero_lt_one hD₁
  refine ⟨min (min 1 v₀) (q ^ (1 / α)),
    lt_min (lt_min zero_lt_one hv₀) (Real.rpow_pos_of_pos hq _), ?_⟩
  intro u M hu hu₀ hLower hUpper
  have hu₁ : u ≤ 1 := (hu₀.trans (min_le_left _ _)).trans (min_le_left _ _)
  have huV : u ≤ v₀ := (hu₀.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hPower := Real.rpow_le_rpow hu.le (hu₀.trans (min_le_right _ _)) hα.le
  rw [← Real.rpow_mul hq.le, one_div_mul_cancel hα.ne', Real.rpow_one] at hPower
  have hSmall : D * u ^ α ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hPower hD).trans ?_
    dsimp only [q]
    rw [one_div, ← div_eq_mul_inv]
    exact (div_le_one hD₁).mpr (le_add_of_nonneg_right zero_le_one)
  exact ⟨hu₁, hSmall, hThreshold hu huV hLower hUpper⟩

/-- Every perturbation along the segment from the cylinder to the localized
graph remains in the quarter ball where the derivative estimates apply. -/
theorem segment_subset_perturbation_quarterBall {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {c₀ M : ℝ} {w : X} (hM : 1 ≤ M) (hc₀ : 0 ≤ c₀)
    (hw : ‖w‖ ≤ perturbationRadius c₀ M / 4) :
    segment ℝ (0 : X) w ⊆ closedBall 0 (perturbationRadius c₀ M / 4) := by
  apply (convex_closedBall (0 : X) _).segment_subset
  · have hBase : 0 ≤ 1 + M := by linarith only [hM]
    have hRadius : 0 ≤ perturbationRadius c₀ M / 4 := by
      exact div_nonneg (mul_nonneg hc₀ (Real.rpow_nonneg hBase _)) (by norm_num)
    exact mem_closedBall_self hRadius
  · rwa [mem_closedBall, dist_zero_right]

end DropFormation.Manuscript.AppD.Lemma02FrameCutoff
