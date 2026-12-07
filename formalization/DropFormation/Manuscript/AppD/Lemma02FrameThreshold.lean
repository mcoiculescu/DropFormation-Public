import DropFormation.Manuscript.AppD.Lemma02FrameCutoffSmallness
import DropFormation.Manuscript.AppD.Lemma02FrameLocalization
import DropFormation.Manuscript.AppD.Lemma02FreezeAssemble
import DropFormation.Manuscript.AppD.Lemma02LogarithmicPowers

/-!
# The common smallness threshold for D.2

The width coefficient is chosen before the frame parameter is restricted.
One restriction then supplies the perturbation ball, the two tail rates and
the physical localization budget.
-/

namespace DropFormation.Manuscript.AppD.Lemma02FrameThreshold

open AppC.Prop01Perturbation (perturbationRadius)
open Lemma02FrameCutoff Lemma02FrameLocalization Lemma02FreezeAssemble Lemma02LogarithmicPowers

/-- For `N = M/16`, the remote separation is `N/2`. Choose the
logarithmic coefficient to obtain all three decay rates at once. -/
theorem exists_frame_width_coefficient {c₁ cRemote cKernel : ℝ}
    (h₁ : 0 < c₁) (hRemote : 0 < cRemote) (hKernel : 0 < cKernel) :
    ∃ M₂ > (0 : ℝ), 8 ≤ c₁ * M₂ ∧ 10 ≤ (cRemote / 32) * M₂ ∧ 10 ≤ (cKernel / 16) * M₂ := by
  let M₂ := 1 + max (8 / c₁) (max (320 / cRemote) (160 / cKernel))
  have hm₁ : 8 / c₁ ≤ M₂ := by
    dsimp only [M₂]
    exact (le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one)
  have hmR : 320 / cRemote ≤ M₂ := by
    dsimp only [M₂]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_left zero_le_one)
  have hmK : 160 / cKernel ≤ M₂ := by
    dsimp only [M₂]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_left zero_le_one)
  have hR := (div_le_iff₀ hRemote).mp hmR
  have hK := (div_le_iff₀ hKernel).mp hmK
  refine ⟨M₂, (div_pos (by norm_num) h₁).trans_le hm₁, ?_, ?_, ?_⟩
  · simpa only [mul_comm] using (div_le_iff₀ h₁).mp hm₁
  · linarith only [hR, show (cRemote / 32) * M₂ = (M₂ * cRemote) / 32 by ring]
  · linarith only [hK, show (cKernel / 16) * M₂ = (M₂ * cKernel) / 16 by ring]

/-- The threshold is uniform in the width and in the particular observation
pair once the frame constants are fixed. -/
theorem exists_frame_threshold {α C D c₀ M₂ A p CRem c₁ cRemote cKernel : ℝ}
    (hα : 0 < α) (hC : 0 ≤ C) (hD : 0 ≤ D) (hc₀ : 0 < c₀) (hM₂ : 0 < M₂)
    (hA : 0 ≤ A) (hp : 0 ≤ p) (hc₁ : 0 < c₁) (hLocalRate : 8 ≤ c₁ * M₂)
    (hcRemote : 0 ≤ cRemote) (hRemoteRate : 10 ≤ cRemote * M₂)
    (hcKernel : 0 ≤ cKernel) (hKernelRate : 10 ≤ cKernel * M₂) :
    ∃ u₀ > (0 : ℝ), ∀ {u M : ℝ}, 0 < u → u ≤ u₀ →
      M₂ * Real.log (1 / u) ≤ M → M ≤ 2 * M₂ * Real.log (1 / u) →
      u ≤ 1 ∧ D * u ^ α ≤ 1 ∧ 32 ≤ M ∧
      C * (M * u) ≤ perturbationRadius c₀ M / 4 ∧ C * (M * u) ≤ 1 / 96 ∧
      Real.exp (-cRemote * M) ≤ u ^ (10 : ℕ) ∧ Real.exp (-cKernel * M) ≤ u ^ (10 : ℕ) ∧
      A * (1 + M) ^ p * u ^ (10 : ℕ) ≤ u ^ (8 : ℕ) ∧
      CRem * M ^ (7 / 2 : ℝ) * Real.exp (-c₁ * M) * u ≤ u ^ (7 : ℕ) := by
  obtain ⟨uG, huG, hG⟩ := exists_logarithmic_frame_graded_threshold hC hD hc₀ hM₂ hα
  obtain ⟨uS, huS, hS⟩ := exists_logarithmic_power_threshold hM₂ hC
    (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 1 / 96 by norm_num)
  obtain ⟨uR, huR, hR⟩ := exists_logarithmic_remote_eighthPower_threshold hM₂ hA hp
  obtain ⟨uL, huL, _, hL⟩ := exists_small_localization_bound (A := CRem) hc₁ hM₂ hLocalRate
  let uW := Real.exp (-(32 / M₂))
  have huW : 0 < uW := Real.exp_pos _
  refine ⟨min (min uG uS) (min uW (min uR uL)),
    lt_min (lt_min huG huS) (lt_min huW (lt_min huR huL)), ?_⟩
  intro u M hu hSmall hLower hUpper
  have hLeft := hSmall.trans (min_le_left (min uG uS) (min uW (min uR uL)))
  have hRight := hSmall.trans (min_le_right (min uG uS) (min uW (min uR uL)))
  have hUWidth := hRight.trans (min_le_left uW (min uR uL))
  have hWidth : 32 ≤ M := by
    have hLogSmall : Real.log u ≤ -(32 / M₂) := by
      simpa only [uW, Real.log_exp] using Real.log_le_log hu hUWidth
    have hLog : 32 / M₂ ≤ Real.log (1 / u) := by
      rw [one_div, Real.log_inv]
      linarith only [hLogSmall]
    have h := (div_le_iff₀ hM₂).mp hLog
    exact (h.trans_eq (mul_comm _ _)).trans hLower
  have hM : 1 ≤ M := (by norm_num : (1 : ℝ) ≤ 32).trans hWidth
  obtain ⟨huOne, hHigh, _, hRadius⟩ := hG hu (hLeft.trans (min_le_left uG uS)) hLower hUpper
  have hRadiusSmall : C * (M * u) ≤ 1 / 96 := by
    have h := hS hu (hLeft.trans (min_le_right uG uS)) hM hUpper
    simp only [Real.rpow_one] at h
    calc
      _ ≤ C * ((1 + M) * u) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hu.le) hC
      _ = C * (1 + M) * u := by ring
      _ ≤ _ := h
  have hRL := hRight.trans (min_le_right uW (min uR uL))
  exact ⟨huOne, hHigh, hWidth, hRadius, hRadiusSmall,
    exp_window_le_tenth_power hu huOne hcRemote hLower hRemoteRate,
    exp_window_le_tenth_power hu huOne hcKernel hLower hKernelRate,
    hR hu (hRL.trans (min_le_left uR uL)) hM hUpper,
    hL hu (hRL.trans (min_le_right uR uL)) hLower⟩

end DropFormation.Manuscript.AppD.Lemma02FrameThreshold
