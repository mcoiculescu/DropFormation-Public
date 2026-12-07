import DropFormation.Manuscript.AppE.Lemma01PairFreezeError
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Uniformity of the freezing error on bounded histories

The scalar logarithmic estimate applies to the product of the sequence
filter with the principal filter of the fixed spacetime box.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairUniformFreezeError

open Filter Set
open scoped Topology
open Lemma01PairFreezeError

/-- On a compact label box the radius envelope is bounded by a fixed
multiple of the terminal slope scale. -/
theorem envelope_le_terminal_scale {H Hstar K ε ω B : ℝ}
    (hH : 0 < H) (hStar : 0 < Hstar) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hω : 0 ≤ ω) (hRadius : H ≤ B * Hstar) :
    K * ε * (min 1 H) ^ ω ≤ (K * B ^ ω) * (ε * Hstar ^ ω) := by
  have hB : 0 ≤ B := ((div_pos hH hStar).le).trans ((div_le_iff₀ hStar).mpr hRadius)
  have hMin := le_min zero_le_one hH.le
  calc
    _ ≤ K * ε * (B * Hstar) ^ ω := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hMin ((min_le_right _ _).trans hRadius) hω) (mul_nonneg hK hε)
    _ = _ := by rw [Real.mul_rpow hB hStar.le]; ring

/-- The bounded second coordinate lies in the inner eighth of the
sixteenth-scale freezing window once the local slope is small. -/
theorem eventually_in_freeze_window {ι : Type*} {l : Filter ι}
    {u M τ : ι → ℝ} {M₂ B : ℝ} (hM₂ : 0 < M₂)
    (hu : Tendsto u l (𝓝 0)) (huPos : ∀ᶠ n in l, 0 < u n)
    (hSep : ∀ᶠ n in l, |τ n| ≤ B)
    (hWindow : ∀ᶠ n in l, M₂ * Real.log (1 / u n) ≤ M n) :
    ∀ᶠ n in l, |τ n| ≤ (M n / 16) / 8 := by
  have hSmall : ∀ᶠ n in l, u n < Real.exp (-(128 * B / M₂)) :=
    hu.eventually (gt_mem_nhds (Real.exp_pos _))
  filter_upwards [hSmall, huPos, hSep, hWindow] with n hn hPos hB hM
  have hLog := Real.log_lt_log hPos hn
  rw [Real.log_exp] at hLog
  have hRecip : 128 * B / M₂ < Real.log (1 / u n) := by
    rw [one_div, Real.log_inv]
    linarith only [hLog]
  have hTerm : 128 * B < M n := ((div_lt_iff₀ hM₂).mp hRecip).trans_le
    (by simpa only [mul_comm] using hM)
  linarith only [hB, hTerm]

/-- The error from Lemma D.2 tends uniformly to zero after division by
the terminal fourth-jet scale on a fixed spacetime box. -/
theorem tendstoUniformlyOn_normalizedFreezeError {X : Type*} {S : Set X}
    {b : ℕ → ℝ} {u M τ error : ℕ → X → ℝ} {C M₂ p α κ D K : ℝ}
    (hC : 0 ≤ C) (hM₂ : 0 ≤ M₂) (hp : 0 ≤ p) (hα : 0 ≤ α)
    (hκ₀ : 0 ≤ κ) (hκ : κ < 5) (hK : 0 ≤ K) (hb : Tendsto b atTop (𝓝 0))
    (hData : ∀ᶠ n in atTop, ∀ x ∈ S,
      0 < b n ∧ 0 < u n x ∧ u n x ≤ C * b n ∧
      (0 ≤ M n x ∧ M n x ≤ 2 * M₂ * Real.log (1 / u n x)) ∧ |τ n x| ≤ D ∧
      |error n x| ≤ K * ((1 + M n x) ^ p * (u n x) ^ (5 : ℝ) * |τ n x| +
        (u n x) ^ (7 : ℝ) * |τ n x| ^ α)) :
    TendstoUniformlyOn (fun n x => error n x / b n ^ κ) (fun _ => 0) atTop S := by
  let F : Filter (ℕ × X) := atTop ×ˢ 𝓟 S
  have hProduct : ∀ᶠ q in F,
      0 < b q.1 ∧ 0 < u q.1 q.2 ∧ u q.1 q.2 ≤ C * b q.1 ∧
      (0 ≤ M q.1 q.2 ∧ M q.1 q.2 ≤ 2 * M₂ * Real.log (1 / u q.1 q.2)) ∧ |τ q.1 q.2| ≤ D ∧
      |error q.1 q.2| ≤ K * ((1 + M q.1 q.2) ^ p * (u q.1 q.2) ^ (5 : ℝ) * |τ q.1 q.2| +
        (u q.1 q.2) ^ (7 : ℝ) * |τ q.1 q.2| ^ α) := by
    simpa only [F, eventually_prod_principal_iff] using hData
  have hLimit := normalized_freeze_error_tendsto_zero (l := F)
    (b := fun q => b q.1) (u := fun q => u q.1 q.2) (M := fun q => M q.1 q.2)
    (τ := fun q => τ q.1 q.2) (error := fun q => error q.1 q.2)
    hC hM₂ hp hα hκ₀ hκ hK (hb.comp tendsto_fst)
    (hProduct.mono fun _ h => h.1) (hProduct.mono fun _ h => h.2.1)
    (hProduct.mono fun _ h => h.2.2.1) (hProduct.mono fun _ h => h.2.2.2.1)
    (hProduct.mono fun _ h => h.2.2.2.2.1) (hProduct.mono fun _ h => h.2.2.2.2.2)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hEvent := (Metric.tendsto_nhds.mp hLimit) ε hε
  simp only [F, eventually_prod_principal_iff] at hEvent
  exact hEvent.mono fun n hn x hx => by rw [dist_comm]; exact hn x hx

end DropFormation.Manuscript.AppE.Lemma01PairUniformFreezeError
