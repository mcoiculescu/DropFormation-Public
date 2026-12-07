import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The characteristic radius and tension on a moving window
-/

namespace DropFormation.Manuscript.AppF.Lemma04WindowScale

open Set

theorem heightTime_abs_lt {v H Q e : ℝ} (hQ : 0 < Q / H ∧ Q / H < 3 / 2)
    (he : |e| ≤ 3 / 200) (hLaw : 6 * v = 1 - Q / H + e) : |v| < 1 / 4 := by
  exact abs_lt.mpr ⟨by linarith only [hQ.2, (abs_le.mp he).1, hLaw],
    by linarith only [hQ.1, (abs_le.mp he).2, hLaw]⟩

/-- On the trajectory of one volume label, the radius during the preceding
radius time stays in the band used to rescale each slice of the window. -/
theorem radius_and_tension_on_past_window {t₀ ρ : ℝ} {H Ht Q e : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (hρ : 0 < ρ) (hCenter : H t₀ = ρ)
    (hCont : ContinuousOn H (Icc 0 t₀))
    (hDeriv : ∀ t ∈ Icc 0 t₀, HasDerivWithinAt H (Ht t) (Icc 0 t₀) t)
    (hQ : ∀ t ∈ Icc 0 t₀, 0 < Q t / H t ∧ Q t / H t < 3 / 2)
    (he : ∀ t ∈ Icc 0 t₀, |e t| ≤ 3 / 200)
    (hLaw : ∀ t ∈ Icc 0 t₀, 6 * Ht t = 1 - Q t / H t + e t) :
    ∀ t ∈ Icc (t₀ - min t₀ ρ) t₀,
      (3 / 4 : ℝ) ≤ H t / ρ ∧ H t / ρ ≤ 5 / 4 ∧ 0 < Q t / ρ ∧ Q t / ρ < 2 := by
  have hAbs (t : ℝ) (ht : t ∈ Icc 0 t₀) : |Ht t| < 1 / 4 :=
    heightTime_abs_lt (hQ t ht) (he t ht) (hLaw t ht)
  let lower : ℝ → ℝ := fun t => (1 / 4 : ℝ) * t - H t
  let upper : ℝ → ℝ := fun t => (1 / 4 : ℝ) * t + H t
  have hLowerD (t : ℝ) (ht : t ∈ interior (Icc 0 t₀)) :
      HasDerivWithinAt lower (1 / 4 - Ht t) (interior (Icc 0 t₀)) t :=
    (((hasDerivAt_id t).const_mul (1 / 4 : ℝ)).hasDerivWithinAt.sub
      ((hDeriv t (interior_subset ht)).mono interior_subset)).congr_deriv (by simp)
  have hUpperD (t : ℝ) (ht : t ∈ interior (Icc 0 t₀)) :
      HasDerivWithinAt upper (1 / 4 + Ht t) (interior (Icc 0 t₀)) t :=
    (((hasDerivAt_id t).const_mul (1 / 4 : ℝ)).hasDerivWithinAt.add
      ((hDeriv t (interior_subset ht)).mono interior_subset)).congr_deriv (by simp)
  have hLower := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    ((continuous_const.mul continuous_id).continuousOn.sub hCont) hLowerD
    (fun t ht => sub_nonneg.mpr (abs_lt.mp (hAbs t (interior_subset ht))).2.le)
  have hUpper := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    ((continuous_const.mul continuous_id).continuousOn.add hCont) hUpperD
    (fun t ht => by linarith only [(abs_lt.mp (hAbs t (interior_subset ht))).1])
  intro t ht
  have hStart : 0 ≤ t := by linarith only [ht.1, min_le_left t₀ ρ]
  have hTime : t₀ - t ≤ ρ := by linarith only [ht.1, min_le_right t₀ ρ]
  have hNow : t ∈ Icc 0 t₀ := ⟨hStart, ht.2⟩
  have hEnd : t₀ ∈ Icc 0 t₀ := ⟨ht₀, le_rfl⟩
  have hLo := hLower hNow hEnd ht.2
  have hHi := hUpper hNow hEnd ht.2
  dsimp [lower] at hLo
  dsimp [upper] at hHi
  rw [hCenter] at hLo hHi
  have hHlo : (3 / 4 : ℝ) * ρ ≤ H t := by linarith only [hLo, hTime]
  have hHhi : H t ≤ (5 / 4 : ℝ) * ρ := by linarith only [hHi, hTime]
  have htH : 0 < H t := (mul_pos (by norm_num) hρ).trans_le hHlo
  have hQPos : 0 < Q t := by simpa only [zero_mul] using (lt_div_iff₀ htH).mp (hQ t hNow).1
  refine ⟨(le_div_iff₀ hρ).mpr hHlo, (div_le_iff₀ hρ).mpr hHhi,
    div_pos hQPos hρ, ?_⟩
  apply (div_lt_iff₀ hρ).mpr
  have htQ := (div_lt_iff₀ htH).mp (hQ t hNow).2
  linarith only [htQ, hHhi, hρ]

end DropFormation.Manuscript.AppF.Lemma04WindowScale
