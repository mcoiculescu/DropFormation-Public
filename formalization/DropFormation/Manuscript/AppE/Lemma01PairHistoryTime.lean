import DropFormation.Manuscript.AppE.Lemma01PairJetCompactness

/-!
# Clock equicontinuity through the initial endpoint

The profile is continuous at the endpoints, and the time-derivative bound
is used on open intervals. Constant extension therefore preserves the
common Lipschitz modulus through the varying initial time.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairHistoryTime

open Set
open Lemma01PairCompactness Lemma01PairJetCompactness

private theorem abs_sub_le_of_historyInterior_derivative {f f' : ℝ → ℝ} {a C u v : ℝ}
    (hf : ContinuousOn f (Icc a 0))
    (hd : ∀ t ∈ Ioo a 0, HasDerivAt f (f' t) t)
    (hC : ∀ t ∈ Ioo a 0, |f' t| ≤ C) (hu : u ∈ Icc a 0) (hv : v ∈ Icc a 0) :
    |f v - f u| ≤ C * |v - u| := by
  have hForward (x y : ℝ) (hx : x ∈ Icc a 0) (hy : y ∈ Icc a 0) (hxy : x < y) :
      |f y - f x| ≤ C * |y - x| := by
    have hSub : Icc x y ⊆ Icc a 0 := fun _ h => ⟨hx.1.trans h.1, h.2.trans hy.2⟩
    have hOpen : Ioo x y ⊆ Ioo a 0 := fun _ h => ⟨hx.1.trans_lt h.1, h.2.trans_le hy.2⟩
    obtain ⟨w, hw, hSlope⟩ := exists_hasDerivAt_eq_slope f f' hxy (hf.mono hSub)
      (fun w hw => hd w (hOpen hw))
    have hBound := hC w (hOpen hw)
    rw [hSlope, abs_div, abs_of_pos (sub_pos.mpr hxy)] at hBound
    simpa only [abs_of_pos (sub_pos.mpr hxy)] using (div_le_iff₀ (sub_pos.mpr hxy)).mp hBound
  rcases lt_trichotomy u v with huv | huv | hvu
  · exact hForward u v hu hv huv
  · simp only [huv, sub_self, abs_zero, mul_zero, le_rfl]
  · simpa only [abs_sub_comm (f u) (f v), abs_sub_comm u v] using hForward v u hv hu hvu

/-- The common time modulus uses only the interior derivative estimates
and the actual endpoint traces of the profiles. -/
theorem timeEquicontinuousOnBoxes_of_interiorHistoryDeriv {a : ℕ → ℝ}
    {f f' : ℕ → ℝ → ℝ → ℝ} (ha : ∀ n, a n ≤ 0)
    (hf : ∀ n x, ContinuousOn (fun v => f n v x) (Icc (a n) 0))
    (hd : ∀ n t x, t ∈ Ioo (a n) 0 → HasDerivAt (fun v => f n v x) (f' n t x) t)
    (hBound : ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ n t x,
      t ∈ Ioo (a n) 0 → |x| ≤ R → |f' n t x| ≤ C) :
    TimeEquicontinuousOnBoxes (fun n t x => f n (historyTime (a n) t) x) := by
  intro R hR ε hε
  obtain ⟨C, hC, hBound⟩ := hBound R hR
  have hC' : 0 < C + 1 := by positivity
  refine ⟨ε / (C + 1), div_pos hε hC', ?_⟩
  intro n t u x _ _ hx hNear
  let t' := historyTime (a n) t
  let u' := historyTime (a n) u
  have ht' : t' ∈ Icc (a n) 0 := historyTime_mem (ha n)
  have hu' : u' ∈ Icc (a n) 0 := historyTime_mem (ha n)
  have hLip : |t' - u'| ≤ |t - u| := by
    simpa only [t', u', Real.dist_eq, NNReal.coe_one, one_mul] using
      (lipschitzWith_historyTime (a n)).dist_le_mul t u
  change |f n t' x - f n u' x| < ε
  calc
    _ ≤ C * |t' - u'| := abs_sub_le_of_historyInterior_derivative (hf n x)
      (fun v hv => hd n v x hv) (fun v hv => hBound n v x hv hx) hu' ht'
    _ ≤ C * |t - u| := mul_le_mul_of_nonneg_left hLip hC
    _ ≤ (C + 1) * |t - u| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < ε := (lt_div_iff₀' hC').mp hNear

end DropFormation.Manuscript.AppE.Lemma01PairHistoryTime
