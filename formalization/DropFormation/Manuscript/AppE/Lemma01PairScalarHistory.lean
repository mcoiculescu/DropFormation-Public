import DropFormation.Manuscript.AppE.Lemma01PairCompactness

/-!
# Compactness of the two scalar histories

The rescaled radius and the minimum-to-first-height ratio have a common
subsequence after extension at the initial endpoints. The limit keeps
the positive lower radius bound needed by the cylinder propagator.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairScalarHistory

open Filter Set
open scoped Topology NNReal
open Lemma01PairCompactness

/-- Uniform Lipschitz bounds and the closed ranges give locally uniform
convergence of the clipped scalar histories on a common subsequence. -/
theorem exists_scalarHistoryLimits {a : ℕ → ℝ} {r m : ℕ → ℝ → ℝ} {r₀ R A B : ℝ}
    (ha : ∀ n, a n ≤ 0) (hr₀ : 0 < r₀) (hA : 0 ≤ A)
    (hr : ∀ n t, t ∈ Icc (a n) 0 → r n t ∈ Icc r₀ R)
    (hm : ∀ n t, t ∈ Icc (a n) 0 → m n t ∈ Icc (0 : ℝ) 1)
    (hrLip : ∀ n t u, t ∈ Icc (a n) 0 → u ∈ Icc (a n) 0 → |r n t - r n u| ≤ A * |t - u|)
    (hmLip : ∀ n t u, t ∈ Icc (a n) 0 → u ∈ Icc (a n) 0 → |m n t - m n u| ≤ B * |t - u|) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ rLimit mLimit : ℝ → ℝ,
      Continuous rLimit ∧ Continuous mLimit ∧
      TendstoLocallyUniformly (fun n t => r (φ n) (historyTime (a (φ n)) t)) rLimit atTop ∧
      TendstoLocallyUniformly (fun n t => m (φ n) (historyTime (a (φ n)) t)) mLimit atTop ∧
      (∀ t, rLimit t ∈ Icc r₀ R) ∧ ∀ t, mLimit t ∈ Icc (0 : ℝ) 1 := by
  let P (n : ℕ) (t : ℝ) := (r n (historyTime (a n) t), m n (historyTime (a n) t))
  let K : ℝ≥0 := ⟨max A B, hA.trans (le_max_left A B)⟩
  have hLip (n : ℕ) : LipschitzWith K (P n) := by
    apply LipschitzWith.of_dist_le_mul
    intro t u
    have ht := historyTime_mem (t := t) (ha n)
    have hu := historyTime_mem (t := u) (ha n)
    have hdist : |historyTime (a n) t - historyTime (a n) u| ≤ |t - u| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        (lipschitzWith_historyTime (a n)).dist_le_mul t u
    simp only [P, Prod.dist_eq, max_le_iff, Real.dist_eq]
    exact ⟨(hrLip n _ _ ht hu).trans (mul_le_mul (le_max_left A B) hdist
      (abs_nonneg _) (hA.trans (le_max_left A B))),
      (hmLip n _ _ ht hu).trans (mul_le_mul (le_max_right A B) hdist
        (abs_nonneg _) (hA.trans (le_max_left A B)))⟩
  have hEqui (J : Set ℝ) (_ : IsCompact J) (ε : ℝ) (hε : 0 < ε) :
      ∃ d : ℝ, 0 < d ∧ ∀ n t, t ∈ J → ∀ u ∈ J, dist t u < d → dist (P n t) (P n u) < ε := by
    let d := ε / ((K : ℝ) + 1)
    have hK : 0 < (K : ℝ) + 1 := by positivity
    refine ⟨d, div_pos hε hK, ?_⟩
    intro n t _ u _ hNear
    calc
      _ ≤ (K : ℝ) * dist t u := (hLip n).dist_le_mul _ _
      _ ≤ ((K : ℝ) + 1) * dist t u := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < ε := (lt_div_iff₀' hK).mp hNear
  have hValue (t : ℝ) : ∃ C : ℝ, ∀ n, dist (P n t) (0 : ℝ × ℝ) ≤ C := by
    refine ⟨max R 1, fun n => ?_⟩
    have ht := historyTime_mem (t := t) (ha n)
    have hR := hr n _ ht
    have hM := hm n _ ht
    have hR₀ := hr₀.le.trans hR.1
    simp only [P, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero, max_le_iff,
      abs_of_nonneg hR₀, abs_of_nonneg hM.1]
    exact ⟨hR.2.trans (le_max_left _ _), hM.2.trans (le_max_right _ _)⟩
  obtain ⟨φ, hφ, g, hg⟩ := exists_locallyUniformLimit 0 (fun n => (hLip n).continuous) hEqui hValue
  have hRlim := uniformContinuous_fst.comp_tendstoLocallyUniformly hg
  have hMlim := uniformContinuous_snd.comp_tendstoLocallyUniformly hg
  refine ⟨φ, hφ, fun t => (g t).1, fun t => (g t).2,
    continuous_fst.comp g.continuous, continuous_snd.comp g.continuous, hRlim, hMlim, ?_, ?_⟩
  · intro t
    exact isClosed_Icc.mem_of_tendsto (hRlim.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t))
      (Eventually.of_forall fun n => hr (φ n) _ (historyTime_mem (ha (φ n))))
  · intro t
    exact isClosed_Icc.mem_of_tendsto (hMlim.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t))
      (Eventually.of_forall fun n => hm (φ n) _ (historyTime_mem (ha (φ n))))

end DropFormation.Manuscript.AppE.Lemma01PairScalarHistory
