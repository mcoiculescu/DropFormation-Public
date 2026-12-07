import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-!
# Compactness for the orthogonal estimate in Lemma A.2

On the closed space of fields orthogonal to the rigid velocities, compactness of
the lower-order embedding removes the lower-order term in the first Korn bound.
-/

open Filter Set
open scoped Topology

namespace DropFormation.Manuscript.AppA.Lemma02Orthogonal

variable {V E W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The first Korn estimate, compact lower-order embedding, and rigidity on the
normalized space give the Korn estimate by strain alone. -/
theorem exists_norm_le_strain (D : V →L[ℝ] E) (J : V →L[ℝ] W)
    (hcompact : IsCompactOperator J) {C : ℝ} (hC : 0 < C)
    (hKorn : ∀ v, ‖v‖ ≤ C * (‖D v‖ + ‖J v‖)) (hrigid : ∀ v, D v = 0 → v = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ v : V, ‖v‖ ≤ B * ‖D v‖ := by
  by_contra hNot
  have hchoose (n : ℕ) : ∃ w : V, ((n : ℝ) + 1) * ‖D w‖ < ‖w‖ := by
    have hn : ¬ ∀ w : V, ‖w‖ ≤ ((n : ℝ) + 1) * ‖D w‖ :=
      fun hAll => hNot ⟨_, by positivity, hAll⟩
    simpa only [not_forall, not_le] using hn
  choose w hw using hchoose
  have hwpos (n : ℕ) : 0 < ‖w n‖ :=
    lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) (hw n)
  let u (n : ℕ) : V := ‖w n‖⁻¹ • w n
  have hu (n : ℕ) : ‖u n‖ = 1 := by
    change ‖‖w n‖⁻¹ • w n‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hwpos n).le),
      inv_mul_cancel₀ (hwpos n).ne']
  have hDu (n : ℕ) : ‖D (u n)‖ ≤ 1 / ((n : ℝ) + 1) := by
    change ‖D (‖w n‖⁻¹ • w n)‖ ≤ 1 / ((n : ℝ) + 1)
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hwpos n).le),
      inv_mul_eq_div]
    refine ((div_lt_div_iff₀ (hwpos n) (by positivity)).2 ?_).le
    rw [mul_comm ‖D (w n)‖ ((n : ℝ) + 1), one_mul]
    exact hw n
  have hDzero : Tendsto (fun n => D (u n)) atTop (𝓝 0) :=
    squeeze_zero_norm hDu tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨K, hK, hJK⟩ :=
    hcompact.image_closedBall_subset_compact (f := J.toLinearMap) 1
  have hJu_mem (n : ℕ) : J (u n) ∈ K :=
    hJK ⟨u n, by simp only [Metric.mem_closedBall, dist_zero_right, hu, le_refl], rfl⟩
  obtain ⟨y, _, φ, hφ, hJ⟩ := hK.isSeqCompact hJu_mem
  let v : ℕ → V := u ∘ φ
  have hDv : Tendsto (fun n => D (v n)) atTop (𝓝 0) :=
    hDzero.comp hφ.tendsto_atTop
  have hPair : Tendsto (fun n => (D (v n), J (v n))) atTop (𝓝 (0, y)) :=
    hDv.prodMk_nhds hJ
  have hDist (m n : ℕ) :
      dist (v m) (v n) ≤ (2 * C) * dist (D (v m), J (v m)) (D (v n), J (v n)) := by
    simp only [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, ← map_sub]
    calc
      _ ≤ C * (‖D (v m - v n)‖ + ‖J (v m - v n)‖) := hKorn _
      _ ≤ _ := by
        rw [mul_comm 2 C, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hC.le
        simpa only [two_mul] using
          add_le_add (le_max_left ‖D (v m - v n)‖ ‖J (v m - v n)‖)
            (le_max_right ‖D (v m - v n)‖ ‖J (v m - v n)‖)
  have hCauchy : CauchySeq v := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => hDist p.1 p.2) ?_
    have hPairDist := cauchySeq_iff_tendsto_dist_atTop_0.mp hPair.cauchySeq
    simpa only [mul_zero] using hPairDist.const_mul (2 * C)
  obtain ⟨v₀, hv₀⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hD₀ : D v₀ = 0 := tendsto_nhds_unique (D.continuous.continuousAt.tendsto.comp hv₀) hDv
  have hZero := hrigid v₀ hD₀
  have hOne : Tendsto (fun n => ‖v n‖) atTop (𝓝 1) := by
    simpa only [v, Function.comp_apply, hu] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  have hNorm := tendsto_nhds_unique hOne hv₀.norm
  rw [hZero, norm_zero] at hNorm
  exact one_ne_zero hNorm

end DropFormation.Manuscript.AppA.Lemma02Orthogonal
