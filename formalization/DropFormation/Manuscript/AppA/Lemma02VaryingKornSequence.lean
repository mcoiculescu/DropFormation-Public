import DropFormation.Manuscript.AppA.Lemma02Orthogonal
import Mathlib.Topology.Sequences

/-!
# Uniform Korn coercivity by the varying-profile contradiction

A sequence of normalized fields has vanishing strain on varying compact
profiles. Convergence of the chart operators freezes the strain and the
physical mean at a limiting profile. The compact velocity projection and
the first Korn estimate then give a limiting rigid field.
-/

open Filter Set
open scoped Topology

namespace DropFormation.Manuscript.AppA.Lemma02VaryingKornSequence

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem tendsto_apply_limit_of_tendsto_operator
    {A : ℕ → V →L[ℝ] E} {A₀ : V →L[ℝ] E} {v : ℕ → V}
    (hA : Tendsto A atTop (𝓝 A₀)) (hv : ∀ n, ‖v n‖ = 1)
    (hAv : Tendsto (fun n => A n (v n)) atTop (𝓝 0)) :
    Tendsto (fun n => A₀ (v n)) atTop (𝓝 0) := by
  have hNorm : Tendsto (fun n => ‖A n - A₀‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      (hA.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => A₀) atTop (𝓝 A₀))).norm
  have hDiff : Tendsto (fun n => (A n - A₀) (v n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by
      simpa only [hv n, mul_one] using (A n - A₀).le_opNorm (v n)) hNorm
  have hEq : (fun n => A n (v n) - (A n - A₀) (v n)) = fun n => A₀ (v n) := by
    funext n
    rw [sub_apply, sub_sub_cancel]
  simpa only [hEq, sub_self] using hAv.sub hDiff

variable {W P : Type*} [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace P] [FirstCountableTopology P]

/-- A single varying-profile contradiction gives a common Korn bound on the
mean-zero fields. -/
theorem exists_uniform_norm_le_strain_on_mean_zero {S : Set P} (hS : IsCompact S)
    (D : P → V →L[ℝ] E) (hD : ContinuousOn D S)
    (mean : P → V →L[ℝ] ℝ) (hmean : ContinuousOn mean S)
    (J : V →L[ℝ] W) (hcompact : IsCompactOperator J) {C : ℝ} (hC : 0 < C)
    (hKorn : ∀ h ∈ S, ∀ v, ‖v‖ ≤ C * (‖D h v‖ + ‖J v‖))
    (hrigid : ∀ h ∈ S, ∀ v, D h v = 0 → mean h v = 0 → v = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ h ∈ S, ∀ v : V, mean h v = 0 → ‖v‖ ≤ B * ‖D h v‖ := by
  classical
  by_contra hNot
  have hChoose (n : ℕ) : ∃ p ∈ S, ∃ w : V, mean p w = 0 ∧
      ((n : ℝ) + 1) * ‖D p w‖ < ‖w‖ := by
    by_contra hFail
    apply hNot
    refine ⟨(n : ℝ) + 1, by positivity, fun p hp w hm => ?_⟩
    by_contra hBad
    exact hFail ⟨p, hp, w, hm, lt_of_not_ge hBad⟩
  choose p hp w hwMean hwBad using hChoose
  have hwPos (n : ℕ) : 0 < ‖w n‖ :=
    lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) (hwBad n)
  let u (n : ℕ) : V := ‖w n‖⁻¹ • w n
  have hu (n : ℕ) : ‖u n‖ = 1 := by
    change ‖‖w n‖⁻¹ • w n‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hwPos n).le), inv_mul_cancel₀ (hwPos n).ne']
  have huMean (n : ℕ) : mean (p n) (u n) = 0 := by
    change mean (p n) (‖w n‖⁻¹ • w n) = 0
    rw [map_smul, hwMean n, smul_zero]
  have hDu (n : ℕ) : ‖D (p n) (u n)‖ ≤ 1 / ((n : ℝ) + 1) := by
    change ‖D (p n) (‖w n‖⁻¹ • w n)‖ ≤ 1 / ((n : ℝ) + 1)
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hwPos n).le), inv_mul_eq_div]
    refine ((div_lt_div_iff₀ (hwPos n) (by positivity)).2 ?_).le
    rw [mul_comm ‖D (p n) (w n)‖ ((n : ℝ) + 1), one_mul]
    exact hwBad n
  have hDu₀ : Tendsto (fun n => D (p n) (u n)) atTop (𝓝 0) :=
    squeeze_zero_norm hDu tendsto_one_div_add_atTop_nhds_zero_nat
  have hMu₀ : Tendsto (fun n => mean (p n) (u n)) atTop (𝓝 0) := by
    simpa only [huMean] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  obtain ⟨p₀, hp₀, φ, hφ, hpLim⟩ := hS.tendsto_subseq hp
  have hpWithin : Tendsto (p ∘ φ) atTop (𝓝[S] p₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hpLim, Eventually.of_forall fun n => hp (φ n)⟩
  let v : ℕ → V := u ∘ φ
  have hv (n : ℕ) : ‖v n‖ = 1 := hu (φ n)
  have hDop : Tendsto (fun n => D (p (φ n))) atTop (𝓝 (D p₀)) :=
    (show Tendsto D (𝓝[S] p₀) (𝓝 (D p₀)) from hD p₀ hp₀).comp hpWithin
  have hMop : Tendsto (fun n => mean (p (φ n))) atTop (𝓝 (mean p₀)) :=
    (show Tendsto mean (𝓝[S] p₀) (𝓝 (mean p₀)) from hmean p₀ hp₀).comp hpWithin
  have hDv : Tendsto (fun n => D p₀ (v n)) atTop (𝓝 0) :=
    tendsto_apply_limit_of_tendsto_operator hDop hv (hDu₀.comp hφ.tendsto_atTop)
  have hMv : Tendsto (fun n => mean p₀ (v n)) atTop (𝓝 0) :=
    tendsto_apply_limit_of_tendsto_operator hMop hv (hMu₀.comp hφ.tendsto_atTop)
  obtain ⟨Q, hQ, hJQ⟩ := hcompact.image_closedBall_subset_compact (f := J.toLinearMap) 1
  have hJmem (n : ℕ) : J (v n) ∈ Q :=
    hJQ ⟨v n, by simp only [Metric.mem_closedBall, dist_zero_right, hv, le_refl], rfl⟩
  obtain ⟨y, _, ψ, hψ, hJ⟩ := hQ.tendsto_subseq hJmem
  let z : ℕ → V := v ∘ ψ
  have hDz : Tendsto (fun n => D p₀ (z n)) atTop (𝓝 0) := hDv.comp hψ.tendsto_atTop
  have hMz : Tendsto (fun n => mean p₀ (z n)) atTop (𝓝 0) := hMv.comp hψ.tendsto_atTop
  have hPair : Tendsto (fun n => (D p₀ (z n), J (z n))) atTop (𝓝 (0, y)) :=
    hDz.prodMk_nhds hJ
  have hDist (m n : ℕ) :
      dist (z m) (z n) ≤ (2 * C) * dist (D p₀ (z m), J (z m)) (D p₀ (z n), J (z n)) := by
    simp only [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, ← map_sub]
    calc
      _ ≤ C * (‖D p₀ (z m - z n)‖ + ‖J (z m - z n)‖) := hKorn p₀ hp₀ _
      _ ≤ _ := by
        rw [mul_comm 2 C, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hC.le
        simpa only [two_mul] using
          add_le_add (le_max_left ‖D p₀ (z m - z n)‖ ‖J (z m - z n)‖)
            (le_max_right ‖D p₀ (z m - z n)‖ ‖J (z m - z n)‖)
  have hCauchy : CauchySeq z := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun p => hDist p.1 p.2) ?_
    have hPairDist := cauchySeq_iff_tendsto_dist_atTop_0.mp hPair.cauchySeq
    simpa only [mul_zero] using hPairDist.const_mul (2 * C)
  obtain ⟨z₀, hz₀⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hD₀ : D p₀ z₀ = 0 := tendsto_nhds_unique ((D p₀).continuous.continuousAt.tendsto.comp hz₀) hDz
  have hM₀ : mean p₀ z₀ = 0 :=
    tendsto_nhds_unique ((mean p₀).continuous.continuousAt.tendsto.comp hz₀) hMz
  have hZero := hrigid p₀ hp₀ z₀ hD₀ hM₀
  have hOne : Tendsto (fun n => ‖z n‖) atTop (𝓝 1) := by
    simpa only [z, Function.comp_apply, hv] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  have hNorm := tendsto_nhds_unique hOne hz₀.norm
  rw [hZero, norm_zero] at hNorm
  exact one_ne_zero hNorm

end DropFormation.Manuscript.AppA.Lemma02VaryingKornSequence
