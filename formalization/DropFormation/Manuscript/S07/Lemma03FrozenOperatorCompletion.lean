import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Completion of the frozen spatial operator

The same bound on individual Fourier polynomials and on their differences
extends the limiting spectral action continuously to the data space.
-/

open Filter
open scoped Topology

namespace DropFormation.Manuscript.S07.Lemma03FrozenOperatorCompletion

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Bounded cutoff operators converge to a bounded linear operator on the full space. -/
theorem exists_operator_of_cutoff_estimates (P : ℕ → Y →L[ℝ] Y) (Q : ℕ → Y →L[ℝ] X)
    {C : ℝ} (hC : 0 ≤ C) (hP : ∀ u, Tendsto (fun n => P n u) atTop (𝓝 u))
    (hSize : ∀ u n, ‖Q n u‖ ≤ C * ‖P n u‖)
    (hDiff : ∀ u n m, ‖Q n u - Q m u‖ ≤ C * ‖P n u - P m u‖) :
    ∃ A : Y →L[ℝ] X, ‖A‖ ≤ C ∧ ∀ u, Tendsto (fun n => Q n u) atTop (𝓝 (A u)) := by
  have hCauchy (u : Y) : CauchySeq (fun n => Q n u) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let δ := ε / (C + 1)
    have hC₁ : 0 < C + 1 := add_pos_of_nonneg_of_pos hC zero_lt_one
    have hδ : 0 < δ := div_pos hε hC₁
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hP u).cauchySeq δ hδ
    refine ⟨N, fun n hn m hm => ?_⟩
    calc
      dist (Q n u) (Q m u) = ‖Q n u - Q m u‖ := dist_eq_norm _ _
      _ ≤ C * ‖P n u - P m u‖ := hDiff u n m
      _ ≤ C * δ := mul_le_mul_of_nonneg_left
        (by rw [← dist_eq_norm]; exact (hN n hn m hm).le) hC
      _ < (C + 1) * δ := mul_lt_mul_of_pos_right (lt_add_of_pos_right C zero_lt_one) hδ
      _ = ε := by dsimp only [δ]; rw [mul_div_cancel₀ _ hC₁.ne']
  choose A hA using fun u => cauchySeq_tendsto_of_complete (hCauchy u)
  have hNorm (u : Y) : ‖A u‖ ≤ C * ‖u‖ :=
    le_of_tendsto_of_tendsto' (hA u).norm (tendsto_const_nhds.mul (hP u).norm) (hSize u)
  let A₀ : Y →ₗ[ℝ] X :=
    { toFun := A
      map_add' := fun u v => by
        have hU := hA (u + v)
        simp only [map_add] at hU
        exact tendsto_nhds_unique hU ((hA u).add (hA v))
      map_smul' := fun r u => by
        have hU := hA (r • u)
        simp only [map_smul] at hU
        exact tendsto_nhds_unique hU (tendsto_const_nhds.smul (hA u)) }
  let A₁ := A₀.mkContinuous C hNorm
  exact ⟨A₁, A₁.opNorm_le_bound hC hNorm, hA⟩

end DropFormation.Manuscript.S07.Lemma03FrozenOperatorCompletion
