import DropFormation.Manuscript.AppE.Lemma01PairHistory
import DropFormation.Manuscript.AppE.Lemma01PairNormalizedEquation
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The initial trace or the full-length history

The subsequence can be taken entirely from either kind of history. The
fifth-jet bound on initial data gives a zero trace in the first case.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairHistoryCases

open Filter Set
open scoped Topology
open Lemma01PairHistory Lemma01PairNormalizedEquation

/-- Among the histories there is an infinite subsequence of one kind. -/
theorem exists_history_kind_subseq {a : ℕ → ℝ} {T₀ : ℝ} {reachesInitial : ℕ → Prop}
    (hChoice : ∀ n, reachesInitial n ∨ a n = -T₀) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∀ n, reachesInitial (φ n)) ∨ ∀ n, a (φ n) = -T₀) := by
  by_cases h : ∃ᶠ n in atTop, reachesInitial n
  · obtain ⟨φ, hφ, hInitial⟩ := extraction_of_frequently_atTop h
    exact ⟨φ, hφ, Or.inl hInitial⟩
  · have hEventually : ∀ᶠ n in atTop, ¬ reachesInitial n := not_frequently.mp h
    obtain ⟨N, hN⟩ := eventually_atTop.mp hEventually
    refine ⟨fun n => n + N, fun j k hjk => Nat.add_lt_add_right hjk N, Or.inr ?_⟩
    intro n
    exact (hChoice (n + N)).resolve_left (hN _ (Nat.le_add_left N n))

/-- At an initial endpoint the sharper fifth-jet bound gains the factor
`b^(5-κ)` in the normalized pair increment. -/
theorem initial_pair_bound_of_rescaled_derivative {A A' : ℝ → ℝ} {W b κ y d P K B : ℝ}
    (hb : 0 < b) (hP : 0 ≤ P) (hK : 0 ≤ K)
    (hW : |W| ≤ P) (hSep : |d| ≤ B)
    (hD : ∀ z ∈ uIcc y (y + d), HasDerivAt A (A' z) z)
    (hFifth : ∀ z ∈ uIcc y (y + d), |A' z| ≤ K * b ^ (5 : ℝ)) :
    |W * (centeredFourth (fun _ => A) b κ 0 y - centeredFourth (fun _ => A) b κ 0 (y + d))| ≤
      (P * K * B) * b ^ (5 - κ) := by
  have hGrad := (convex_uIcc (𝕜 := ℝ) y (y + d)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hD z hz).hasDerivWithinAt)
    (fun z hz => by simpa only [Real.norm_eq_abs] using hFifth z hz)
    left_mem_uIcc right_mem_uIcc
  have hInc : |A y - A (y + d)| ≤ (K * b ^ (5 : ℝ)) * |d| := by
    rw [abs_sub_comm]
    simpa only [Real.norm_eq_abs, add_sub_cancel_left] using hGrad
  have hSub : centeredFourth (fun _ => A) b κ 0 y - centeredFourth (fun _ => A) b κ 0 (y + d) =
      (A y - A (y + d)) / b ^ κ := by
    unfold centeredFourth
    rw [← sub_div]
    ring
  rw [hSub, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos hb κ)]
  calc
    _ ≤ P * (((K * b ^ (5 : ℝ)) * |d|) / b ^ κ) :=
      mul_le_mul hW (div_le_div_of_nonneg_right hInc (Real.rpow_pos_of_pos hb κ).le)
        (by positivity) hP
    _ ≤ P * (((K * b ^ (5 : ℝ)) * B) / b ^ κ) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hSep (by positivity)) (Real.rpow_pos_of_pos hb κ).le) hP
    _ = _ := by rw [Real.rpow_sub hb]; ring

/-- The two alternatives pass to the limiting past time, and the
initial-data alternative gives a vanishing trace. -/
theorem limiting_history_cases {a b : ℕ → ℝ} {s κ T₀ : ℝ} {V : ℕ → ℝ × ℝ → ℝ} {v : ℝ × ℝ → ℝ}
    (ha : Tendsto a atTop (𝓝 s)) (hsa : ∀ n, a n ≤ 0) (hs : s ≤ 0)
    (hb : Tendsto b atTop (𝓝 0)) (hκ : κ < 5)
    (hV : TendstoLocallyUniformly V v atTop) (hv : Continuous v)
    (hKind : (∀ x : ℝ, ∃ A : ℝ, ∀ n, |V n (a n, x)| ≤ A * b n ^ (5 - κ)) ∨
      (∀ n, a n = -T₀)) : (∀ x, v (s, x) = 0) ∨ s = -T₀ := by
  rcases hKind with hData | hLong
  · exact Or.inl (initialTrace_eq_zero ha hsa hs hb hκ hV hv hData)
  · right
    exact tendsto_nhds_unique ha (tendsto_const_nhds.congr (fun n => (hLong n).symm))

end DropFormation.Manuscript.AppE.Lemma01PairHistoryCases
