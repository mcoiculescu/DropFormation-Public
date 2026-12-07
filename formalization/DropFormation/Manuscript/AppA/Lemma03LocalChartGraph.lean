import DropFormation.Manuscript.AppA.Lemma03WeakExtension
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Extension of a local C¹ graph in Lemma A.3

A smooth cutoff in the base chart gives a compactly supported global
graph. The two graphs and their derivatives agree on an open neighborhood
of the compact part of the chart.
-/

open Filter Set
open scoped ContDiff Topology

namespace DropFormation.Manuscript.AppA.Lemma03LocalChartGraph

open Lemma03WeakExtension

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- A cutoff extends a C¹ graph on an open set to a global graph with
bounded derivative and preserves its first derivative near the compact set. -/
theorem exists_cutoff_graph_extension {S O : Set X} (hS : IsCompact S) (hO : IsOpen O)
    (hSO : S ⊆ O) {g : X → ℝ} (hg : ContDiffOn ℝ 1 g O) :
    ∃ (χ : X → ℝ) (V : Set X) (M : ℝ),
      IsOpen V ∧ S ⊆ V ∧ V ⊆ O ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧ EqOn χ 1 V ∧
      ContDiff ℝ 1 (χ * g) ∧ HasCompactSupport (χ * g) ∧ tsupport (χ * g) ⊆ O ∧
      0 ≤ M ∧ (∀ x, ‖fderiv ℝ (χ * g) x‖ ≤ M) ∧
      EqOn (χ * g) g V ∧ EqOn (fderiv ℝ (χ * g)) (fderiv ℝ g) V := by
  obtain ⟨χ, hχ, hχc, hχO, hχS⟩ := exists_cutoff hS hO hSO
  let V := O ∩ interior {x : X | χ x = 1}
  have hV : IsOpen V := hO.inter isOpen_interior
  have hSV : S ⊆ V := fun x hx =>
    ⟨hSO hx, mem_interior_iff_mem_nhds.2 (hχS x hx)⟩
  have hOne : EqOn χ 1 V := by
    intro x hx
    change χ x = 1
    exact (show x ∈ {y : X | χ y = 1} from interior_subset hx.2)
  let g' := χ * g
  have hg'Diff : ContDiff ℝ 1 g' := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ O
    · exact (hχ.of_le (by simp)).contDiffAt.mul ((hg x hx).contDiffAt (hO.mem_nhds hx))
    · have hZero : χ =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hχO h))
      have hg'Zero : g' =ᶠ[𝓝 x] 0 := hZero.mono fun y hy => by simp [g', hy]
      exact contDiffAt_const.congr_of_eventuallyEq hg'Zero
  have hg'c : HasCompactSupport g' := hχc.mul_right
  have hg'O : tsupport g' ⊆ O := tsupport_mul_subset_left.trans hχO
  obtain ⟨M, hM⟩ := (hg'Diff.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hg'c.fderiv ℝ)
  have hAgree : EqOn g' g V := by
    intro x hx
    change χ x * g x = g x
    rw [show χ x = 1 from hOne hx, one_mul]
  have hDAgree : EqOn (fderiv ℝ g') (fderiv ℝ g) V := fun _ hx =>
    (hAgree.eventuallyEq_of_mem (hV.mem_nhds hx)).fderiv_eq
  exact ⟨χ, V, max M 0, hV, hSV, inter_subset_left, hχ, hχc, hχO, hOne,
    hg'Diff, hg'c, hg'O, le_max_right _ _, fun x => (hM x).trans (le_max_left _ _), hAgree, hDAgree⟩

end DropFormation.Manuscript.AppA.Lemma03LocalChartGraph
