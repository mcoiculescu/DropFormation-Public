import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.ClusterPt

/-!
# The first Korn estimate at chart limits

The first estimate on the reference weak jets passes to the closure of the
smooth chart family by continuity of the reference strain operators.
-/

open Filter Set
open scoped Topology

namespace DropFormation.Manuscript.AppA.Lemma02KornChartLimit

variable {P V E W : Type*} [TopologicalSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem firstKorn_on_closure {S : Set P} (D : P → V →L[ℝ] E) (hD : ContinuousOn D (closure S))
    (J : V →L[ℝ] W) {C : ℝ} (hFirst : ∀ p ∈ S, ∀ v : V, ‖v‖ ≤ C * (‖D p v‖ + ‖J v‖)) :
    ∀ p ∈ closure S, ∀ v : V, ‖v‖ ≤ C * (‖D p v‖ + ‖J v‖) := by
  intro p hp v
  let _ : (𝓝[S] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hp
  have hlim : Tendsto D (𝓝[S] p) (𝓝 (D p)) := (hD p hp).mono subset_closure
  have hnorm := ((ContinuousLinearMap.apply ℝ E v).continuous.continuousAt.tendsto.comp hlim).norm
  have hMem : ∀ᶠ q in 𝓝[S] p, q ∈ S := self_mem_nhdsWithin
  have hbound : ∀ᶠ q in 𝓝[S] p, ‖v‖ ≤ C * (‖D q v‖ + ‖J v‖) :=
    hMem.mono fun q hq => hFirst q hq v
  exact ge_of_tendsto ((hnorm.add_const ‖J v‖).const_mul C) hbound

end DropFormation.Manuscript.AppA.Lemma02KornChartLimit
