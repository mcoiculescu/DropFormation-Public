import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Local compactness of the rescaled histories in Lemma E.1

Arzelà–Ascoli on the compact-open space gives one subsequence for a family of
profiles with values in a finite product. Constant extension at the varying
endpoints is implemented by clipping the time coordinate.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairCompactness

open Filter Set Function Topology
open scoped Topology

/-- Locally equicontinuous, pointwise bounded profiles admit a locally uniform subsequence. -/
theorem exists_locallyUniformLimit {X Y : Type*} [MetricSpace X] [LocallyCompactSpace X]
    [SigmaCompactSpace X] [MetricSpace Y] [ProperSpace Y] {f : ℕ → X → Y} (y₀ : Y)
    (hf : ∀ n, Continuous (f n))
    (hEqui : ∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ d : ℝ, 0 < d ∧ ∀ n x, x ∈ K → ∀ y ∈ K, dist x y < d → dist (f n x) (f n y) < ε)
    (hValue : ∀ x : X, ∃ B : ℝ, ∀ n, dist (f n x) y₀ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : C(X, Y),
      TendstoLocallyUniformly (fun n => f (φ n)) g atTop := by
  let pack (n : ℕ) : C(X, Y) := ⟨f n, hf n⟩
  let A := range pack
  have hEmbedding : IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact (α := X) (β := Y)) := by
    refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, ?_⟩
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith
  have hA : IsCompact (closure A) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun q : C(X, Y) => (q : X → Y)) (𝔖 := {K : Set X | IsCompact K})
      (fun _ hK => hK) hEmbedding (s := A)
    · intro K hK x hx
      rw [Metric.nhdsWithin_basis_ball.equicontinuousWithinAt_iff Metric.uniformity_basis_dist]
      intro ε hε
      obtain ⟨d, hd, hclose⟩ := hEqui K hK ε hε
      refine ⟨d, hd, ?_⟩
      intro y hy q
      obtain ⟨n, hn⟩ := q.2
      change dist (q.1 x) (q.1 y) < ε
      rw [← hn]
      exact hclose n x hx y hy.2 (by simpa only [dist_comm x y] using (Metric.mem_ball.mp hy.1))
    · intro K _ x _
      obtain ⟨B, hB⟩ := hValue x
      refine ⟨Metric.closedBall y₀ B, isCompact_closedBall _ _, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact Metric.mem_closedBall.mpr (hB n)
  obtain ⟨g, _, φ, hφ, hg⟩ := IsCompact.tendsto_subseq hA (x := pack)
    (fun n => subset_closure (mem_range_self n))
  exact ⟨φ, hφ, g, ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hg⟩

/-- Time in the history extended constantly at both endpoints. -/
def historyTime (a t : ℝ) : ℝ := min 0 (max a t)

theorem historyTime_mem {a t : ℝ} (ha : a ≤ 0) : historyTime a t ∈ Icc a 0 :=
  ⟨le_min ha (le_max_left _ _), min_le_left _ _⟩

theorem historyTime_eq_on {a t : ℝ} (ht : t ∈ Icc a 0) : historyTime a t = t := by
  rw [historyTime, max_eq_right ht.1, min_eq_right ht.2]

theorem lipschitzWith_historyTime (a : ℝ) : LipschitzWith 1 (historyTime a) :=
  (LipschitzWith.id.const_max a).const_min 0

theorem tendsto_historyTime {ι : Type*} {l : Filter ι} {a t : ι → ℝ} {a₀ t₀ : ℝ}
    (ha : Tendsto a l (𝓝 a₀)) (ht : Tendsto t l (𝓝 t₀)) :
    Tendsto (fun n => historyTime (a n) (t n)) l (𝓝 (historyTime a₀ t₀)) :=
  tendsto_const_nhds.min (ha.max ht)

/-- The value at a moving evaluation point passes to the locally uniform limit. -/
theorem tendsto_historyValue {ι : Type*} {l : Filter ι} {F : ι → ℝ × ℝ → ℝ}
    {G : ℝ × ℝ → ℝ} {a t y : ι → ℝ} {a₀ t₀ y₀ : ℝ}
    (hF : TendstoLocallyUniformly F G l) (hG : Continuous G)
    (ha : Tendsto a l (𝓝 a₀)) (ht : Tendsto t l (𝓝 t₀)) (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun n => F n (historyTime (a n) (t n), y n)) l (𝓝 (G (historyTime a₀ t₀, y₀))) :=
  hF.tendsto_comp hG.continuousAt ((tendsto_historyTime ha ht).prodMk_nhds hy)

/-- A fixed compact time test in the limiting interval eventually lies inside every history. -/
theorem eventually_contains_compact_timeTest {ι : Type*} {l : Filter ι} {a : ι → ℝ}
    {a₀ : ℝ} {K : Set ℝ} (ha : Tendsto a l (𝓝 a₀)) (hK : IsCompact K)
    (hOpen : K ⊆ Ioo a₀ 0) : ∀ᶠ n in l, K ⊆ Ioo (a n) 0 := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact Eventually.of_forall fun _ => by simp [h]
  obtain ⟨m, hm, hMin⟩ := hK.exists_isMinOn h continuous_id.continuousOn
  have hBefore := ha.eventually_lt tendsto_const_nhds (hOpen hm).1
  filter_upwards [hBefore] with n hn t ht
  exact ⟨hn.trans_le (hMin ht), (hOpen ht).2⟩

end DropFormation.Manuscript.AppE.Lemma01PairCompactness
