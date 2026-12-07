import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Weak limits of the bounded truncations in Lemma A.1

The graph of a zero-trace Sobolev space is a closed Hilbert subspace. A
bounded family in such a subspace has a weak cluster point with the same
norm bound. Any scalar test pairing that converges identifies its value
at the cluster point.
-/

namespace DropFormation.Manuscript.AppA.Lemma01WeakLimit

open Filter InnerProductSpace Metric Set
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A bounded family in a real Hilbert space has a vector of the same
bound realizing all convergent continuous linear test pairings. -/
theorem exists_bounded_pairing_limit {ι : Type*} {l : Filter ι} [NeBot l]
    {u : ι → H} {C : ℝ} (hBound : ∀ᶠ i in l, ‖u i‖ ≤ C) :
    ∃ v : H, ‖v‖ ≤ C ∧ ∀ (L : H →L[ℝ] ℝ) {a : ℝ},
      Tendsto (fun i ↦ L (u i)) l (𝓝 a) → L v = a := by
  let w := fun i ↦ (toDual ℝ H (u i)).toWeakDual
  let S : Set (WeakDual ℝ H) := WeakDual.toStrongDual ⁻¹' closedBall 0 C
  have hS : IsCompact S := WeakDual.isCompact_closedBall _ _
  have hMap : Filter.map w l ≤ 𝓟 S := by
    rw [Filter.le_principal_iff]
    apply hBound.mono
    intro i hi
    change (toDual ℝ H (u i)).toWeakDual.toStrongDual ∈ closedBall 0 C
    simpa only [StrongDual.toStrongDual_toWeakDual, mem_closedBall, dist_zero_right,
      LinearIsometryEquiv.norm_map] using hi
  obtain ⟨p, hp, hCluster⟩ := hS.exists_mapClusterPt hMap
  let v := (toDual ℝ H).symm p.toStrongDual
  have hpNorm : ‖p.toStrongDual‖ ≤ C := by
    simpa only [S, mem_preimage, mem_closedBall, dist_zero_right] using hp
  refine ⟨v, ?_, ?_⟩
  · simpa only [v, LinearIsometryEquiv.norm_map] using hpNorm
  intro L a hLim
  let y := (toDual ℝ H).symm L
  have hTest (x : H) : L x = ⟪x, y⟫_ℝ := by
    rw [real_inner_comm y x]
    change L x = (toDual ℝ H y) x
    rw [show toDual ℝ H y = L from (toDual ℝ H).apply_symm_apply L]
  have hValue : p y = L v := by
    rw [hTest]
    change (p.toStrongDual) y = (toDual ℝ H v) y
    rw [show toDual ℝ H v = p.toStrongDual from (toDual ℝ H).apply_symm_apply _]
  have hEval := hCluster.continuousAt_comp
    ((WeakDual.eval_continuous y).continuousAt (x := p))
  have hEq : (fun z : WeakDual ℝ H ↦ z y) ∘ w = fun i ↦ L (u i) := by
    funext i
    change ⟪u i, y⟫_ℝ = L (u i)
    exact (hTest _).symm
  rw [hEq, hValue] at hEval
  exact eq_of_nhds_neBot (hEval.clusterPt.mono hLim).neBot

/-- Applying the compactness argument inside the closed graph subspace
keeps the limit in that subspace. -/
theorem exists_bounded_pairing_limit_submodule (K : Submodule ℝ H)
    (hK : IsClosed (K : Set H)) {ι : Type*} {l : Filter ι} [NeBot l]
    {u : ι → K} {C : ℝ} (hBound : ∀ᶠ i in l, ‖u i‖ ≤ C) :
    ∃ v : K, ‖v‖ ≤ C ∧ ∀ (L : H →L[ℝ] ℝ) {a : ℝ},
      Tendsto (fun i ↦ L (u i : H)) l (𝓝 a) → L (v : H) = a := by
  let : CompleteSpace K := hK.completeSpace_coe
  obtain ⟨v, hv, hLim⟩ := exists_bounded_pairing_limit hBound
  exact ⟨v, hv, fun L a h ↦ hLim (L.comp K.subtypeL) (a := a) h⟩

end DropFormation.Manuscript.AppA.Lemma01WeakLimit
