import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Separate norm bounds at the weak limit in Lemma A.1

A weak cluster point of the bounded truncations inherits the bound on
their gradients. This retains the gradient estimate when the ambient
Hilbert norm also includes the velocity.
-/

namespace DropFormation.Manuscript.AppA.Lemma01WeakLimitBounds

open Filter InnerProductSpace Metric Set
open scoped InnerProductSpace Topology

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A single weak cluster point realizes all convergent scalar pairings
and preserves a separate norm bound on its image under a continuous linear map. -/
theorem exists_bounded_pairing_limit_with_projection {ι : Type*} {l : Filter ι} [NeBot l]
    {u : ι → H} {C R : ℝ} (P : H →L[ℝ] E) (hBound : ∀ᶠ i in l, ‖u i‖ ≤ C)
    (hProjected : ∀ᶠ i in l, ‖P (u i)‖ ≤ R) :
    ∃ v : H, ‖v‖ ≤ C ∧ ‖P v‖ ≤ R ∧ ∀ (L : H →L[ℝ] ℝ) {a : ℝ},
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
  have hvNorm : ‖v‖ ≤ C := by
    simpa only [S, mem_preimage, mem_closedBall, dist_zero_right,
      v, LinearIsometryEquiv.norm_map] using hp
  have hPairing (L : H →L[ℝ] ℝ) : MapClusterPt (L v) l (fun i ↦ L (u i)) := by
    let y := (toDual ℝ H).symm L
    have hTest (x : H) : L x = ⟪x, y⟫_ℝ := by
      rw [real_inner_comm y x]
      change L x = (toDual ℝ H y) x
      rw [show toDual ℝ H y = L from (toDual ℝ H).apply_symm_apply L]
    have hValue : p y = L v := by
      rw [hTest]
      change p.toStrongDual y = (toDual ℝ H v) y
      rw [show toDual ℝ H v = p.toStrongDual from (toDual ℝ H).apply_symm_apply _]
    have hEval := hCluster.continuousAt_comp
      ((WeakDual.eval_continuous y).continuousAt (x := p))
    have hEq : (fun z : WeakDual ℝ H ↦ z y) ∘ w = fun i ↦ L (u i) := by
      funext i
      change ⟪u i, y⟫_ℝ = L (u i)
      exact (hTest _).symm
    rwa [hEq, hValue] at hEval
  have hvProjected : ‖P v‖ ≤ R := by
    let L : H →L[ℝ] ℝ := (innerSL ℝ (P v)).comp P
    have hEvent : ∀ᶠ i in l, L (u i) ∈ Iic (‖P v‖ * R) :=
      hProjected.mono fun i hi ↦ (real_inner_le_norm (P v) (P (u i))).trans
        (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
    have hSq : ‖P v‖ ^ 2 ≤ ‖P v‖ * R := by
      have hClosed : L v ≤ ‖P v‖ * R := isClosed_Iic.mem_of_mapClusterPt (hPairing L) hEvent
      simpa only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        real_inner_self_eq_norm_sq] using hClosed
    rcases lt_or_eq_of_le (norm_nonneg (P v)) with hPos | hZero
    · exact le_of_mul_le_mul_left (by simpa only [pow_two] using hSq) hPos
    · obtain ⟨i, hi⟩ := hProjected.exists
      rw [← hZero]
      exact (norm_nonneg (P (u i))).trans hi
  exact ⟨v, hvNorm, hvProjected, fun L _ hLim ↦
    eq_of_nhds_neBot ((hPairing L).clusterPt.mono hLim).neBot⟩

/-- The cluster point stays in the closed graph subspace and retains
the separate bound on its projection. -/
theorem exists_bounded_pairing_limit_submodule_with_projection (K : Submodule ℝ H)
    (hK : IsClosed (K : Set H)) {ι : Type*} {l : Filter ι} [NeBot l]
    {u : ι → K} {C R : ℝ} (P : H →L[ℝ] E) (hBound : ∀ᶠ i in l, ‖u i‖ ≤ C)
    (hProjected : ∀ᶠ i in l, ‖P (u i : H)‖ ≤ R) :
    ∃ v : K, ‖v‖ ≤ C ∧ ‖P (v : H)‖ ≤ R ∧ ∀ (L : H →L[ℝ] ℝ) {a : ℝ},
      Tendsto (fun i ↦ L (u i : H)) l (𝓝 a) → L (v : H) = a := by
  let : CompleteSpace K := hK.completeSpace_coe
  obtain ⟨v, hv, hvProjected, hLim⟩ :=
    exists_bounded_pairing_limit_with_projection (P.comp K.subtypeL) hBound hProjected
  exact ⟨v, hv, hvProjected, fun L a h ↦ hLim (L.comp K.subtypeL) (a := a) h⟩

end DropFormation.Manuscript.AppA.Lemma01WeakLimitBounds
