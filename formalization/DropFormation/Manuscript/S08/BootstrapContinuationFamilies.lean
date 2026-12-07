import DropFormation.Manuscript.S08.BootstrapContinuation

/-!
# Simultaneous compact bootstrap families

The scalar, neck and whole-period bounds can have different parameter
spaces. A finite disjoint union retains compactness and preserves the
strict and weak constraints at each time.
-/

open Filter Set
open scoped Topology

namespace DropFormation.Manuscript.S08.BootstrapContinuationFamilies

open BootstrapContinuation

/-- The disjoint union of two compact parameter sets is compact. -/
theorem isCompact_sum_constraints {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} {J : Set Y} (hK : IsCompact K) (hJ : IsCompact J) :
    IsCompact (Sum.inl '' K ∪ Sum.inr '' J : Set (X ⊕ Y)) :=
  (hK.image continuous_inl).union (hJ.image continuous_inr)

/-- A constraint on the joined family is equivalent to the two component
constraints at that time. -/
theorem sum_constraint_forall_iff {X Y : Type*} {K : Set X} {J : Set Y}
    {F : ℝ → X → ℝ} {G : ℝ → Y → ℝ} {u : ℝ} {P : ℝ → Prop} :
    (∀ z ∈ (Sum.inl '' K ∪ Sum.inr '' J : Set (X ⊕ Y)),
      P (Sum.elim (F u) (G u) z)) ↔
      (∀ x ∈ K, P (F u x)) ∧ (∀ y ∈ J, P (G u y)) := by
  constructor
  · intro h
    exact ⟨fun x hx => h (Sum.inl x) (Or.inl ⟨x, hx, rfl⟩),
      fun y hy => h (Sum.inr y) (Or.inr ⟨y, hy, rfl⟩)⟩
  · rintro ⟨hF, hG⟩ z (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact hF x hx
    · exact hG y hy

/-- Relative joint continuity of the component constraints gives relative
joint continuity on the disjoint union. -/
theorem continuousWithinAt_sum_constraints {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {D : Set ℝ} {K : Set X} {J : Set Y}
    {t : ℝ} {F : ℝ → X → ℝ} {G : ℝ → Y → ℝ}
    (hF : ∀ x ∈ K, ContinuousWithinAt (fun z : ℝ × X => F z.1 z.2) (D ×ˢ K) (t, x))
    (hG : ∀ y ∈ J, ContinuousWithinAt (fun z : ℝ × Y => G z.1 z.2) (D ×ˢ J) (t, y)) :
    ∀ z ∈ (Sum.inl '' K ∪ Sum.inr '' J : Set (X ⊕ Y)),
      ContinuousWithinAt (fun p : ℝ × (X ⊕ Y) => Sum.elim (F p.1) (G p.1) p.2)
        (D ×ˢ (Sum.inl '' K ∪ Sum.inr '' J)) (t, z) := by
  rintro z (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
  · have hEmbed : Topology.IsOpenEmbedding (Prod.map (@id ℝ) (Sum.inl : X → X ⊕ Y)) :=
      Topology.IsOpenEmbedding.id.prodMap Topology.IsOpenEmbedding.inl
    have hMap := hEmbed.map_nhdsWithin_preimage_eq
      (D ×ˢ (Sum.inl '' K ∪ Sum.inr '' J)) (t, x)
    simp only [Prod.map_apply, id_eq, preimage_prod_map_prod, preimage_id, preimage_union,
      preimage_image_eq K Sum.inl_injective, preimage_inl_image_inr, union_empty] at hMap
    rw [ContinuousWithinAt, ← hMap, tendsto_map'_iff]
    exact (hF x hx).tendsto
  · have hEmbed : Topology.IsOpenEmbedding (Prod.map (@id ℝ) (Sum.inr : Y → X ⊕ Y)) :=
      Topology.IsOpenEmbedding.id.prodMap Topology.IsOpenEmbedding.inr
    have hMap := hEmbed.map_nhdsWithin_preimage_eq
      (D ×ˢ (Sum.inl '' K ∪ Sum.inr '' J)) (t, y)
    simp only [Prod.map_apply, id_eq, preimage_prod_map_prod, preimage_id, preimage_union,
      preimage_inr_image_inl, preimage_image_eq J Sum.inr_injective, empty_union] at hMap
    rw [ContinuousWithinAt, ← hMap, tendsto_map'_iff]
    exact (hG y hy).tendsto

/-- Two different compact families close on the same physical time
prefix with their simultaneous strict improvement. -/
theorem compact_families_close {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {T : WithTop ℝ} {K : Set X} {J : Set Y}
    {F : ℝ → X → ℝ} {G : ℝ → Y → ℝ} {Regular : ℝ → Prop}
    (hK : IsCompact K) (hJ : IsCompact J)
    (hInitial : Regular 0 ∧ (∀ x ∈ K, F 0 x < 0) ∧ (∀ y ∈ J, G 0 y < 0))
    (hRecover : ∀ t ∈ lifespan T, 0 < t →
      (∀ u ∈ Ico 0 t, Regular u ∧ (∀ x ∈ K, F u x < 0) ∧ (∀ y ∈ J, G u y < 0)) →
      Regular t)
    (hRegOpen : ∀ t ∈ lifespan T, Regular t → ∀ᶠ u in 𝓝[lifespan T] t, Regular u)
    (hF : ∀ t ∈ lifespan T, Regular t → ∀ x ∈ K,
      ContinuousWithinAt (fun z : ℝ × X => F z.1 z.2) (lifespan T ×ˢ K) (t, x))
    (hG : ∀ t ∈ lifespan T, Regular t → ∀ y ∈ J,
      ContinuousWithinAt (fun z : ℝ × Y => G z.1 z.2) (lifespan T ×ˢ J) (t, y))
    (hImprove : ∀ t ∈ lifespan T, 0 < t →
      (∀ u ∈ Icc 0 t, Regular u ∧ (∀ x ∈ K, F u x ≤ 0) ∧ (∀ y ∈ J, G u y ≤ 0)) →
      (∀ x ∈ K, F t x < 0) ∧ (∀ y ∈ J, G t y < 0)) :
    ∀ t ∈ lifespan T, Regular t ∧ (∀ x ∈ K, F t x < 0) ∧ (∀ y ∈ J, G t y < 0) := by
  let U : Set (X ⊕ Y) := Sum.inl '' K ∪ Sum.inr '' J
  let R (t : ℝ) : X ⊕ Y → ℝ := Sum.elim (F t) (G t)
  have hStrict (u : ℝ) : (∀ z ∈ U, R u z < 0) ↔
      (∀ x ∈ K, F u x < 0) ∧ (∀ y ∈ J, G u y < 0) :=
    sum_constraint_forall_iff (K := K) (J := J) (F := F) (G := G) (u := u) (P := (· < 0))
  have hWeak (u : ℝ) : (∀ z ∈ U, R u z ≤ 0) ↔
      (∀ x ∈ K, F u x ≤ 0) ∧ (∀ y ∈ J, G u y ≤ 0) :=
    sum_constraint_forall_iff (K := K) (J := J) (F := F) (G := G) (u := u) (P := (· ≤ 0))
  have hJoined := compact_family_closes (T := T) (K := U) (F := R)
    (isCompact_sum_constraints hK hJ)
    ⟨hInitial.1, (hStrict 0).2 hInitial.2⟩
    (fun t ht htPos hPrior => hRecover t ht htPos (fun u hu =>
      ⟨(hPrior u hu).1, (hStrict u).1 (hPrior u hu).2⟩))
    hRegOpen
    (fun t ht hReg => continuousWithinAt_sum_constraints (hF t ht hReg) (hG t ht hReg))
    (fun t ht htPos hPrior => (hStrict t).2 (hImprove t ht htPos (fun u hu =>
      ⟨(hPrior u hu).1, (hWeak u).1 (hPrior u hu).2⟩)))
  exact fun t ht => ⟨(hJoined t ht).1, (hStrict t).1 (hJoined t ht).2⟩

end DropFormation.Manuscript.S08.BootstrapContinuationFamilies
