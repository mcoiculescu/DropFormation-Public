import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.Monotone

/-!
# Continuation of the bootstrap in §8

The strict bounds hold until the supremum of the times reached from zero.
At a positive endpoint the recovered chart gives closed inequalities by
continuity. Strict improvement then gives a neighborhood on which all the
bounds hold, uniformly over the compact set of constraint parameters.
-/

open Filter Set
open scoped Topology

namespace DropFormation.Manuscript.S08.BootstrapContinuation

/-- A relative neighborhood of every reachable endpoint extends the prefix
of times on which the property holds. -/
theorem prefix_of_local_restart {T : ℝ} (hT : 0 ≤ T) {P : ℝ → Prop} (hZero : P 0)
    (hRestart : ∀ t ∈ Icc 0 T, (∀ r ∈ Ico 0 t, P r) → ∀ᶠ r in 𝓝[Icc 0 T] t, P r) :
    ∀ t ∈ Icc 0 T, P t := by
  let reached : Set ℝ := {t | t ∈ Icc 0 T ∧ ∀ r ∈ Icc 0 t, P r}
  have hZeroReached : 0 ∈ reached :=
    ⟨⟨le_rfl, hT⟩, fun r hr => (le_antisymm hr.2 hr.1).symm ▸ hZero⟩
  have hNonempty : reached.Nonempty := ⟨0, hZeroReached⟩
  have hBdd : BddAbove reached := ⟨T, fun _ hr => hr.1.2⟩
  let c := sSup reached
  have hc : c ∈ Icc 0 T := ⟨le_csSup hBdd hZeroReached,
    csSup_le hNonempty fun _ hr => hr.1.2⟩
  have hBefore (r : ℝ) (hr : r ∈ Ico 0 c) : P r := by
    obtain ⟨s, hs, hrs⟩ := exists_lt_of_lt_csSup hNonempty hr.2
    exact hs.2 r ⟨hr.1, hrs.le⟩
  have hNear := hRestart c hc hBefore
  have hAt : P c := hNear.self_of_nhdsWithin hc
  have hPrefix (r : ℝ) (hr : r ∈ Icc 0 c) : P r := by
    rcases hr.2.eq_or_lt with heq | hlt
    · exact heq.symm ▸ hAt
    · exact hBefore r ⟨hr.1, hlt⟩
  have hEnd : T ≤ c := by
    by_contra! hcT
    obtain ⟨U, hU, hInside⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hNear
    obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hU
    let d := min T (c + ε / 2)
    have hcd : c < d := lt_min hcT (lt_add_of_pos_right _ (half_pos hε))
    have hdT : d ≤ T := min_le_left _ _
    have hd : d ∈ reached := by
      refine ⟨⟨hc.1.trans hcd.le, hdT⟩, fun r hr => ?_⟩
      by_cases hrc : r ≤ c
      · exact hPrefix r ⟨hr.1, hrc⟩
      · have hrBall : r ∈ Metric.ball c ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hrc))]
          have hR := hr.2.trans (min_le_right T (c + ε / 2))
          linarith only [hR, hε]
        exact hInside ⟨hBall hrBall, ⟨hr.1, hr.2.trans hdT⟩⟩
    exact hcd.not_ge (le_csSup hBdd hd)
  intro t ht
  exact hPrefix t ⟨ht.1, ht.2.trans hEnd⟩

/-- The physical times before a positive lifespan endpoint. -/
def lifespan (T : WithTop ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ (t : WithTop ℝ) < T}

private theorem prefix_subset_lifespan {T : WithTop ℝ} {t : ℝ} (ht : t ∈ lifespan T) :
    Icc 0 t ⊆ lifespan T := fun _ hr =>
  ⟨hr.1, (WithTop.coe_le_coe.mpr hr.2).trans_lt ht.2⟩

/-- Restriction to any finite prefix gives continuation up to the positive
lifespan endpoint, which can initially be infinite. -/
theorem prefix_of_local_restart_lifespan {T : WithTop ℝ} {P : ℝ → Prop} (hZero : P 0)
    (hRestart : ∀ t ∈ lifespan T, (∀ r ∈ Ico 0 t, P r) → ∀ᶠ r in 𝓝[lifespan T] t, P r) :
    ∀ t ∈ lifespan T, P t := by
  intro t ht
  refine prefix_of_local_restart ht.1 hZero (fun s hs hBefore => ?_) t ⟨ht.1, le_rfl⟩
  exact (hRestart s (prefix_subset_lifespan ht hs) hBefore).filter_mono
    (nhdsWithin_mono s (prefix_subset_lifespan ht))

/-- Strict negativity on a compact spatial slice persists for nearby times
in the relative time domain. -/
theorem eventually_all_lt_of_compact {X : Type*} [TopologicalSpace X]
    {D : Set ℝ} {K : Set X} {t : ℝ} {F : ℝ → X → ℝ}
    (ht : t ∈ D) (hK : IsCompact K)
    (hCont : ∀ k ∈ K, ContinuousWithinAt (fun z : ℝ × X => F z.1 z.2)
      (D ×ˢ K) (t, k))
    (hNeg : ∀ k ∈ K, F t k < 0) :
    ∀ᶠ u in 𝓝[D] t, ∀ k ∈ K, F u k < 0 := by
  let t₀ : D := ⟨t, ht⟩
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hLocal (k : K) : ∀ᶠ z : D × K in 𝓝 (t₀, k), F z.1 z.2 < 0 := by
    have hMap : map (fun z : D × K => ((z.1 : ℝ), (z.2 : X))) (𝓝 (t₀, k)) =
        𝓝[D ×ˢ K] (t, (k : X)) := by
      rw [nhds_prod_eq,
        ← Filter.prod_map_map_eq (m₁ := (Subtype.val : D → ℝ))
          (m₂ := (Subtype.val : K → X)),
        map_nhds_subtype_val, map_nhds_subtype_val, ← nhdsWithin_prod_eq]
    have hNear : ∀ᶠ z : ℝ × X in 𝓝[D ×ˢ K] (t, (k : X)), F z.1 z.2 < 0 :=
      (hCont k k.property).tendsto (Iio_mem_nhds (hNeg k k.property))
    rw [← hMap, Filter.eventually_map] at hNear
    exact hNear
  have hAll : ∀ᶠ u : D in 𝓝 t₀, ∀ k ∈ (univ : Set K), F u k < 0 :=
    (isCompact_univ : IsCompact (univ : Set K)).eventually_forall_of_forall_eventually
      (fun k _ => hLocal k)
  apply (eventually_nhds_subtype_iff D t₀ (fun u => ∀ k ∈ K, F u k < 0)).1
  filter_upwards [hAll] with u hu
  exact fun k hk => hu ⟨k, hk⟩ (mem_univ _)

/-- The weak inequalities hold at a positive recovered endpoint by
one-sided continuity at each fixed constraint parameter. -/
theorem weak_at_recovered_endpoint {X : Type*} [TopologicalSpace X]
    {T : WithTop ℝ} {t : ℝ} {K : Set X} {F : ℝ → X → ℝ}
    (ht : t ∈ lifespan T) (htPos : 0 < t)
    (hCont : ∀ k ∈ K, ContinuousWithinAt (fun z : ℝ × X => F z.1 z.2)
      (lifespan T ×ˢ K) (t, k))
    (hBefore : ∀ u ∈ Ico 0 t, ∀ k ∈ K, F u k ≤ 0) :
    ∀ k ∈ K, F t k ≤ 0 := by
  intro k hk
  have hClose : ∀ᶠ u : ℝ in 𝓝[<] t, u ∈ Ioo 0 t := Ioo_mem_nhdsLT htPos
  have hId : Tendsto (fun u : ℝ => u) (𝓝[<] t) (𝓝 t) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hSlice : Tendsto (fun u : ℝ => (u, k)) (𝓝[<] t)
      (𝓝[lifespan T ×ˢ K] (t, k)) :=
    tendsto_nhdsWithin_iff.2 ⟨hId.prodMk_nhds tendsto_const_nhds,
      hClose.mono fun _ hu => ⟨prefix_subset_lifespan ht ⟨hu.1.le, hu.2.le⟩, hk⟩⟩
  exact le_of_tendsto ((hCont k hk).tendsto.comp hSlice)
    (hClose.mono fun u hu => hBefore u ⟨hu.1.le, hu.2⟩ k hk)

/-- Compact weak bounds and regular geometry persist on the whole positive
lifespan if the endpoint chart can be recovered and Proposition 8.1 supplies
strict improvement on every weak prefix. -/
theorem compact_family_closes {X : Type*} [TopologicalSpace X]
    {T : WithTop ℝ} {K : Set X} {F : ℝ → X → ℝ} {Regular : ℝ → Prop}
    (hK : IsCompact K) (hInitial : Regular 0 ∧ ∀ k ∈ K, F 0 k < 0)
    (hRecover : ∀ t ∈ lifespan T, 0 < t →
      (∀ u ∈ Ico 0 t, Regular u ∧ ∀ k ∈ K, F u k < 0) → Regular t)
    (hRegOpen : ∀ t ∈ lifespan T, Regular t → ∀ᶠ u in 𝓝[lifespan T] t, Regular u)
    (hJoint : ∀ t ∈ lifespan T, Regular t → ∀ k ∈ K,
      ContinuousWithinAt (fun z : ℝ × X => F z.1 z.2) (lifespan T ×ˢ K) (t, k))
    (hImprove : ∀ t ∈ lifespan T, 0 < t →
      (∀ u ∈ Icc 0 t, Regular u ∧ ∀ k ∈ K, F u k ≤ 0) → ∀ k ∈ K, F t k < 0) :
    ∀ t ∈ lifespan T, Regular t ∧ ∀ k ∈ K, F t k < 0 := by
  refine prefix_of_local_restart_lifespan hInitial (fun t ht hBefore => ?_)
  have hNow : Regular t ∧ ∀ k ∈ K, F t k < 0 := by
    rcases eq_or_lt_of_le ht.1 with hZero | hPos
    · simpa only [← hZero] using hInitial
    · have hReg := hRecover t ht hPos hBefore
      have hAt := weak_at_recovered_endpoint ht hPos (hJoint t ht hReg)
        (fun u hu k hk => (hBefore u hu).2 k hk |>.le)
      have hWeak (u : ℝ) (hu : u ∈ Icc 0 t) : Regular u ∧ ∀ k ∈ K, F u k ≤ 0 := by
        rcases hu.2.eq_or_lt with heq | hlt
        · subst u
          exact ⟨hReg, hAt⟩
        · exact ⟨(hBefore u ⟨hu.1, hlt⟩).1,
            fun k hk => (hBefore u ⟨hu.1, hlt⟩).2 k hk |>.le⟩
      exact ⟨hReg, hImprove t ht hPos hWeak⟩
  exact (hRegOpen t ht hNow.1).and (eventually_all_lt_of_compact ht hK
    (hJoint t ht hNow.1) hNow.2)

end DropFormation.Manuscript.S08.BootstrapContinuation
