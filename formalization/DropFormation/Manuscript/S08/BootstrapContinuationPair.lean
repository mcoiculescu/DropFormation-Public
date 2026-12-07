import DropFormation.Manuscript.AppE.Lemma01PairQuotient

/-!
# The natural pair quotient at the continuation time

The whole-period fourth-derivative constraint in §8 divides the increment by
the natural height and distance scales. The Lipschitz bound makes its zero
diagonal value continuous. Ordered pairs of compact labels form the test
family for strict improvement at the continuation time.
-/

namespace DropFormation.Manuscript.S08.BootstrapContinuationPair

open Filter Set
open scoped Topology
open DropFormation.Manuscript.AppE.Lemma01PairQuotient

noncomputable section

variable {X : Type*} [MetricSpace X]

/-- The unweighted quotient of the natural fourth-derivative pair bound. -/
def naturalPairQuotient (ε κ q α : ℝ) (H a : X → ℝ) (x y : X) : ℝ :=
  |a x - a y| / pairScale ε κ q α (H x) (H y) (dist x y)

@[simp] theorem naturalPairQuotient_diagonal (ε κ q α : ℝ) (H a : X → ℝ) (x : X) :
    naturalPairQuotient ε κ q α H a x x = 0 := by
  simp [naturalPairQuotient]

theorem naturalPairQuotient_eq_distanceQuotient_div (ε κ q α : ℝ) (H a : X → ℝ) (x y : X) :
    naturalPairQuotient ε κ q α H a x y =
      distanceQuotient α a x y / (ε ^ κ * ((H x + H y) / 2) ^ q) := by
  rw [naturalPairQuotient, pairScale, distanceQuotient, div_mul_eq_div_div_swap]

private theorem labelPairScale_pos {ε κ q α : ℝ} {H : X → ℝ} {x y : X}
    (hε : 0 < ε) (hx : 0 < H x) (hy : 0 < H y) (hxy : x ≠ y) :
    0 < pairScale ε κ q α (H x) (H y) (dist x y) :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos hε κ) (Real.rpow_pos_of_pos (half_pos (add_pos hx hy)) q))
    (Real.rpow_pos_of_pos (dist_pos.mpr hxy) α)

/-- The quotient form of the weak bound includes the diagonal. -/
theorem naturalPairQuotient_le_iff {ε κ q α L : ℝ} {H a : X → ℝ} {x y : X}
    (hε : 0 < ε) (hα : 0 < α) (hx : 0 < H x) (hy : 0 < H y) (hL : 0 ≤ L) :
    naturalPairQuotient ε κ q α H a x y ≤ L ↔
      |a x - a y| ≤ L * pairScale ε κ q α (H x) (H y) (dist x y) := by
  by_cases hxy : x = y
  · subst y
    simp [pairScale, Real.zero_rpow hα.ne', hL]
  · exact div_le_iff₀ (labelPairScale_pos hε hx hy hxy)

/-- At distinct labels the strict bound is equivalent to the strict product
inequality. -/
theorem naturalPairQuotient_lt_iff_of_ne {ε κ q α L : ℝ} {H a : X → ℝ} {x y : X}
    (hε : 0 < ε) (hx : 0 < H x) (hy : 0 < H y) (hxy : x ≠ y) :
    naturalPairQuotient ε κ q α H a x y < L ↔
      |a x - a y| < L * pairScale ε κ q α (H x) (H y) (dist x y) :=
  div_lt_iff₀ (labelPairScale_pos hε hx hy hxy)

theorem naturalPairQuotient_diagonal_lt_iff (ε κ q α L : ℝ) (H a : X → ℝ) (x : X) :
    naturalPairQuotient ε κ q α H a x x < L ↔ 0 < L := by
  rw [naturalPairQuotient_diagonal]

/-- The weak quotient and product bounds express the same condition on all
ordered pairs. -/
theorem forall_naturalPairQuotient_le_iff {ε κ q α L : ℝ} {H a : X → ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hH : ∀ x, 0 < H x) (hL : 0 ≤ L) :
    (∀ x y, naturalPairQuotient ε κ q α H a x y ≤ L) ↔
      ∀ x y, |a x - a y| ≤ L * pairScale ε κ q α (H x) (H y) (dist x y) :=
  ⟨fun h x y => (naturalPairQuotient_le_iff hε hα (hH x) (hH y) hL).mp (h x y),
    fun h x y => (naturalPairQuotient_le_iff hε hα (hH x) (hH y) hL).mpr (h x y)⟩

/-- A positive level supplies the strict inequality at coincident labels.
The strict product inequalities at distinct labels supply the other pairs. -/
theorem forall_naturalPairQuotient_lt_iff {ε κ q α L : ℝ} {H a : X → ℝ}
    (hε : 0 < ε) (hH : ∀ x, 0 < H x) (hL : 0 < L) :
    (∀ x y, naturalPairQuotient ε κ q α H a x y < L) ↔
      ∀ x y, x ≠ y → |a x - a y| < L * pairScale ε κ q α (H x) (H y) (dist x y) := by
  constructor
  · intro h x y hxy
    exact (naturalPairQuotient_lt_iff_of_ne hε (hH x) (hH y) hxy).mp (h x y)
  · intro h x y
    by_cases hxy : x = y
    · subst y
      simpa only [naturalPairQuotient_diagonal] using hL
    · exact (naturalPairQuotient_lt_iff_of_ne hε (hH x) (hH y) hxy).mpr (h x y hxy)

/-- The natural quotient is jointly continuous on each positive time region
with a uniform spatial Lipschitz bound for the fourth derivative. -/
theorem continuousOn_naturalPairQuotient {ι : Type*} [TopologicalSpace ι]
    {I : Set ι} {H a : ι → X → ℝ} {ε κ q α K : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hα' : α < 1)
    (hH : ContinuousOn (fun p : ι × X => H p.1 p.2) (I ×ˢ univ))
    (hHp : ∀ t ∈ I, ∀ x, 0 < H t x)
    (ha : ContinuousOn (fun p : ι × X => a p.1 p.2) (I ×ˢ univ))
    (hLip : ∀ t ∈ I, ∀ x y, |a t x - a t y| ≤ K * dist x y) :
    ContinuousOn (fun p : ι × (X × X) => naturalPairQuotient ε κ q α (H p.1) (a p.1) p.2.1 p.2.2)
      (I ×ˢ univ) := by
  have h₁ : ContinuousOn (fun p : ι × (X × X) => H p.1 p.2.1) (I ×ˢ univ) :=
    hH.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
      (fun _ hp => ⟨hp.1, mem_univ _⟩)
  have h₂ : ContinuousOn (fun p : ι × (X × X) => H p.1 p.2.2) (I ×ˢ univ) :=
    hH.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      (fun _ hp => ⟨hp.1, mem_univ _⟩)
  have hAvg (p : ι × (X × X)) (hp : p ∈ I ×ˢ (univ : Set (X × X))) :
      0 < (H p.1 p.2.1 + H p.1 p.2.2) / 2 :=
    half_pos (add_pos (hHp p.1 hp.1 _) (hHp p.1 hp.1 _))
  have hHeightPow := ((h₁.add h₂).div_const 2).rpow_const (p := q)
    (fun p hp => Or.inl (hAvg p hp).ne')
  have hDen : ContinuousOn
      (fun p : ι × (X × X) => ε ^ κ * ((H p.1 p.2.1 + H p.1 p.2.2) / 2) ^ q)
      (I ×ˢ univ) := continuousOn_const.mul hHeightPow
  refine ((continuousOn_distanceQuotient hα hα' ha hLip).div hDen (fun p hp =>
    (mul_pos (Real.rpow_pos_of_pos hε κ) (Real.rpow_pos_of_pos (hAvg p hp) q)).ne')).congr ?_
  intro p _
  exact naturalPairQuotient_eq_distanceQuotient_div ε κ q α (H p.1) (a p.1) p.2.1 p.2.2

/-- Compactness of the ordered-pair test family makes a strict time-slice
bound persist in a relative neighborhood of the time. -/
theorem eventually_naturalPairQuotient_lt {ι : Type*} [TopologicalSpace ι] [CompactSpace X]
    {I : Set ι} {H a : ι → X → ℝ} {ε κ q α L : ℝ} {t : ι} (ht : t ∈ I)
    (hQ : ContinuousOn (fun p : ι × (X × X) => naturalPairQuotient ε κ q α (H p.1) (a p.1) p.2.1 p.2.2)
      (I ×ˢ univ))
    (hLt : ∀ x y, naturalPairQuotient ε κ q α (H t) (a t) x y < L) :
    ∀ᶠ r in 𝓝[I] t, ∀ x y, naturalPairQuotient ε κ q α (H r) (a r) x y < L := by
  let f (p : I × (X × X)) := naturalPairQuotient ε κ q α (H p.1) (a p.1) p.2.1 p.2.2
  have hCont : Continuous f := hQ.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun (p : I × (X × X)) => ⟨p.1.property, mem_univ _⟩)
  have hNear : ∀ᶠ r : I in 𝓝 (⟨t, ht⟩ : I), ∀ z ∈ (univ : Set (X × X)), f (r, z) < L := by
    apply (isCompact_univ : IsCompact (univ : Set (X × X))).eventually_forall_of_forall_eventually
    intro z _
    have hz : f ((⟨t, ht⟩ : I), z) < L := hLt z.1 z.2
    exact (hCont.continuousAt (x := ((⟨t, ht⟩ : I), z))).tendsto.eventually (Iio_mem_nhds hz)
  apply (eventually_nhds_subtype_iff I (⟨t, ht⟩ : I)
    (fun r => ∀ x y, naturalPairQuotient ε κ q α (H r) (a r) x y < L)).1
  exact hNear.mono fun _ hr x y => hr (x, y) (mem_univ _)

/-- A first contact with a positive level has an attaining pair of distinct
labels. -/
theorem exists_naturalPairQuotient_firstContact [CompactSpace X]
    {H a : ℝ → X → ℝ} {ε κ q α L t₀ t₁ : ℝ} (hL : 0 < L)
    (hQ : ContinuousOn (fun p : ℝ × (X × X) => naturalPairQuotient ε κ q α (H p.1) (a p.1) p.2.1 p.2.2)
      (Icc t₀ t₁ ×ˢ univ))
    (hStart : ∀ x y, naturalPairQuotient ε κ q α (H t₀) (a t₀) x y < L)
    (hHit : ∃ t ∈ Icc t₀ t₁, ∃ x y, L ≤ naturalPairQuotient ε κ q α (H t) (a t) x y) :
    ∃ t ∈ Ioc t₀ t₁, ∃ x y, x ≠ y ∧ naturalPairQuotient ε κ q α (H t) (a t) x y = L ∧
      (∀ u ∈ Ico t₀ t, ∀ z w, naturalPairQuotient ε κ q α (H u) (a u) z w < L) ∧
      (∀ z w, naturalPairQuotient ε κ q α (H t) (a t) z w ≤ L) := by
  obtain ⟨t, ht, ⟨x, y⟩, hEq, hPrior, hAt⟩ := exists_firstContact
    (f := fun (t : ℝ) (p : X × X) => naturalPairQuotient ε κ q α (H t) (a t) p.1 p.2)
    hQ (fun p => hStart p.1 p.2) (by
      obtain ⟨t, ht, x, y, hxy⟩ := hHit
      exact ⟨t, ht, (x, y), hxy⟩)
  refine ⟨t, ht, x, y, ?_, hEq, fun u hu z w => hPrior u hu (z, w), fun z w => hAt (z, w)⟩
  intro hxy
  subst y
  rw [naturalPairQuotient_diagonal] at hEq
  exact hL.ne' hEq.symm

end

end DropFormation.Manuscript.S08.BootstrapContinuationPair
