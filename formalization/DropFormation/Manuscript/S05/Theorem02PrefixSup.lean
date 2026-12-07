import DropFormation.Manuscript.AppF.Lemma05Suprema

/-!
# The compact prefix supremum in Theorem 5.2

Joint continuity of the centre score gives a continuous supremum over a
closed time prefix and a compact space of centres. The parametrization by
the unit interval also covers the prefix of length zero.
-/

open Set

namespace DropFormation.Manuscript.S05.Theorem02PrefixSup

open AppF.Lemma05Suprema (continuous_sSup_range_of_compact)

variable {X : Type*}

private def prefixValues (F : ℝ → X → ℝ) (T : ℝ) : Set ℝ :=
  {r | ∃ t ∈ Icc 0 T, ∃ x : X, F t x = r}

/-- The supremum of the centre score over the closed time prefix. -/
noncomputable def prefixSup (F : ℝ → X → ℝ) (T : ℝ) : ℝ :=
  sSup (prefixValues F T)

private theorem prefixValues_nonempty [Nonempty X] (F : ℝ → X → ℝ) {T : ℝ}
    (hT : 0 ≤ T) : (prefixValues F T).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨F 0 x, 0, ⟨le_rfl, hT⟩, x, rfl⟩

/-- A pointwise upper bound on the prefix bounds its supremum. -/
theorem prefixSup_le [Nonempty X] {F : ℝ → X → ℝ} {T B : ℝ}
    (hT : 0 ≤ T) (h : ∀ t ∈ Icc 0 T, ∀ x, F t x ≤ B) : prefixSup F T ≤ B := by
  apply csSup_le (prefixValues_nonempty F hT)
  rintro _ ⟨t, ht, x, rfl⟩
  exact h t ht x

/-- The prefix of length zero consists of the initial scores. -/
theorem prefixSup_zero_le [Nonempty X] {F : ℝ → X → ℝ} {B : ℝ}
    (h : ∀ x, F 0 x ≤ B) : prefixSup F 0 ≤ B := by
  apply prefixSup_le le_rfl
  intro t ht x
  simpa only [le_antisymm ht.2 ht.1] using h x

private theorem prefixValues_eq_image (F : ℝ → X → ℝ) (T : ℝ) :
    prefixValues F T = (fun p : ℝ × X => F p.1 p.2) '' (Icc 0 T ×ˢ univ) := by
  ext r
  constructor
  · rintro ⟨t, ht, x, rfl⟩
    exact ⟨(t, x), ⟨ht, mem_univ x⟩, rfl⟩
  · rintro ⟨⟨t, x⟩, ht, hx⟩
    exact ⟨t, ht.1, x, hx⟩

private theorem isCompact_prefixValues [TopologicalSpace X] [CompactSpace X]
    {F : ℝ → X → ℝ} {T tb : ℝ}
    (hF : ContinuousOn (fun p : ℝ × X => F p.1 p.2) (Icc 0 tb ×ˢ univ))
    (hT : T ≤ tb) : IsCompact (prefixValues F T) := by
  rw [prefixValues_eq_image]
  have hCompact : IsCompact (Icc (0 : ℝ) T ×ˢ (univ : Set X)) :=
    isCompact_Icc.prod isCompact_univ
  refine hCompact.image_of_continuousOn (hF.mono ?_)
  intro p hp
  exact ⟨⟨hp.1.1, hp.1.2.trans hT⟩, hp.2⟩

/-- Each score on a nonempty prefix is bounded by its supremum. -/
theorem le_prefixSup [TopologicalSpace X] [CompactSpace X]
    {F : ℝ → X → ℝ} {T tb t : ℝ}
    (hF : ContinuousOn (fun p : ℝ × X => F p.1 p.2) (Icc 0 tb ×ˢ univ))
    (hT : T ∈ Icc 0 tb) (ht : t ∈ Icc 0 T) (x : X) : F t x ≤ prefixSup F T :=
  le_csSup (isCompact_prefixValues hF hT.2).bddAbove ⟨t, ht, x, rfl⟩

/-- The supremum is attained at a time and centre in the prefix. -/
theorem exists_prefixSup_eq [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {F : ℝ → X → ℝ} {T tb : ℝ}
    (hF : ContinuousOn (fun p : ℝ × X => F p.1 p.2) (Icc 0 tb ×ˢ univ))
    (hT : T ∈ Icc 0 tb) : ∃ t ∈ Icc 0 T, ∃ x : X, prefixSup F T = F t x := by
  obtain ⟨t, ht, x, hx⟩ :=
    (isCompact_prefixValues hF hT.2).sSup_mem (prefixValues_nonempty F hT.1)
  exact ⟨t, ht, x, hx.symm⟩

private theorem scale_mem_prefix {T v : ℝ} (hT : 0 ≤ T) (hv : v ∈ Icc (0 : ℝ) 1) :
    v * T ∈ Icc 0 T :=
  ⟨mul_nonneg hv.1 hT, by simpa only [one_mul] using mul_le_mul_of_nonneg_right hv.2 hT⟩

private theorem image_scale_unitInterval {T : ℝ} (hT : 0 ≤ T) :
    (fun v : ℝ => v * T) '' Icc (0 : ℝ) 1 = Icc 0 T := by
  rw [← segment_eq_Icc hT, segment_eq_image']
  simp only [sub_zero, zero_add, smul_eq_mul]

/-- The exact prefix supremum is continuous on the closed time interval. -/
theorem continuousOn_prefixSup [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {F : ℝ → X → ℝ} {tb : ℝ}
    (hF : ContinuousOn (fun p : ℝ × X => F p.1 p.2) (Icc 0 tb ×ˢ univ)) :
    ContinuousOn (prefixSup F) (Icc 0 tb) := by
  let I := Icc (0 : ℝ) tb
  let J := Icc (0 : ℝ) 1
  let : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let : Nonempty J := ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩⟩
  let g (T : I) (p : J × X) := F ((p.1 : ℝ) * (T : ℝ)) p.2
  have hg : Continuous (fun p : I × (J × X) => g p.1 p.2) := by
    have hMap : Continuous (fun p : I × (J × X) =>
        ((p.2.1 : ℝ) * (p.1 : ℝ), p.2.2)) :=
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).mul
        (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_snd)
    exact hF.comp_continuous hMap (fun p => by
      have ht := scale_mem_prefix p.1.property.1 p.2.1.property
      exact ⟨⟨ht.1, ht.2.trans p.1.property.2⟩, mem_univ _⟩)
  have hRange (T : I) : range (g T) = prefixValues F (T : ℝ) := by
    ext r
    constructor
    · rintro ⟨⟨v, x⟩, hvx⟩
      exact ⟨_, scale_mem_prefix T.property.1 v.property, x, hvx⟩
    · rintro ⟨t, ht, x, hx⟩
      rw [← image_scale_unitInterval T.property.1] at ht
      obtain ⟨v, hv, rfl⟩ := ht
      exact ⟨(⟨v, hv⟩, x), hx⟩
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun T : I => prefixSup F (T : ℝ))
  exact (continuous_sSup_range_of_compact hg).congr
    (fun T => congrArg sSup (hRange T))

end DropFormation.Manuscript.S05.Theorem02PrefixSup
