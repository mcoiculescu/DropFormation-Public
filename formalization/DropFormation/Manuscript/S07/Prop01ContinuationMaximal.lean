import DropFormation.Manuscript.S07.Prop01ContinuationLocality
import DropFormation.Manuscript.S07.Prop01ContinuationTime

/-!
# The maximal positive Stokes evolution in Proposition 7.1

Local existence supplies one positive lifetime. Agreement on common intervals
lets the graph be defined on the union of all positive lifetimes. The local
time-regularity and field witnesses then give a positive evolution on each
interval covered by this union, including the interval ending at its finite
supremum.
-/

namespace DropFormation.Manuscript.S07.Prop01ContinuationMaximal

open Filter Set
open scoped Topology
open Prop01ContinuationLocality

/-- Positive evolutions from the same datum agree throughout their common
existence interval. -/
def PositiveStokesOverlapUnique {L : ℝ} [Fact (0 < L)] (η γ α : ℝ) : Prop :=
  ∀ {T S : ℝ} {h₀ : AddCircle L → ℝ} {h g : ℝ → AddCircle L → ℝ},
    IsPositiveStokesEvolution η γ α T h₀ h →
    IsPositiveStokesEvolution η γ α S h₀ g →
    EqOn h g (Ico 0 (min T S))

/-- A common graph realizes every covered interval of positive existence.
At every time in that interval, a local witness supplies the actual graph
regularity and Stokes fields. -/
theorem exists_compatible_positiveStokesEvolution {L : ℝ} [Fact (0 < L)] {η γ α : ℝ}
    (hUnique : PositiveStokesOverlapUnique (L := L) η γ α) (h₀ : AddCircle L → ℝ) :
    ∃ h : ℝ → AddCircle L → ℝ,
      (∀ {S : ℝ} {g : ℝ → AddCircle L → ℝ}, IsPositiveStokesEvolution η γ α S h₀ g →
        EqOn h g (Ico 0 S)) ∧
      ∀ T > 0, (∀ t ∈ Ico 0 T, ∃ (S : ℝ) (g : ℝ → AddCircle L → ℝ),
          t ∈ Ico 0 S ∧ IsPositiveStokesEvolution η γ α S h₀ g) →
        IsPositiveStokesEvolution η γ α T h₀ h := by
  classical
  let available : Set ℝ := {t | ∃ (S : ℝ) (g : ℝ → AddCircle L → ℝ),
    t ∈ Ico 0 S ∧ IsPositiveStokesEvolution η γ α S h₀ g}
  have hAvailable (t : available) : ∃ (S : ℝ) (g : ℝ → AddCircle L → ℝ),
      (t : ℝ) ∈ Ico 0 S ∧ IsPositiveStokesEvolution η γ α S h₀ g := t.property
  choose S g hTime hEvolution using hAvailable
  let h (t : ℝ) : AddCircle L → ℝ :=
    if ht : t ∈ available then g ⟨t, ht⟩ t else h₀
  have hEq {R : ℝ} {f : ℝ → AddCircle L → ℝ}
      (hf : IsPositiveStokesEvolution η γ α R h₀ f) :
      EqOn h f (Ico 0 R) := by
    intro t ht
    have ha : t ∈ available := ⟨R, f, ht, hf⟩
    change (if h' : t ∈ available then g ⟨t, h'⟩ t else h₀) = f t
    rw [dite_eq_left ha]
    exact (hUnique (hEvolution ⟨t, ha⟩) hf) ⟨ht.1, lt_min (hTime ⟨t, ha⟩).2 ht.2⟩
  refine ⟨h, hEq, ?_⟩
  intro T hT hCover
  have hZero : (0 : ℝ) ∈ available := hCover 0 ⟨le_rfl, hT⟩
  have hInit : h 0 = h₀ :=
    (hEq (hEvolution ⟨0, hZero⟩) (hTime ⟨0, hZero⟩)).trans (hEvolution ⟨0, hZero⟩).1
  apply isPositiveStokesEvolution_of_local hInit
  intro t ht
  let i : available := ⟨t, hCover t ht⟩
  let U := Ico (0 : ℝ) T ∩ Iio (S i)
  have hsub : U ⊆ Ico 0 (S i) := fun _ hτ ↦ ⟨hτ.1.1, hτ.2⟩
  have hnear : U ∈ 𝓝[Ico 0 T] t :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (hTime i).2))
  have hLocEq : EqOn h (g i) U := (hEq (hEvolution i)).mono hsub
  obtain ⟨_, hp, hreg, u, p, hstokes, hkin⟩ := hEvolution i
  refine ⟨U, inter_subset_left, hnear, ?_, hasGraphTimeRegularity_congr_graph
    (hreg.mono hsub) hLocEq, u, p, ?_, kinematicOn_congr_graph (hkin.mono hsub) hLocEq⟩
  · intro τ hτ z
    rw [hLocEq hτ]
    exact hp τ (hsub hτ) z
  · intro τ hτ
    rw [hLocEq hτ]
    exact hstokes τ (hsub hτ)

/-- A positive evolution with overlap uniqueness has either a finite maximal
lifetime or a graph solving the equations on every bounded positive interval. -/
theorem exists_maximal_or_global_positiveStokesEvolution {L : ℝ} [Fact (0 < L)] {η γ α : ℝ}
    {h₀ : AddCircle L → ℝ} (hUnique : PositiveStokesOverlapUnique (L := L) η γ α)
    (hLocal : ∃ T > 0, ∃ h, IsPositiveStokesEvolution η γ α T h₀ h) :
    (∃ T > 0, ∃ h, IsPositiveStokesEvolution η γ α T h₀ h ∧
      IsUniqueMaximalStokesEvolution η γ α T h₀ h) ∨
    ∃ h, (∀ T > 0, IsPositiveStokesEvolution η γ α T h₀ h) ∧
      ∀ T > 0, ∀ g, IsPositiveStokesEvolution η γ α T h₀ g → EqOn g h (Ico 0 T) := by
  obtain ⟨h, hEq, hBuild⟩ := exists_compatible_positiveStokesEvolution hUnique h₀
  let lifetimes : Set ℝ := {T | 0 < T ∧ ∃ g, IsPositiveStokesEvolution η γ α T h₀ g}
  have hne : lifetimes.Nonempty := hLocal
  by_cases hbound : BddAbove lifetimes
  · let T := sSup lifetimes
    have hT : 0 < T := by
      obtain ⟨S, hS⟩ := hne
      exact hS.1.trans_le (le_csSup hbound hS)
    have he : IsPositiveStokesEvolution η γ α T h₀ h := by
      apply hBuild T hT
      intro t ht
      obtain ⟨S, hS, htS⟩ := exists_lt_of_lt_csSup hne ht.2
      obtain ⟨g, hg⟩ := hS.2
      exact ⟨S, g, ⟨ht.1, htS⟩, hg⟩
    refine Or.inl ⟨T, hT, h, he, ?_, ?_⟩
    · intro S _ g hg
      have hsub : Ico (0 : ℝ) (min T S) ⊆ Ico 0 S :=
        fun _ ht ↦ ⟨ht.1, ht.2.trans_le (min_le_right T S)⟩
      exact (hEq hg).symm.mono hsub
    · rintro ⟨S, hS, g, hg, _⟩
      have hm : S ∈ lifetimes := ⟨hT.trans hS, g, hg⟩
      exact hS.not_ge (le_csSup hbound hm)
  · refine Or.inr ⟨h, ?_, fun _ _ _ hg ↦ (hEq hg).symm⟩
    intro T hT
    apply hBuild T hT
    intro t ht
    obtain ⟨S, hS, htS⟩ := not_bddAbove_iff.mp hbound t
    obtain ⟨g, hg⟩ := hS.2
    exact ⟨S, g, ⟨ht.1, htS⟩, hg⟩

end DropFormation.Manuscript.S07.Prop01ContinuationMaximal
