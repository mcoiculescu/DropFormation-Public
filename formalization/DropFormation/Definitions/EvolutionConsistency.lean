import DropFormation.Definitions.MainStatement

/-!
# Equality on the interval of positive evolution

The predicates use ambient functions for convenience, but their assertions
depend only on values at times in the positive existence interval.
-/

namespace DropFormation

open Set

theorem IsPositiveStokesEvolution.congr_graph {L : ℝ} [Fact (0 < L)] {η γ α T : ℝ}
    {h₀ : AddCircle L → ℝ} {h g : ℝ → AddCircle L → ℝ}
    (hp : IsPositiveStokesEvolution η γ α T h₀ h) (hT : 0 < T)
    (heq : EqOn g h (Ico 0 T)) : IsPositiveStokesEvolution η γ α T h₀ g := by
  obtain ⟨hinit, hpos, hreg, u, p, hstokes, hkin⟩ := hp
  have hz : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  refine ⟨(heq hz).trans hinit, ?_, ?_, u, p, ?_, ?_⟩
  · intro t ht z
    rw [heq ht]
    exact hpos t ht z
  · obtain ⟨v₃, v₂, d₂, hc₃, hc₂, hd₂, hvals, hderiv⟩ := hreg
    refine ⟨v₃, v₂, d₂, hc₃, hc₂, hd₂, ?_, hderiv⟩
    intro t ht
    rw [heq ht]
    exact hvals t ht
  · intro t ht
    rw [heq ht]
    exact hstokes t ht
  · intro t ht z
    rw [heq ht]
    exact (hkin t ht z).congr_of_mem (fun τ hτ ↦ by rw [heq hτ]) ht

theorem IsUniqueMaximalStokesEvolution.congr_graph {L : ℝ} [Fact (0 < L)] {η γ α T : ℝ}
    {h₀ : AddCircle L → ℝ} {h g : ℝ → AddCircle L → ℝ}
    (hu : IsUniqueMaximalStokesEvolution η γ α T h₀ h) (heq : EqOn g h (Ico 0 T)) :
    IsUniqueMaximalStokesEvolution η γ α T h₀ g := by
  constructor
  · intro T' hT' u hp
    have hsub : Ico (0 : ℝ) (min T T') ⊆ Ico 0 T :=
      fun _ ht => ⟨ht.1, ht.2.trans_le (min_le_left T T')⟩
    exact (hu.1 T' hT' u hp).trans (heq.symm.mono hsub)
  · rintro ⟨T', hT', u, hp, hext⟩
    exact hu.2 ⟨T', hT', u, hp, hext.trans heq⟩

end DropFormation
