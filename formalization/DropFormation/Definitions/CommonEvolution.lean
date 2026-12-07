import DropFormation.Definitions.EvolutionConsistency
import DropFormation.Definitions.LittleHolderEmbedding

/-!
# Matching the solutions across Hölder exponents

This identifies the per-exponent witnesses in Theorem 1.1 by weakening their
regularity to a common class and applying uniqueness there.
-/

namespace DropFormation

open Set

theorem HasGraphTimeRegularity.weaken {L : ℝ} [Fact (0 < L)] {α β : ℝ}
    {times : Set ℝ} {h : ℝ → AddCircle L → ℝ}
    (hreg : HasGraphTimeRegularity times β h) (hαβ : α ≤ β) :
    HasGraphTimeRegularity times α h := by
  obtain ⟨v₃, v₂, d₂, hv₃, hv₂, hd₂, hvals, hderiv⟩ := hreg
  have hL : 0 < L := Fact.out
  let i₃ := littleHolderEmbedding L 3 hL hαβ
  let i₂ := littleHolderEmbedding L 2 hL hαβ
  refine ⟨i₃ ∘ v₃, i₂ ∘ v₂, i₂ ∘ d₂, i₃.continuous.comp_continuousOn hv₃,
    i₂.continuous.comp_continuousOn hv₂, i₂.continuous.comp_continuousOn hd₂, ?_, ?_⟩
  · intro t ht
    constructor
    · funext z
      exact (littleHolderEmbedding_apply hL hαβ (v₃ t) z).trans
        (congrFun (hvals t ht).1 z)
    · funext z
      exact (littleHolderEmbedding_apply hL hαβ (v₂ t) z).trans
        (congrFun (hvals t ht).2 z)
  · intro t ht
    exact i₂.hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht)

theorem IsPositiveStokesEvolution.weaken {L : ℝ} [Fact (0 < L)] {η γ α β T : ℝ}
    {h₀ : AddCircle L → ℝ} {h : ℝ → AddCircle L → ℝ}
    (hβ : IsPositiveStokesEvolution η γ β T h₀ h) (hαβ : α ≤ β) :
    IsPositiveStokesEvolution η γ α T h₀ h := by
  obtain ⟨hinit, hpos, hreg, hfields⟩ := hβ
  exact ⟨hinit, hpos, hreg.weaken hαβ, hfields⟩

theorem exists_commonPinchEvolution {L : ℝ} [Fact (0 < L)]
    {η γ δ T : ℝ} {h₀ : AddCircle L → ℝ} {Φ : ℝ → ℝ} (hT : 0 < T)
    (hClass : ∀ α ∈ Ioo (0 : ℝ) 1,
      ∃
        h : ℝ → AddCircle L → ℝ,
        IsPositiveStokesEvolution η γ α T h₀ h ∧
        IsSmoothPositiveTime h T ∧
        IsUniqueMaximalStokesEvolution η γ α T h₀ h ∧
        HasPinchRate h δ γ η T ∧
        ∃
          (zStar : AddCircle L) (scale : ℝ), 0 < scale ∧
          HasSimilarityLimit h Φ δ γ η T zStar scale ∧ HasSmoothExteriorLimit h T zStar) :
    ∃
      h : ℝ → AddCircle L → ℝ,
      (∀ α ∈ Ioo (0 : ℝ) 1, IsPositiveStokesEvolution η γ α T h₀ h ∧
        IsUniqueMaximalStokesEvolution η γ α T h₀ h) ∧
      IsSmoothPositiveTime h T ∧ HasPinchRate h δ γ η T ∧
      ∃
        (zStar : AddCircle L) (scale : ℝ), 0 < scale ∧
        HasSimilarityLimit h Φ δ γ η T zStar scale ∧ HasSmoothExteriorLimit h T zStar := by
  let α₀ : ℝ := 1 / 2
  have hα₀ : α₀ ∈ Ioo (0 : ℝ) 1 := by norm_num [α₀]
  obtain ⟨h, _, hSmooth, h₀unique, hRate, hLimit⟩ := hClass α₀ hα₀
  refine ⟨h, ?_, hSmooth, hRate, hLimit⟩
  intro α hα
  let β := max α α₀
  have hβ : β ∈ Ioo (0 : ℝ) 1 :=
    ⟨hα.1.trans_le (le_max_left _ _), max_lt hα.2 hα₀.2⟩
  obtain ⟨v, hv, _, _⟩ := hClass β hβ
  obtain ⟨w, hw, _, hwunique, _⟩ := hClass α hα
  have hvh : EqOn v h (Ico 0 T) := by
    simpa only [min_self] using h₀unique.1 T hT v (hv.weaken (le_max_right α α₀))
  have hvw : EqOn v w (Ico 0 T) := by
    simpa only [min_self] using hwunique.1 T hT v (hv.weaken (le_max_left α α₀))
  have hhW := hvh.symm.trans hvw
  exact ⟨hw.congr_graph hT hhW, hwunique.congr_graph hhW⟩

end DropFormation
