import DropFormation.Manuscript.S08.CommonPinchEvolution
import DropFormation.Manuscript.S08.ExteriorFromBounds

/-!
# The normalized pinch-off conclusion for one initial datum
-/

namespace DropFormation.Manuscript.S08.NormalizedPinchAssembly

open Filter Set
open scoped Topology
open S07.Prop01ContinuationMaximal
open AppG.Prop01InverseLift (periodicOrbit)

/-- The normalized solution in the bootstrap exponent gives the common graph.
The exterior derivative bounds upgrade the exterior limit at the same point
that centers the similarity limit. -/
theorem pinch_conclusions_of_estimates {L T δ β₀ zStar scale : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} {h : ℝ → AddCircle L → ℝ} {hExt : ℝ → ℝ}
    (hδ : 2 < δ) (hT : 0 < T) (hβ₀ : β₀ ∈ Ioo (0 : ℝ) 1) (hScale : 0 < scale)
    (he : IsPositiveStokesEvolution 1 1 β₀ T h₀ h) (hSmooth : IsSmoothPositiveTime h T)
    (hUnique : ∀ α ∈ Ioo (0 : ℝ) 1, PositiveStokesOverlapUnique (L := L) 1 1 α)
    (hExist : ∀ α ∈ Ioo (0 : ℝ) 1, ∃ T₀ > 0, ∃ g, IsPositiveStokesEvolution 1 1 α T₀ h₀ g)
    (hRate : HasPinchRate h δ 1 1 T)
    (hProfile : HasSimilarityLimit h (Similarity.eulerianProfile δ hδ) δ 1 1 T
      (zStar : AddCircle L) scale)
    (hPer : Function.Periodic hExt L)
    (hExtPos : ∀ z ∈ (periodicOrbit L zStar)ᶜ, 0 < hExt z)
    (hExtLimit : TendstoLocallyUniformlyOn (fun t => liftCircle L (h t)) hExt
      (𝓝[<] T) (periodicOrbit L zStar)ᶜ)
    (hExtJets : ∀ J : Set ℝ, IsCompact J → J ⊆ (periodicOrbit L zStar)ᶜ → ∀ k : ℕ,
      ∃ M ≥ 0, ∀ᶠ t in 𝓝[<] T, ∀ z ∈ J, ∀ j, 1 ≤ j → j ≤ k →
        |iteratedDeriv j (liftCircle L (h t)) z| ≤ M) :
    (∀ z, 0 < h₀ z) ∧ ∃ (T₁ : ℝ) (g : ℝ → AddCircle L → ℝ), 0 < T₁ ∧
      (∀ α ∈ Ioo (0 : ℝ) 1, IsPositiveStokesEvolution 1 1 α T₁ h₀ g ∧
        IsUniqueMaximalStokesEvolution 1 1 α T₁ h₀ g) ∧
      IsSmoothPositiveTime g T₁ ∧ HasPinchRate g δ 1 1 T₁ ∧
      ∃ (point : AddCircle L) (lengthScale : ℝ), 0 < lengthScale ∧
        HasSimilarityLimit g (Similarity.eulerianProfile δ hδ) δ 1 1 T₁ point lengthScale ∧
        HasSmoothExteriorLimit g T₁ point := by
  have hPos : ∀ z, 0 < h₀ z := by
    rw [← he.1]
    exact he.2.1 0 ⟨le_rfl, hT⟩
  have hCommon := CommonPinchEvolution.common_of_pinchRate hT zero_lt_one zero_lt_one
    (one_lt_two.trans hδ) hβ₀ he hRate hUnique hExist hSmooth
  have hExterior := ExteriorFromBounds.hasSmoothExteriorLimit_of_bounds hT
    hSmooth hPer hExtPos hExtLimit hExtJets
  exact ⟨hPos, T, h, hT, hCommon, hSmooth, hRate, zStar, scale, hScale, hProfile, hExterior⟩

end DropFormation.Manuscript.S08.NormalizedPinchAssembly
