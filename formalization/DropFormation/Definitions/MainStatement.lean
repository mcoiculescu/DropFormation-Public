import DropFormation.Definitions.Evolution
import DropFormation.Definitions.EulerianProfile
import DropFormation.Definitions.PeriodicSobolev

/-!
# The conclusion of Theorem 1.1

The parameters \(\delta\) and \(\Phi\) are to be instantiated by the
unique selected exponent of Proposition 3.1 and its Eulerian profile.
-/

namespace DropFormation

open Set

/-- The assertion of Theorem 1.1 for the specified exponent and profile. -/
def PinchOffConclusion {L : ℝ} [Fact (0 < L)] (η γ δ : ℝ) (Φ : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, 12 ≤ s →
    ∃ U : Set (PeriodicSobolev L s), IsOpen U ∧ U.Nonempty ∧
      ∀ f ∈ U,
        (∀ z, 0 < f.continuousProfile z) ∧
        ∃ (T : ℝ) (h : ℝ → AddCircle L → ℝ), 0 < T ∧
          (∀ α ∈ Ioo (0 : ℝ) 1,
            IsPositiveStokesEvolution η γ α T f.continuousProfile h ∧
            IsUniqueMaximalStokesEvolution η γ α T f.continuousProfile h) ∧
          IsSmoothPositiveTime h T ∧ HasPinchRate h δ γ η T ∧
          ∃ (zStar : AddCircle L) (scale : ℝ), 0 < scale ∧
            HasSimilarityLimit h Φ δ γ η T zStar scale ∧
            HasSmoothExteriorLimit h T zStar

end DropFormation
