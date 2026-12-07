import DropFormation.Definitions.LittleHolderLinear
import DropFormation.Definitions.Stokes

/-!
# Time regularity and uniqueness class of Theorem 1.1

The time derivative is the derivative in the little Hölder norm within
the positive evolution interval. This gives the one-sided derivative at
the initial time.
-/

namespace DropFormation

open Set

/-- Continuity in \(c^{3,\alpha}\) and continuous differentiability in \(c^{2,\alpha}\). -/
def HasGraphTimeRegularity {L : ℝ} [Fact (0 < L)] (times : Set ℝ) (α : ℝ)
    (h : ℝ → AddCircle L → ℝ) : Prop :=
  ∃ (values₃ : ℝ → LittleHolder L 3 α) (values₂ derivative₂ : ℝ → LittleHolder L 2 α),
    ContinuousOn values₃ times ∧ ContinuousOn values₂ times ∧
      ContinuousOn derivative₂ times ∧
      (∀ t ∈ times, (fun z ↦ values₃ t z) = h t ∧ (fun z ↦ values₂ t z) = h t) ∧
      ∀ t ∈ times, HasDerivWithinAt values₂ (derivative₂ t) times t

/-- A positive graph evolution in the uniqueness class. -/
def IsPositiveStokesEvolution {L : ℝ} [Fact (0 < L)] (η γ α T : ℝ)
    (h₀ : AddCircle L → ℝ) (h : ℝ → AddCircle L → ℝ) : Prop :=
  h 0 = h₀ ∧
    (∀ t ∈ Ico 0 T, ∀ z, 0 < h t z) ∧
    HasGraphTimeRegularity (Ico 0 T) α h ∧
    ∃ (u : ℝ → Velocity L) (p : ℝ → Pressure L),
      (∀ t ∈ Ico 0 T, ClassicalStokes η γ (h t) (u t) (p t)) ∧
      KinematicOn (Ico 0 T) h u

/-- Joint smoothness at positive times, checked in the periodic axial lift. -/
def IsSmoothPositiveTime {L : ℝ} (h : ℝ → AddCircle L → ℝ) (T : ℝ) : Prop :=
  ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun tz : ℝ × ℝ ↦ liftCircle L (h tz.1) tz.2)
    (Ioo 0 T ×ˢ univ)

/-- Uniqueness on each common positive interval and impossibility of a positive extension. -/
def IsUniqueMaximalStokesEvolution {L : ℝ} [Fact (0 < L)] (η γ α T : ℝ)
    (h₀ : AddCircle L → ℝ) (h : ℝ → AddCircle L → ℝ) : Prop :=
  (∀ T' > 0, ∀ g, IsPositiveStokesEvolution η γ α T' h₀ g →
    EqOn g h (Ico 0 (min T T'))) ∧
    ¬ ∃ T' > T, ∃ g, IsPositiveStokesEvolution η γ α T' h₀ g ∧ EqOn g h (Ico 0 T)

end DropFormation
