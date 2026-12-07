import DropFormation.Manuscript.AppA.Lemma02PeriodicCutCompact
import DropFormation.Manuscript.AppA.Lemma02PeriodicOrthogonal

/-!
The two Korn estimates on a positive periodic tube in the physical
periodic Sobolev graph. The norm on that graph is the physical H¹ norm
with the Frobenius gradient.
-/

namespace DropFormation.Manuscript.AppA.Lemma02PeriodicKorn

open Lemma01PeriodicH1Graph Lemma02PeriodicCutCompact Lemma02PeriodicFirstKorn
open Lemma02PeriodicOrthogonal

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}

/-- Both bounds on actual periodic weak fields, including the rigid-orthogonal
bound from compactness of the physical cut and rigidity across its seam. -/
theorem exists_physical_periodicKorn (hc : Continuous h) (hp : ∀ z, 0 < h z)
    (h₂ : ContDiff ℝ 2 (liftCircle L h)) :
    (∃ C > 0, ∀ v : periodicH1Graph hc,
      ‖v‖ ≤ C * (‖periodicStrainProjection hc v‖ + ‖periodicValueProjection hc v‖)) ∧
    (∃ C > 0, ∀ v : periodicH1Graph hc, v ∈ periodicRigidOrthogonal hc →
      ‖v‖ ≤ C * ‖periodicStrainProjection hc v‖) := by
  obtain ⟨C, hC, hFirst⟩ := exists_periodic_firstKorn hc hp h₂
  refine ⟨⟨C, hC, fun v => (norm_le_periodic_value_add_gradient hc v).trans (hFirst v)⟩, ?_⟩
  exact exists_periodic_orthogonalKorn_of_cut_compact hc hp h₂
    (isCompactOperator_cutTube_velocityProjection Fact.out hc hp h₂)

end DropFormation.Manuscript.AppA.Lemma02PeriodicKorn
