import DropFormation.Manuscript.AppA.Lemma01DivergenceInverse
import DropFormation.Manuscript.AppA.Lemma01PeriodicFullInverse

/-!
# Lemma A.1

The divergence has a bounded linear right inverse on mean-zero data in
a star-shaped domain, with the gradient bound from the manuscript.
On a fixed positive periodic tube it has a bounded right inverse on
all scalar $L^2$ data.
-/

namespace DropFormation.Manuscript.AppA.Lemma01

open Bornology MeasureTheory Metric Set
open DropFormation.Manuscript.AppA.Lemma01DivergenceInverse
open DropFormation.Manuscript.AppA.Lemma01LiftExtension
open DropFormation.Manuscript.AppA.Lemma01LpRestriction
open DropFormation.Manuscript.AppA.Lemma01MeanZeroInverse
open DropFormation.Manuscript.AppA.Lemma01PeriodicFullInverse
open DropFormation.Manuscript.AppA.Lemma01PeriodicH1Graph
open DropFormation.Manuscript.AppA.Lemma01PeriodicInverse
open DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph

/-- Both divergence inverses of Lemma A.1. -/
theorem result :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ {U : Set Cartesian}, IsOpen U → ∀ (hUb : IsBounded U),
      U.Nonempty → ∀ (c : Cartesian) {ρ : ℝ}, 0 < ρ →
        (∀ x ∈ ball c ρ, StarConvex ℝ x U) →
        ∃ B : meanZeroL2 U hUb →L[ℝ] zeroTraceGraph U,
          (∀ q, restrictionLp U (divergenceClass U (B q)) = (q : Lp ℝ 2 (volume.restrict U))) ∧
          ∀ q, ‖gradientComponent U (B q)‖ ≤ K * (diam U / ρ) ^ (5 / 2 : ℝ) * ‖q‖) ∧
    (∀ {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ} (hc : Continuous h),
      (∀ z, 0 < h z) → ContDiff ℝ 2 (liftCircle L h) →
        ∃ B : PeriodicSourceLp h →L[ℝ] periodicH1Graph hc,
          ∀ q, periodicDivergence h (B q) = q) := by
  refine ⟨exists_meanZeroDivergenceLift_gradient_bound, ?_⟩
  intro L hL h hc hp h₂
  exact exists_periodic_divergenceLift hc hp h₂

end DropFormation.Manuscript.AppA.Lemma01
