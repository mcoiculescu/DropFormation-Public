import DropFormation.Manuscript.AppA.Lemma02FixedKorn
import DropFormation.Manuscript.AppA.Lemma02PeriodicKorn
import DropFormation.Manuscript.AppA.Lemma02UniformLocalCap

/-!
# Lemma A.2

The first Korn inequality on the bounded Lipschitz domains and fixed
periodic tubes of the manuscript, its uniform version on chart images of
a fixed convex cap, and the strain-only inequality on the rigid-orthogonal
subspace of a fixed domain.
-/

namespace DropFormation.Manuscript.AppA.Lemma02

open Bornology MeasureTheory Set
open Lemma01MeanZeroInverse Lemma01PeriodicH1Graph Lemma01PiolaCommute Lemma01ZeroTraceGraph
open Lemma02FixedKorn Lemma02FrobeniusKornNorm Lemma02LipschitzCharts
open Lemma02PeriodicFirstKorn Lemma02PeriodicKorn Lemma02PeriodicOrthogonal
open Lemma02RigidOrthogonality Lemma02UniformLocalCap Lemma02WeakH1Closed

set_option maxHeartbeats 1600000 in
/-- The fixed-domain, periodic, and uniform cap estimates of Lemma A.2. -/
theorem result :
    (∀ {Ω : Set Cartesian}, IsOpen Ω → ∀ (hΩb : IsBounded Ω),
      IsConnected Ω → HasLipschitzBoundary Ω →
      ∀ (B : meanZeroL2 Ω hΩb →L[ℝ] zeroTraceGraph Ω),
        (∀ q, restrictedDivergence Ω (B q) = (q : Lp ℝ 2 (volume.restrict Ω))) →
        (∃ C > 0, ∀ v : VelocityJets Ω,
          physicalH1Norm v ≤ C * (frobeniusL2Norm (strainProjection Ω v) + ‖v.val.1‖)) ∧
        (∃ C > 0, ∀ v : VelocityJets Ω, v ∈ rigidOrthogonal Ω →
          physicalH1Norm v ≤ C * frobeniusL2Norm (strainProjection Ω v))) ∧
    (∀ {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ} (hc : Continuous h),
      (∀ z, 0 < h z) → ContDiff ℝ 2 (liftCircle L h) →
      (∃ C > 0, ∀ v : periodicH1Graph hc,
        ‖v‖ ≤ C * (‖periodicStrainProjection hc v‖ + ‖periodicValueProjection hc v‖)) ∧
      (∃ C > 0, ∀ v : periodicH1Graph hc, v ∈ periodicRigidOrthogonal hc →
        ‖v‖ ≤ C * ‖periodicStrainProjection hc v‖)) ∧
    (∀ {U : Set Cartesian}, IsOpen U → IsBounded U → U.Nonempty → Convex ℝ U →
      ∀ {R : ℝ}, 0 ≤ R → ∃ C > 0, ∀ (F : OpenPartialHomeomorph Cartesian Cartesian),
        F.source = U → ContDiffOn ℝ 2 F F.source → ContDiffOn ℝ 2 F.symm F.target →
        (∀ x ∈ F.source, ‖fderiv ℝ F x‖ ≤ R ∧ ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ R) →
        (∀ y ∈ F.target, ‖fderiv ℝ F.symm y‖ ≤ R ∧ ‖fderiv ℝ (fderiv ℝ F.symm) y‖ ≤ R) →
        ∀ v : VelocityJets F.target,
          physicalH1Norm v ≤ C * (frobeniusL2Norm (strainProjection F.target v) + ‖v.val.1‖)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Ω hΩ hΩb hConn hLip B hB
    exact physical_first_and_orthogonalKorn_lipschitz hΩ hΩb hConn hLip B hB
  · intro L hL h hc hp h₂
    exact exists_physical_periodicKorn hc hp h₂
  · intro U hU hUb hUne hConv R hR
    exact exists_uniform_physical_firstKorn_localCap hU hUb hUne hConv hR

end DropFormation.Manuscript.AppA.Lemma02
