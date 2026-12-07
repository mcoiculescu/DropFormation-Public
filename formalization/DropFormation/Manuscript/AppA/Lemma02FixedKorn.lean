import DropFormation.Manuscript.AppA.Lemma01PiolaCommute
import DropFormation.Manuscript.AppA.Lemma02DivergenceAdapter
import DropFormation.Manuscript.AppA.Lemma02FrobeniusKornNorm
import DropFormation.Manuscript.AppA.Lemma02LipschitzCompact
import DropFormation.Manuscript.AppA.Lemma02RigidOrthogonality
import DropFormation.Manuscript.AppA.Lemma02WeakKorn

/-!
The fixed-domain Korn estimates in Lemma A.2. The zero-trace right
inverse supplies the divergence test. On a bounded Lipschitz domain,
the compact physical H¹ value projection supplies the contradiction
on the subspace orthogonal to rigid velocities.
-/

open Bornology MeasureTheory Set

namespace DropFormation.Manuscript.AppA.Lemma02FixedKorn

open Lemma01LiftExtension Lemma01MeanZeroInverse Lemma01Piola Lemma01PiolaCommute Lemma01ZeroTraceGraph
open Lemma02DivergenceAdapter Lemma02FrobeniusKornNorm Lemma02LipschitzCharts Lemma02LipschitzCompact
open Lemma02RigidOrthogonality Lemma02WeakH1Closed Lemma02WeakKorn Lemma02ZeroTrace

set_option maxHeartbeats 1600000 in
/-- The gradient of the zero-trace mean-zero inverse supplies the test
bound for first Korn on the physical cut domain. -/
theorem firstKorn_of_meanZero_inverse {Ω : Set Cartesian}
    (hΩ : IsOpen Ω) (hΩb : IsBounded Ω) (hΩne : Ω.Nonempty)
    (B : meanZeroL2 Ω hΩb →L[ℝ] zeroTraceGraph Ω)
    (hB : ∀ q, restrictedDivergence Ω (B q) = (q : ScalarLp Ω)) :
    ∃ C > 0, ∀ v : VelocityJets Ω,
      ‖v.val.1‖ + ‖v.val.2‖ ≤ C * (‖strainProjection Ω v‖ + ‖v.val.1‖) := by
  let _ : IsFiniteMeasure ((volume : Measure Cartesian).restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  let G := (gradientComponent Ω).comp B
  have hGrad (q : meanZeroL2 Ω hΩb) : ‖gradientComponent Ω (B q)‖ ≤ ‖G‖ * ‖q‖ :=
    G.le_opNorm q
  have hLift : HasZeroTraceDivergenceLift Ω ‖G‖ :=
    hasZeroTraceDivergenceLift_of_restricted_inverse hΩ hΩb B hB hGrad
  obtain ⟨C, hC, hKorn⟩ := exists_weak_korn_constant hΩ hΩne (norm_nonneg G) hLift
  refine ⟨C, hC, fun v => ?_⟩
  change ‖v.val.1‖ + ‖v.val.2‖ ≤ C * (‖strainLp Ω v.val.2‖ + ‖v.val.1‖)
  simpa only [Lp.toLp_coeFn] using
    hKorn v.property (Lp.memLp v.val.1) (Lp.memLp v.val.2)

set_option maxHeartbeats 1600000 in
/-- Both fixed-domain Korn estimates with the actual weak H¹ topology. -/
theorem first_and_orthogonalKorn_lipschitz {Ω : Set Cartesian}
    (hΩ : IsOpen Ω) (hΩb : IsBounded Ω) (hConn : IsConnected Ω) (hLip : HasLipschitzBoundary Ω)
    (B : meanZeroL2 Ω hΩb →L[ℝ] zeroTraceGraph Ω)
    (hB : ∀ q, restrictedDivergence Ω (B q) = (q : ScalarLp Ω)) :
    (∃ C > 0, ∀ v : VelocityJets Ω,
      ‖v.val.1‖ + ‖v.val.2‖ ≤ C * (‖strainProjection Ω v‖ + ‖v.val.1‖)) ∧
    (∃ C > 0, ∀ v : VelocityJets Ω, v ∈ rigidOrthogonal Ω →
      ‖v.val.1‖ + ‖v.val.2‖ ≤ C * ‖strainProjection Ω v‖) := by
  obtain ⟨C, hC, hFirst⟩ := firstKorn_of_meanZero_inverse hΩ hΩb hConn.nonempty B hB
  have hCompact : IsCompactOperator (velocityProjection Ω) :=
    isCompactOperator_lipschitz_valueProjection (F := Cartesian) hΩ hΩb hLip
  exact ⟨⟨C, hC, hFirst⟩, exists_orthogonal_korn hΩ hConn hCompact hC hFirst⟩

set_option maxHeartbeats 1600000 in
/-- Both estimates in the Euclidean (H^1) and Frobenius strain norms
of Lemma A.2. -/
theorem physical_first_and_orthogonalKorn_lipschitz {Ω : Set Cartesian}
    (hΩ : IsOpen Ω) (hΩb : IsBounded Ω) (hConn : IsConnected Ω) (hLip : HasLipschitzBoundary Ω)
    (B : meanZeroL2 Ω hΩb →L[ℝ] zeroTraceGraph Ω)
    (hB : ∀ q, restrictedDivergence Ω (B q) = (q : ScalarLp Ω)) :
    (∃ C > 0, ∀ v : VelocityJets Ω,
      physicalH1Norm v ≤ C * (frobeniusL2Norm (strainProjection Ω v) + ‖v.val.1‖)) ∧
    (∃ C > 0, ∀ v : VelocityJets Ω, v ∈ rigidOrthogonal Ω →
      physicalH1Norm v ≤ C * frobeniusL2Norm (strainProjection Ω v)) := by
  obtain ⟨⟨C, hC, hFirst⟩, ⟨C', hC', hSecond⟩⟩ :=
    first_and_orthogonalKorn_lipschitz hΩ hΩb hConn hLip B hB
  refine ⟨⟨2 * C, mul_pos (by norm_num) hC, ?_⟩, ⟨2 * C', mul_pos (by norm_num) hC', ?_⟩⟩
  · intro v
    calc
      _ ≤ 2 * (‖v.val.1‖ + ‖v.val.2‖) := physicalH1Norm_le_two_mul_sum v
      _ ≤ 2 * (C * (‖strainProjection Ω v‖ + ‖v.val.1‖)) :=
        mul_le_mul_of_nonneg_left (hFirst v) (by norm_num)
      _ ≤ 2 * (C * (frobeniusL2Norm (strainProjection Ω v) + ‖v.val.1‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (add_le_add (operatorL2Norm_le_frobeniusL2Norm _) le_rfl) hC.le) (by norm_num)
      _ = _ := (mul_assoc _ _ _).symm
  · intro v hv
    calc
      _ ≤ 2 * (‖v.val.1‖ + ‖v.val.2‖) := physicalH1Norm_le_two_mul_sum v
      _ ≤ 2 * (C' * ‖strainProjection Ω v‖) :=
        mul_le_mul_of_nonneg_left (hSecond v hv) (by norm_num)
      _ ≤ 2 * (C' * frobeniusL2Norm (strainProjection Ω v)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (operatorL2Norm_le_frobeniusL2Norm _) hC'.le) (by norm_num)
      _ = _ := (mul_assoc _ _ _).symm

end DropFormation.Manuscript.AppA.Lemma02FixedKorn
