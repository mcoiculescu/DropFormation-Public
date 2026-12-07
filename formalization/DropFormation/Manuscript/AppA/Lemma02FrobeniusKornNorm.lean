import DropFormation.Manuscript.AppA.Lemma02WeakH1Closed
import DropFormation.Manuscript.AppA.Lemma02ZeroTrace
import DropFormation.Manuscript.AppA.Lemma03PhysicalGradient

/-!
# Physical norms in Lemma A.2

The Cartesian operator-valued weak derivative gives the Frobenius gradient
through its matrix of entries. The conventional `H¹` norm uses this matrix
norm for its derivative contribution.
-/

open MeasureTheory Set

namespace DropFormation.Manuscript.AppA.Lemma02FrobeniusKornNorm

open Lemma02WeakH1Closed (VelocityJets)
open Lemma02ZeroTrace (GradientLp)
open Lemma03PhysicalGradient

variable {Ω : Set Cartesian}

/-- The `L²` norm of the Cartesian matrix of a derivative or strain field. -/
noncomputable def frobeniusL2Norm (A : GradientLp Ω) : ℝ :=
  ‖cartesianFrobenius.toContinuousLinearMap.compLp A‖

/-- The Hilbert `H¹` norm with the Frobenius gradient. -/
noncomputable def physicalH1Norm (v : VelocityJets Ω) : ℝ :=
  Real.sqrt (‖v.val.1‖ ^ 2 + frobeniusL2Norm v.val.2 ^ 2)

/-- The operator-valued `L²` norm is bounded by the Frobenius `L²` norm. -/
theorem operatorL2Norm_le_frobeniusL2Norm (A : GradientLp Ω) :
    ‖A‖ ≤ frobeniusL2Norm A := by
  unfold frobeniusL2Norm
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cartesianFrobenius.toContinuousLinearMap.coeFn_compLp A] with x hx
  rw [hx]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    (opNorm_sq_le_cartesianFrobenius_sq (A x))

/-- The three-dimensional Frobenius `L²` norm is at most twice the
operator-valued `L²` norm. -/
theorem frobeniusL2Norm_le_two_mul_operatorL2Norm (A : GradientLp Ω) :
    frobeniusL2Norm A ≤ 2 * ‖A‖ := by
  let F := cartesianFrobenius.toContinuousLinearMap
  have hF : ‖F‖ ≤ 2 := by
    refine F.opNorm_le_bound (by norm_num) fun D => ?_
    change ‖cartesianFrobenius D‖ ≤ 2 * ‖D‖
    apply (sq_le_sq₀ (norm_nonneg (cartesianFrobenius D))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg D))).1
    calc
      ‖cartesianFrobenius D‖ ^ 2 ≤ 3 * ‖D‖ ^ 2 := cartesianFrobenius_sq_le_three_opNorm_sq D
      _ ≤ (2 * ‖D‖) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  exact (F.norm_compLp_le A).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg A))

/-- The sum of the two operator-jet component norms controls the physical
`H¹` norm with a universal factor. -/
theorem physicalH1Norm_le_two_mul_sum (v : VelocityJets Ω) :
    physicalH1Norm v ≤ 2 * (‖v.val.1‖ + ‖v.val.2‖) := by
  have hGradient : 0 ≤ frobeniusL2Norm v.val.2 := by
    unfold frobeniusL2Norm
    exact norm_nonneg _
  calc
    physicalH1Norm v ≤ ‖v.val.1‖ + frobeniusL2Norm v.val.2 := by
      unfold physicalH1Norm
      refine Real.sqrt_le_iff.2 ⟨add_nonneg (norm_nonneg _) hGradient, ?_⟩
      nlinarith only [mul_nonneg (norm_nonneg v.val.1) hGradient]
    _ ≤ ‖v.val.1‖ + 2 * ‖v.val.2‖ :=
      add_le_add le_rfl (frobeniusL2Norm_le_two_mul_operatorL2Norm v.val.2)
    _ ≤ 2 * (‖v.val.1‖ + ‖v.val.2‖) := by linarith only [norm_nonneg v.val.1]

end DropFormation.Manuscript.AppA.Lemma02FrobeniusKornNorm
