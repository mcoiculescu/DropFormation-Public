import DropFormation.Manuscript.S03.Prop01
import DropFormation.Manuscript.S04.Lemma01KernelSign
import DropFormation.Manuscript.S04.Lemma01SignedTail
import DropFormation.Manuscript.S04.Lemma01TimeResponse

/-!
# Lemma 4.1

The unweighted norm of the signed response equals the covariance in the
height coordinate. The strict scalar bound and exponential kernel tail
allow a positive exponential weight.
-/

namespace DropFormation.Manuscript.S04.Lemma01

noncomputable section

open Set MeasureTheory Similarity
open DropFormation.Manuscript.S03.Prop01 (deltaZero two_lt_deltaZero deltaZero_selected deltaZero_bounds)

theorem gain_zero_lt_five_sixths :
    weightedResponseGain (signedResponse deltaZero two_lt_deltaZero) 0 < 5 / 6 := by
  have hL : 10 / 3 < 2 * deltaZero - 1 := by linarith [deltaZero_bounds.1]
  have hU : 2 * deltaZero - 1 < 67 / 20 := by linarith [deltaZero_bounds.2]
  have hsign := heightResponse_nonpos two_lt_deltaZero deltaZero_selected
  have hidentity := Lemma01TimeResponse.integral_abs_heightResponse_eq_covariance
    two_lt_deltaZero deltaZero_selected hsign
  calc
    weightedResponseGain (signedResponse deltaZero two_lt_deltaZero) 0
        = ∫ v in Ioi (0 : ℝ), |heightResponse deltaZero two_lt_deltaZero v| := by
          simp only [weightedResponseGain, zero_mul, Real.exp_zero, one_mul,
            signedResponse_eq_heightResponse]
    _ = (3 / 4) * Lemma01Covariance.momentCovariance (Lemma01Covariance.heightMeasure deltaZero)
          id (Lemma01Covariance.weightPrimitive (2 * deltaZero - 1)) := hidentity
    _ < 5 / 6 :=
      Lemma01Covariance.heightCovariance_gain_lt_five_sixths two_lt_deltaZero deltaZero_selected hL hU

/-- The weighted response is integrable and has gain below one for a positive exponent. -/
theorem result :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 / 100 ∧
      weightedResponseGain (signedResponse deltaZero two_lt_deltaZero) μ < 1 ∧
      IntegrableOn (fun v : ℝ ↦ Real.exp (μ * v) * |signedResponse deltaZero two_lt_deltaZero v|)
        (Ioi 0) :=
  exists_weighted_signedResponseGain_lt_one_from_signedTail two_lt_deltaZero deltaZero_selected.1
    (gain_zero_lt_five_sixths.trans (by norm_num))

/-- The positive weight used in Proposition 4.2. -/
alias exists_integrable_weighted_gain_lt_one := result

end

end DropFormation.Manuscript.S04.Lemma01
