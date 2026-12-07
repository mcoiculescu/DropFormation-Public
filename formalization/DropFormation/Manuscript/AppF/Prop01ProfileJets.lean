import DropFormation.Manuscript.S03.ProfileRegularity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Topology.Order.Compact

/-!
# Global derivative bounds for the similarity profile

The profile equation in (boot:data-f) yields a polynomial for each
scale-weighted derivative. Bounds on these polynomials control the far field,
and continuity of the profile derivatives controls the interval near zero.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF

open Set Similarity
open scoped ContDiff

private def profileEquationPolynomial (δ : ℝ) : Polynomial ℝ :=
  Polynomial.C (δ⁻¹) * (1 - Polynomial.X) *
    (1 + Polynomial.C (2 * δ - 1) * Polynomial.X)

/-- The polynomial giving the `k`-th derivative after multiplication by
the `k`-th power of the label and division by the profile height. -/
def profileJetPolynomial (δ : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | k + 1 =>
    let R := profileJetPolynomial δ k
    profileEquationPolynomial δ * (R - Polynomial.X * R.derivative) -
      Polynomial.C (k : ℝ) * R

private theorem profile_contDiff_order (δ : ℝ) (hδ : 2 < δ) (n : ℕ∞ω) :
    ContDiff ℝ n (profile δ hδ) :=
  contDiff_iff_contDiffAt.mpr fun y => (analyticAt_profile δ hδ y).contDiffAt

private theorem hasDerivAt_profile_iteratedDeriv (δ : ℝ) (hδ : 2 < δ)
    (k : ℕ) (y : ℝ) :
    HasDerivAt (iteratedDeriv k (profile δ hδ))
      (iteratedDeriv (k + 1) (profile δ hδ) y) y := by
  rw [iteratedDeriv_succ]
  exact ((profile_contDiff_order δ hδ (k + 1)).differentiable_iteratedDeriv' k y).hasDerivAt

private theorem profile_deriv_eq_polynomial (δ : ℝ) (hδ : 2 < δ) (y : ℝ) :
    y * deriv (profile δ hδ) y =
      profile δ hδ y * (profileEquationPolynomial δ).eval ((profile δ hδ y)⁻¹) := by
  let f := profile δ hδ
  have hδ₀ : δ ≠ 0 := by linarith
  have hf₀ : f y ≠ 0 := (zero_lt_one.trans_le (one_le_profile δ hδ y)).ne'
  calc
    y * deriv f y = (f y - 1) * (f y + (2 * δ - 1)) / (δ * f y) :=
      profile_deriv_mul_label δ hδ y
    _ = f y * (profileEquationPolynomial δ).eval ((f y)⁻¹) := by
      simp only [profileEquationPolynomial, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      field_simp [hδ₀, hf₀]

private theorem mul_natCast_pow_pred (k : ℕ) (y : ℝ) :
    y * ((k : ℝ) * y ^ (k - 1)) = (k : ℝ) * y ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one, pow_succ]
    ring

/-- The scale-weighted profile derivatives are the height times a polynomial
in the reciprocal height, including at the center of the model. -/
theorem profile_weighted_iteratedDeriv_eq (δ : ℝ) (hδ : 2 < δ) (k : ℕ) :
    ∀ y : ℝ, y ^ k * iteratedDeriv k (profile δ hδ) y =
      profile δ hδ y * (profileJetPolynomial δ k).eval ((profile δ hδ y)⁻¹) := by
  let f := profile δ hδ
  change ∀ y : ℝ, y ^ k * iteratedDeriv k f y =
    f y * (profileJetPolynomial δ k).eval ((f y)⁻¹)
  induction k with
  | zero =>
    intro y
    simp only [pow_zero, iteratedDeriv_zero, profileJetPolynomial, Polynomial.eval_one,
      one_mul, mul_one]
  | succ k ih =>
    intro y
    let R := profileJetPolynomial δ k
    have hf₀ : f y ≠ 0 := (zero_lt_one.trans_le (one_le_profile δ hδ y)).ne'
    have hEq : (fun t => t ^ k * iteratedDeriv k f t) = fun t => f t * R.eval ((f t)⁻¹) :=
      funext ih
    have hLeft := (hasDerivAt_pow k y).mul (hasDerivAt_profile_iteratedDeriv δ hδ k y)
    have hF : HasDerivAt f (deriv f y) y :=
      (analyticAt_profile δ hδ y).differentiableAt.hasDerivAt
    have hEvalR := R.hasDerivAt ((f y)⁻¹)
    have hComp := hEvalR.comp y (hF.inv hf₀)
    have hEval : HasDerivAt (fun t => R.eval ((f t)⁻¹))
        (R.derivative.eval ((f y)⁻¹) * (-deriv f y / f y ^ 2)) y :=
      hComp
    have hRight := hF.mul hEval
    have hDiff :
        (k : ℝ) * y ^ (k - 1) * iteratedDeriv k f y +
            y ^ k * iteratedDeriv (k + 1) f y =
          deriv f y * R.eval ((f y)⁻¹) +
            f y * (R.derivative.eval ((f y)⁻¹) * (-deriv f y / f y ^ 2)) := by
      calc
        _ = deriv (fun t => t ^ k * iteratedDeriv k f t) y := hLeft.deriv.symm
        _ = deriv (fun t => f t * R.eval ((f t)⁻¹)) y :=
          congrArg (fun g : ℝ → ℝ => deriv g y) hEq
        _ = _ := hRight.deriv
    calc
      y ^ (k + 1) * iteratedDeriv (k + 1) f y =
          y * ((k : ℝ) * y ^ (k - 1) * iteratedDeriv k f y +
            y ^ k * iteratedDeriv (k + 1) f y) -
              (k : ℝ) * (y ^ k * iteratedDeriv k f y) := by
        rw [mul_add, ← mul_assoc y ((k : ℝ) * y ^ (k - 1)), mul_natCast_pow_pred k y,
          pow_succ y k]
        ring
      _ = y * (deriv f y * R.eval ((f y)⁻¹) +
          f y * (R.derivative.eval ((f y)⁻¹) * (-deriv f y / f y ^ 2))) -
            (k : ℝ) * (f y * R.eval ((f y)⁻¹)) := by
        rw [hDiff, ih y]
      _ = (y * deriv f y) *
          (R.eval ((f y)⁻¹) - (f y)⁻¹ * R.derivative.eval ((f y)⁻¹)) -
            (k : ℝ) * (f y * R.eval ((f y)⁻¹)) := by
        field_simp [hf₀]
        ring
      _ = f y * (profileJetPolynomial δ (k + 1)).eval ((f y)⁻¹) := by
        change _ = f y *
          (profileEquationPolynomial δ * (R - Polynomial.X * R.derivative) -
            Polynomial.C (k : ℝ) * R).eval ((f y)⁻¹)
        rw [show y * deriv f y = f y * (profileEquationPolynomial δ).eval ((f y)⁻¹)
          from profile_deriv_eq_polynomial δ hδ y]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
        ring

/-- Each ordinary profile derivative is bounded by the height divided by
the corresponding power of `1 + |y|`, with a constant depending only on
the profile exponent and the derivative order. -/
theorem profile_iteratedDeriv_bound (δ : ℝ) (hδ : 2 < δ) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ y : ℝ, |iteratedDeriv k (profile δ hδ) y| ≤
      D * profile δ hδ y / (1 + |y|) ^ k := by
  let f := profile δ hδ
  let R := profileJetPolynomial δ k
  have hPolyCont : Continuous (fun z : ℝ => |R.eval z|) :=
    (continuous_iff_continuousAt.mpr fun z => (R.hasDerivAt z).continuousAt).abs
  have hJetCont : Continuous (fun y => |iteratedDeriv k f y|) :=
    ((profile_contDiff_order δ hδ k).continuous_iteratedDeriv' k).abs
  obtain ⟨z, _, hZ⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0, by simp⟩) hPolyCont.continuousOn
  obtain ⟨w, _, hW⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-1 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩) hJetCont.continuousOn
  let A := |R.eval z|
  let B := |iteratedDeriv k f w|
  let D := (2 : ℝ) ^ k * (A + B + 1)
  have hA : 0 ≤ A := abs_nonneg _
  have hB : 0 ≤ B := abs_nonneg _
  have hD : 0 < D := by
    dsimp [D, A, B]
    positivity
  have hDA : (2 : ℝ) ^ k * A ≤ D :=
    mul_le_mul_of_nonneg_left (show A ≤ A + B + 1 by linarith) (by positivity)
  have hDB : (2 : ℝ) ^ k * B ≤ D :=
    mul_le_mul_of_nonneg_left (show B ≤ A + B + 1 by linarith) (by positivity)
  refine ⟨D, hD, fun y => ?_⟩
  change |iteratedDeriv k f y| ≤ D * f y / (1 + |y|) ^ k
  have hFy : 1 ≤ f y := one_le_profile δ hδ y
  have hFPos : 0 < f y := zero_lt_one.trans_le hFy
  apply (le_div_iff₀ (show 0 < (1 + |y|) ^ k by positivity)).mpr
  by_cases hNear : |y| ≤ 1
  · have hMem : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp hNear
    have hDy : |iteratedDeriv k f y| ≤ B := isMaxOn_iff.mp hW y hMem
    have hWeight : (1 + |y|) ^ k ≤ (2 : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ B * (2 : ℝ) ^ k := mul_le_mul hDy hWeight (by positivity) hB
      _ = (2 : ℝ) ^ k * B := mul_comm _ _
      _ ≤ D := hDB
      _ ≤ D * f y := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hFy hD.le
  · have hFar : 1 ≤ |y| := (lt_of_not_ge hNear).le
    have hMem : (f y)⁻¹ ∈ Icc (0 : ℝ) 1 :=
      ⟨inv_nonneg.mpr hFPos.le, (inv_le_one₀ hFPos).mpr hFy⟩
    have hRy : |R.eval ((f y)⁻¹)| ≤ A := isMaxOn_iff.mp hZ _ hMem
    have hWeighted : |y| ^ k * |iteratedDeriv k f y| = f y * |R.eval ((f y)⁻¹)| := by
      have hAbs := congrArg abs (profile_weighted_iteratedDeriv_eq δ hδ k y)
      change |y ^ k * iteratedDeriv k f y| = |f y * R.eval ((f y)⁻¹)| at hAbs
      simpa only [abs_mul, abs_pow, abs_of_nonneg hFPos.le] using hAbs
    have hWeight : (1 + |y|) ^ k ≤ (2 * |y|) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ |iteratedDeriv k f y| * (2 * |y|) ^ k :=
        mul_le_mul_of_nonneg_left hWeight (abs_nonneg _)
      _ = (2 : ℝ) ^ k * (|y| ^ k * |iteratedDeriv k f y|) := by
        rw [mul_pow]
        ring
      _ = (2 : ℝ) ^ k * (f y * |R.eval ((f y)⁻¹)|) := by rw [hWeighted]
      _ ≤ (2 : ℝ) ^ k * (f y * A) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRy hFPos.le) (by positivity)
      _ = ((2 : ℝ) ^ k * A) * f y := by ring
      _ ≤ D * f y := mul_le_mul_of_nonneg_right hDA hFPos.le

/-- The weighted profile derivative estimate with the manuscript's weight
⟨y⟩ = √(1 + y²). -/
theorem profile_iteratedDeriv_bound_bracket (δ : ℝ) (hδ : 2 < δ) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ y : ℝ, |iteratedDeriv k (profile δ hδ) y| ≤
      D * profile δ hδ y / (Real.sqrt (1 + y ^ 2)) ^ k := by
  obtain ⟨D, hD₀, hD⟩ := profile_iteratedDeriv_bound δ hδ k
  refine ⟨D, hD₀, fun y => ?_⟩
  have hBracket : Real.sqrt (1 + y ^ 2) ≤ 1 + |y| := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith [abs_nonneg y, sq_abs y]
  have hBracketPos : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hWeight : (Real.sqrt (1 + y ^ 2)) ^ k ≤ (1 + |y|) ^ k :=
    pow_le_pow_left₀ hBracketPos.le hBracket _
  apply (le_div_iff₀ (pow_pos hBracketPos _)).mpr
  exact (mul_le_mul_of_nonneg_left hWeight (abs_nonneg _)).trans
    ((le_div_iff₀ (show 0 < (1 + |y|) ^ k by positivity)).mp (hD y))

end DropFormation.Manuscript.AppF
