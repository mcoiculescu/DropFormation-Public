import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-!
# Iteration on nested half-boxes in Appendix A.5

At the radii `2 - 2⁻ⁿ`, the gap is `2⁻⁽ⁿ⁺¹⁾`. After interpolation,
the forcing terms give the geometric ratio `θ * 2 ^ κ`, while the
remainder is controlled by the upper bound on the largest box.
-/

namespace DropFormation.Manuscript.AppA.Lemma05GeometricIteration

open Filter
open scoped BigOperators Topology

theorem dyadic_radius_gap (n : ℕ) :
    (2 - ((2 : ℝ)⁻¹) ^ (n + 1)) - (2 - ((2 : ℝ)⁻¹) ^ n) =
      ((2 : ℝ)⁻¹) ^ (n + 1) := by
  simp only [pow_succ]
  ring

/-- The nested-box estimate obtained by iterating the absorbed inequality. -/
theorem dyadic_geometric_iteration {X : ℕ → ℝ} {θ κ A : ℝ}
    (hθ : 0 ≤ θ) (hκ : 0 ≤ κ) (hContract : θ * (2 : ℝ) ^ κ < 1)
    (hBounded : ∃ M : ℝ, ∀ n, X n ≤ M)
    (hStep : ∀ n : ℕ, X n ≤ θ * X (n + 1) + A * ((2 : ℝ) ^ κ) ^ (n + 1)) :
    X 0 ≤ A * (2 : ℝ) ^ κ / (1 - θ * (2 : ℝ) ^ κ) := by
  let r : ℝ := (2 : ℝ) ^ κ
  let q : ℝ := θ * r
  have hr : 1 ≤ r := Real.one_le_rpow (by norm_num) hκ
  have hq₀ : 0 ≤ q := mul_nonneg hθ (zero_le_one.trans hr)
  have hq₁ : q < 1 := hContract
  have hθr : θ ≤ q := by
    calc
      θ = θ * 1 := (mul_one θ).symm
      _ ≤ θ * r := mul_le_mul_of_nonneg_left hr hθ
  have hθ₁ : θ < 1 := hθr.trans_lt hq₁
  have hIter (n : ℕ) :
      X 0 ≤ θ ^ n * X n + (A * r) * (∑ i ∈ Finset.range n, q ^ i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hNext := mul_le_mul_of_nonneg_left (hStep n) (pow_nonneg hθ n)
      refine ih.trans ((add_le_add hNext le_rfl).trans_eq ?_)
      change θ ^ n * (θ * X (n + 1) + A * r ^ (n + 1)) +
          (A * r) * (∑ i ∈ Finset.range n, q ^ i) =
        θ ^ (n + 1) * X (n + 1) + (A * r) * (∑ i ∈ Finset.range (n + 1), q ^ i)
      have hqPow : q ^ n = θ ^ n * r ^ n := mul_pow θ r n
      rw [Finset.sum_range_succ, pow_succ θ n, pow_succ r n, hqPow]
      ring
  obtain ⟨M, hM⟩ := hBounded
  have hRemainder : Tendsto (fun n : ℕ => θ ^ n * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ hθ₁).mul_const M
  have hGeometric := (hasSum_geometric_of_lt_one hq₀ hq₁).tendsto_sum_nat.const_mul (A * r)
  have hLimit : Tendsto
      (fun n : ℕ => θ ^ n * M + (A * r) * (∑ i ∈ Finset.range n, q ^ i))
      atTop (𝓝 (A * r / (1 - q))) := by
    simpa only [zero_add, div_eq_mul_inv] using hRemainder.add hGeometric
  have hBound (n : ℕ) : X 0 ≤ θ ^ n * M + (A * r) * (∑ i ∈ Finset.range n, q ^ i) :=
    (hIter n).trans (add_le_add (mul_le_mul_of_nonneg_left (hM n) (pow_nonneg hθ n)) le_rfl)
  exact ge_of_tendsto hLimit (Eventually.of_forall hBound)

end DropFormation.Manuscript.AppA.Lemma05GeometricIteration
