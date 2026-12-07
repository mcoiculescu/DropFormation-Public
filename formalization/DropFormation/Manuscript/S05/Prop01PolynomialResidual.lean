import DropFormation.Manuscript.S05.Prop01WeightedClosure

/-!
# Weighted polynomial residuals of the quintic comparison

The radial recurrence cancels all weights below five. The remaining terms
are affine in the force ratio and use only jet orders one through six.
The radial powers are bounded on the normalized disk.
-/

namespace DropFormation.Manuscript.S05.Prop01PolynomialResidual

open Prop01ComparisonRecursion
open Prop01WeightedEvaluation (coefficientMass)
open Prop01WeightedMonomials (Monomial Valid)

private def asWeightedTerm (t : Term) : Monomial :=
  ⟨t.coeff, t.powers.force, t.powers.radial, t.powers.jets⟩

private theorem evaluate_asWeightedTerms (ρ θ : ℝ) (a : ℕ → ℝ) (p : Expansion) :
    Prop01WeightedMonomials.evaluate θ ρ a (p.map asWeightedTerm) = evaluate ρ θ a p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    change (asWeightedTerm t).eval θ ρ a +
        Prop01WeightedMonomials.evaluate θ ρ a (p.map asWeightedTerm) =
      t.eval ρ θ a + evaluate ρ θ a p
    rw [ih]
    simp only [asWeightedTerm, Monomial.eval, Term.eval, Powers.eval]
    ring

private def allowedExponents (m : ℕ) (p : Expansion) : Prop :=
  ∀ t ∈ p, t.powers.force ≤ 1 ∧ ∀ j ∈ t.powers.jets, 1 ≤ j ∧ j ≤ m

private instance (m : ℕ) (p : Expansion) : Decidable (allowedExponents m p) :=
  inferInstanceAs (Decidable (∀ t ∈ p, t.powers.force ≤ 1 ∧
    ∀ j ∈ t.powers.jets, 1 ≤ j ∧ j ≤ m))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem quinticAllowedExponents :
    allowedExponents 6 (radialMomentum (comparison 5)) ∧
    allowedExponents 6 (axialMomentum (comparison 5)) ∧
    allowedExponents 6 (radialTraction (comparison 5)) := by
  decide +kernel

private theorem asWeightedTerms_valid {n m : ℕ} {p : Expansion}
    (hCancel : vanishesBelow n p) (hAllowed : allowedExponents m p) :
    Valid n m (p.map asWeightedTerm) := by
  intro u hu
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
  have hWeight : n ≤ t.powers.jets.sum := by
    by_contra hBelow
    have ht' : t ∈ p.filter (fun v => decide (v.powers.jets.sum < n)) :=
      List.mem_filter.mpr ⟨ht, decide_eq_true (Nat.lt_of_not_ge hBelow)⟩
    change (p.filter (fun v => decide (v.powers.jets.sum < n))) = [] at hCancel
    rw [hCancel] at ht'
    exact List.not_mem_nil ht'
  exact ⟨hWeight, hAllowed t ht⟩

/-- A common positive coefficient bound for all three quintic polynomials. -/
noncomputable def quinticResidualConstant : ℝ :=
  max 1 (max (coefficientMass ((radialMomentum (comparison 5)).map asWeightedTerm))
    (max (coefficientMass ((axialMomentum (comparison 5)).map asWeightedTerm))
      (coefficientMass ((radialTraction (comparison 5)).map asWeightedTerm))))

theorem quinticResidualConstant_pos : 0 < quinticResidualConstant :=
  zero_lt_one.trans_le (le_max_left _ _)

/-- The weight-five bound for each Taylor-polynomial part of the normalized
quintic residual, on the closed normalized disk. -/
theorem quintic_polynomial_residuals_le {ν s ρ θ : ℝ} {a : ℕ → ℝ}
    (hν : 0 < ν) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hρ : |ρ| ≤ 1)
    (hA : ∀ j, 1 ≤ j → j ≤ 6 → |a j| ≤ s ^ (min (j : ℝ) ν)) :
    |evaluate ρ θ a (radialMomentum (comparison 5))| ≤
        quinticResidualConstant * (1 + |θ|) * s ^ (min (5 : ℝ) ν) ∧
    |evaluate ρ θ a (axialMomentum (comparison 5))| ≤
        quinticResidualConstant * (1 + |θ|) * s ^ (min (5 : ℝ) ν) ∧
    |evaluate ρ θ a (radialTraction (comparison 5))| ≤
        quinticResidualConstant * (1 + |θ|) * s ^ (min (5 : ℝ) ν) := by
  have hBound (p : Expansion) (hCancel : vanishesBelow 5 p)
      (hAllowed : allowedExponents 6 p)
      (hMass : coefficientMass (p.map asWeightedTerm) ≤ quinticResidualConstant) :
      |evaluate ρ θ a p| ≤ quinticResidualConstant * (1 + |θ|) * s ^ (min (5 : ℝ) ν) := by
    rw [← evaluate_asWeightedTerms]
    have hEval := Prop01WeightedEvaluation.abs_evaluate_le (θ := θ)
      (asWeightedTerms_valid hCancel hAllowed) hν.le hs hs1 hρ hA
    exact hEval.trans ((mul_le_mul_of_nonneg_right hMass
      (mul_nonneg (by positivity) (Real.rpow_nonneg hs _))).trans_eq
        (mul_assoc _ _ _).symm)
  exact ⟨hBound _ quinticCancellation.1 quinticAllowedExponents.1
      ((le_max_left _ _).trans (le_max_right _ _)),
    hBound _ quinticCancellation.2.1 quinticAllowedExponents.2.1
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    hBound _ quinticCancellation.2.2 quinticAllowedExponents.2.2
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

end DropFormation.Manuscript.S05.Prop01PolynomialResidual
