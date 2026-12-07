import DropFormation.Manuscript.AppE.Lemma01PairHistoryJets
import DropFormation.Manuscript.S05.Prop01WeightedClosure
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Saturated bounds for the rescaled fourth-jet polynomials

The terms have at most three jet factors. Their weights are six and seven
for the second and third derivatives, respectively. The saturated bounds
therefore give the same power of the small scale for both derivatives.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairHistoryJetBounds

open Lemma01PairHistoryJets S05.Prop01GradedProducts

private theorem abs_jet_sum_le {a : ℕ → ℝ} {p : List (ℤ × List ℕ)} {b κ U : ℝ}
    (hb : 0 < b) (hb₁ : b ≤ 1) (hκ₀ : 0 ≤ κ) (hκ₅ : κ ≤ 5) (hU : 1 ≤ U)
    (ha : ∀ j, 1 ≤ j → j ≤ 7 → |a j| ≤ U * b ^ (min (j : ℝ) κ))
    (hp : ∀ t ∈ p, t.2.length ≤ 3 ∧ 5 ≤ t.2.sum ∧ ∀ j ∈ t.2, 1 ≤ j ∧ j ≤ 7) :
    |(p.map fun t => (t.1 : ℝ) * (t.2.map a).prod).sum| ≤
      (p.map fun t => |(t.1 : ℝ)|).sum * (U ^ 3 * b ^ κ) := by
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  let term (t : ℤ × List ℕ) := (t.1 : ℝ) * (t.2.map a).prod
  have hTerm (t : ℤ × List ℕ) (ht : t ∈ p) : |term t| ≤ |(t.1 : ℝ)| * (U ^ 3 * b ^ κ) := by
    obtain ⟨hLength, hWeight, hIndices⟩ := hp t ht
    have hWeightReal : (5 : ℝ) ≤ (t.2.sum : ℝ) := by exact_mod_cast hWeight
    have hScaled (j : ℕ) (hj : j ∈ t.2) : |a j / U| ≤ b ^ (min (j : ℝ) κ) := by
      rw [abs_div, abs_of_pos hUpos]
      apply (div_le_iff₀ hUpos).mpr
      rw [mul_comm (b ^ (min (j : ℝ) κ)) U]
      exact ha j (hIndices j hj).1 (hIndices j hj).2
    have hProduct := abs_jet_product_le hκ₀ hb.le hb₁ (a := fun j => a j / U) (L := t.2) hScaled
    rw [min_eq_right (hκ₅.trans hWeightReal)] at hProduct
    have hRestore : (t.2.map a).prod = U ^ t.2.length * (t.2.map fun j => a j / U).prod := by
      calc
        _ = (t.2.map fun j => U * (a j / U)).prod := by simp only [mul_div_cancel₀ _ hUpos.ne']
        _ = _ := by
          rw [List.prod_map_mul (f := fun _ : ℕ => U) (g := fun j => a j / U)]
          simp only [List.map_const', List.prod_replicate]
    change |(t.1 : ℝ) * (t.2.map a).prod| ≤ _
    rw [abs_mul, hRestore, abs_mul, abs_of_nonneg (pow_nonneg hUpos.le _)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hProduct (pow_nonneg hUpos.le _)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hU hLength) (Real.rpow_nonneg hb.le _)))
      (abs_nonneg _)
  calc
    _ ≤ (p.map fun t => |term t|).sum := by
      have hSub := List.le_sum_of_subadditive (fun x : ℝ => |x|) abs_zero.le abs_add_le (p.map term)
      rw [List.map_map] at hSub
      exact hSub
    _ ≤ (p.map fun t => |(t.1 : ℝ)| * (U ^ 3 * b ^ κ)).sum := List.sum_le_sum hTerm
    _ = _ := List.sum_map_mul_right p (fun t => |(t.1 : ℝ)|) (U ^ 3 * b ^ κ)

/-- The saturated jet bounds through order seven control both polynomials
with the common constant `28 * U ^ 3`. -/
theorem abs_rawSecond_rawThird_le {a : ℕ → ℝ → ℝ} {y b κ U : ℝ}
    (hb : 0 < b) (hb₁ : b ≤ 1) (hκ₀ : 0 ≤ κ) (hκ₅ : κ ≤ 5) (hU : 1 ≤ U)
    (ha : ∀ j, 1 ≤ j → j ≤ 7 → |a j y| ≤ U * b ^ (min (j : ℝ) κ)) :
    |rawSecond a y| ≤ 28 * U ^ 3 * b ^ κ ∧ |rawThird a y| ≤ 28 * U ^ 3 * b ^ κ := by
  let secondTerms : List (ℤ × List ℕ) := [(3, [2, 4]), (4, [1, 5]), (1, [6])]
  let thirdTerms : List (ℤ × List ℕ) :=
    [(3, [3, 4]), (-6, [1, 2, 4]), (7, [2, 5]), (-8, [1, 1, 5]), (3, [1, 6]), (1, [7])]
  have hSecondTerms :
      ∀ t ∈ secondTerms, t.2.length ≤ 3 ∧ 5 ≤ t.2.sum ∧ ∀ j ∈ t.2, 1 ≤ j ∧ j ≤ 7 := by
    dsimp only [secondTerms]
    decide
  have hThirdTerms :
      ∀ t ∈ thirdTerms, t.2.length ≤ 3 ∧ 5 ≤ t.2.sum ∧ ∀ j ∈ t.2, 1 ≤ j ∧ j ≤ 7 := by
    dsimp only [thirdTerms]
    decide
  have hSecondEval : (secondTerms.map fun t => (t.1 : ℝ) * (t.2.map fun j => a j y).prod).sum =
      rawSecond a y := by
    norm_num [secondTerms, rawSecond, List.sum_cons, List.prod_cons]; ring
  have hThirdEval : (thirdTerms.map fun t => (t.1 : ℝ) * (t.2.map fun j => a j y).prod).sum =
      rawThird a y := by
    norm_num [thirdTerms, rawThird, List.sum_cons, List.prod_cons]; ring
  have hSecondMass : (secondTerms.map fun t => |(t.1 : ℝ)|).sum = 8 := by
    norm_num [secondTerms, List.sum_cons]
  have hThirdMass : (thirdTerms.map fun t => |(t.1 : ℝ)|).sum = 28 := by
    norm_num [thirdTerms, List.sum_cons]
  have hSecond := abs_jet_sum_le (a := fun j => a j y) hb hb₁ hκ₀ hκ₅ hU ha hSecondTerms
  have hThird := abs_jet_sum_le (a := fun j => a j y) hb hb₁ hκ₀ hκ₅ hU ha hThirdTerms
  rw [hSecondEval, hSecondMass] at hSecond
  rw [hThirdEval, hThirdMass] at hThird
  have hSecondCommon : |rawSecond a y| ≤ 28 * (U ^ 3 * b ^ κ) :=
    hSecond.trans (mul_le_mul_of_nonneg_right (by norm_num)
      (mul_nonneg (pow_nonneg (zero_le_one.trans hU) _) (Real.rpow_nonneg hb.le _)))
  exact ⟨by simpa only [mul_assoc] using hSecondCommon, by simpa only [mul_assoc] using hThird⟩

end DropFormation.Manuscript.AppE.Lemma01PairHistoryJetBounds
