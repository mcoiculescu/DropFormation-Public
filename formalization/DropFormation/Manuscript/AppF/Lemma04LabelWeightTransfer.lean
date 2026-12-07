import DropFormation.Manuscript.AppF.Lemma04LabelExpansion
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Saturated weights under label differentiation in Lemma F.4

The ordinary and natural exponents agree after accounting for the jet weight
of each coefficient. The same estimate serves the remainder (initial weight
four) and the full closure (initial weight two).
-/

open Set
open scoped ContDiff

namespace DropFormation.Manuscript.AppF.Lemma04LabelWeightTransfer

open Lemma04LabelConversion Lemma04LabelExpansion
open S05.Prop01WeightedMonomials S05.Prop01WeightedEvaluation S05.Prop01GradedProducts

private theorem mass_nonneg (p : Expansion) : 0 ≤ coefficientMass p := by
  induction p with
  | nil => simp [coefficientMass]
  | cons t p ih => exact add_nonneg (abs_nonneg (t.coeff : ℝ)) ih

private noncomputable def rowMass (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), coefficientMass (coefficient j i)

private theorem rowMass_nonneg (j : ℕ) : 0 ≤ rowMass j :=
  Finset.sum_nonneg fun i _ => mass_nonneg (coefficient j i)

/-- One positive constant for the ordinary derivative orders zero through four. -/
noncomputable def transferConstant : ℝ :=
  1 + ∑ j ∈ Finset.range 5, rowMass j

theorem transferConstant_pos : 0 < transferConstant :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => rowMass_nonneg j)

private theorem rowMass_le_constant {j : ℕ} (hj : j ≤ 4) : rowMass j ≤ transferConstant := by
  calc
    rowMass j ≤ ∑ k ∈ Finset.range 5, rowMass k :=
      Finset.single_le_sum (fun k _ => rowMass_nonneg k)
        (Finset.mem_range.mpr (by omega))
    _ ≤ transferConstant := le_add_of_nonneg_left zero_le_one

private theorem graded_power_product_le {w ν : ℝ} (hw : 0 ≤ w) (hw₁ : w ≤ 1) (hν : 0 ≤ ν)
    {j i m : ℕ} (hi : i ≤ j) :
    w ^ (min ((j - i : ℕ) : ℝ) ν) * w ^ (min ((m + i : ℕ) : ℝ) ν) ≤
      w ^ (min ((m + j : ℕ) : ℝ) ν) := by
  let a (k : ℕ) := w ^ (min (k : ℝ) ν)
  have ha (k : ℕ) : 0 ≤ a k := Real.rpow_nonneg hw _
  have hSum : (j - i) + (m + i) = m + j := by omega
  have h := abs_jet_product_le hν hw hw₁ (a := a) (L := [j - i, m + i])
    (fun k _ => le_of_eq (abs_of_nonneg (ha k)))
  change |a (j - i) * (a (m + i) * 1)| ≤ _ at h
  rw [mul_one, abs_of_nonneg (mul_nonneg (ha (j - i)) (ha (m + i)))] at h
  simpa [a, List.sum_cons, hSum] using h

/-- Every natural bound with initial weight `m` transfers to the ordinary
label expansion through order four. -/
theorem abs_sum_coefficients_le {A F : ℕ → ℝ} {w ν B : ℝ} {j m : ℕ}
    (hj : j ≤ 4) (hw : 0 ≤ w) (hw₁ : w ≤ 1) (hν : 0 ≤ ν) (hB : 0 ≤ B)
    (hA : ∀ k, 1 ≤ k → k ≤ j + 1 → |A k| ≤ w ^ (min (k : ℝ) ν))
    (hF : ∀ i ≤ j, |F i| ≤ B * w ^ (min ((m + i : ℕ) : ℝ) ν)) :
    |∑ i ∈ Finset.range (j + 1), evaluate 0 0 A (coefficient j i) * F i| ≤
      transferConstant * (B * w ^ (min ((m + j : ℕ) : ℝ) ν)) := by
  have hTerm (i : ℕ) (hi : i ∈ Finset.range (j + 1)) :
      |evaluate 0 0 A (coefficient j i) * F i| ≤
        coefficientMass (coefficient j i) * (B * w ^ (min ((m + j : ℕ) : ℝ) ν)) := by
    have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    let p := coefficient j i
    let u := w ^ (min ((j - i : ℕ) : ℝ) ν)
    let v := w ^ (min ((m + i : ℕ) : ℝ) ν)
    have hu : 0 ≤ u := Real.rpow_nonneg hw _
    have hC : |evaluate 0 0 A p| ≤ coefficientMass p * u := by
      simpa [p, u] using abs_evaluate_le (θ := (0 : ℝ))
        (coefficient_weight j i).valid hν hw hw₁ (by simp : |(0 : ℝ)| ≤ 1) hA
    change |evaluate 0 0 A p * F i| ≤ _
    rw [abs_mul]
    calc
      _ ≤ (coefficientMass p * u) * (B * v) :=
        mul_le_mul hC (hF i hij) (abs_nonneg _) (mul_nonneg (mass_nonneg p) hu)
      _ = (coefficientMass p * B) * (u * v) := by ring
      _ ≤ (coefficientMass p * B) * w ^ (min ((m + j : ℕ) : ℝ) ν) :=
        mul_le_mul_of_nonneg_left (graded_power_product_le hw hw₁ hν hij)
          (mul_nonneg (mass_nonneg p) hB)
      _ = _ := by ring
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), |evaluate 0 0 A (coefficient j i) * F i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (j + 1),
        coefficientMass (coefficient j i) * (B * w ^ (min ((m + j : ℕ) : ℝ) ν)) :=
      Finset.sum_le_sum hTerm
    _ = rowMass j * (B * w ^ (min ((m + j : ℕ) : ℝ) ν)) := by
      rw [rowMass, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (rowMass_le_constant hj)
      (mul_nonneg hB (Real.rpow_nonneg hw _))

/-- A rescaled jet envelope `K*w` leaves the ordinary exponent unchanged. -/
theorem abs_sum_coefficients_le_of_rescaled {A F : ℕ → ℝ} {K w ν B : ℝ} {j m : ℕ}
    (hj : j ≤ 4) (hK : 1 ≤ K) (hw : 0 ≤ w) (hSmall : K * w ≤ 1) (hν : 0 ≤ ν)
    (hB : 0 ≤ B)
    (hA : ∀ k, 1 ≤ k → k ≤ j + 1 → |A k| ≤ (K * w) ^ (min (k : ℝ) ν))
    (hF : ∀ i ≤ j, |F i| ≤ B * w ^ (min ((m + i : ℕ) : ℝ) ν)) :
    |∑ i ∈ Finset.range (j + 1), evaluate 0 0 A (coefficient j i) * F i| ≤
      transferConstant * B * K ^ ν * w ^ (min ((m + j : ℕ) : ℝ) ν) := by
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hL : w ≤ K * w := le_mul_of_one_le_left hw hK
  have hF' (i : ℕ) (hi : i ≤ j) :
      |F i| ≤ B * (K * w) ^ (min ((m + i : ℕ) : ℝ) ν) :=
    (hF i hi).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hw hL (le_min (Nat.cast_nonneg _) hν)) hB)
  have h := abs_sum_coefficients_le hj (mul_nonneg hK₀ hw) hSmall hν hB hA hF'
  let q := min ((m + j : ℕ) : ℝ) ν
  change _ ≤ transferConstant * B * K ^ ν * w ^ q
  calc
    _ ≤ transferConstant * (B * (K * w) ^ q) := h
    _ = transferConstant * B * K ^ q * w ^ q := by
      rw [Real.mul_rpow hK₀ hw]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK (min_le_right _ _))
        (mul_nonneg transferConstant_pos.le hB)) (Real.rpow_nonneg hw _)

/-- The pointwise ordinary label estimates in the actual inverse-volume coordinate. -/
theorem abs_ordinary_le_of_natural {h Z f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {j m : ℕ} (hj : j ≤ 4) (hH : ContDiffOn ℝ j (h ∘ Z) I) (hf : ContDiffOn ℝ j f I)
    (hpos : ∀ s ∈ I, h (Z s) ≠ 0) (hh : ∀ s ∈ I, DifferentiableAt ℝ h (Z s))
    (hJets : ∀ s ∈ I, ∀ k, 1 ≤ k → k ≤ j → DifferentiableAt ℝ (iteratedDeriv k h) (Z s))
    (hZ : ∀ s ∈ I, HasDerivAt Z ((h (Z s) ^ (2 : ℕ))⁻¹) s)
    {s K w ν B : ℝ} (hs : s ∈ I) (hK : 1 ≤ K) (hw : 0 ≤ w) (hSmall : K * w ≤ 1)
    (hν : 0 ≤ ν) (hB : 0 ≤ B)
    (hA : ∀ k, 1 ≤ k → k ≤ j + 1 → |pulledJet h Z k s| ≤ (K * w) ^ (min (k : ℝ) ν))
    (hF : ∀ i ≤ j, |naturalPower (h ∘ Z) f i s| ≤ B * w ^ (min ((m + i : ℕ) : ℝ) ν)) :
    |ordinary (h ∘ Z) j f s| ≤
      transferConstant * B * K ^ ν * w ^ (min ((m + j : ℕ) : ℝ) ν) := by
  rw [ordinary_eq_sum_coefficients hI hH hf hpos hh hJets hZ hs]
  exact abs_sum_coefficients_le_of_rescaled hj hK hw hSmall hν hB hA hF

end DropFormation.Manuscript.AppF.Lemma04LabelWeightTransfer
