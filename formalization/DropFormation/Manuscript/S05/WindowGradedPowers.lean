import DropFormation.Manuscript.AppG.ExteriorShiftPartitions
import DropFormation.Manuscript.S05.Prop01WeightedMonomials
import DropFormation.Manuscript.S06.Prop01HolderCalculus
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
# Graded powers in the ninth differentiated window equation

A multiblock partition of order nine has at least two positive orders.
Truncation at the window exponent therefore leaves at least `κ + 1`
powers. In the drift product the undifferentiated corrected velocity
supplies one power when its derivative order is zero.
-/

namespace DropFormation.Manuscript.S05.WindowGradedPowers

open AppG.ExteriorShiftPartitions Prop01WeightedMonomials
open S06.Prop01HolderCalculus
open scoped BigOperators

theorem holderBound_finset_sum {ι : Type*} {I : Set ℝ} {σ : ℝ}
    (s : Finset ι) (f : ι → ℝ → ℝ) (B : ι → ℝ)
    (h : ∀ i ∈ s, HolderBound I σ (B i) (B i) (f i)) :
    HolderBound I σ (∑ i ∈ s, B i) (∑ i ∈ s, B i) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, abs_zero] using
      (HolderBound.constant (D := I) (α := σ) (0 : ℝ))
  | @insert i s hi ih =>
      have hFirst : HolderBound I σ (B i) (B i) (f i) := h i (Finset.mem_insert_self _ _)
      have hRest := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      simpa only [Finset.sum_insert hi] using hFirst.add_same hRest

theorem min_total_le_sum_min {ι : Type*} (s : Finset ι) (weight : ι → ℕ)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    min (∑ i ∈ s, (weight i : ℝ)) κ ≤ ∑ i ∈ s, min (weight i : ℝ) κ := by
  classical
  by_cases hLarge : ∃ i ∈ s, κ ≤ (weight i : ℝ)
  · obtain ⟨i, hi, hwi⟩ := hLarge
    have hPicked := Finset.single_le_sum (f := fun j => min (weight j : ℝ) κ)
      (fun j _ => le_min (Nat.cast_nonneg (weight j)) hκ) hi
    rw [min_eq_right hwi] at hPicked
    exact (min_le_right _ _).trans hPicked
  · have hEq : (∑ i ∈ s, min (weight i : ℝ) κ) = ∑ i ∈ s, (weight i : ℝ) := by
      refine Finset.sum_congr rfl fun i hi => min_eq_left ?_
      exact le_of_not_ge fun h => hLarge ⟨i, hi, h⟩
    rw [hEq]
    exact min_le_left _ _

/-- A positive multiblock order retains one power beyond saturation. -/
theorem truncatedOrders_ge {ι : Type*} (s : Finset ι) (weight : ι → ℕ) {κ : ℝ}
    (hκ : 1 ≤ κ) (hCard : 2 ≤ s.card) (hPos : ∀ i ∈ s, 1 ≤ weight i)
    (hSum : κ + 1 ≤ ∑ i ∈ s, (weight i : ℝ)) :
    κ + 1 ≤ ∑ i ∈ s, min (weight i : ℝ) κ := by
  classical
  by_cases hLarge : ∃ i ∈ s, κ ≤ (weight i : ℝ)
  · obtain ⟨i, hi, hwi⟩ := hLarge
    have hRest : (s.erase i).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hi]
      omega
    obtain ⟨j, hj⟩ := hRest
    have hjS : j ∈ s := (Finset.mem_erase.mp hj).2
    have hOne : 1 ≤ min (weight j : ℝ) κ := le_min (by exact_mod_cast hPos j hjS) hκ
    have hLower : 1 ≤ ∑ k ∈ s.erase i, min (weight k : ℝ) κ := hOne.trans
      (Finset.single_le_sum (fun k _ => le_min (Nat.cast_nonneg _) (zero_le_one.trans hκ)) hj)
    rw [← Finset.add_sum_erase s (fun k => min (weight k : ℝ) κ) hi, min_eq_right hwi]
    exact add_le_add le_rfl hLower
  · have hEq : (∑ i ∈ s, min (weight i : ℝ) κ) = ∑ i ∈ s, (weight i : ℝ) := by
      refine Finset.sum_congr rfl fun i hi => min_eq_left ?_
      exact le_of_not_ge fun h => hLarge ⟨i, hi, h⟩
    exact hSum.trans_eq hEq.symm

theorem partition_truncatedOrders_ge {κ : ℝ} (hκ : 1 ≤ κ) (hκ₅ : κ ≤ 5)
    (p : OrderedFinpartition 9) (hMulti : p ≠ singleBlock 9 (by decide)) :
    κ + 1 ≤ ∑ i : Fin p.length, min (p.partSize i : ℝ) κ := by
  have hPos := p.length_pos (show 0 < 9 by decide)
  have hNotOne : p.length ≠ 1 := fun h => hMulti (eq_singleBlock_of_length_eq_one p (by decide) h)
  have hCard : 2 ≤ p.length := by omega
  apply truncatedOrders_ge Finset.univ p.partSize hκ
  · simpa only [Finset.card_univ, Fintype.card_fin] using hCard
  · exact fun i _ => p.partSize_pos i
  · rw [← Nat.cast_sum, sum_partSize]
    norm_num
    linarith only [hκ₅]

/-- Convert a lower bound for the sum of truncated exponents into a bound
for the product of the corresponding quantities. -/
theorem gradedProduct_le {ι : Type*} (s : Finset ι) (weight : ι → ℕ) (f : ι → ℝ)
    {u C κ w : ℝ} (hu : 0 < u) (huOne : u ≤ 1) (hC : 0 ≤ C)
    (hNonneg : ∀ i ∈ s, 0 ≤ f i) (hGrade : ∀ i ∈ s, f i ≤ C * u ^ min (weight i : ℝ) κ)
    (hExp : w ≤ ∑ i ∈ s, min (weight i : ℝ) κ) :
    ∏ i ∈ s, f i ≤ C ^ s.card * u ^ w := by
  calc
    _ ≤ ∏ i ∈ s, C * u ^ min (weight i : ℝ) κ := Finset.prod_le_prod hNonneg hGrade
    _ = C ^ s.card * u ^ (∑ i ∈ s, min (weight i : ℝ) κ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Real.rpow_sum_of_pos hu]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hu huOne hExp)
      (pow_nonneg hC _)

/-- The corrected velocity contributes one power also at derivative order
zero. The other two orders are those of the reciprocal and of the graph
factor in a term of the differentiated drift. -/
theorem driftTerm_truncatedOrders_ge {κ : ℝ} (hκ : 1 ≤ κ) (hκ₅ : κ ≤ 5)
    {p q r : ℕ} (hr : 1 ≤ r) (hSum : p + q + r = 9) :
    κ + 1 ≤ max 1 (min (p : ℝ) κ) + min (q : ℝ) κ + min (r : ℝ) κ := by
  have hReal : (p : ℝ) + (q : ℝ) + (r : ℝ) = 9 := by exact_mod_cast hSum
  have hr₁ : 1 ≤ min (r : ℝ) κ := le_min (by exact_mod_cast hr) hκ
  have hq₀ : 0 ≤ min (q : ℝ) κ := le_min (Nat.cast_nonneg _) (zero_le_one.trans hκ)
  have hp₁ : 1 ≤ max 1 (min (p : ℝ) κ) := le_max_left _ _
  by_cases hp : κ ≤ (p : ℝ)
  · rw [min_eq_right hp, max_eq_right hκ]
    linarith only [hq₀, hr₁]
  by_cases hq : κ ≤ (q : ℝ)
  · rw [min_eq_right hq]
    linarith only [hp₁, hr₁]
  by_cases hr' : κ ≤ (r : ℝ)
  · rw [min_eq_right hr']
    linarith only [hp₁, hq₀]
  rw [min_eq_left (le_of_not_ge hp), min_eq_left (le_of_not_ge hq), min_eq_left (le_of_not_ge hr')]
  linarith only [hReal, hκ₅, le_max_right (1 : ℝ) (p : ℝ)]

/-- A weighted monomial with at least two positive jet factors and total
order nine obeys the sharper window grade. -/
theorem abs_multiJetMonomial_le {t : Monomial} {a : ℕ → ℝ} {u C κ : ℝ}
    (hu : 0 < u) (huOne : u ≤ 1) (hC : 0 ≤ C) (hκ : 1 ≤ κ) (hκ₅ : κ ≤ 5)
    (hTotal : t.jets.sum = 9) (hCard : 2 ≤ t.jets.length)
    (hPos : ∀ j ∈ t.jets, 1 ≤ j)
    (hJet : ∀ j ∈ t.jets, |a j| ≤ C * u ^ min (j : ℝ) κ) :
    |(t.jets.map a).prod| ≤ C ^ t.jets.length * u ^ (κ + 1) := by
  let order : Fin t.jets.length → ℕ := t.jets.get
  have hWeight (i : Fin t.jets.length) : order i ∈ t.jets := List.get_mem _ _
  have hSum : ∑ i : Fin t.jets.length, order i = 9 := by
    rw [← List.sum_ofFn, show List.ofFn order = t.jets from List.ofFn_get _]
    exact hTotal
  have hPower : κ + 1 ≤ ∑ i : Fin t.jets.length, min (order i : ℝ) κ := by
    apply truncatedOrders_ge Finset.univ order hκ
    · simpa only [Finset.card_univ, Fintype.card_fin] using hCard
    · exact fun i _ => hPos _ (hWeight i)
    · rw [← Nat.cast_sum, hSum]
      norm_num
      linarith only [hκ₅]
  have hProd := gradedProduct_le Finset.univ order (fun i => |a (order i)|) hu huOne hC
    (fun _ _ => abs_nonneg _) (fun i _ => hJet _ (hWeight i)) hPower
  rw [Finset.card_univ, Fintype.card_fin, ← List.prod_ofFn] at hProd
  change (List.ofFn (fun i : Fin t.jets.length => |a t.jets[(i : ℕ)]|)).prod ≤ _ at hProd
  rw [List.ofFn_getElem_eq_map t.jets (fun j => |a j|)] at hProd
  have hAbs (L : List ℕ) : |(L.map a).prod| = (L.map fun j => |a j|).prod := by
    induction L with
    | nil => simp
    | cons j L ih => simp only [List.map_cons, List.prod_cons, abs_mul, ih]
  rw [hAbs]
  exact hProd

end DropFormation.Manuscript.S05.WindowGradedPowers
