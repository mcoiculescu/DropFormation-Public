import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import DropFormation.Manuscript.S03.Prop01Arithmetic

/-!
# Proposition 3.1, convergence and geometric tail

The factors in the manuscript's recurrence give a geometric majorant from
the second index onward. The resulting series is absolutely convergent, and
the bounds from the rational recurrence determine its signs at the two
specified endpoints.
-/

open scoped BigOperators

noncomputable section

namespace DropFormation.Manuscript.S03.Prop01Tail

open Prop01Arithmetic (qLower qUpper)

def delta (q : ℝ) : ℝ := 1 + 1 / (2 * (q - 1))

def weight (q : ℝ) : ℝ :=
  let c := q / (q - 1)
  c / (1 + c)

def ell (q : ℝ) : ℝ := 9 / 2 - delta q - 4 / 3 * (3 - delta q) * q

def ratio (q : ℝ) (n : ℕ) : ℝ :=
  weight q * ((n : ℝ) + 1 / 2 - delta q) * ((n : ℝ) + 3 / 2) /
    (((n : ℝ) + 1) * ((n : ℝ) + 11 / 2 - delta q))

def term (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => term q n * ratio q n

def summand (q : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + ell q) * term q n

def partialSum (q : ℝ) (N : ℕ) : ℝ := ∑ n ∈ Finset.range N, summand q n

def tailBound (q : ℝ) : ℝ := summand q 60 / (1 - weight q)

@[simp, norm_cast]
theorem cast_delta (q : ℚ) : (Prop01Arithmetic.delta q : ℝ) = delta q := by
  simp [Prop01Arithmetic.delta, delta]

@[simp, norm_cast]
theorem cast_weight (q : ℚ) : (Prop01Arithmetic.weight q : ℝ) = weight q := by
  simp [Prop01Arithmetic.weight, weight]

@[simp, norm_cast]
theorem cast_ell (q : ℚ) : (Prop01Arithmetic.ell q : ℝ) = ell q := by
  simp [Prop01Arithmetic.ell, ell]

@[simp, norm_cast]
theorem cast_term (q : ℚ) (n : ℕ) : (Prop01Arithmetic.term q n : ℝ) = term q n := by
  induction n with
  | zero => simp [Prop01Arithmetic.term, term]
  | succ n ih => simp [Prop01Arithmetic.term, term, ratio, ih]

@[simp, norm_cast]
theorem cast_summand (q : ℚ) (n : ℕ) :
    (Prop01Arithmetic.summand q n : ℝ) = summand q n := by
  simp [Prop01Arithmetic.summand, summand]

@[simp, norm_cast]
theorem cast_partialSum (q : ℚ) (N : ℕ) :
    (Prop01Arithmetic.partialSum q N : ℝ) = partialSum q N := by
  induction N with
  | zero => simp [Prop01Arithmetic.partialSum, partialSum]
  | succ n ih => simp [Prop01Arithmetic.partialSum, partialSum, Finset.sum_range_succ, ih]

@[simp, norm_cast]
theorem cast_tailBound (q : ℚ) : (Prop01Arithmetic.tailBound q : ℝ) = tailBound q := by
  simp [Prop01Arithmetic.tailBound, tailBound]

private theorem ratio_den_pos {q : ℝ} (hd : delta q < 5 / 2) (n : ℕ) :
    0 < ((n : ℝ) + 1) * ((n : ℝ) + 11 / 2 - delta q) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  exact mul_pos (by linarith) (by linarith)

private theorem ratio_neg {q : ℝ} (hw : 0 < weight q) (hd : delta q < 5 / 2)
    {n : ℕ} (hn : (n : ℝ) + 1 / 2 < delta q) : ratio q n < 0 := by
  unfold ratio
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw (sub_neg.mpr hn)) (by positivity))
    (ratio_den_pos hd n)

private theorem ratio_pos {q : ℝ} (hw : 0 < weight q) (hd : delta q < 5 / 2)
    {n : ℕ} (hn : 2 ≤ n) : 0 < ratio q n := by
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold ratio
  exact div_pos (mul_pos (mul_pos hw (by linarith)) (by positivity)) (ratio_den_pos hd n)

theorem term_pos {q : ℝ} (hdLower : 2 < delta q) (hdUpper : delta q < 5 / 2)
    (hw : 0 < weight q) {n : ℕ} (hn : 2 ≤ n) : 0 < term q n := by
  have hZero : ratio q 0 < 0 := ratio_neg hw hdUpper (by norm_num; linarith)
  have hOne : ratio q 1 < 0 := ratio_neg hw hdUpper (by norm_num; linarith)
  have hBase : 0 < term q 2 := by
    change 0 < 1 * ratio q 0 * ratio q 1
    simpa only [one_mul] using mul_pos_of_neg_of_neg hZero hOne
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => exact hBase
  | succ k ih =>
      exact mul_pos ih (ratio_pos hw hdUpper (n := 2 + k) (by omega))

theorem summand_pos {q : ℝ} (hdLower : 2 < delta q) (hdUpper : delta q < 5 / 2)
    (hEll : 0 < ell q) (hw : 0 < weight q) {n : ℕ} (hn : 2 ≤ n) : 0 < summand q n := by
  unfold summand
  exact mul_pos (by positivity) (term_pos hdLower hdUpper hw hn)

/-- The factor comparison printed in Proposition 3.1 gives a strict geometric bound. -/
theorem summand_succ_lt {q : ℝ} (hdLower : 2 < delta q) (hdUpper : delta q < 5 / 2)
    (hEll : 0 < ell q) (hw : 0 < weight q) {n : ℕ} (hn : 2 ≤ n) :
    summand q (n + 1) < weight q * summand q n := by
  let x : ℝ := n
  have hx : 2 ≤ x := by
    dsimp [x]
    exact_mod_cast hn
  let a := x + 1 / 2 - delta q
  let b := x + 3 / 2
  let d := x + 11 / 2 - delta q
  have ha' : a < x := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hb' : b < d := by dsimp [b, d]; linarith
  have hxe : 0 < x + 1 + ell q := by linarith
  have hp : 0 < weight q * term q n := mul_pos hw (term_pos hdLower hdUpper hw hn)
  have hProduct : a * (x + 1 + ell q) * b < (x + 1) * d * (x + ell q) := by
    calc
      a * (x + 1 + ell q) * b < x * (x + 1 + ell q) * b :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ha' hxe) hb
      _ ≤ (x + 1) * (x + ell q) * b :=
        mul_le_mul_of_nonneg_right (by nlinarith) hb.le
      _ < (x + 1) * (x + ell q) * d :=
        mul_lt_mul_of_pos_left hb' (mul_pos (by linarith) (by linarith))
      _ = (x + 1) * d * (x + ell q) := by ring
  have hFrac : a * (x + 1 + ell q) * b / ((x + 1) * d) < x + ell q := by
    apply (div_lt_iff₀ (show 0 < (x + 1) * d from ratio_den_pos hdUpper n)).2
    calc
      a * (x + 1 + ell q) * b < (x + 1) * d * (x + ell q) := hProduct
      _ = (x + ell q) * ((x + 1) * d) := by ring
  calc
    summand q (n + 1) =
        (weight q * term q n) * (a * (x + 1 + ell q) * b / ((x + 1) * d)) := by
      simp only [summand, term, ratio, Nat.cast_succ, a, b, d, x]
      ring
    _ < (weight q * term q n) * (x + ell q) := mul_lt_mul_of_pos_left hFrac hp
    _ = weight q * summand q n := by simp only [summand, x]; ring

private theorem geometric_comparison {q : ℝ} (hdLower : 2 < delta q)
    (hdUpper : delta q < 5 / 2) (hEll : 0 < ell q) (hw : 0 < weight q) (n : ℕ) :
    summand q (n + 60) ≤ summand q 60 * weight q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hs := (summand_succ_lt hdLower hdUpper hEll hw
        (n := n + 60) (by omega)).le
      have hShift : n + 1 + 60 = n + 60 + 1 := by omega
      rw [hShift, pow_succ']
      calc
        summand q (n + 60 + 1) ≤ weight q * summand q (n + 60) := hs
        _ ≤ weight q * (summand q 60 * weight q ^ n) := mul_le_mul_of_nonneg_left ih hw.le
        _ = summand q 60 * (weight q * weight q ^ n) := by ring

theorem series_bounds {q : ℝ} (hdLower : 2 < delta q) (hdUpper : delta q < 5 / 2)
    (hEll : 0 < ell q) (hw : 0 < weight q) (hwUpper : weight q < 1) :
    Summable (fun n => |summand q n|) ∧
    partialSum q 60 ≤ (∑' n, summand q n) ∧
    (∑' n, summand q n) ≤ partialSum q 60 + tailBound q := by
  have hNonneg (n : ℕ) : 0 ≤ summand q (n + 60) :=
    (summand_pos hdLower hdUpper hEll hw (by omega)).le
  have hMain := (hasSum_geometric_of_lt_one hw.le hwUpper).mul_left (summand q 60)
  have hLe := geometric_comparison hdLower hdUpper hEll hw
  have hShifted : Summable (fun n => summand q (n + 60)) :=
    .of_nonneg_of_le hNonneg hLe hMain.summable
  have hAbsShifted : Summable (fun n => |summand q (n + 60)|) := by
    have hAbsEq : (fun n : ℕ => |summand q (n + 60)|) =
        (fun n : ℕ => summand q (n + 60)) := by
      funext n
      exact abs_of_nonneg (hNonneg n)
    exact hAbsEq.symm ▸ hShifted
  have hAll := (summable_nat_add_iff 60).mp hShifted
  have hSplit := hAll.sum_add_tsum_nat_add 60
  change partialSum q 60 + (∑' n, summand q (n + 60)) = _ at hSplit
  rw [← hSplit]
  refine ⟨(summable_nat_add_iff 60).mp hAbsShifted, ?_, ?_⟩
  · exact le_add_of_nonneg_right (tsum_nonneg hNonneg)
  · have hTail := hShifted.tsum_le_tsum hLe hMain.summable
    rw [hMain.tsum_eq] at hTail
    exact add_le_add_right (by simpa only [tailBound, div_eq_mul_inv] using hTail)
      (partialSum q 60)

/-- The exact endpoint calculations give opposite signs for the convergent series. -/
theorem endpointSeriesSigns :
    0 < (∑' n, summand (qLower : ℝ) n) ∧
    (∑' n, summand (qUpper : ℝ) n) < 0 := by
  obtain ⟨ha, hb, hc, hd, he⟩ := Prop01Arithmetic.lowerEndpointParameters
  obtain ⟨hf, hg, hh, hi, hj⟩ := Prop01Arithmetic.upperEndpointParameters
  have lower := series_bounds (q := (qLower : ℝ))
    (by exact_mod_cast ha) (by simpa using (Rat.cast_lt (K := ℝ)).2 hb) (by exact_mod_cast hc)
    (by exact_mod_cast hd) (by exact_mod_cast he)
  have upper := series_bounds (q := (qUpper : ℝ))
    (by exact_mod_cast hf) (by simpa using (Rat.cast_lt (K := ℝ)).2 hg) (by exact_mod_cast hh)
    (by exact_mod_cast hi) (by exact_mod_cast hj)
  constructor
  · apply lt_of_lt_of_le _ lower.2.1
    exact_mod_cast Prop01Arithmetic.endpointSigns.1
  · apply lt_of_le_of_lt upper.2.2
    exact_mod_cast Prop01Arithmetic.endpointSigns.2

theorem exponentEndpointBounds :
    (21748717006384 : ℝ) / 10000000000000 < delta (qUpper : ℝ) ∧
    delta (qUpper : ℝ) < delta (qLower : ℝ) ∧
    delta (qLower : ℝ) < (21748717006661 : ℝ) / 10000000000000 := by
  obtain ⟨hl, hm, hu⟩ := Prop01Arithmetic.exponentEndpointBounds
  exact ⟨by simpa using (Rat.cast_lt (K := ℝ)).2 hl,
    by simpa using (Rat.cast_lt (K := ℝ)).2 hm,
    by simpa using (Rat.cast_lt (K := ℝ)).2 hu⟩

/-- The tension bracket transfers to the printed exponent bracket. -/
theorem exponentBoundsOfTensionBounds {q : ℝ}
    (hqLower : (qLower : ℝ) < q) (hqUpper : q < (qUpper : ℝ)) :
    (21748717006384 : ℝ) / 10000000000000 < delta q ∧
    delta q < (21748717006661 : ℝ) / 10000000000000 := by
  have hOneLower : (1 : ℝ) < (qLower : ℝ) := by norm_num [qLower]
  have hOneQ : (1 : ℝ) < q := hOneLower.trans hqLower
  have hReverseLeft : delta (qUpper : ℝ) < delta q := by
    unfold delta
    exact add_lt_add_right
      (one_div_lt_one_div_of_lt (by linarith : 0 < 2 * (q - 1))
        (by linarith : 2 * (q - 1) < 2 * ((qUpper : ℝ) - 1))) 1
  have hReverseRight : delta q < delta (qLower : ℝ) := by
    unfold delta
    exact add_lt_add_right
      (one_div_lt_one_div_of_lt (by linarith : 0 < 2 * ((qLower : ℝ) - 1))
        (by linarith : 2 * ((qLower : ℝ) - 1) < 2 * (q - 1))) 1
  exact ⟨exponentEndpointBounds.1.trans hReverseLeft,
    hReverseRight.trans exponentEndpointBounds.2.2⟩

end DropFormation.Manuscript.S03.Prop01Tail
