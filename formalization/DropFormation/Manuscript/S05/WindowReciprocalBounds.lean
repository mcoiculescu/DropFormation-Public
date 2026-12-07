import DropFormation.Manuscript.S05.WindowGradedPowers
import DropFormation.Manuscript.S05.WindowReciprocalJets
import DropFormation.Manuscript.S06.Prop01HolderCalculus

/-!
# Graded Hölder bounds for reciprocal window jets

On the region where the radius is bounded below, its powers and reciprocal
powers are bounded Hölder multipliers. Each term of the order-`n` reciprocal
jet then inherits the truncated power corresponding to total order `n`.
-/

namespace DropFormation.Manuscript.S05.WindowReciprocalBounds

open Set Prop01JetIdentities Prop01WeightedEvaluation Prop01WeightedMonomials
  WindowGradedPowers WindowReciprocalJets
open S06.Prop01HolderCalculus (HolderBound)
open scoped BigOperators

private theorem holder_pow {I : Set ℝ} {σ C : ℝ} {f : ℝ → ℝ}
    (hf : HolderBound I σ C C f) (n : ℕ) :
    HolderBound I σ ((2 * C) ^ n) ((2 * C) ^ n) (fun x => f x ^ n) := by
  induction n with
  | zero =>
    simpa only [pow_zero, abs_one] using
      (HolderBound.constant (D := I) (α := σ) (1 : ℝ)).weaken
        (show |(1 : ℝ)| ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
  | succ n ih => simpa only [pow_succ'] using hf.mul_same ih

private theorem min_listSum_le_sum_min (orders : List ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    min (orders.sum : ℝ) κ ≤ (orders.map fun j : ℕ => min (j : ℝ) κ).sum := by
  let weight : Fin orders.length → ℕ := orders.get
  have hTotal : (∑ i : Fin orders.length, (weight i : ℝ)) = (orders.sum : ℝ) := by
    rw [← Nat.cast_sum, ← List.sum_ofFn, show List.ofFn weight = orders from List.ofFn_get _]
  have hTruncated : (∑ i : Fin orders.length, min (weight i : ℝ) κ) =
      (orders.map fun j : ℕ => min (j : ℝ) κ).sum := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map orders (fun j : ℕ => min (j : ℝ) κ))
  simpa only [hTotal, hTruncated] using min_total_le_sum_min Finset.univ weight hκ

private theorem length_le_sum_of_pos (orders : List ℕ) (hpos : ∀ j ∈ orders, 1 ≤ j) :
    orders.length ≤ orders.sum := by
  induction orders with
  | nil => simp
  | cons j orders ih =>
    have hj := hpos j List.mem_cons_self
    have hl := ih (fun k hk => hpos k (List.mem_cons_of_mem j hk))
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem holder_jet_product {I : Set ℝ} {σ u κ C : ℝ} {a : ℕ → ℝ → ℝ}
    (hu : 0 < u) (orders : List ℕ)
    (hJet : ∀ j : ℕ, j ∈ orders → HolderBound I σ (C * u ^ min (j : ℝ) κ)
      (C * u ^ min (j : ℝ) κ) (a j)) :
    HolderBound I σ ((2 * C) ^ orders.length * u ^ (orders.map fun j : ℕ => min (j : ℝ) κ).sum)
      ((2 * C) ^ orders.length * u ^ (orders.map fun j : ℕ => min (j : ℝ) κ).sum)
      (fun x => (orders.map fun j => a j x).prod) := by
  induction orders with
  | nil =>
    change HolderBound I σ ((2 * C) ^ (0 : ℕ) * u ^ (0 : ℝ))
      ((2 * C) ^ (0 : ℕ) * u ^ (0 : ℝ)) (fun _ => 1)
    simpa only [pow_zero, Real.rpow_zero, one_mul] using
      (HolderBound.constant (D := I) (α := σ) (1 : ℝ)).weaken
        (show |(1 : ℝ)| ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
  | cons j orders ih =>
    have hTail := ih (fun k hk => hJet k (List.mem_cons_of_mem j hk))
    have hProd := (hJet j List.mem_cons_self).mul_same hTail
    have hCoeff : 2 * (C * u ^ min (j : ℝ) κ) *
          ((2 * C) ^ orders.length * u ^ (orders.map fun k : ℕ => min (k : ℝ) κ).sum) =
        (2 * C) ^ (orders.length + 1) *
          u ^ (min (j : ℝ) κ + (orders.map fun k : ℕ => min (k : ℝ) κ).sum) := by
      rw [pow_succ', Real.rpow_add hu]
      ring
    rw [hCoeff] at hProd
    simpa only [List.length_cons, List.map_cons, List.sum_cons, List.prod_cons] using hProd

private theorem holder_evaluate {I : Set ℝ} {σ M : ℝ} {θ q : ℝ → ℝ} {a : ℕ → ℝ → ℝ}
    (p : Expansion) (hTerm : ∀ t ∈ p,
      HolderBound I σ (|(t.coeff : ℝ)| * M) (|(t.coeff : ℝ)| * M)
        (fun x => t.eval (θ x) (q x) (fun j => a j x))) :
    HolderBound I σ (coefficientMass p * M) (coefficientMass p * M)
      (fun x => evaluate (θ x) (q x) (fun j => a j x) p) := by
  induction p with
  | nil =>
    simpa only [coefficientMass, evaluate, List.map_nil, List.sum_nil, zero_mul, abs_zero] using
      HolderBound.constant (D := I) (α := σ) (0 : ℝ)
  | cons t p ih =>
    have hTail := ih (fun s hs => hTerm s (List.mem_cons_of_mem t hs))
    change HolderBound I σ ((|(t.coeff : ℝ)| + coefficientMass p) * M)
      ((|(t.coeff : ℝ)| + coefficientMass p) * M)
      (fun x => t.eval (θ x) (q x) (fun j => a j x) + evaluate (θ x) (q x) (fun j => a j x) p)
    rw [add_mul]
    exact (hTerm t List.mem_cons_self).add_same hTail

/-- Reciprocal jets through order eight share a constant depending only on
the radius bound and the constants in the ordinary jet estimates. -/
theorem exists_holderBound_iteratedDeriv_inv (H A : ℝ) (hH : 1 ≤ H) (hA : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {I : Set ℝ} {σ κ u : ℝ} {b : ℝ → ℝ},
      0 ≤ κ → 0 < u → u ≤ 1 → ContDiff ℝ 8 b → (∀ x, b x ≠ 0) →
      (∀ x ∈ I, (1 / 2 : ℝ) ≤ b x) → HolderBound I σ H H b →
      (∀ j : ℕ, 1 ≤ j → j ≤ 8 → HolderBound I σ (A * u ^ min (j : ℝ) κ)
        (A * u ^ min (j : ℝ) κ) (iteratedDeriv j b)) →
      ∀ n : ℕ, n ≤ 8 → HolderBound I σ (C * u ^ min (n : ℝ) κ) (C * u ^ min (n : ℝ) κ)
        (iteratedDeriv n (fun x => (b x)⁻¹)) := by
  let B := 4 * H
  let J := 2 * (2 * H) ^ (8 : ℕ) * A
  let P := 2 * (2 * B) * (2 * J) ^ (8 : ℕ)
  let Q := 1 + ∑ k ∈ Finset.range 9, |coefficientMass (reciprocalExpansion k)|
  let C := 2 * (2 * B) ^ (8 : ℕ) * (Q * P)
  have hB : 1 ≤ B := by dsimp only [B]; linarith
  have h2H : 1 ≤ 2 * H := by linarith
  have h2B : 1 ≤ 2 * B := by linarith
  have hJ : 1 ≤ J := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h2H)) hA
  have h2J : 1 ≤ 2 * J := by linarith
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) h2B) (one_le_pow₀ h2J)
  have hQ : 1 ≤ Q := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨C, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h2B))
    (one_le_mul_of_one_le_of_one_le hQ hP), ?_⟩
  intro I σ κ u b hκ hu huOne hb hpos hlo hRadius hJets n hn
  have hInv : HolderBound I σ B B (fun x => (b x)⁻¹) := by
    apply (hRadius.inv_pos (by norm_num : (0 : ℝ) < 1 / 2) hlo).weaken
    · have h2 : (2 : ℝ) ≤ B := by dsimp only [B]; linarith
      simpa only [one_div, inv_inv] using h2
    · exact (show H / (1 / 2 : ℝ) ^ 2 = B by dsimp only [B]; ring).le
  have hNormalized (j : ℕ) (hj : 1 ≤ j) (hj8 : j ≤ 8) :
      HolderBound I σ (J * u ^ min (j : ℝ) κ) (J * u ^ min (j : ℝ) κ) (jet b j) := by
    have hRadiusPower := holder_pow hRadius (j - 1)
    have hPower := pow_le_pow_right₀ h2H (show j - 1 ≤ 8 by omega)
    have hMul := (hRadiusPower.weaken hPower hPower).mul_same (hJets j hj hj8)
    change HolderBound I σ (J * u ^ min (j : ℝ) κ) (J * u ^ min (j : ℝ) κ)
      (fun x => b x ^ (j - 1) * iteratedDeriv j b x)
    simpa only [J, mul_assoc] using hMul
  have hTerm (t : Monomial) (ht : t ∈ reciprocalExpansion n) :
      HolderBound I σ (|(t.coeff : ℝ)| * (P * u ^ min (n : ℝ) κ))
        (|(t.coeff : ℝ)| * (P * u ^ min (n : ℝ) κ))
        (fun x => t.eval (forceRatio b 1 x) (inverseSlope b x) (fun j => jet b j x)) := by
    obtain ⟨hnormal, hweight, hforce, hord⟩ := reciprocalExpansion_jet_shape ht
    have hProd := holder_jet_product hu t.jets
      (fun j hj => hNormalized j (hord j hj).1 ((hord j hj).2.trans hn))
    have hLen : t.jets.length ≤ 8 :=
      ((length_le_sum_of_pos t.jets fun j hj => (hord j hj).1).trans_eq hweight).trans hn
    have hExponent := min_listSum_le_sum_min t.jets hκ
    rw [hweight] at hExponent
    have hProdBound : (2 * J) ^ t.jets.length * u ^ (t.jets.map fun j : ℕ => min (j : ℝ) κ).sum ≤
        (2 * J) ^ (8 : ℕ) * u ^ min (n : ℝ) κ :=
      mul_le_mul (pow_le_pow_right₀ h2J hLen) (Real.rpow_le_rpow_of_exponent_ge hu huOne hExponent)
        (Real.rpow_nonneg hu.le _) (pow_nonneg (zero_le_one.trans h2J) _)
    have hForceBound : (2 * B) ^ t.forcePower ≤ 2 * B := by
      simpa only [pow_one] using pow_le_pow_right₀ h2B hforce
    have hMul := ((holder_pow hInv t.forcePower).weaken hForceBound hForceBound).mul_same
      (hProd.weaken hProdBound hProdBound)
    have hMonomial := hMul.scale (t.coeff : ℝ)
    rw [show 2 * (2 * B) * ((2 * J) ^ (8 : ℕ) * u ^ min (n : ℝ) κ) =
      P * u ^ min (n : ℝ) κ by simp only [P, mul_assoc]] at hMonomial
    refine hMonomial.congr ?_
    intro x _
    simp only [Monomial.eval, forceRatio, one_div, hnormal, pow_zero, one_mul]
  have hEval := holder_evaluate (θ := forceRatio b 1) (q := inverseSlope b) (a := jet b)
    (reciprocalExpansion n) hTerm
  have hMass : coefficientMass (reciprocalExpansion n) ≤ Q := by
    have hSum : |coefficientMass (reciprocalExpansion n)| ≤
        ∑ k ∈ Finset.range 9, |coefficientMass (reciprocalExpansion k)| :=
      Finset.single_le_sum (f := fun k => |coefficientMass (reciprocalExpansion k)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : n < 9))
    exact (le_abs_self _).trans (hSum.trans (le_add_of_nonneg_left zero_le_one))
  have hEvalBound : coefficientMass (reciprocalExpansion n) * (P * u ^ min (n : ℝ) κ) ≤
      Q * (P * u ^ min (n : ℝ) κ) :=
    mul_le_mul_of_nonneg_right hMass (mul_nonneg (zero_le_one.trans hP) (Real.rpow_nonneg hu.le _))
  have hPow := pow_le_pow_right₀ h2B hn
  have hMul := ((holder_pow hInv n).weaken hPow hPow).mul_same (hEval.weaken hEvalBound hEvalBound)
  have hCoeff : 2 * (2 * B) ^ (8 : ℕ) * (Q * (P * u ^ min (n : ℝ) κ)) =
      C * u ^ min (n : ℝ) κ := by simp only [C, mul_assoc]
  rw [hCoeff] at hMul
  have hreg : (max 2 n : ℕ) ≤ 8 := by omega
  refine hMul.congr ?_
  intro x _
  change (b x)⁻¹ ^ n * physicalEval b 1 (reciprocalExpansion n) x =
    iteratedDeriv n (fun y => (b y)⁻¹) x
  exact (iteratedDeriv_inv_eq n (hb.of_le (by exact_mod_cast hreg)) hpos x).symm

end DropFormation.Manuscript.S05.WindowReciprocalBounds
