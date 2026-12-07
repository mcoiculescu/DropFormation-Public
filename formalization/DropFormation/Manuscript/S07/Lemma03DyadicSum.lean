import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scalar dyadic summation and interpolation

The geometric split at the dyadic scale of a spatial increment gives the
Hölder exponent. Interpolation follows from the geometric mean of the two
pointwise scaled bounds.
-/

open scoped BigOperators

namespace DropFormation.Manuscript.S07.Lemma03DyadicSum

/-- Summing the dyadic increment bound preserves the fractional Hölder exponent. -/
theorem tsum_dyadic_min_le_rpow {α d : ℝ} (hα : 0 < α) (hα₁ : α < 1) (hd : 0 ≤ d) :
    (∑' n : ℕ, ((2 : ℝ) ^ (-α)) ^ n * min 1 ((2 : ℝ) ^ n * d)) ≤
      (((2 : ℝ) ^ (1 - α)) / ((2 : ℝ) ^ (1 - α) - 1) +
        (1 - (2 : ℝ) ^ (-α))⁻¹) * d ^ α := by
  by_cases hd₀ : d = 0
  · subst d
    simp only [mul_zero, min_eq_right (zero_le_one : (0 : ℝ) ≤ 1),
      Real.zero_rpow hα.ne', tsum_zero, le_refl]
  have hdp : 0 < d := lt_of_le_of_ne hd (fun he => hd₀ he.symm)
  let q : ℝ := (2 : ℝ) ^ (-α)
  let r : ℝ := (2 : ℝ) ^ (1 - α)
  let f : ℕ → ℝ := fun n => q ^ n * min 1 ((2 : ℝ) ^ n * d)
  change (∑' n : ℕ, f n) ≤ (r / (r - 1) + (1 - q)⁻¹) * d ^ α
  have htwo : (0 : ℝ) < 2 := by norm_num
  have htwo₁ : (1 : ℝ) < 2 := by norm_num
  have hq₀ : 0 < q := Real.rpow_pos_of_pos htwo _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg htwo₁ (neg_neg_of_pos hα)
  have hr₁ : 1 < r := Real.one_lt_rpow htwo₁ (sub_pos.mpr hα₁)
  have hr₀ : 0 < r := zero_lt_one.trans hr₁
  have hratio : 0 ≤ r / (r - 1) := div_nonneg hr₀.le (sub_pos.mpr hr₁).le
  have hqden : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hq₁).le
  have hgeom : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_lt_one hq₀.le hq₁
  have hle (n : ℕ) : f n ≤ q ^ n := by
    calc
      f n ≤ q ^ n * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (pow_nonneg hq₀.le n)
      _ = q ^ n := mul_one _
  have hsum : Summable f :=
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (pow_nonneg hq₀.le n)
        (le_min zero_le_one (mul_nonneg (pow_nonneg htwo.le n) hd)))
      hle hgeom
  by_cases hd₁ : d ≤ 1
  · obtain ⟨N, hN, hN'⟩ := exists_nat_pow_near (one_le_inv_iff₀.mpr ⟨hdp, hd₁⟩) htwo₁
    have hrq : r = 2 * q := by
      dsimp only [r, q]
      rw [sub_eq_add_neg, Real.rpow_add htwo, Real.rpow_one]
    have hdpow (n : ℕ) (s : ℝ) : ((2 : ℝ) ^ s) ^ n = ((2 : ℝ) ^ n) ^ s := by
      rw [← Real.rpow_mul_natCast htwo.le, mul_comm, Real.rpow_natCast_mul htwo.le]
    have hdα : d * (d⁻¹) ^ (1 - α) = d ^ α := by
      calc
        d * (d⁻¹) ^ (1 - α) = d ^ (1 : ℝ) * d ^ (-(1 - α)) := by
          rw [Real.rpow_one, Real.rpow_neg_eq_inv_rpow]
        _ = d ^ α := by
          rw [← Real.rpow_add hdp]
          congr 1
          ring
    have hNpow : r ^ N ≤ (d⁻¹) ^ (1 - α) := by
      dsimp only [r]
      rw [hdpow]
      exact Real.rpow_le_rpow (pow_nonneg htwo.le N) hN (sub_nonneg.mpr hα₁.le)
    have hprefix :
        (∑ n ∈ Finset.range (N + 1), f n) ≤ r / (r - 1) * d ^ α := by
      calc
        (∑ n ∈ Finset.range (N + 1), f n) ≤ ∑ n ∈ Finset.range (N + 1), r ^ n * d := by
          refine Finset.sum_le_sum fun n _ => ?_
          calc
            f n ≤ q ^ n * ((2 : ℝ) ^ n * d) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (pow_nonneg hq₀.le n)
            _ = r ^ n * d := by rw [hrq, mul_pow]; ring
        _ = ((r ^ (N + 1) - 1) / (r - 1)) * d := by
          rw [← Finset.sum_mul, geom_sum_eq hr₁.ne']
        _ ≤ (r ^ (N + 1) / (r - 1)) * d :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (sub_pos.mpr hr₁).le) hd
        _ = (r / (r - 1)) * (d * r ^ N) := by
          simp only [pow_succ, div_eq_mul_inv]
          ring
        _ ≤ (r / (r - 1)) * (d * (d⁻¹) ^ (1 - α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNpow hd) hratio
        _ = _ := by rw [hdα]
    have hNinv : ((2 : ℝ) ^ (N + 1))⁻¹ < d := by
      simpa only [inv_inv] using
        (inv_lt_inv₀ (pow_pos htwo (N + 1)) (inv_pos.mpr hdp)).2 hN'
    have hqN : q ^ (N + 1) ≤ d ^ α := by
      dsimp only [q]
      rw [hdpow, Real.rpow_neg_eq_inv_rpow]
      exact Real.rpow_le_rpow (inv_nonneg.mpr (pow_nonneg htwo.le _)) hNinv.le hα.le
    have htail :
        (∑' n : ℕ, f (n + (N + 1))) ≤ (1 - q)⁻¹ * d ^ α := by
      have htailf := (summable_nat_add_iff (N + 1)).2 hsum
      have htailq := (summable_nat_add_iff (N + 1)).2 hgeom
      calc
        (∑' n : ℕ, f (n + (N + 1))) ≤ ∑' n : ℕ, q ^ (n + (N + 1)) :=
          htailf.tsum_le_tsum (fun n => hle (n + (N + 1))) htailq
        _ = (1 - q)⁻¹ * q ^ (N + 1) := by
          simp only [pow_add, tsum_mul_right, tsum_geometric_of_lt_one hq₀.le hq₁]
        _ ≤ _ := mul_le_mul_of_nonneg_left hqN hqden
    calc
      (∑' n : ℕ, f n) =
          (∑ n ∈ Finset.range (N + 1), f n) + (∑' n : ℕ, f (n + (N + 1))) :=
        (hsum.sum_add_tsum_nat_add (N + 1)).symm
      _ ≤ (r / (r - 1)) * d ^ α + (1 - q)⁻¹ * d ^ α := add_le_add hprefix htail
      _ = _ := (add_mul _ _ _).symm
  · have hdα : 1 ≤ d ^ α := Real.one_le_rpow (le_of_lt (lt_of_not_ge hd₁)) hα.le
    have hconst : 0 ≤ r / (r - 1) + (1 - q)⁻¹ := add_nonneg hratio hqden
    calc
      (∑' n : ℕ, f n) ≤ ∑' n : ℕ, q ^ n := hsum.tsum_le_tsum hle hgeom
      _ = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq₀.le hq₁
      _ ≤ r / (r - 1) + (1 - q)⁻¹ := le_add_of_nonneg_left hratio
      _ ≤ _ := le_mul_of_one_le_right hconst hdα

/-- Interpolation of two scaled pointwise block estimates. -/
theorem weighted_block_le_geometric {N d s₀ s₁ θ C₀ C₁ : ℝ} (hN : 0 < N) (hd : 0 ≤ d)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (h₀ : N ^ s₀ * d ≤ C₀) (h₁ : N ^ s₁ * d ≤ C₁) :
    N ^ ((1 - θ) * s₀ + θ * s₁) * d ≤ C₀ ^ (1 - θ) * C₁ ^ θ := by
  have hC₀ : 0 ≤ C₀ := (mul_nonneg (Real.rpow_nonneg hN.le _) hd).trans h₀
  have hC₁ : 0 ≤ C₁ := (mul_nonneg (Real.rpow_nonneg hN.le _) hd).trans h₁
  by_cases hzero : d = 0
  · rw [hzero, mul_zero]
    exact mul_nonneg (Real.rpow_nonneg hC₀ _) (Real.rpow_nonneg hC₁ _)
  have hdp : 0 < d := lt_of_le_of_ne hd (fun he => hzero he.symm)
  have hscale₀ : N ^ ((1 - θ) * s₀) = (N ^ s₀) ^ (1 - θ) := by
    rw [mul_comm, Real.rpow_mul hN.le]
  have hscale₁ : N ^ (θ * s₁) = (N ^ s₁) ^ θ := by
    rw [mul_comm, Real.rpow_mul hN.le]
  have hmix : d ^ (1 - θ) * d ^ θ = d := by
    rw [← Real.rpow_add hdp, sub_add_cancel, Real.rpow_one]
  have hfactor : (N ^ s₀ * d) ^ (1 - θ) * (N ^ s₁ * d) ^ θ =
      ((N ^ s₀) ^ (1 - θ) * (N ^ s₁) ^ θ) * (d ^ (1 - θ) * d ^ θ) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hN.le _) hd,
      Real.mul_rpow (Real.rpow_nonneg hN.le _) hd]
    ac_rfl
  calc
    _ = (N ^ s₀ * d) ^ (1 - θ) * (N ^ s₁ * d) ^ θ := by
      rw [hfactor, hmix, Real.rpow_add hN, hscale₀, hscale₁]
    _ ≤ _ := mul_le_mul
      (Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hN.le _) hd) h₀ (sub_nonneg.mpr hθ₁.le))
      (Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hN.le _) hd) h₁ hθ₀.le)
      (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hN.le _) hd) _)
      (Real.rpow_nonneg hC₀ _)

end DropFormation.Manuscript.S07.Lemma03DyadicSum
