import DropFormation.Manuscript.AppC.Prop01RemoteShapeEstimate

/-!
# Uniform constants for the remote shape estimate

The inverse perturbation radius is a fixed power of the window width.
The order range in Proposition C.1 bounds the polynomial growth and gives
one exponential rate for every derivative in that range.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Prop01RemoteShapePolynomial

open scoped BigOperators
open Prop01Perturbation Prop01RemoteShapeEstimate

/-- The worst inverse-radius power through derivative order `k + 2`. -/
noncomputable def remoteWidthExponent (k : ℕ) : ℝ := (3 / 2 : ℝ) * ((k + 2 : ℕ) : ℝ)

private noncomputable def radiusCoefficient (c₀ : ℝ) (m : ℕ) : ℝ :=
  (2 : ℝ) ^ m * (4 * (m : ℝ) / c₀) ^ m

/-- A uniform polynomial bound for the coefficient from the optimized cube. -/
theorem exists_remoteShapeConstant_le_polynomial (k : ℕ) {c₀ C p : ℝ}
    (hc₀ : 0 < c₀) (hC : 0 ≤ C) :
    ∃ C' > 0, ∀ {M B D : ℝ} {m : ℕ}, 1 ≤ M → m ≤ k + 2 →
      B ≤ C * (1 + M) ^ p → D ≤ C * (1 + M) ^ p →
      remoteShapeConstant (perturbationRadius c₀ M) B D m ≤
        C' * (1 + M) ^ (p + remoteWidthExponent k) := by
  let S := ∑ j ∈ Finset.range (k + 3), radiusCoefficient c₀ j
  have hcoef (j : ℕ) : 0 ≤ radiusCoefficient c₀ j := by
    unfold radiusCoefficient
    positivity
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => hcoef j
  refine ⟨1 + C * S + C * (c₀ / 4), by positivity, fun {M B D m} hM hm hB hD => ?_⟩
  let A := 1 + M
  have hA₁ : 1 ≤ A := by dsimp [A]; linarith
  have hA : 0 < A := zero_lt_one.trans_le hA₁
  have ha : radiusCoefficient c₀ m ≤ S := by
    apply Finset.single_le_sum (fun j _ => hcoef j)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
  have hR : 0 < perturbationRadius c₀ M := mul_pos hc₀ (Real.rpow_pos_of_pos hA _)
  have hRle : perturbationRadius c₀ M ≤ c₀ := by
    have h := Real.rpow_le_rpow_of_exponent_le hA₁ (by norm_num : -(3 / 2 : ℝ) ≤ 0)
    rw [Real.rpow_zero] at h
    exact mul_le_of_le_one_right hc₀.le h
  have hpowers : (4 * (m : ℝ) / perturbationRadius c₀ M) ^ m =
      (4 * (m : ℝ) / c₀) ^ m * A ^ ((3 / 2 : ℝ) * (m : ℝ)) := by
    have hquot : 4 * (m : ℝ) / perturbationRadius c₀ M =
        (4 * (m : ℝ) / c₀) * A ^ (3 / 2 : ℝ) := by
      change 4 * (m : ℝ) / (c₀ * A ^ (-(3 / 2) : ℝ)) = _
      rw [Real.rpow_neg hA.le]
      field_simp [hc₀.ne', (Real.rpow_pos_of_pos hA (3 / 2 : ℝ)).ne']
    rw [hquot, mul_pow, Real.rpow_mul_natCast hA.le]
  have he : (3 / 2 : ℝ) * (m : ℝ) ≤ remoteWidthExponent k := by
    have hm' : (m : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_left hm' (by norm_num)
  have hTarget : 0 ≤ A ^ (p + remoteWidthExponent k) := Real.rpow_nonneg hA.le _
  have hFirst : (2 : ℝ) ^ m * B * (4 * (m : ℝ) / perturbationRadius c₀ M) ^ m ≤
      (C * S) * A ^ (p + remoteWidthExponent k) := by
    calc
      _ ≤ (2 : ℝ) ^ m * (C * A ^ p) * (4 * (m : ℝ) / perturbationRadius c₀ M) ^ m := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by positivity))
          (pow_nonneg (div_nonneg (by positivity) hR.le) _)
      _ = (C * radiusCoefficient c₀ m) * A ^ (p + (3 / 2 : ℝ) * (m : ℝ)) := by
        rw [hpowers, Real.rpow_add hA, radiusCoefficient]
        ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left ha hC)
        (Real.rpow_le_rpow_of_exponent_le hA₁ (add_le_add le_rfl he))
        (Real.rpow_nonneg hA.le _) (mul_nonneg hC hS)
  have hexponent : 0 ≤ remoteWidthExponent k := by unfold remoteWidthExponent; positivity
  have hSecond : D * (perturbationRadius c₀ M / 4) ≤
      (C * (c₀ / 4)) * A ^ (p + remoteWidthExponent k) := by
    calc
      _ ≤ (C * A ^ p) * (perturbationRadius c₀ M / 4) :=
        mul_le_mul_of_nonneg_right hD (div_nonneg hR.le (by norm_num))
      _ ≤ (C * A ^ p) * (c₀ / 4) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hRle (by norm_num))
          (mul_nonneg hC (Real.rpow_nonneg hA.le _))
      _ = (C * (c₀ / 4)) * A ^ p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hA₁ (le_add_of_nonneg_right hexponent))
        (mul_nonneg hC (by positivity))
  calc
    remoteShapeConstant (perturbationRadius c₀ M) B D m ≤
        (C * S) * A ^ (p + remoteWidthExponent k) +
          (C * (c₀ / 4)) * A ^ (p + remoteWidthExponent k) := add_le_add hFirst hSecond
    _ = (C * S + C * (c₀ / 4)) * A ^ (p + remoteWidthExponent k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hTarget

/-- All permitted derivative orders admit the common positive decay rate
`c / (k + 3)`. -/
theorem remoteShape_exp_le {k m : ℕ} (hm : m ≤ k + 2) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.exp (-c * d / ((m : ℝ) + 1)) ≤ Real.exp (-(c / ((k : ℝ) + 3)) * d) := by
  have hden : (m : ℝ) + 1 ≤ (k : ℝ) + 3 := by
    have hm' : (m : ℝ) ≤ ((k : ℝ) + 2) := by exact_mod_cast hm
    linarith
  apply Real.exp_le_exp.mpr
  rw [show -(c / ((k : ℝ) + 3)) * d = -c * d / ((k : ℝ) + 3) by ring]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    (mul_le_mul_of_nonpos_left hden (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hd))

end DropFormation.Manuscript.AppC.Prop01RemoteShapePolynomial
