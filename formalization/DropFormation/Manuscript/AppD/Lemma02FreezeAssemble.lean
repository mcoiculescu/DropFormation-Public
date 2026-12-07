import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Assembling the two-point bound in Lemma D.2

The lower partitions, the variation of the derivative, and the kernel tail
are controlled in first derivative. The closure localization and the exterior
top derivative contribute Hölder errors. This module combines those bounds.
-/

namespace DropFormation.Manuscript.AppD.Lemma02FreezeAssemble

open Set

/-- The logarithmic choice of the frame radius gives the ten powers of `u` used for both tails. -/
theorem exp_window_le_tenth_power {u M M₂ c : ℝ}
    (hu : 0 < u) (hu₁ : u ≤ 1) (hc : 0 ≤ c)
    (hM : M₂ * Real.log (1 / u) ≤ M) (hM₂ : 10 ≤ c * M₂) :
    Real.exp (-c * M) ≤ u ^ (10 : ℕ) := by
  have hLog : 0 ≤ Real.log (1 / u) := Real.log_nonneg ((le_div_iff₀ hu).mpr (by simpa using hu₁))
  have hMain : 10 * Real.log (1 / u) ≤ c * M := by
    calc
      _ ≤ (c * M₂) * Real.log (1 / u) := mul_le_mul_of_nonneg_right hM₂ hLog
      _ = c * (M₂ * Real.log (1 / u)) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hM hc
  calc
    _ ≤ Real.exp (-(10 * Real.log (1 / u))) := by
      apply Real.exp_le_exp.mpr
      linarith only [hMain, show -c * M = -(c * M) by ring]
    _ = _ := by
      rw [one_div, Real.log_inv, mul_neg, neg_neg, ← Real.rpow_natCast,
        Real.rpow_def_of_pos hu]
      congr 1
      ring

/-- Unpacking the bound on `s_{κ,10}` gives the capped weight of the homogeneous jet. -/
theorem jet_le_of_gradedSize {a W κ : ℝ} {j : ℕ} (hj : 1 ≤ j) (hκ : 0 < κ)
    (hJet : |a| ^ (1 / min (j : ℝ) κ) ≤ W) :
    |a| ≤ W ^ min (j : ℝ) κ := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hp : 0 < min (j : ℝ) κ := lt_min hj' hκ
  have hNonneg : 0 ≤ |a| ^ (1 / min (j : ℝ) κ) := Real.rpow_nonneg (abs_nonneg a) _
  have h := Real.rpow_le_rpow hNonneg hJet hp.le
  rwa [one_div, Real.rpow_inv_rpow (abs_nonneg a) hp.ne'] at h

/-- On the positive radius band, differentiating in the frame loses at most `2^(j-1)` from
the homogeneous jet estimate. -/
theorem frameDerivative_le_of_homogeneousJet {h d A : ℝ} {j : ℕ}
    (hHeight : (1 / 2 : ℝ) ≤ h) (hJet : |h ^ (j - 1) * d| ≤ A) :
    |d| ≤ (2 : ℝ) ^ (j - 1) * A := by
  have hh : 0 ≤ h := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hHeight
  have hp : 0 < (1 / 2 : ℝ) ^ (j - 1) := pow_pos (by norm_num) _
  rw [abs_mul, abs_of_nonneg (pow_nonneg hh _)] at hJet
  have hPower := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hHeight (j - 1)
  have hBound := (mul_le_mul_of_nonneg_right hPower (abs_nonneg d)).trans hJet
  calc
    _ ≤ A / (1 / 2 : ℝ) ^ (j - 1) := (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hBound)
    _ = _ := by rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]

private theorem increment_le_of_deriv_le {f f' : ℝ → ℝ} {τ D : ℝ}
    (hf : ∀ x ∈ uIcc 0 τ, HasDerivAt f (f' x) x)
    (hD : ∀ x ∈ uIcc 0 τ, |f' x| ≤ D) :
    |f 0 - f τ| ≤ D * |τ| := by
  have h := (convex_uIcc (𝕜 := ℝ) 0 τ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hf x hx).hasDerivWithinAt) (fun x hx => by
      simpa only [Real.norm_eq_abs] using hD x hx) right_mem_uIcc left_mem_uIcc
  simpa only [Real.norm_eq_abs, zero_sub, abs_neg] using h

/-- On either side of the first label, a derivative bound and a supremum bound imply the Hölder
bound on the increment at that label. -/
theorem holderIncrement_of_sup_deriv {f f' : ℝ → ℝ} {τ A α : ℝ}
    (hA : 0 ≤ A) (hα : α ∈ Icc (0 : ℝ) 1)
    (hf : ∀ x ∈ uIcc 0 τ, HasDerivAt f (f' x) x)
    (hD : ∀ x ∈ uIcc 0 τ, |f' x| ≤ A)
    (hMax : ∀ x ∈ uIcc 0 τ, |f x| ≤ A) :
    |f 0 - f τ| ≤ (2 * A) * |τ| ^ α := by
  rcases le_total |τ| 1 with hτ | hτ
  · have hPower := Real.self_le_rpow_of_le_one (abs_nonneg τ) hτ hα.2
    calc
      _ ≤ A * |τ| := increment_le_of_deriv_le hf hD
      _ ≤ A * |τ| ^ α := mul_le_mul_of_nonneg_left hPower hA
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg τ) α)
  · have hPower := Real.one_le_rpow hτ hα.1
    calc
      _ ≤ |f 0| + |f τ| := abs_sub _ _
      _ ≤ 2 * A := by linarith only [hMax 0 left_mem_uIcc, hMax τ right_mem_uIcc]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hPower

/-- Multiplying a localized Hölder remainder by a bounded coefficient with bounded derivative
preserves its order at the two labels. -/
theorem holderIncrement_mul {f g f' : ℝ → ℝ} {τ A B α : ℝ} (hA : 0 ≤ A)
    (hα : α ∈ Icc (0 : ℝ) 1)
    (hf : ∀ x ∈ uIcc 0 τ, HasDerivAt f (f' x) x)
    (hD : ∀ x ∈ uIcc 0 τ, |f' x| ≤ A)
    (hMax : ∀ x ∈ uIcc 0 τ, |f x| ≤ A) (hg : |g τ| ≤ B)
    (hHolder : |g 0 - g τ| ≤ B * |τ| ^ α) :
    |f 0 * g 0 - f τ * g τ| ≤ 3 * A * B * |τ| ^ α := by
  rw [show f 0 * g 0 - f τ * g τ = f 0 * (g 0 - g τ) + (f 0 - f τ) * g τ by ring]
  calc
    _ ≤ |f 0| * |g 0 - g τ| + |f 0 - f τ| * |g τ| := by
      simpa only [abs_mul] using abs_add_le (f 0 * (g 0 - g τ)) ((f 0 - f τ) * g τ)
    _ ≤ A * (B * |τ| ^ α) + ((2 * A) * |τ| ^ α) * B :=
      add_le_add (mul_le_mul (hMax 0 left_mem_uIcc) hHolder (abs_nonneg _) hA)
        (mul_le_mul (holderIncrement_of_sup_deriv hA hα hf hD hMax) hg (abs_nonneg _) (by positivity))
    _ = _ := by ring

/-- The localization error, lower partitions, exterior top direction, variation from the
cylinder, and omitted tail sum to the full frozen residual. -/
theorem freeze_remainder_identity {Be BG DGfull DGnear DGfar Pa PaNear PaFar : ℝ}
    (hD : DGfull = DGnear + DGfar) (hP : Pa = PaNear + PaFar) :
    Be - Pa = (Be - BG) + (BG - DGfull) + DGfar + (DGnear - PaNear) - PaFar := by
  rw [hD, hP]
  ring

/-- The individual D.2 remainders give the increment estimate with the original powers of `u`. -/
theorem twoPointFreezeBound {Be Pa loc lower top variation tail : ℝ → ℝ}
    {lower' variation' tail' : ℝ → ℝ} {τ u P A α : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hP : 1 ≤ P) (hA : 0 ≤ A)
    (hId : ∀ x ∈ uIcc 0 τ, Be x - Pa x = loc x + lower x + top x + variation x - tail x)
    (hLoc : |loc 0 - loc τ| ≤ A * u ^ (7 : ℕ) * |τ| ^ α)
    (hTop : |top 0 - top τ| ≤ A * u ^ (8 : ℕ) * |τ| ^ α)
    (hLower : ∀ x ∈ uIcc 0 τ, HasDerivAt lower (lower' x) x)
    (hVar : ∀ x ∈ uIcc 0 τ, HasDerivAt variation (variation' x) x)
    (hTail : ∀ x ∈ uIcc 0 τ, HasDerivAt tail (tail' x) x)
    (hLower' : ∀ x ∈ uIcc 0 τ, |lower' x| ≤ A * P * u ^ (5 : ℕ))
    (hVar' : ∀ x ∈ uIcc 0 τ, |variation' x| ≤ A * P * u ^ (5 : ℕ))
    (hTail' : ∀ x ∈ uIcc 0 τ, |tail' x| ≤ A * u ^ (8 : ℕ)) :
    |(Be 0 - Be τ) - (Pa 0 - Pa τ)| ≤
      (3 * A) * (P * u ^ (5 : ℕ) * |τ| + u ^ (7 : ℕ) * |τ| ^ α) := by
  have hIncLower := increment_le_of_deriv_le hLower hLower'
  have hIncVar := increment_le_of_deriv_le hVar hVar'
  have hIncTail := increment_le_of_deriv_le hTail hTail'
  have hU₇ : u ^ (8 : ℕ) ≤ u ^ (7 : ℕ) := pow_le_pow_of_le_one hu.1 hu.2 (by norm_num)
  have hU₅ : u ^ (8 : ℕ) ≤ u ^ (5 : ℕ) := pow_le_pow_of_le_one hu.1 hu.2 (by norm_num)
  have hTop' := hTop.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU₇ hA)
    (Real.rpow_nonneg (abs_nonneg τ) α))
  have hTail₅ : A * u ^ (8 : ℕ) ≤ A * P * u ^ (5 : ℕ) :=
    (mul_le_mul_of_nonneg_left hU₅ hA).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hA hP) (pow_nonneg hu.1 _))
  have hTail'' := hIncTail.trans (mul_le_mul_of_nonneg_right hTail₅ (abs_nonneg τ))
  rw [show (Be 0 - Be τ) - (Pa 0 - Pa τ) = (Be 0 - Pa 0) - (Be τ - Pa τ) by ring,
    hId 0 left_mem_uIcc, hId τ right_mem_uIcc]
  rw [show loc 0 + lower 0 + top 0 + variation 0 - tail 0 -
        (loc τ + lower τ + top τ + variation τ - tail τ) =
      (loc 0 - loc τ) + (lower 0 - lower τ) + (top 0 - top τ) +
        (variation 0 - variation τ) - (tail 0 - tail τ) by ring]
  refine (abs_sub _ _).trans ?_
  calc
    _ ≤ |loc 0 - loc τ| + |lower 0 - lower τ| + |top 0 - top τ| +
        |variation 0 - variation τ| + |tail 0 - tail τ| := by
      refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ le_rfl)) le_rfl
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by linarith only [hLoc, hTop', hIncLower, hIncVar, hTail'',
      mul_nonneg (mul_nonneg hA (pow_nonneg hu.1 7)) (Real.rpow_nonneg (abs_nonneg τ) α)]

end DropFormation.Manuscript.AppD.Lemma02FreezeAssemble
