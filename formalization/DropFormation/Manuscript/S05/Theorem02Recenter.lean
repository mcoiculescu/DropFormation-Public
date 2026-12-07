import DropFormation.Manuscript.AppF.Lemma03
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recentring on a moving-window slice

At each point of a window slice, the radius chart gives the exact affine
change of variable for all spatial derivatives. Unit-chart bounds therefore
control the higher derivatives on the window. For nearby pairs the two
points belong to one unit chart. For farther pairs the supremum bound
controls the Hölder quotient.
-/

namespace DropFormation.Manuscript.S05.Theorem02Recenter

open Set AppF.Lemma03
open scoped ContDiff

/-- The exact rescaling of an ordinary derivative from the chart centred
at a point of the original radius frame. -/
theorem iteratedDeriv_radiusFrame_recenter {h : ℝ → ℝ} {z ρ x y : ℝ} {j : ℕ}
    (hh : ContDiff ℝ j h) (hρ : 0 < ρ) (hx : 0 < radiusFrame h z ρ x)
    (hj : 1 ≤ j) :
    iteratedDeriv j (radiusFrame h z ρ) y =
      (radiusFrame h z ρ x)⁻¹ ^ (j - 1) *
        iteratedDeriv j (radiusFrame h (z + ρ * x) (h (z + ρ * x)))
          ((y - x) / radiusFrame h z ρ x) := by
  let b := radiusFrame h z ρ
  let p := z + ρ * x
  let r := h p
  let s := b x
  let f := radiusFrame h p r
  have hs : 0 < s := hx
  have hrs : r = ρ * s := by
    change r = ρ * (r / ρ)
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hρ.ne']
  have hPoint (t : ℝ) : p + r * (s⁻¹ * (t - x)) = z + ρ * t := by
    rw [hrs]
    change z + ρ * x + ρ * s * (s⁻¹ * (t - x)) = _
    calc
      _ = z + ρ * x + ρ * (s * s⁻¹) * (t - x) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hs.ne']; ring
  have hFrame : b = fun t => s * f (s⁻¹ * (t - x)) := by
    funext t
    change h (z + ρ * t) / ρ = s * (h (p + r * (s⁻¹ * (t - x))) / r)
    rw [hPoint, hrs, ← div_div, mul_div_assoc', mul_div_cancel_left₀ _ hs.ne']
  have hf : ContDiff ℝ j f := by
    change ContDiff ℝ j (fun t : ℝ => h (p + r * t) / r)
    exact (hh.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const r
  have hDeriv : iteratedDeriv j b y =
      s * ((s⁻¹) ^ j * iteratedDeriv j f (s⁻¹ * (y - x))) := by
    rw [hFrame, iteratedDeriv_const_mul_field]
    have hShift := congrFun
      (iteratedDeriv_comp_sub_const j (fun t : ℝ => f (s⁻¹ * t)) x) y
    rw [hShift, iteratedDeriv_comp_const_mul hf]
  have hFactor : s * (s⁻¹) ^ j = (s⁻¹) ^ (j - 1) := by
    calc
      _ = s * (s⁻¹) ^ ((j - 1) + 1) := by rw [Nat.sub_add_cancel hj]
      _ = (s * s⁻¹) * (s⁻¹) ^ (j - 1) := by rw [pow_succ]; ring
      _ = _ := by rw [mul_inv_cancel₀ hs.ne', one_mul]
  change iteratedDeriv j b y = s⁻¹ ^ (j - 1) * iteratedDeriv j f ((y - x) / s)
  rw [hDeriv, ← mul_assoc, hFactor, div_eq_inv_mul]

/-- Supremum and Hölder bounds through order ten on a whole window slice
from its rescaled unit-chart bounds. The short-pair cutoff is one half in
the coordinates of the original slice. -/
theorem highDerivative_bounds_of_unitCharts {h u : ℝ → ℝ}
    {z ρ M A ε B κ σ : ℝ}
    (hh : ContDiff ℝ 10 h) (hρ : 0 < ρ) (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hScale₀ : 0 ≤ A * ε)
    (hBand : ∀ x ∈ Icc (-M) M, (1 / 2 : ℝ) ≤ radiusFrame h z ρ x ∧
      radiusFrame h z ρ x ≤ 2)
    (hScale : ∀ x ∈ Icc (-M) M, 0 ≤ u (z + ρ * x) ∧ u (z + ρ * x) ≤ A * ε)
    (hUnit : ∀ x ∈ Icc (-M) M, ∀ j : ℕ, 5 ≤ j → j ≤ 10 →
      let f := radiusFrame h (z + ρ * x) (h (z + ρ * x))
      (∀ s ∈ Icc (-1 : ℝ) 1, |iteratedDeriv j f s| ≤ B * u (z + ρ * x) ^ κ) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
        |iteratedDeriv j f s - iteratedDeriv j f t| ≤
          (B * u (z + ρ * x) ^ κ) * |s - t| ^ σ)) :
    ∀ j : ℕ, 5 ≤ j → j ≤ 10 →
      (∀ x ∈ Icc (-M) M, |iteratedDeriv j (radiusFrame h z ρ) x| ≤
        (2 : ℝ) ^ (12 : ℕ) * (B * (A * ε) ^ κ)) ∧
      (∀ x ∈ Icc (-M) M, ∀ y ∈ Icc (-M) M,
        |iteratedDeriv j (radiusFrame h z ρ) x - iteratedDeriv j (radiusFrame h z ρ) y| ≤
          ((2 : ℝ) ^ (12 : ℕ) * (B * (A * ε) ^ κ)) * |x - y| ^ σ) := by
  intro j hj hj₁₀
  let b := radiusFrame h z ρ
  let v := iteratedDeriv j b
  let f (x : ℝ) := radiusFrame h (z + ρ * x) (h (z + ρ * x))
  let K := B * (A * ε) ^ κ
  have hK : 0 ≤ K := mul_nonneg hB (Real.rpow_nonneg hScale₀ _)
  have hC₁ : (512 : ℝ) ≤ (2 : ℝ) ^ (12 : ℕ) := by norm_num
  have hxPos (x : ℝ) (hx : x ∈ Icc (-M) M) : 0 < b x :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hBand x hx).1
  have hxInv (x : ℝ) (hx : x ∈ Icc (-M) M) : (b x)⁻¹ ≤ 2 := by
    have hb : (1 / 2 : ℝ) ≤ b x := (hBand x hx).1
    rw [← one_div, div_le_iff₀ (hxPos x hx)]
    linarith only [hb]
  have hFactor (x : ℝ) (hx : x ∈ Icc (-M) M) :
      0 ≤ (b x)⁻¹ ^ (j - 1) ∧ (b x)⁻¹ ^ (j - 1) ≤ 512 := by
    have hInv₀ : 0 ≤ (b x)⁻¹ := inv_nonneg.mpr (hxPos x hx).le
    refine ⟨pow_nonneg hInv₀ _, ?_⟩
    calc
      _ ≤ (2 : ℝ) ^ (j - 1) := pow_le_pow_left₀ hInv₀ (hxInv x hx) _
      _ ≤ (2 : ℝ) ^ (9 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = _ := by norm_num
  have hLocalCap (x : ℝ) (hx : x ∈ Icc (-M) M) :
      B * u (z + ρ * x) ^ κ ≤ K :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hScale x hx).1 (hScale x hx).2 hκ) hB
  have hhj : ContDiff ℝ j h := hh.of_le (by exact_mod_cast hj₁₀)
  have hRecenter (x : ℝ) (hx : x ∈ Icc (-M) M) (y : ℝ) :
      v y = (b x)⁻¹ ^ (j - 1) * iteratedDeriv j (f x) ((y - x) / b x) :=
    iteratedDeriv_radiusFrame_recenter hhj hρ (hxPos x hx) (by omega)
  have hSup (x : ℝ) (hx : x ∈ Icc (-M) M) : |v x| ≤ 512 * K := by
    rw [hRecenter x hx x, sub_self, zero_div, abs_mul, abs_of_nonneg (hFactor x hx).1]
    have hAtZero : |iteratedDeriv j (f x) 0| ≤ K :=
      ((hUnit x hx j hj hj₁₀).1 0 (by norm_num)).trans (hLocalCap x hx)
    exact mul_le_mul (hFactor x hx).2 hAtZero (abs_nonneg _) (by norm_num)
  constructor
  · intro x hx
    exact (hSup x hx).trans (mul_le_mul_of_nonneg_right hC₁ hK)
  · intro x hx y hy
    change |v x - v y| ≤ ((2 : ℝ) ^ (12 : ℕ) * K) * |x - y| ^ σ
    have hDist : 0 ≤ |x - y| ^ σ := Real.rpow_nonneg (abs_nonneg _) _
    by_cases hNear : |x - y| ≤ 1 / 2
    · let t := (y - x) / b x
      have htBound : |t| ≤ 2 * |x - y| := by
        change |(y - x) / b x| ≤ _
        rw [div_eq_inv_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (hxPos x hx).le),
          abs_sub_comm y x]
        exact mul_le_mul_of_nonneg_right (hxInv x hx) (abs_nonneg _)
      have ht : t ∈ Icc (-1 : ℝ) 1 :=
        abs_le.mp (htBound.trans (by linarith only [hNear]))
      have hTwo : (2 : ℝ) ^ σ ≤ 2 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hσ₁
      have htPow : |(0 : ℝ) - t| ^ σ ≤ 2 * |x - y| ^ σ := by
        rw [zero_sub, abs_neg]
        calc
          _ ≤ (2 * |x - y|) ^ σ := Real.rpow_le_rpow (abs_nonneg _) htBound hσ
          _ = (2 : ℝ) ^ σ * |x - y| ^ σ := Real.mul_rpow (by norm_num) (abs_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_right hTwo hDist
      have hLocalDiff : |iteratedDeriv j (f x) 0 - iteratedDeriv j (f x) t| ≤
          K * (2 * |x - y| ^ σ) := by
        apply ((hUnit x hx j hj hj₁₀).2 0 (by norm_num) t ht).trans
        exact mul_le_mul (hLocalCap x hx) htPow (Real.rpow_nonneg (abs_nonneg _) _) hK
      have hxJet : v x = (b x)⁻¹ ^ (j - 1) * iteratedDeriv j (f x) 0 := by
        simpa only [sub_self, zero_div] using hRecenter x hx x
      rw [hxJet, hRecenter x hx y, ← mul_sub, abs_mul, abs_of_nonneg (hFactor x hx).1]
      change (b x)⁻¹ ^ (j - 1) * |iteratedDeriv j (f x) 0 - iteratedDeriv j (f x) t| ≤ _
      calc
        _ ≤ 512 * (K * (2 * |x - y| ^ σ)) :=
          mul_le_mul (hFactor x hx).2 hLocalDiff (abs_nonneg _) (by norm_num)
        _ = (1024 * K) * |x - y| ^ σ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) hK) hDist
    · have hFar : (1 / 2 : ℝ) ≤ |x - y| := (lt_of_not_ge hNear).le
      have hFarPow : (1 / 2 : ℝ) ≤ |x - y| ^ σ := by
        calc
          _ = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 2 : ℝ) ^ σ :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hσ₁
          _ ≤ _ := Real.rpow_le_rpow (by norm_num) hFar hσ
      calc
        _ ≤ |v x| + |v y| := by simpa only [Real.norm_eq_abs] using norm_sub_le (v x) (v y)
        _ ≤ 512 * K + 512 * K := add_le_add (hSup x hx) (hSup y hy)
        _ = (2048 * K) * (1 / 2) := by ring
        _ ≤ (2048 * K) * |x - y| ^ σ := mul_le_mul_of_nonneg_left hFarPow (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) hK) hDist

end DropFormation.Manuscript.S05.Theorem02Recenter
