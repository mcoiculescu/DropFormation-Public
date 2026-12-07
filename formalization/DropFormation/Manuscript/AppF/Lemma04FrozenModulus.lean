import DropFormation.Manuscript.AppF.Lemma03
import DropFormation.Manuscript.AppF.Lemma04LabelConversion
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp

/-!
# Freezing the fourth label derivative on a short arc

The central twelfth power differs from the variable factor by
`(ρ / h z)^12`. A slope bound and a radius band control the increment of
this ratio in the natural distance on the physical lift.
-/

namespace DropFormation.Manuscript.AppF.Lemma04FrozenModulus

open Set MeasureTheory
open scoped Interval
open Lemma03 (naturalDistance)
open Lemma04LabelConversion (ordinary)

/-- The ratio between central and variable fourth-order label factors. -/
noncomputable def frozenFactor (ρ : ℝ) (h : ℝ → ℝ) (z : ℝ) : ℝ :=
  (ρ / h z) ^ (12 : ℕ)

theorem frozenFourth_eq {h Z S r : ℝ → ℝ} {ρ z : ℝ} (hh : h z ≠ 0)
    (hinv : Z (S z) = z) :
    ρ ^ (12 : ℕ) * iteratedDeriv 4 r (S z) =
      frozenFactor ρ h z * ordinary (h ∘ Z) 4 r (S z) := by
  simp only [frozenFactor, ordinary, Function.comp_apply, hinv, Nat.reduceMul]
  rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hh)]

/-- The exact ratio derivative before conversion to natural arc length. -/
theorem hasDerivAt_frozenFactor {h : ℝ → ℝ} {ρ z : ℝ}
    (hd : DifferentiableAt ℝ h z) (hh : h z ≠ 0) :
    HasDerivAt (frozenFactor ρ h)
      (-(12 * deriv h z / h z) * frozenFactor ρ h z) z := by
  have hq : HasDerivAt (fun y => ρ / h y) (-(ρ * deriv h z) / (h z) ^ 2) z := by
    simpa only [zero_mul, zero_sub] using!
      (hasDerivAt_const z ρ).fun_div hd.hasDerivAt hh
  refine (hq.fun_pow 12).congr_deriv ?_
  norm_num [frozenFactor, div_pow]
  field_simp [hh]

private theorem frozenFactor_nonneg (ρ : ℝ) (h : ℝ → ℝ) (z : ℝ) :
    0 ≤ frozenFactor ρ h z := by
  unfold frozenFactor
  positivity

theorem frozenFactor_le {h : ℝ → ℝ} {ρ z : ℝ} (hρ : 0 < ρ)
    (hLower : ρ / 2 ≤ h z) : frozenFactor ρ h z ≤ (2 : ℝ) ^ (12 : ℕ) := by
  have hh : 0 < h z := (half_pos hρ).trans_le hLower
  unfold frozenFactor
  exact pow_le_pow_left₀ (div_nonneg hρ.le hh.le)
    ((div_le_iff₀ hh).2 (by linarith only [hLower])) _

/-- The radius-normalized separation and the natural distance are comparable
on the actual arc between the two physical points. -/
theorem arc_distance_comparison {h : ℝ → ℝ} {ρ x y : ℝ} (hρ : 0 < ρ)
    (hh : ContinuousOn h [[x,y]])
    (hBand : ∀ z ∈ [[x,y]], ρ / 2 ≤ h z ∧ h z ≤ 2 * ρ) :
    |y - x| / ρ ≤ 2 * naturalDistance h x y ∧
      naturalDistance h x y ≤ 2 * (|y - x| / ρ) := by
  have hp (z : ℝ) (hz : z ∈ [[x,y]]) : 0 < h z :=
    (half_pos hρ).trans_le (hBand z hz).1
  have hInv : ContinuousOn (fun z => (h z)⁻¹) [[x,y]] :=
    hh.inv₀ (fun z hz => (hp z hz).ne')
  have hScaled : ContinuousOn (fun z => (2 * ρ) * (h z)⁻¹) [[x,y]] :=
    continuousOn_const.mul hInv
  have hLower (z : ℝ) (hz : z ∈ Ι x y) :
      ‖(1 : ℝ)‖ ≤ (2 * ρ) * (h z)⁻¹ := by
    have hz' := uIoc_subset_uIcc hz
    rw [Real.norm_eq_abs, abs_one, ← div_eq_mul_inv]
    exact (le_div_iff₀ (hp z hz')).2 (by simpa using (hBand z hz').2)
  have hL := intervalIntegral.norm_integral_le_abs_of_norm_le
    (μ := volume) (a := x) (b := y)
    ((ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ hLower))
    hScaled.intervalIntegrable
  rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul, mul_one,
    intervalIntegral.integral_const_mul, abs_mul,
    abs_of_nonneg (mul_nonneg zero_le_two hρ.le)] at hL
  have hUpper (z : ℝ) (hz : z ∈ Ι x y) :
      ‖(h z)⁻¹‖ ≤ 2 / ρ := by
    have hz' := uIoc_subset_uIcc hz
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hp z hz').le)]
    calc
      _ ≤ (ρ / 2)⁻¹ := inv_anti₀ (half_pos hρ) (hBand z hz').1
      _ = _ := by rw [inv_div]
  have hU := intervalIntegral.norm_integral_le_abs_of_norm_le
    (μ := volume) (a := x) (b := y)
    ((ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ hUpper))
    (continuous_const.intervalIntegrable x y)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul, abs_mul,
    abs_of_nonneg (div_nonneg zero_le_two hρ.le)] at hU
  unfold naturalDistance
  refine ⟨(div_le_iff₀ hρ).2 ?_, hU.trans_eq (by ring)⟩
  rwa [mul_right_comm 2 ρ] at hL

/-- The natural derivative of the ratio costs one slope factor. -/
theorem abs_natural_deriv_frozenFactor_le {h : ℝ → ℝ} {ρ δ z : ℝ} (hρ : 0 < ρ)
    (hLower : ρ / 2 ≤ h z) (hd : DifferentiableAt ℝ h z) (hSlope : |deriv h z| ≤ δ) :
    |h z * deriv (frozenFactor ρ h) z| ≤ 12 * (2 : ℝ) ^ (12 : ℕ) * δ := by
  have hh : 0 < h z := (half_pos hρ).trans_le hLower
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hSlope
  have hDeriv : h z * deriv (frozenFactor ρ h) z =
      -(12 * deriv h z) * frozenFactor ρ h z := by
    rw [(hasDerivAt_frozenFactor (ρ := ρ) hd hh.ne').deriv]
    field_simp [hh.ne']
  rw [hDeriv, abs_mul, abs_neg, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (12 : ℝ)),
    abs_of_nonneg (frozenFactor_nonneg ρ h z)]
  calc
    _ ≤ (12 * δ) * (2 : ℝ) ^ (12 : ℕ) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left hSlope (by norm_num))
        (frozenFactor_le hρ hLower) (frozenFactor_nonneg ρ h z) (by positivity)
    _ = _ := by ring

theorem abs_deriv_frozenFactor_le {h : ℝ → ℝ} {ρ δ z : ℝ} (hρ : 0 < ρ)
    (hLower : ρ / 2 ≤ h z) (hd : DifferentiableAt ℝ h z) (hSlope : |deriv h z| ≤ δ) :
    |deriv (frozenFactor ρ h) z| ≤ 24 * (2 : ℝ) ^ (12 : ℕ) * δ / ρ := by
  have hh : 0 < h z := (half_pos hρ).trans_le hLower
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hSlope
  have hNat := abs_natural_deriv_frozenFactor_le hρ hLower hd hSlope
  rw [abs_mul, abs_of_pos hh, mul_comm (h z)] at hNat
  calc
    _ ≤ 12 * (2 : ℝ) ^ (12 : ℕ) * δ / h z := (le_div_iff₀ hh).2 hNat
    _ ≤ 12 * (2 : ℝ) ^ (12 : ℕ) * δ / (ρ / 2) :=
      div_le_div_of_nonneg_left (by positivity) (half_pos hρ) hLower
    _ = _ := by
      field_simp [hρ.ne']
      ring

/-- The ratio increment costs one power of the natural arc length. -/
theorem frozenFactor_increment_le {h : ℝ → ℝ} {ρ δ x y : ℝ} (hρ : 0 < ρ)
    (hδ : 0 ≤ δ) (hd : ∀ z ∈ [[x,y]], DifferentiableAt ℝ h z)
    (hBand : ∀ z ∈ [[x,y]], ρ / 2 ≤ h z ∧ h z ≤ 2 * ρ)
    (hSlope : ∀ z ∈ [[x,y]], |deriv h z| ≤ δ) :
    |frozenFactor ρ h y - frozenFactor ρ h x| ≤
      48 * (2 : ℝ) ^ (12 : ℕ) * δ * naturalDistance h x y := by
  have hCont : ContinuousOn h [[x,y]] := fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have hLip := (convex_uIcc x y).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hasDerivAt_frozenFactor (ρ := ρ) (hd z hz)
      ((half_pos hρ).trans_le (hBand z hz).1).ne').differentiableAt)
    (fun z hz => by rw [Real.norm_eq_abs]; exact
      abs_deriv_frozenFactor_le hρ (hBand z hz).1 (hd z hz) (hSlope z hz))
    left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs] at hLip
  calc
    _ ≤ (24 * (2 : ℝ) ^ (12 : ℕ) * δ / ρ) * |y - x| := hLip
    _ = (24 * (2 : ℝ) ^ (12 : ℕ) * δ) * (|y - x| / ρ) := by ring
    _ ≤ (24 * (2 : ℝ) ^ (12 : ℕ) * δ) * (2 * naturalDistance h x y) :=
      mul_le_mul_of_nonneg_left (arc_distance_comparison hρ hCont hBand).1 (by positivity)
    _ = _ := by ring

/-- Multiplication by the frozen ratio preserves a supplied ordinary
fourth-order increment on a central half-window. -/
theorem frozenFactor_mul_increment_le {h g : ℝ → ℝ} {ρ δ α B C x y : ℝ}
    (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hB : 0 ≤ B)
    (hd : ∀ z ∈ [[x,y]], DifferentiableAt ℝ h z)
    (hBand : ∀ z ∈ [[x,y]], ρ / 2 ≤ h z ∧ h z ≤ 2 * ρ)
    (hSlope : ∀ z ∈ [[x,y]], |deriv h z| ≤ δ) (hShort : |y - x| ≤ ρ)
    (hPoint : |g x| ≤ B)
    (hHolder : |g y - g x| ≤ C * naturalDistance h x y ^ α) :
    |frozenFactor ρ h y * g y - frozenFactor ρ h x * g x| ≤
      (2 : ℝ) ^ (12 : ℕ) * (C + 96 * δ * B) * naturalDistance h x y ^ α := by
  let d := naturalDistance h x y
  have hd₀ : 0 ≤ d := abs_nonneg _
  have hCont : ContinuousOn h [[x,y]] := fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have hShort' : |y - x| / ρ ≤ 1 := (div_le_iff₀ hρ).2 (by simpa using hShort)
  have hd₂ : d ≤ 2 := (arc_distance_comparison hρ hCont hBand).2.trans (by linarith)
  have hPow : d ≤ 2 * d ^ α := by
    by_cases hd₁ : d ≤ 1
    · have h := Real.rpow_le_rpow_of_exponent_ge' hd₀ hd₁ hα hα₁
      rw [Real.rpow_one] at h
      linarith only [h, Real.rpow_nonneg hd₀ α]
    · have h := Real.one_le_rpow (le_of_lt (lt_of_not_ge hd₁)) hα
      linarith only [hd₂, h]
  have hRatio := frozenFactor_increment_le hρ hδ hd hBand hSlope
  have hSplit :
      frozenFactor ρ h y * g y - frozenFactor ρ h x * g x =
        frozenFactor ρ h y * (g y - g x) +
          (frozenFactor ρ h y - frozenFactor ρ h x) * g x := by ring
  rw [hSplit]
  calc
    _ ≤ |frozenFactor ρ h y * (g y - g x)| +
        |(frozenFactor ρ h y - frozenFactor ρ h x) * g x| := abs_add_le _ _
    _ ≤ (2 : ℝ) ^ (12 : ℕ) * (C * d ^ α) +
        (48 * (2 : ℝ) ^ (12 : ℕ) * δ * d) * B := by
      rw [abs_mul, abs_mul, abs_of_nonneg (frozenFactor_nonneg ρ h y)]
      exact add_le_add
        ((mul_le_mul_of_nonneg_right (frozenFactor_le hρ (hBand y right_mem_uIcc).1)
          (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hHolder (by positivity)))
        (mul_le_mul hRatio hPoint (abs_nonneg _) (by positivity))
    _ ≤ (2 : ℝ) ^ (12 : ℕ) * (C * d ^ α) +
        (48 * (2 : ℝ) ^ (12 : ℕ) * δ * (2 * d ^ α)) * B := by
      have hc : 0 ≤ 48 * (2 : ℝ) ^ (12 : ℕ) * δ := by positivity
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPow hc) hB) _
    _ = _ := by change _ = _ * d ^ α; ring

/-- The frozen central power controls the actual ordinary fourth derivative
pulled back from the inverse volume coordinate. -/
theorem frozenLabelFourth_increment_le {h Z S r : ℝ → ℝ} {c δ α B C x y : ℝ}
    (hρ : 0 < h c) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hB : 0 ≤ B)
    (hd : ∀ z ∈ [[x,y]], DifferentiableAt ℝ h z)
    (hBand : ∀ z ∈ [[x,y]], h c / 2 ≤ h z ∧ h z ≤ 2 * h c)
    (hSlope : ∀ z ∈ [[x,y]], |deriv h z| ≤ δ) (hShort : |y - x| ≤ h c)
    (hInvX : Z (S x) = x) (hInvY : Z (S y) = y)
    (hPoint : |ordinary (h ∘ Z) 4 r (S x)| ≤ B)
    (hHolder : |ordinary (h ∘ Z) 4 r (S y) - ordinary (h ∘ Z) 4 r (S x)| ≤
      C * naturalDistance h x y ^ α) :
    |(h c) ^ (12 : ℕ) *
      (iteratedDeriv 4 r (S y) - iteratedDeriv 4 r (S x))| ≤
      (2 : ℝ) ^ (12 : ℕ) * (C + 96 * δ * B) * naturalDistance h x y ^ α := by
  have hx : h x ≠ 0 := ((half_pos hρ).trans_le (hBand x left_mem_uIcc).1).ne'
  have hy : h y ≠ 0 := ((half_pos hρ).trans_le (hBand y right_mem_uIcc).1).ne'
  rw [mul_sub, frozenFourth_eq hy hInvY, frozenFourth_eq hx hInvX]
  exact frozenFactor_mul_increment_le (g := fun z => ordinary (h ∘ Z) 4 r (S z))
    hρ hδ hα hα₁ hB hd hBand hSlope hShort hPoint hHolder

end DropFormation.Manuscript.AppF.Lemma04FrozenModulus
