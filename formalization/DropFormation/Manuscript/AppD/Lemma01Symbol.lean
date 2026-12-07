import DropFormation.Manuscript.AppC.Lemma04Bessel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The positive-frequency symbol in Lemma D.1

The factorization uses the cylindrical symbol quotients and the coefficientwise
inequality for the modified Bessel series. Positive-frequency sign follows using
the already proved denominator positivity in Section C.3.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppD.Lemma01Symbol

open DropFormation.Manuscript.AppA.Lemma04Integral
open DropFormation.Manuscript.AppC.Lemma04Bessel

theorem two_mul_besselI1Term_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    2 * besselI1Term x n ≤ x * besselI0Term x n := by
  have hfac : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  unfold besselI1Term besselI0Term
  rw [← mul_div_assoc, ← mul_div_assoc]
  have heq : 2 * (x / 2 * ((x / 2) ^ 2) ^ n) = x * ((x / 2) ^ 2) ^ n := by ring
  rw [heq]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

theorem two_le_besselRatio {x : ℝ} (hx : 0 < x) :
    2 ≤ x * besselI0 x / besselI1 x := by
  apply (le_div_iff₀ (besselI1_pos hx)).2
  unfold besselI0 besselI1
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact ((summable_besselI1Term hx.le).mul_left 2).tsum_le_tsum
    (two_mul_besselI1Term_le hx.le) ((summable_besselI0Term x).mul_left x)

/-- In the Bessel ratio used in Lemma D.1, the normalized denominator has
the polynomial form that gives its limit at zero. -/
theorem cylinderDenominator_over_sq (x i0 i1 : ℝ) (hi1 : i1 ≠ 0) :
    cylinderDenominator x i0 i1 / i1 ^ 2 = (x * i0 / i1) ^ 2 - x ^ 2 - 1 := by
  unfold cylinderDenominator
  field_simp [hi1]

noncomputable def cylinderPsi (θ x i0 i1 : ℝ) : ℝ :=
  1 - 6 * cylinderOmega x i0 i1 + 2 * (θ - 1) * (1 - cylinderBe x i0 i1)

/-- The displayed factorization in the proof of Lemma D.1. -/
theorem cylinderPsi_factor (θ x i0 i1 : ℝ) (hi1 : i1 ≠ 0)
    (hden : cylinderDenominator x i0 i1 ≠ 0) :
    cylinderDenominator x i0 i1 / i1 ^ 2 * cylinderPsi θ x i0 i1 =
      (x * i0 / i1 - 2) * ((2 - θ) * (x * i0 / i1) + 1 + θ) + (1 + θ) * x ^ 2 := by
  unfold cylinderPsi cylinderOmega cylinderBe
  field_simp [hi1, hden]
  unfold cylinderDenominator
  ring

/-- A positive frequency gives a strictly positive symbol once the Bessel ratio and
denominator bounds used in Lemma D.1 are available. -/
theorem cylinderPsi_positive_of_ratio (θ x i0 i1 : ℝ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 3 / 2) (hx : 0 < x) (hi1 : i1 ≠ 0)
    (hden : 0 < cylinderDenominator x i0 i1) (hv : 2 ≤ x * i0 / i1) :
    0 < cylinderPsi θ x i0 i1 := by
  have hl : 0 ≤ x * i0 / i1 - 2 := sub_nonneg.mpr hv
  have hθ₂ : 0 ≤ 2 - θ := by linarith
  have hr : 0 ≤ (2 - θ) * (x * i0 / i1) + 1 + θ := by
    have hprod := mul_nonneg hθ₂ (by linarith [hv] : 0 ≤ x * i0 / i1)
    linarith
  have hquad : 0 < (1 + θ) * x ^ 2 := by positivity
  have hprod := add_pos_of_nonneg_of_pos (mul_nonneg hl hr) hquad
  rw [← cylinderPsi_factor θ x i0 i1 hi1 hden.ne'] at hprod
  have hfactor : 0 < cylinderDenominator x i0 i1 / i1 ^ 2 :=
    div_pos hden (sq_pos_of_ne_zero hi1)
  exact (mul_pos_iff_of_pos_left hfactor).mp hprod

/-- The positive-frequency symbol using the actual Bessel series. -/
theorem cylinderPsi_positive (θ x : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 3 / 2)
    (hx : 0 < x) (hden : 0 < cylinderDenominator x (besselI0 x) (besselI1 x)) :
    0 < cylinderPsi θ x (besselI0 x) (besselI1 x) :=
  cylinderPsi_positive_of_ratio θ x (besselI0 x) (besselI1 x) hθ₀ hθ₁ hx
    (besselI1_pos hx).ne' hden (two_le_besselRatio hx)

theorem cylinderPsi_positive_at_bessel (θ x : ℝ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 3 / 2) (hx : 0 < x) :
    0 < cylinderPsi θ x (besselI0 x) (besselI1 x) :=
  cylinderPsi_positive θ x hθ₀ hθ₁ hx (cylinderDenominator_pos hx)

end DropFormation.Manuscript.AppD.Lemma01Symbol
