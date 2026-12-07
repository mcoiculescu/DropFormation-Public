import DropFormation.Manuscript.AppC.Lemma04Bessel
import Mathlib.Tactic.LinearCombination

/-!
# The cylinder traction system in Section C.3

The two traction rows have determinant twice the Bessel denominator. Their
solution gives the radial trace used in the cylinder multiplier.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma04Traction

open DropFormation.Manuscript.AppA.Lemma04Integral
open DropFormation.Manuscript.AppC.Lemma04Bessel

theorem traction_rows_determinant (x i0 i1 : ℝ) :
    2 * (x * i0 - i1) * (x * i0 + i1) - (x * i1) * (2 * x * i1) =
      2 * cylinderDenominator x i0 i1 := by
  unfold cylinderDenominator
  ring

theorem cylinder_traction_radial_trace {x i0 i1 e C P : ℝ}
    (hden : cylinderDenominator x i0 i1 ≠ 0)
    (h₁ : 2 * (x * i0 - i1) * C + x * i1 * P = 1 - x ^ 2)
    (h₂ : 2 * x * i1 * C + (x * i0 + i1) * P = 3 * e * x) :
    C * i1 + P * i0 / 2 = cylinderOmega x i0 i1 + e * cylinderBe x i0 i1 := by
  have h := mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) hden
  have htrace : (C * i1 + P * i0 / 2) * (2 * cylinderDenominator x i0 i1) =
      (1 - x ^ 2) * i1 ^ 2 + (3 * e * x) * (x * (i0 ^ 2 - i1 ^ 2) - i0 * i1) := by
    unfold cylinderDenominator
    linear_combination i1 ^ 2 * h₁ + (x * (i0 ^ 2 - i1 ^ 2) - i0 * i1) * h₂
  rw [(eq_div_iff h).2 htrace]
  unfold cylinderOmega cylinderBe
  ring

theorem cylinder_traction_solve {x i0 i1 e : ℝ}
    (hden : cylinderDenominator x i0 i1 ≠ 0) :
    ∃! p : ℝ × ℝ,
      2 * (x * i0 - i1) * p.1 + x * i1 * p.2 = 1 - x ^ 2 ∧
      2 * x * i1 * p.1 + (x * i0 + i1) * p.2 = 3 * e * x := by
  let d := 2 * cylinderDenominator x i0 i1
  have hd : d ≠ 0 := mul_ne_zero two_ne_zero hden
  let C := ((x * i0 + i1) * (1 - x ^ 2) - x * i1 * (3 * e * x)) / d
  let P := (2 * (x * i0 - i1) * (3 * e * x) - 2 * x * i1 * (1 - x ^ 2)) / d
  refine ⟨(C, P), ⟨?_, ?_⟩, fun p hp => ?_⟩
  · change 2 * (x * i0 - i1) * C + x * i1 * P = 1 - x ^ 2
    dsimp [C, P]
    field_simp [hd]
    dsimp [d, cylinderDenominator]
    ring
  · change 2 * x * i1 * C + (x * i0 + i1) * P = 3 * e * x
    dsimp [C, P]
    field_simp [hd]
    dsimp [d, cylinderDenominator]
    ring
  · apply Prod.ext
    · change p.1 = C
      apply (eq_div_iff hd).2
      dsimp [d, cylinderDenominator]
      linear_combination (x * i0 + i1) * hp.1 - (x * i1) * hp.2
    · change p.2 = P
      apply (eq_div_iff hd).2
      dsimp [d, cylinderDenominator]
      linear_combination (2 * (x * i0 - i1)) * hp.2 - (2 * x * i1) * hp.1

theorem cylinder_traction_solve_at_bessel {x : ℝ} (hx : 0 < x) (e : ℝ) :
    ∃! p : ℝ × ℝ,
      2 * (x * besselI0 x - besselI1 x) * p.1 + x * besselI1 x * p.2 = 1 - x ^ 2 ∧
      2 * x * besselI1 x * p.1 + (x * besselI0 x + besselI1 x) * p.2 = 3 * e * x := by
  exact cylinder_traction_solve (cylinderDenominator_pos hx).ne'

end DropFormation.Manuscript.AppC.Lemma04Traction
