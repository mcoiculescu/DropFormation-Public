import DropFormation.Manuscript.S08.BootstrapForcingPrefix

/-!
# Increasing the common forcing coefficient

The coefficient can be increased to satisfy the initial model bounds
while keeping the three estimates on the bootstrap prefix.
-/

open MeasureTheory

namespace DropFormation.Manuscript.S08.BootstrapForcingBudgetMonotone

open S03.Prop01 (deltaZero)
open S04.Prop02 (Chart)
open S06.Prop01 (neckParameter)
open S06.Prop01Tension (labelBracket)
open BootstrapNeckDecay (gammaC gammaC_pos exponential_budget_factor)
open BootstrapForcingPrefix (ForcingBounds)

/-- Increasing the common coefficient preserves all three forcing bounds. -/
theorem forcingBounds_mono {C : Chart} {CF CF' ε u : ℝ}
    (hCF : CF ≤ CF') (hε : 0 ≤ ε) (hv : 0 ≤ neckParameter C 0)
    (h : ForcingBounds C CF ε u) : ForcingBounds C CF' ε u := by
  let v := neckParameter C 0
  let decay := Real.exp (-(2 * gammaC) * u)
  have hQuadratic : CF * v ^ (2 : ℕ) * decay ≤ CF' * v ^ (2 : ℕ) * decay :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCF (sq_nonneg v)) (Real.exp_nonneg _)
  have hMoment : CF * ε * v * Real.exp (-gammaC * u) ≤
      CF' * ε * v * Real.exp (-gammaC * u) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCF hε) hv) (Real.exp_nonneg _)
  refine ⟨h.1.trans hQuadratic, ?_, h.2.2.trans hMoment⟩
  intro y hy
  have hCore : 0 ≤ min |y| 1 ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (le_min (abs_nonneg _) zero_le_one) _
  have hWeight : 0 ≤ labelBracket y ^ ((5 - 2 * deltaZero) / deltaZero) :=
    Real.rpow_nonneg (Real.sqrt_nonneg _) _
  exact (h.2.1 y hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQuadratic (abs_nonneg _)) hCore) hWeight)

/-- The exact finite-time integrated modulation estimate is preserved
when the common forcing coefficient is increased. -/
theorem integral_modulation_budget_mono {C : Chart} {CF CF' σ : ℝ}
    (hσ : 0 ≤ σ) (hCF : CF ≤ CF')
    (h : (∫ u in (0 : ℝ)..σ, |C.M₁ u|) ≤ (1 - Real.exp (-(2 * gammaC) * σ)) *
      ((CF * neckParameter C 0 ^ (2 : ℕ)) / (2 * gammaC))) :
    (∫ u in (0 : ℝ)..σ, |C.M₁ u|) ≤ (1 - Real.exp (-(2 * gammaC) * σ)) *
      ((CF' * neckParameter C 0 ^ (2 : ℕ)) / (2 * gammaC)) := by
  have hRate : 0 < 2 * gammaC := mul_pos (by norm_num) gammaC_pos
  exact h.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCF (sq_nonneg _)) hRate.le)
    (exponential_budget_factor hσ hRate).1)

end DropFormation.Manuscript.S08.BootstrapForcingBudgetMonotone
