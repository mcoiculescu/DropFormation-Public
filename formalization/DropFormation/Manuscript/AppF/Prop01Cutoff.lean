import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The cutoff for the model in Proposition F.1

Integrating a smooth derivative between zero and one gives the
nondecreasing cutoff in the reference manuscript's equation
`asm:model`. Its derivative is one through label radius one eighth
and zero from radius one quarter onward.
-/

noncomputable section

open Set

namespace DropFormation

private def initialCutoffSlope (x : ℝ) : ℝ :=
  1 - Real.smoothTransition (8 * x - 1)

private theorem contDiff_initialCutoffSlope :
    ContDiff ℝ (↑(⊤ : ℕ∞)) initialCutoffSlope := by
  unfold initialCutoffSlope
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The radial cutoff used in the unit-label model of Proposition F.1. -/
def initialCutoff (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, initialCutoffSlope y

private theorem hasDerivAt_initialCutoff (x : ℝ) :
    HasDerivAt initialCutoff (initialCutoffSlope x) x := by
  have hcont := contDiff_initialCutoffSlope.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

theorem contDiff_initialCutoff : ContDiff ℝ (↑(⊤ : ℕ∞)) initialCutoff := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (hasDerivAt_initialCutoff x).differentiableAt, ?_⟩
  rw [show deriv initialCutoff = initialCutoffSlope from
    funext fun x => (hasDerivAt_initialCutoff x).deriv]
  exact contDiff_initialCutoffSlope

private theorem initialCutoffSlope_eq_one {x : ℝ} (hx : x ≤ 1 / 8) :
    initialCutoffSlope x = 1 := by
  rw [initialCutoffSlope, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

private theorem initialCutoffSlope_eq_zero {x : ℝ} (hx : 1 / 4 ≤ x) :
    initialCutoffSlope x = 0 := by
  rw [initialCutoffSlope, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem initialCutoff_eq_self {x : ℝ} (hx : x ≤ 1 / 8) : initialCutoff x = x := by
  calc
    initialCutoff x = ∫ _ in (0 : ℝ)..x, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro y hy
      apply initialCutoffSlope_eq_one
      rcases Set.mem_uIcc.mp hy with ⟨_, h⟩ | ⟨_, h⟩
      · exact h.trans hx
      · exact h.trans (by norm_num)
    _ = x := by simp

/-- From radius one quarter onward the cutoff equals its value at one quarter. -/
theorem initialCutoff_eq_const {x : ℝ} (hx : 1 / 4 ≤ x) :
    initialCutoff x = initialCutoff (1 / 4) := by
  have hcont := contDiff_initialCutoffSlope.continuous
  have hzero : (∫ y in (1 / 4 : ℝ)..x, initialCutoffSlope y) = 0 := by
    calc
      _ = ∫ _ in (1 / 4 : ℝ)..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le hx]
        intro y hy
        exact initialCutoffSlope_eq_zero hy.1
      _ = 0 := by simp
  simpa only [initialCutoff, hzero, add_zero] using
    (intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable 0 (1 / 4)) (hcont.intervalIntegrable (1 / 4) x)).symm

theorem hasDerivAt_initialCutoff_of_le {x : ℝ} (hx : x ≤ 1 / 8) :
    HasDerivAt initialCutoff 1 x := by
  simpa only [initialCutoffSlope_eq_one hx] using hasDerivAt_initialCutoff x

theorem hasDerivAt_initialCutoff_zero_of_ge {x : ℝ} (hx : 1 / 4 ≤ x) :
    HasDerivAt initialCutoff 0 x := by
  simpa only [initialCutoffSlope_eq_zero hx] using hasDerivAt_initialCutoff x

theorem monotone_initialCutoff : Monotone initialCutoff :=
  monotone_of_hasDerivAt_nonneg hasDerivAt_initialCutoff fun _ =>
    sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem strictMonoOn_initialCutoff : StrictMonoOn initialCutoff (Iic (1 / 4)) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic _) contDiff_initialCutoff.continuous.continuousOn
  intro x hx
  rw [interior_Iic] at hx
  rw [(hasDerivAt_initialCutoff x).deriv]
  exact sub_pos.mpr (Real.smoothTransition.lt_one_of_lt_one (by
    have hx' : x < (1 / 4 : ℝ) := hx
    linarith))

theorem initialCutoff_pos {x : ℝ} (hx : 0 < x) : 0 < initialCutoff x := by
  by_cases h : x ≤ 1 / 8
  · simpa only [initialCutoff_eq_self h] using hx
  · have hcut := monotone_initialCutoff (le_of_not_ge h)
    rw [initialCutoff_eq_self le_rfl] at hcut
    exact lt_of_lt_of_le (by norm_num) hcut

theorem min_le_initialCutoff (x : ℝ) : min x (1 / 8) ≤ initialCutoff x := by
  rw [← initialCutoff_eq_self (min_le_right x (1 / 8))]
  exact monotone_initialCutoff (min_le_left x (1 / 8))

theorem initialCutoff_le_self (x : ℝ) : initialCutoff x ≤ x := by
  have hmono : Monotone (fun y => y - initialCutoff y) :=
    monotone_of_hasDerivAt_nonneg
      (fun y => (hasDerivAt_id y).sub (hasDerivAt_initialCutoff y)) fun y =>
        sub_nonneg.mpr (sub_le_self _ (Real.smoothTransition.nonneg (8 * y - 1)))
  by_cases hx : 0 ≤ x
  · have h := hmono hx
    have hzero : initialCutoff 0 = 0 := initialCutoff_eq_self (by norm_num)
    simpa only [hzero, sub_self, sub_nonneg] using h
  · exact le_of_eq (initialCutoff_eq_self (le_trans (le_of_not_ge hx) (by norm_num)))

theorem quarter_mul_le_initialCutoff {x : ℝ} (hx : x ≤ 1 / 2) (hx₀ : 0 ≤ x) :
    x / 4 ≤ initialCutoff x := by
  refine le_trans (le_min (by linarith) (by linarith)) (min_le_initialCutoff x)

end DropFormation
