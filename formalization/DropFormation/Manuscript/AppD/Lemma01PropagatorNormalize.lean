import DropFormation.Manuscript.AppD.Lemma01PropagatorPhase
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The normalized evolution multiplier in Lemma D.1

Positive time mass allows the frequency scale to be chosen by the equation
Y(k₀) = 1. This choice controls the multiplier and its first derivative by
integrable bounds independent of the time coefficients.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace DropFormation.Manuscript.AppD.Lemma01PropagatorPhase

open DropFormation.Manuscript.AppD.Lemma01FrequencyBounds
open DropFormation.Manuscript.AppD.Lemma01IntegratedScale

noncomputable section

variable {T : Type*} [MeasurableSpace T] {μ : Measure T} {a r θ : T → ℝ} {R : ℝ}

@[simp] theorem evolutionMultiplier_zero : evolutionMultiplier μ a r θ 0 = 1 := by
  simp [evolutionMultiplier]

theorem evolutionMultiplier_neg (k : ℝ) :
    evolutionMultiplier μ a r θ (-k) = evolutionMultiplier μ a r θ k := by
  simp [evolutionMultiplier, integratedCylinderPhase_neg]

private theorem deriv_integratedCylinderPhase_zero (h : PhaseCoefficients μ a r θ R) :
    deriv (integratedCylinderPhase μ a r θ) 0 = 0 := by
  rw [(integratedCylinderPhase_hasDerivAt h 0).2.deriv]
  simp [deriv_extendedCylinderPsi_zero]

theorem rescaledEvolutionMultiplier_hasDerivAt (h : PhaseCoefficients μ a r θ R) (k₀ y : ℝ) :
    HasDerivAt (fun z : ℝ => evolutionMultiplier μ a r θ (k₀ * z))
      (↑(Real.exp (-integratedCylinderPhase μ a r θ (k₀ * y)) *
        (-(k₀ * deriv (integratedCylinderPhase μ a r θ) (k₀ * y)))) : ℂ) y := by
  have hd := (integratedCylinderPhase_hasDerivAt h (k₀ * y)).2
  have hp := hd.congr_deriv hd.deriv.symm
  have hcomp := hp.comp y ((hasDerivAt_id y).const_mul k₀)
  apply HasDerivAt.ofReal_comp
  apply (hcomp.neg.exp).congr_deriv
  simp only [Function.comp_apply, Pi.neg_apply, mul_one]
  ring

theorem exists_evolutionMultiplier_normalization :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ (μ : Measure T) (a r θ : T → ℝ) (R : ℝ), PhaseCoefficients μ a r θ R →
        0 < (∫ t, a t ∂μ) →
        ∃ k₀ > (0 : ℝ), integratedScale μ a r k₀ = 1 ∧
          let m := fun y : ℝ => evolutionMultiplier μ a r θ (k₀ * y)
          let E := fun y : ℝ => Real.exp (-c * min (y ^ 2) |y|)
          Differentiable ℝ m ∧ (∀ y, ‖m y‖ ≤ E y) ∧
            (∀ y, ‖deriv m y‖ ≤ C * max 1 |y| * E y) := by
  obtain ⟨c, hc, C, hC, hbound⟩ := extendedCylinderPsi_frequency_bounds
  refine ⟨c, hc, C, hC, fun μ a r θ R h hmass => ?_⟩
  obtain ⟨k₀, hk₀, hYone, hY⟩ := exists_normalized_integratedScale
    h.weight_integrable h.weight_nonneg hmass h.radius_measurable h.radius_pos h.radius_le h.bound_nonneg
  refine ⟨k₀, hk₀, hYone, ?_⟩
  intro m E
  have hdiff (y : ℝ) := rescaledEvolutionMultiplier_hasDerivAt h k₀ y
  have hPhase (y : ℝ) := integratedCylinderPhase_bounds h hbound (k₀ * y)
  have hLow (y : ℝ) : c * min (y ^ 2) |y| ≤ integratedCylinderPhase μ a r θ (k₀ * y) := by
    have hy := (hY |y| (abs_nonneg y)).1
    rw [sq_abs, min_comm] at hy
    exact (mul_le_mul_of_nonneg_left hy hc.le).trans
      (by simpa only [abs_mul, abs_of_pos hk₀] using (hPhase y).1)
  have hExp (y : ℝ) : Real.exp (-integratedCylinderPhase μ a r θ (k₀ * y)) ≤ E y :=
    Real.exp_le_exp.mpr (by linarith [hLow y])
  refine ⟨fun y => (hdiff y).differentiableAt, fun y => ?_, fun y => ?_⟩
  · dsimp [m, evolutionMultiplier]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hExp y
  · have hScaleD : |k₀ * deriv (integratedCylinderPhase μ a r θ) (k₀ * y)| ≤ C * max 1 |y| := by
      by_cases hy₀ : y = 0
      · rw [hy₀, mul_zero, deriv_integratedCylinderPhase_zero h, mul_zero, abs_zero]
        positivity
      · have hw := (hPhase y).2.2
        rw [abs_mul k₀ y, abs_of_pos hk₀] at hw
        have hy := mul_le_mul_of_nonneg_left (hY |y| (abs_nonneg y)).2 hC.le
        have heq : |(k₀ * y) * deriv (integratedCylinderPhase μ a r θ) (k₀ * y)| =
            |y| * |k₀ * deriv (integratedCylinderPhase μ a r θ) (k₀ * y)| := by
          simp only [abs_mul]
          ring
        have hmax : max |y| (|y| ^ 2) = |y| * max 1 |y| := by
          rw [mul_max_of_nonneg _ _ (abs_nonneg y), mul_one, pow_two]
        rw [heq] at hw
        rw [hmax, mul_left_comm C] at hy
        exact le_of_mul_le_mul_left (hw.trans hy) (abs_pos.mpr hy₀)
    change ‖deriv (fun z : ℝ => evolutionMultiplier μ a r θ (k₀ * z)) y‖ ≤ _
    rw [(hdiff y).deriv, Complex.norm_real, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      norm_neg, Real.norm_eq_abs]
    exact (mul_le_mul (hExp y) hScaleD (abs_nonneg _) (Real.exp_pos _).le).trans_eq (mul_comm _ _)

end

end DropFormation.Manuscript.AppD.Lemma01PropagatorPhase
