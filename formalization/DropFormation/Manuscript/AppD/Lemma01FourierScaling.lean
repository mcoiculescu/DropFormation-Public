import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Frequency-scale invariance of the kernel bound in Lemma D.1

Positive frequency dilation preserves the physical L¹ norm of the inverse kernel.
-/

namespace DropFormation.Manuscript.AppD.Lemma01FourierScaling

open MeasureTheory
open scoped ENNReal FourierTransform RealInnerProductSpace

/-- Positive dilation of the frequency variable rescales the inverse Fourier integral. -/
theorem inverseFourier_dilate (m : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    𝓕⁻ (fun y : ℝ => m (a * y)) x = a⁻¹ • 𝓕⁻ m (x / a) := by
  rw [Real.fourierInv_eq', Real.fourierInv_eq']
  let G : ℝ → ℂ := fun y =>
    Complex.exp (↑(2 * Real.pi * ⟪y, x / a⟫) * Complex.I) • m y
  change _ = a⁻¹ • ∫ y : ℝ, G y
  have hinner (y : ℝ) : ⟪y, x⟫ = ⟪a * y, x / a⟫ := by
    rw [Real.inner_apply, Real.inner_apply]
    field_simp
  calc
    (∫ y : ℝ, Complex.exp (↑(2 * Real.pi * ⟪y, x⟫) * Complex.I) • m (a * y)) =
        ∫ y : ℝ, G (a * y) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by dsimp only [G]; rw [hinner y]
    _ = a⁻¹ • ∫ y : ℝ, G y := by rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr ha)]

/-- The rescaled inverse Fourier kernel has the same integral norm. -/
theorem integral_norm_inverseFourier_dilate (m : ℝ → ℂ) {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, ‖𝓕⁻ (fun y : ℝ => m (a * y)) x‖) = ∫ x : ℝ, ‖𝓕⁻ m x‖ := by
  simp_rw [inverseFourier_dilate m ha, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
  rw [integral_const_mul]
  have hcomp :
      (fun x : ℝ => ‖𝓕⁻ m (x / a)‖) = (fun x : ℝ => ‖𝓕⁻ m (a⁻¹ * x)‖) := by
    funext x
    rw [div_eq_mul_inv, mul_comm x a⁻¹]
  rw [hcomp, Measure.integral_comp_mul_left (fun y : ℝ => ‖𝓕⁻ m y‖) a⁻¹,
    inv_inv, abs_of_pos ha, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

theorem integrable_inverseFourier_dilate_iff (m : ℝ → ℂ) {a : ℝ} (ha : 0 < a) :
    Integrable (𝓕⁻ (fun y : ℝ => m (a * y))) volume ↔ Integrable (𝓕⁻ m) volume := by
  have hcomp : 𝓕⁻ (fun y : ℝ => m (a * y)) =
      a⁻¹ • (fun x : ℝ => 𝓕⁻ m (a⁻¹ * x)) := by
    funext x
    rw [inverseFourier_dilate m ha x, div_eq_mul_inv, mul_comm x a⁻¹]
    rfl
  rw [hcomp, integrable_smul_iff (inv_ne_zero ha.ne') _]
  exact integrable_comp_mul_left_iff (𝓕⁻ m) (inv_ne_zero ha.ne')

theorem eLpNorm_inverseFourier_dilate_one {m : ℝ → ℂ} {a : ℝ} (ha : 0 < a)
    (hm : Integrable (𝓕⁻ m) volume) :
    eLpNorm (𝓕⁻ (fun y : ℝ => m (a * y))) 1 volume = eLpNorm (𝓕⁻ m) 1 volume := by
  have hscaled := (integrable_inverseFourier_dilate_iff m ha).2 hm
  simp only [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hm,
    ← ofReal_integral_norm_eq_lintegral_enorm hscaled, integral_norm_inverseFourier_dilate m ha]

end DropFormation.Manuscript.AppD.Lemma01FourierScaling
