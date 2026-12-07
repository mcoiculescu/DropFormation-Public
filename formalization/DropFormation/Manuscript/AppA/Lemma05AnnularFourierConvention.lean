import DropFormation.Manuscript.AppA.Lemma05AnnularKernel

/-!
# Angular Fourier inversion in Lemma A.5

The flat traction equations use angular frequency. The conversion preserves
the integral of the kernel norm on the tangential plane.
-/

open MeasureTheory
open scoped FourierTransform

namespace DropFormation.Manuscript.AppA.Lemma05AnnularFourierConvention

noncomputable section

open Lemma05AnnularKernel

/-- The positive-phase inverse Fourier transform in angular frequency on the plane. -/
def angularInverse (m : Plane → ℂ) (x : Plane) : ℂ :=
  ((2 * Real.pi) ^ (2 : ℕ))⁻¹ •
    ∫ ξ : Plane, Complex.exp (((inner ℝ ξ x : ℝ) : ℂ) * Complex.I) * m ξ

/-- Angular-frequency inversion is the mathlib inverse at the spatial scale `(2π)⁻¹`. -/
theorem angularInverse_eq_scaled_inverse (m : Plane → ℂ) (x : Plane) :
    angularInverse m x = ((2 * Real.pi) ^ (2 : ℕ))⁻¹ •
      (𝓕⁻ m) ((2 * Real.pi)⁻¹ • x) := by
  unfold angularInverse
  rw [Real.fourierInv_eq']
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ξ
  have hπ : 2 * Real.pi ≠ 0 := (mul_pos (by norm_num) Real.pi_pos).ne'
  have hphase : 2 * Real.pi * inner ℝ ξ ((2 * Real.pi)⁻¹ • x) = inner ℝ ξ x := by
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hπ, one_mul]
  simp only [hphase, smul_eq_mul]

/-- The same change of convention, expressed as frequency dilation. -/
theorem angularInverse_eq_inverse_frequency_dilate (m : Plane → ℂ) (x : Plane) :
    angularInverse m x = (𝓕⁻ (fun ξ : Plane => m ((2 * Real.pi) • ξ))) x := by
  rw [angularInverse_eq_scaled_inverse]
  have hπ : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  simpa only [inv_inv, inv_pow] using (inverse_dilate m hπ x).symm

/-- Changing Fourier convention leaves the planar integral of the kernel norm unchanged. -/
theorem integral_norm_angularInverse (m : Plane → ℂ) :
    (∫ x : Plane, ‖angularInverse m x‖) = ∫ x : Plane, ‖(𝓕⁻ m) x‖ := by
  simp_rw [angularInverse_eq_inverse_frequency_dilate]
  have hπ : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  simpa only [inv_inv] using integral_norm_inverse_dilate m hπ

/-- The angular inverse of a Schwartz symbol is integrable. -/
theorem integrable_angularInverse (m : Symbol) : Integrable (angularInverse m) volume := by
  have hπ : (2 * Real.pi)⁻¹ ≠ 0 :=
    (inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)).ne'
  change Integrable (fun x : Plane => angularInverse (m : Plane → ℂ) x) volume
  simp_rw [angularInverse_eq_scaled_inverse, ← SchwartzMap.fourierInv_coe]
  have hDil : Integrable (fun x : Plane => (𝓕⁻ m) ((2 * Real.pi)⁻¹ • x)) :=
    (𝓕⁻ m).integrable.comp_smul hπ
  refine (hDil.smul (((2 * Real.pi) ^ (2 : ℕ))⁻¹)).congr ?_
  exact Filter.Eventually.of_forall fun x => by simp only [Pi.smul_apply]

end

end DropFormation.Manuscript.AppA.Lemma05AnnularFourierConvention
