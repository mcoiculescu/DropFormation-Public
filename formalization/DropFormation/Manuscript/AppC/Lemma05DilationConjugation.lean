import DropFormation.Manuscript.AppC.Lemma05CylinderSymbol
import DropFormation.Manuscript.AppD.Lemma01FourierScaling

/-!
# Spatial dilation of the moving-window multiplier

Under the positive spatial dilation, the original real-line Fourier
multiplier is evaluated at the frequency divided by the dilation.
-/

namespace DropFormation.Manuscript.AppC.Lemma05DilationConjugation

open scoped FourierTransform
open MeasureTheory
open AppD.Lemma01FourierScaling Lemma04Strip Lemma05CylinderSymbol

/-- Positive spatial dilation in the forward real-line Fourier transform. -/
theorem fourier_dilate (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    𝓕 (fun y : ℝ => f (a * y)) x = a⁻¹ • 𝓕 f (x / a) := by
  calc
    _ = 𝓕⁻ (fun y : ℝ => f (a * y)) (-x) := by rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    _ = a⁻¹ • 𝓕⁻ f ((-x) / a) := inverseFourier_dilate f ha _
    _ = _ := by rw [Real.fourierInv_eq_fourier_neg, neg_div, neg_neg]

private theorem inverseFourier_const_mul (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ (fun y : ℝ => c * f y) x = c * 𝓕⁻ f x := by
  simp only [Real.fourierInv_eq', smul_eq_mul, ← integral_const_mul]
  congr 1
  funext y
  ring

/-- Conjugating a Fourier multiplier by spatial dilation divides its argument by the scale. -/
theorem conjugate_lineFourierMultiplier_dilate (m f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    𝓕⁻ (fun ξ : ℝ => m ξ * 𝓕 (fun y : ℝ => f (a⁻¹ * y)) ξ) (a * x) =
      𝓕⁻ (fun ξ : ℝ => m (ξ / a) * 𝓕 f ξ) x := by
  let g (ξ : ℝ) := m (ξ / a) * 𝓕 f ξ
  have hSymbol : (fun ξ : ℝ => m ξ * 𝓕 (fun y : ℝ => f (a⁻¹ * y)) ξ) =
      fun ξ : ℝ => (a : ℂ) * g (a * ξ) := by
    funext ξ
    rw [fourier_dilate f (inv_pos.mpr ha), inv_inv, div_inv_eq_mul, Complex.real_smul]
    change m ξ * ((a : ℂ) * 𝓕 f (ξ * a)) = (a : ℂ) * (m ((a * ξ) / a) * 𝓕 f (a * ξ))
    rw [mul_div_cancel_left₀ _ ha.ne', mul_comm ξ a]
    ring
  rw [hSymbol, inverseFourier_const_mul (a : ℂ) (fun y => g (a * y)), inverseFourier_dilate g ha,
    mul_div_cancel_left₀ _ ha.ne', Complex.real_smul]
  change (a : ℂ) * ((↑a⁻¹ : ℂ) * 𝓕⁻ g x) = 𝓕⁻ g x
  rw [← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne'), one_mul]

/-- The conjugated cylinder uses exactly the dilated symbol of Lemma C.5. -/
theorem conjugate_cylinderFourierMultiplier {a : ℝ} (ha : 0 < a) (R e : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ (fun ξ : ℝ =>
        cylinderMultiplier R e ((2 * Real.pi * ξ : ℝ) : ℂ) *
          𝓕 (fun y : ℝ => f (a⁻¹ * y)) ξ) (a * x) =
      𝓕⁻ (fun ξ : ℝ => dilatedSymbol R e a (2 * Real.pi * ξ) * 𝓕 f ξ) x := by
  rw [conjugate_lineFourierMultiplier_dilate (fun ξ : ℝ =>
    cylinderMultiplier R e ((2 * Real.pi * ξ : ℝ) : ℂ)) f ha]
  simp only [dilatedSymbol, mul_div_assoc]

end DropFormation.Manuscript.AppC.Lemma05DilationConjugation
