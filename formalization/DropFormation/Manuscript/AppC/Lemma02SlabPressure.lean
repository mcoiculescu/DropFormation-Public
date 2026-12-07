import DropFormation.Manuscript.AppC.Lemma02Stress
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The homogeneous pressure estimate from an end-zero divergence lift

The test field has divergence equal to the pressure. Its gradient estimate
is supplied by the slab divergence inverse.
-/

open Filter MeasureTheory

namespace DropFormation.Manuscript.AppC.Lemma02SlabPressure

open Lemma02Stress

theorem pressure_energy_le_of_divergence_lift {μ : Measure Cartesian}
    {p : Cartesian → ℝ} {A B : Cartesian → Cartesian →L[ℝ] Cartesian} {K : ℝ} (hK : 0 ≤ K)
    (hp : Integrable (fun x => p x ^ 2) μ)
    (hA : Integrable (fun x => strainDensity (A x)) μ)
    (hB : Integrable (fun x => gradientDensity (B x)) μ)
    (hPair : Integrable (fun x => frobeniusPairing (strain (A x)) (B x)) μ)
    (hLift : ∀ᵐ x ∂μ, divergenceOf (B x) = p x)
    (hNorm : (∫ x, gradientDensity (B x) ∂μ) ≤ K * ∫ x, p x ^ 2 ∂μ)
    (hWeak : (∫ x, frobeniusPairing (stress 1 (p x) (A x)) (B x) ∂μ) = 0) :
    (∫ x, p x ^ 2 ∂μ) ≤ (4 * (K + 1)) * ∫ x, strainDensity (A x) ∂μ := by
  let d := 2 * (K + 1)
  have hd : 0 < d := by dsimp only [d]; linarith only [hK]
  have hContract : (fun x => frobeniusPairing (stress 1 (p x) (A x)) (B x)) =ᵐ[μ]
      fun x => 2 * frobeniusPairing (strain (A x)) (B x) - p x ^ 2 := by
    filter_upwards [hLift] with x hx
    rw [stress_pairing, hx, pow_two]
  rw [integral_congr_ae hContract, integral_sub (hPair.const_mul 2) hp, integral_const_mul] at hWeak
  have hYoung : (∫ x, 2 * frobeniusPairing (strain (A x)) (B x) ∂μ) ≤
      ∫ x, d * strainDensity (A x) + d⁻¹ * gradientDensity (B x) ∂μ :=
    integral_mono (hPair.const_mul 2) ((hA.const_mul d).add (hB.const_mul d⁻¹))
      (fun x => two_frobeniusPairing_le_quadratic hd (strain (A x)) (B x))
  rw [integral_add (hA.const_mul d) (hB.const_mul d⁻¹), integral_const_mul,
    integral_const_mul, integral_const_mul] at hYoung
  have hBTerm := mul_le_mul_of_nonneg_left hNorm (inv_nonneg.mpr hd.le)
  have hCoeff : d⁻¹ * K ≤ 1 / 2 := by
    rw [mul_comm, ← div_eq_mul_inv]
    apply (div_le_iff₀ hd).2
    dsimp only [d]
    linarith
  have hP₀ : 0 ≤ ∫ x, p x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg (p x)
  have hPBound := mul_le_mul_of_nonneg_right hCoeff hP₀
  rw [← mul_assoc] at hBTerm
  rw [show 4 * (K + 1) = 2 * d by dsimp only [d]; ring]
  linarith only [hWeak, hYoung, hBTerm, hPBound]

end DropFormation.Manuscript.AppC.Lemma02SlabPressure
