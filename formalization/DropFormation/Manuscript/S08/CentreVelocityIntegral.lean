import DropFormation.Manuscript.AppG.Prop01Velocity
import DropFormation.Manuscript.S08.CentreResponse
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The fixed-label velocity in rescaled volume coordinates

The sawtooth formula from Appendix G is integrated over the period centered
at the fixed label. Translating the negative half of that period gives the
negative branch of the kernel used in §8.
-/

namespace DropFormation.Manuscript.S08.CentreVelocityIntegral

open MeasureTheory Set
open CentreResponse AppG.Prop01Velocity

/-- Pull the sawtooth integral back to the centered, rescaled label period. -/
private theorem integral_kernel_eq_centred {S ell sStar : ℝ} {G : ℝ → ℝ}
    (hS : 0 < S) (hell : 0 < ell) (hG : Continuous G) (hperiod : Function.Periodic G S) :
    (∫ s in sStar..sStar + S, velocityKernel S sStar s * G s) =
      ell * (∫ y in -(S / (2 * ell))..S / (2 * ell),
        centreKernel S ell y * G (sStar + ell * y)) := by
  let W := S / (2 * ell)
  let B (y : ℝ) := velocityKernel S sStar (sStar + ell * y) * G (sStar + ell * y)
  let C (y : ℝ) := centreKernel S ell y * G (sStar + ell * y)
  have hW : 0 < W := div_pos hS (mul_pos (by norm_num) hell)
  have hWlo : -W ≤ 0 := neg_nonpos.mpr hW.le
  have hWhi : W ≤ 2 * W := by linarith only [hW]
  have hScaledPeriod : ell * (2 * W) = S := by
    dsimp [W]
    field_simp [hell.ne']
  have hKC : Continuous (velocityKernel S sStar) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_velocityKernel S sStar x).continuousAt
  have hAffine : Continuous (fun y : ℝ => sStar + ell * y) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hBC : Continuous B := (hKC.comp hAffine).mul (hG.comp hAffine)
  have hScaled :
      (∫ s in sStar..sStar + S, velocityKernel S sStar s * G s) = ell * ∫ y in 0..2 * W, B y := by
    symm
    simpa only [smul_eq_mul, mul_zero, add_zero, hScaledPeriod, B] using
      intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 2 * W)
        (fun s => velocityKernel S sStar s * G s) ell sStar
  have hTranslate :
      (∫ y in W..2 * W, B y) = ∫ y in -W..0, B (y + 2 * W) := by
    simpa only [zero_add, show -W + 2 * W = W by ring] using
      (intervalIntegral.integral_comp_add_right (a := -W) (b := 0) B (2 * W)).symm
  have hRight : EqOn B C (Ioo 0 W) := by
    intro y hy
    unfold B C velocityKernel centreKernel
    rw [ite_eq_left hy.1.le]
    ring
  have hLeft : EqOn (fun y => B (y + 2 * W)) C (Ioo (-W) 0) := by
    intro y hy
    have hShift : sStar + ell * (y + 2 * W) = (sStar + ell * y) + S := by
      rw [mul_add, hScaledPeriod, add_assoc]
    change velocityKernel S sStar (sStar + ell * (y + 2 * W)) *
      G (sStar + ell * (y + 2 * W)) = centreKernel S ell y * G (sStar + ell * y)
    rw [hShift, hperiod (sStar + ell * y)]
    unfold velocityKernel centreKernel
    rw [ite_eq_right (not_le_of_gt hy.2)]
    field_simp [hS.ne']
    ring
  have hLC := hBC.comp (continuous_id.add continuous_const : Continuous (fun y : ℝ => y + 2 * W))
  have hIntL : IntervalIntegrable C volume (-W) 0 :=
    (hLC.intervalIntegrable (-W) 0).congr_uIoo (uIoo_of_le hWlo ▸ hLeft)
  have hIntR : IntervalIntegrable C volume 0 W :=
    (hBC.intervalIntegrable 0 W).congr_uIoo (uIoo_of_le hW.le ▸ hRight)
  change _ = ell * ∫ y in -W..W, C y
  rw [hScaled]
  congr 1
  calc
    (∫ y in 0..2 * W, B y) = (∫ y in 0..W, B y) + ∫ y in W..2 * W, B y :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hBC.intervalIntegrable 0 W) (hBC.intervalIntegrable W (2 * W))).symm
    _ = (∫ y in 0..W, C y) + ∫ y in -W..0, C y := by
      rw [intervalIntegral.integral_congr_Ioo_of_le hW.le hRight, hTranslate,
        intervalIntegral.integral_congr_Ioo_of_le hWlo hLeft]
    _ = ∫ y in -W..W, C y := by
      rw [add_comm, intervalIntegral.integral_add_adjacent_intervals hIntL hIntR]

/-- The exact rescaled velocity identity at the fixed label in §8. -/
theorem labelVelocity_eq_rescaledCentreIntegral {S ell m tension : ℝ}
    {H Ht E v : ℝ → ℝ} (hS : 0 < S) (hell : 0 < ell) (hm : 0 < m)
    (hH : Continuous H) (hHt : Continuous Ht) (hpos : ∀ s, 0 < H s)
    (hv : Function.Periodic v S)
    (hv' : ∀ s, HasDerivAt v (-(2 * ((H s ^ 3)⁻¹ * Ht s))) s)
    (hLaw : ∀ s, Ht s = (1 / 6 : ℝ) * (1 - (tension - E s) / H s))
    (sStar : ℝ) (hMean : (∫ s in sStar..sStar + S, v s) = 0) :
    let X := fun y => H (sStar + ell * y) / m
    let e := fun y => E (sStar + ell * y) / H (sStar + ell * y)
    v sStar = (ell / m ^ 3) * ∫ y : ℝ, centreIntegrand S ell (tension / m) X e y := by
  let X (y : ℝ) := H (sStar + ell * y) / m
  let e (y : ℝ) := E (sStar + ell * y) / H (sStar + ell * y)
  let G (s : ℝ) := (H s ^ 3)⁻¹ * Ht s
  let W := S / (2 * ell)
  let B (y : ℝ) := (1 / 6 : ℝ) * centreKernel S ell y * (X y ^ 3)⁻¹ *
    (1 - (tension / m) / X y + e y)
  have hGC : Continuous G :=
    ((hH.pow 3).inv₀ fun s => pow_ne_zero 3 (hpos s).ne').mul hHt
  have hGPeriod : Function.Periodic G S := by
    intro s
    have heq : deriv v (s + S) = deriv v s := by
      rw [← deriv_comp_add_const v S s, show (fun x => v (x + S)) = v from funext hv]
    rw [(hv' (s + S)).deriv, (hv' s).deriv] at heq
    change G (s + S) = G s
    linarith only [heq]
  have hSaw := labelVelocity_eq_integral_kernel hS hGC hv hv' sStar hMean
  have hW : 0 < W := div_pos hS (mul_pos (by norm_num) hell)
  have hWle : -W ≤ W := by linarith only [hW]
  have hIntegral :
      (∫ y in -W..W, B y) = ∫ y : ℝ, centreIntegrand S ell (tension / m) X e y := by
    rw [intervalIntegral.integral_of_le hWle, integral_Ioc_eq_integral_Ioo]
    exact (integral_indicator measurableSet_Ioo).symm
  change v sStar = ell / m ^ 3 * ∫ y : ℝ, centreIntegrand S ell (tension / m) X e y
  calc
    v sStar = ell * (∫ y in -W..W, centreKernel S ell y * G (sStar + ell * y)) :=
      hSaw.trans (integral_kernel_eq_centred hS hell hGC hGPeriod)
    _ = ell * (∫ y in -W..W, (m ^ 3)⁻¹ * B y) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro y _
      change centreKernel S ell y * G (sStar + ell * y) = (m ^ 3)⁻¹ * B y
      dsimp [B, X, e, G]
      rw [hLaw]
      field_simp [hm.ne', (hpos (sStar + ell * y)).ne']
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, hIntegral]
      simp only [div_eq_mul_inv, mul_assoc]

end DropFormation.Manuscript.S08.CentreVelocityIntegral
