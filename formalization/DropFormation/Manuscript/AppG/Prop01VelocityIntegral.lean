import DropFormation.Manuscript.AppG.Prop01VelocityBound
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Uniform exterior velocity bound in Proposition G.1

On the signed collar, the subtracted kernel contributes a factor of the
distance. Outside the collar a uniform lower height bound suffices.
-/

namespace DropFormation.Manuscript.AppG.Prop01VelocityIntegral

open MeasureTheory Set
open Prop01Velocity Prop01VelocityBound

noncomputable section

theorem abs_labelVelocity_le {S s₀ sStar B C c b p : ℝ} {v H Ht : ℝ → ℝ}
    (hS : 0 < S) (hB : 0 < B) (hNearLeft : s₀ < sStar - B)
    (hNearRight : sStar + B < s₀ + S) (hC : 0 ≤ C) (hc : 0 < c) (hb : 0 < b)
    (hp : 2 < p) (hH : Continuous H) (hHt : Continuous Ht) (hPos : ∀ s, 0 < H s)
    (hv : Function.Periodic v S)
    (hv' : ∀ s, HasDerivAt v (-(2 * ((H s ^ 3)⁻¹ * Ht s))) s)
    (hMean : (∫ s in s₀..s₀ + S, v s) = 0)
    (hRate : ∀ s ∈ Icc s₀ (s₀ + S), |Ht s| ≤ C)
    (hLowerNear : ∀ x ∈ Icc (-B) B, c * |x| ^ (1 / p : ℝ) ≤ H (sStar + x))
    (hLowerAway : ∀ s ∈ Icc s₀ (s₀ + S), s - sStar ∉ Icc (-B) B → b ≤ H s) :
    |v s₀| ≤ (∫ x in Icc (-B) B, (2 / S * C * (c ^ 3)⁻¹) * |x| ^ (1 - 3 / p : ℝ)) +
      S * (2 * C * (b ^ 3)⁻¹) := by
  let a := s₀ - sStar
  let d := s₀ + S - sStar
  let N := Icc (-B) B
  let G (s : ℝ) := (H s ^ 3)⁻¹ * Ht s
  let J (s : ℝ) := (velocityKernel S s₀ s - velocityKernel S s₀ sStar) * G s
  let M (x : ℝ) := (2 / S * C * (c ^ 3)⁻¹) * |x| ^ (1 - 3 / p : ℝ)
  let D := 2 * C * (b ^ 3)⁻¹
  have hab : a ≤ d := by dsimp only [a, d]; linarith
  have hNearSub : N ⊆ Ioc a d := fun x hx => ⟨by
    have h := (show -B ≤ x from hx.1)
    dsimp only [a]
    linarith, by
    have h := (show x ≤ B from hx.2)
    dsimp only [d]
    linarith⟩
  have hDom (x : ℝ) (hx : x ∈ Icc a d) : sStar + x ∈ Icc s₀ (s₀ + S) :=
    ⟨by have h := hx.1; dsimp only [a] at h; linarith,
     by have h := hx.2; dsimp only [d] at h; linarith⟩
  have hG : Continuous G := ((hH.pow 3).inv₀ fun s => pow_ne_zero 3 (hPos s).ne').mul hHt
  have hKc : Continuous (velocityKernel S s₀) := continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_velocityKernel S s₀ s).continuousAt
  have hJ : Continuous J := (hKc.sub continuous_const).mul hG
  have hM : IntegrableOn M N := integrableOn_cancelledVelocityMajorant hB.le hp
  have hMI : IntervalIntegrable (N.indicator M) volume a d :=
    ((integrable_indicator_iff measurableSet_Icc).mpr hM).intervalIntegrable
  have hDI : IntervalIntegrable (fun _ : ℝ => D) volume a d := continuous_const.intervalIntegrable _ _
  have hD₀ : 0 ≤ D := by dsimp only [D]; positivity
  have hBound (x : ℝ) (hx : x ∈ Icc a d) : |J (sStar + x)| ≤ N.indicator M x + D := by
    by_cases hn : x ∈ N
    · rw [indicator_of_mem hn]
      have hM₀ : 0 ≤ M x := by dsimp only [M]; positivity
      by_cases hx₀ : x = 0
      · subst x
        simp only [add_zero, J, sub_self, zero_mul, abs_zero]
        exact add_nonneg hM₀ hD₀
      exact (cancelledVelocityIntegrand_le hS hc hx₀ (hLowerNear x hn)
        (hRate _ (hDom x hx))).trans (le_add_of_nonneg_right hD₀)
    rw [indicator_of_notMem hn, zero_add]
    have hLower : b ≤ H (sStar + x) :=
      hLowerAway _ (hDom x hx) (by simpa only [add_sub_cancel_left] using hn)
    have hI : (H (sStar + x) ^ 3)⁻¹ ≤ (b ^ 3)⁻¹ := by
      have hCube : b ^ 3 ≤ H (sStar + x) ^ 3 := pow_le_pow_left₀ hb.le hLower _
      exact inv_anti₀ (pow_pos hb 3) hCube
    have hX : |x| ≤ S := by
      have hA := hx.1
      have hD := hx.2
      dsimp only [a] at hA
      dsimp only [d] at hD
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hK : 2 / S * |x| ≤ (2 : ℝ) := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hS).mpr (mul_le_mul_of_nonneg_left hX (by norm_num))
    change |(velocityKernel S s₀ (sStar + x) - velocityKernel S s₀ sStar) *
      ((H (sStar + x) ^ 3)⁻¹ * Ht (sStar + x))| ≤ D
    rw [velocityKernel_sub_velocityKernel, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / S), abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (hPos _).le 3))]
    calc
      _ ≤ 2 * ((H (sStar + x) ^ 3)⁻¹ * C) :=
        mul_le_mul hK (mul_le_mul_of_nonneg_left (hRate _ (hDom x hx))
          (inv_nonneg.mpr (pow_nonneg (hPos _).le 3)))
          (mul_nonneg (inv_nonneg.mpr (pow_nonneg (hPos _).le 3)) (abs_nonneg _)) (by norm_num)
      _ ≤ 2 * ((b ^ 3)⁻¹ * C) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hI hC) (by norm_num)
      _ = D := by dsimp only [D]; ring
  have hVel := labelVelocity_eq_integral_kernel_sub hS hG hv hv' s₀ hMean
    (velocityKernel S s₀ sStar)
  change v s₀ = (∫ s in s₀..s₀ + S, J s) at hVel
  have hTranslate : (∫ x in a..d, J (sStar + x)) = ∫ s in s₀..s₀ + S, J s := by
    have ha : sStar + a = s₀ := by dsimp only [a]; ring
    have hd : sStar + d = s₀ + S := by dsimp only [d]; ring
    rw [intervalIntegral.integral_comp_add_left, ha, hd]
  have hCount : (∫ x in a..d, N.indicator M x) = ∫ x in N, M x := by
    rw [intervalIntegral.integral_of_le hab, integral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hNearSub]
  have hWidth : d - a = S := by dsimp only [a, d]; ring
  rw [hVel, ← hTranslate]
  calc
    _ ≤ ∫ x in a..d, |J (sStar + x)| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ x in a..d, N.indicator M x + D :=
      intervalIntegral.integral_mono_on hab
        ((hJ.comp (continuous_const.add continuous_id)).abs.intervalIntegrable _ _)
        (hMI.add hDI) hBound
    _ = _ := by
      rw [intervalIntegral.integral_add hMI hDI, hCount, intervalIntegral.integral_const,
        hWidth, smul_eq_mul]

end

end DropFormation.Manuscript.AppG.Prop01VelocityIntegral
