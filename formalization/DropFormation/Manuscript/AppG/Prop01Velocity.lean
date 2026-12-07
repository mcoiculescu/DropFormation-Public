import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The mean axial velocity in Proposition G.1

Axial normalization and the differentiated inverse-label equation yield the
signed sawtooth representation. Subtracting its value at the pinch label then
removes one power of the exterior velocity singularity.
-/

namespace DropFormation.Manuscript.AppG.Prop01Velocity

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- One period of the signed kernel in the inverse-label velocity identity. -/
def velocityKernel (S s₀ s : ℝ) : ℝ :=
  1 - 2 * (s - s₀) / S

theorem hasDerivAt_velocityKernel (S s₀ s : ℝ) :
    HasDerivAt (velocityKernel S s₀) (-(2 / S)) s := by
  have hd : HasDerivAt (fun x : ℝ => 2 * (x - s₀) / S) (2 / S) s := by
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id s).sub_const s₀).const_mul (2 : ℝ)).div_const S
  exact hd.const_sub 1

/-- The normalized sectional flux integrates to zero after passing to volume labels. -/
theorem integral_labelVelocity_eq_zero {L S : ℝ} {h Q Z : ℝ → ℝ}
    (hh : Continuous h) (hpos : ∀ x, 0 < h x) (hQ : Continuous Q)
    (hQperiod : Function.Periodic Q L) (hQmean : (∫ x in 0..L, Q x) = 0)
    (hZ' : ∀ s, HasDerivAt Z ((h (Z s) ^ 2)⁻¹) s)
    (hZperiod : ∀ s, Z (s + S) = Z s + L) (s₀ : ℝ) :
    (∫ s in s₀..s₀ + S, Q (Z s) / (Real.pi * h (Z s) ^ 2)) = 0 := by
  let W (x : ℝ) := ∫ y in Z s₀..x, Q y / Real.pi
  have hQC : Continuous (fun x => Q x / Real.pi) := hQ.div_const _
  have hW' (x : ℝ) : HasDerivAt W (Q x / Real.pi) x :=
    intervalIntegral.integral_hasDerivAt_right (hQC.intervalIntegrable _ x)
      (hQC.stronglyMeasurableAtFilter volume (𝓝 x)) hQC.continuousAt
  have hZC : Continuous Z := continuous_iff_continuousAt.mpr fun s => (hZ' s).continuousAt
  have hInt : Continuous (fun s => Q (Z s) / (Real.pi * h (Z s) ^ 2)) :=
    (hQ.comp hZC).div (continuous_const.mul ((hh.comp hZC).pow 2)) fun s =>
      mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 (hpos (Z s)).ne')
  have hD (s : ℝ) : HasDerivAt (W ∘ Z) (Q (Z s) / (Real.pi * h (Z s) ^ 2)) s :=
    ((hW' (Z s)).comp s (hZ' s)).congr_deriv (by rw [← div_eq_mul_inv, div_div])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s)
    (hInt.intervalIntegrable _ _)]
  simp only [Function.comp_apply, W, intervalIntegral.integral_same, sub_zero, hZperiod,
    intervalIntegral.integral_div, hQperiod.intervalIntegral_add_eq (Z s₀) 0, zero_add,
    hQmean, zero_div]

/-- The affine kernel difference at the pinch label has one factor of signed distance. -/
theorem velocityKernel_sub_velocityKernel (S s₀ sStar x : ℝ) :
    velocityKernel S s₀ (sStar + x) - velocityKernel S s₀ sStar = -(2 / S) * x := by
  unfold velocityKernel
  ring

/-- Periodicity of the label velocity forces the differentiated radius term to have zero mean. -/
theorem integral_radiusTerm_eq_zero {S : ℝ} {v G : ℝ → ℝ}
    (hG : Continuous G) (hv : Function.Periodic v S)
    (hv' : ∀ s, HasDerivAt v (-(2 * G s)) s) (s₀ : ℝ) :
    (∫ s in s₀..s₀ + S, G s) = 0 := by
  have hFund := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hv' s) ((continuous_const.mul hG).neg.intervalIntegrable s₀ (s₀ + S))
  rw [hv s₀, sub_self, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hFund
  linarith

/-- The normalized inverse-label velocity is the pairing with the sawtooth kernel. -/
theorem labelVelocity_eq_integral_kernel {S : ℝ} {v G : ℝ → ℝ}
    (hS : 0 < S) (hG : Continuous G) (hv : Function.Periodic v S)
    (hv' : ∀ s, HasDerivAt v (-(2 * G s)) s) (s₀ : ℝ)
    (hMean : (∫ s in s₀..s₀ + S, v s) = 0) :
    v s₀ = ∫ s in s₀..s₀ + S, velocityKernel S s₀ s * G s := by
  let K := velocityKernel S s₀
  have hK : Continuous K := continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_velocityKernel S s₀ s).continuousAt
  have hvC : Continuous v := continuous_iff_continuousAt.mpr fun s => (hv' s).continuousAt
  have hProduct (s : ℝ) : HasDerivAt (fun x => K x * v x)
      (-(2 / S) * v s - 2 * (K s * G s)) s := by
    refine ((hasDerivAt_velocityKernel S s₀ s).fun_mul (hv' s)).congr_deriv ?_
    change -(2 / S) * v s + K s * -(2 * G s) = -(2 / S) * v s - 2 * (K s * G s)
    ring
  have hTerm₁ : IntervalIntegrable (fun s => -(2 / S) * v s) volume s₀ (s₀ + S) :=
    (continuous_const.mul hvC).intervalIntegrable _ _
  have hTerm₂ : IntervalIntegrable (fun s => 2 * (K s * G s)) volume s₀ (s₀ + S) :=
    (continuous_const.mul (hK.mul hG)).intervalIntegrable _ _
  have hFund := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hProduct s) (hTerm₁.sub hTerm₂)
  have hLeft : K s₀ = 1 := by simp [K, velocityKernel]
  have hRight : K (s₀ + S) = -1 := by
    norm_num [K, velocityKernel, mul_div_cancel_right₀ _ hS.ne']
  rw [intervalIntegral.integral_sub hTerm₁ hTerm₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hMean, hLeft, hRight, hv s₀] at hFund
  linarith

/-- The constant subtraction used to cancel the exterior kernel singularity. -/
theorem labelVelocity_eq_integral_kernel_sub {S : ℝ} {v G : ℝ → ℝ}
    (hS : 0 < S) (hG : Continuous G) (hv : Function.Periodic v S)
    (hv' : ∀ s, HasDerivAt v (-(2 * G s)) s) (s₀ : ℝ)
    (hMean : (∫ s in s₀..s₀ + S, v s) = 0) (b : ℝ) :
    v s₀ = ∫ s in s₀..s₀ + S, (velocityKernel S s₀ s - b) * G s := by
  have hK : Continuous (velocityKernel S s₀) := continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_velocityKernel S s₀ s).continuousAt
  have hTerm₁ : IntervalIntegrable (fun s => velocityKernel S s₀ s * G s) volume s₀ (s₀ + S) :=
    (hK.mul hG).intervalIntegrable _ _
  have hTerm₂ : IntervalIntegrable (fun s => b * G s) volume s₀ (s₀ + S) :=
    (continuous_const.mul hG).intervalIntegrable _ _
  simp only [sub_mul, intervalIntegral.integral_sub hTerm₁ hTerm₂,
    intervalIntegral.integral_const_mul, integral_radiusTerm_eq_zero hG hv hv' s₀, mul_zero, sub_zero]
  exact labelVelocity_eq_integral_kernel hS hG hv hv' s₀ hMean

end

end DropFormation.Manuscript.AppG.Prop01Velocity
