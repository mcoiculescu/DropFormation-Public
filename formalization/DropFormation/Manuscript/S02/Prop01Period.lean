import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Proposition 2.1, radius and period identities

These are the last steps in Proposition 2.1. The transformed section-force
identity and the derivative of the inverse label map are the inputs supplied
by the preceding part of its proof.
-/

namespace DropFormation.Manuscript.S02.Prop01Period

open MeasureTheory

/-- Substitution of the section-force error into the material radius law. -/
theorem radiusLaw {γ η H T E velocityGradient radiusRate : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (hH : 0 < H)
    (hError : E = T - γ * H - 3 * η * H ^ 2 * velocityGradient)
    (hRate : radiusRate = -(H * velocityGradient) / 2) :
    radiusRate = (γ / (6 * η)) * (1 - (T - E) / (γ * H)) := by
  rw [hRate, hError]
  field_simp [ne_of_gt hγ, ne_of_gt hη, ne_of_gt hH]
  ring

/-- Integrating the derivative of the inverse volume label gives the axial period. -/
theorem periodLength {L S : ℝ} {H z : ℝ → ℝ}
    (hH : Continuous H) (hPositive : ∀ s, 0 < H s)
    (hz : ∀ s, HasDerivAt z ((H s ^ 2)⁻¹) s)
    (hzPeriod : z S = z 0 + L) :
    L = ∫ s in 0..S, (H s ^ 2)⁻¹ := by
  have hInverse : Continuous (fun s => (H s ^ 2)⁻¹) :=
    (hH.pow 2).inv₀ fun s => pow_ne_zero 2 (ne_of_gt (hPositive s))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hz s)
    (hInverse.intervalIntegrable 0 S), hzPeriod]
  ring

/-- Periodicity of the mean velocity gives the tension quotient in volume labels. -/
theorem tensionQuotient {S γ η T : ℝ} {H E z velocity velocityGradient : ℝ → ℝ}
    (hS : 0 < S) (hH : Continuous H) (hPositive : ∀ s, 0 < H s)
    (hE : Continuous E) (hGradient : Continuous velocityGradient)
    (hz : ∀ s, HasDerivAt z ((H s ^ 2)⁻¹) s)
    (hVelocity : ∀ x, HasDerivAt velocity (velocityGradient x) x)
    (hVelocityPeriod : velocity (z S) = velocity (z 0))
    (hError : ∀ s, E s = T - γ * H s - 3 * η * H s ^ 2 * velocityGradient (z s)) :
    T = (γ * (∫ s in 0..S, (H s ^ 3)⁻¹) + ∫ s in 0..S, E s * (H s ^ 4)⁻¹) /
      (∫ s in 0..S, (H s ^ 4)⁻¹) := by
  have hInverse (k : ℕ) : Continuous (fun s => (H s ^ k)⁻¹) :=
    (hH.pow k).inv₀ fun s => pow_ne_zero k (ne_of_gt (hPositive s))
  have hzContinuous : Continuous z := continuous_iff_continuousAt.mpr fun s =>
    (hz s).continuousAt
  have hPrimitive :
      ∀ s, HasDerivAt (velocity ∘ z) (velocityGradient (z s) * (H s ^ 2)⁻¹) s :=
    fun s => (hVelocity (z s)).comp s (hz s)
  have hZero : (∫ s in 0..S, velocityGradient (z s) * (H s ^ 2)⁻¹) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hPrimitive s)
      (((hGradient.comp hzContinuous).mul (hInverse 2)).intervalIntegrable 0 S)]
    exact sub_eq_zero.mpr hVelocityPeriod
  have hPoint (s : ℝ) :
      T * (H s ^ 4)⁻¹ - (γ * (H s ^ 3)⁻¹ + E s * (H s ^ 4)⁻¹) =
        (3 * η) * (velocityGradient (z s) * (H s ^ 2)⁻¹) := by
    rw [hError s]
    field_simp [ne_of_gt (hPositive s)]
    ring
  have hBalance :
      (∫ s in 0..S, T * (H s ^ 4)⁻¹ - (γ * (H s ^ 3)⁻¹ + E s * (H s ^ 4)⁻¹)) = 0 := by
    simp only [hPoint, intervalIntegral.integral_const_mul, hZero, mul_zero]
  have hTerm₄ : IntervalIntegrable (fun s => T * (H s ^ 4)⁻¹) volume 0 S :=
    (continuous_const.mul (hInverse 4)).intervalIntegrable 0 S
  have hTerm₃ : IntervalIntegrable (fun s => γ * (H s ^ 3)⁻¹) volume 0 S :=
    (continuous_const.mul (hInverse 3)).intervalIntegrable 0 S
  have hTermE : IntervalIntegrable (fun s => E s * (H s ^ 4)⁻¹) volume 0 S :=
    (hE.mul (hInverse 4)).intervalIntegrable 0 S
  rw [intervalIntegral.integral_sub hTerm₄ (hTerm₃.add hTermE),
    intervalIntegral.integral_add hTerm₃ hTermE] at hBalance
  simp only [intervalIntegral.integral_const_mul] at hBalance
  have hDenom : 0 < ∫ s in 0..S, (H s ^ 4)⁻¹ :=
    intervalIntegral.integral_pos hS (hInverse 4).continuousOn
      (fun s _ => inv_nonneg.mpr (pow_nonneg (hPositive s).le 4))
      ⟨0, ⟨le_rfl, hS.le⟩, inv_pos.mpr (pow_pos (hPositive 0) 4)⟩
  exact (eq_div_iff (ne_of_gt hDenom)).2 (sub_eq_zero.mp hBalance)

end DropFormation.Manuscript.S02.Prop01Period
