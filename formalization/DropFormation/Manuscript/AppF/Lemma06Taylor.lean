import DropFormation.Manuscript.S06.Prop01Local
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Taylor factor at the centre of the signed chart

The quadratic factor in the signed chart extends to the critical label as
the integral of the second derivative against `1 - v` on `[0,1]`.
-/

namespace DropFormation.Manuscript.AppF.Lemma06Taylor

open MeasureTheory Set

/-- The quadratic Taylor remainder coefficient, evaluated through the centre. -/
noncomputable def weightedQuadraticFactor (f₂ : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, (1 - v) * f₂ (x₀ + v * (x - x₀))

/-- At the centre the Taylor factor is half of the second derivative. -/
@[simp] theorem weightedQuadraticFactor_same (f₂ : ℝ → ℝ) (x₀ : ℝ) :
    weightedQuadraticFactor f₂ x₀ x₀ = f₂ x₀ / 2 := by
  simp only [weightedQuadraticFactor, sub_self, mul_zero, add_zero,
    intervalIntegral.integral_mul_const]
  have hWeight : (∫ v in (0 : ℝ)..1, 1 - v) = 1 / 2 := by
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun v : ℝ => v)
      (continuous_const.intervalIntegrable 0 1)
      (continuous_id.intervalIntegrable 0 1)]
    norm_num [intervalIntegral.integral_const, integral_id]
  rw [hWeight]
  ring

/-- The integral factor varies continuously with both its endpoints and a
continuous family of second derivatives. -/
theorem continuous_weightedQuadraticFactor_param {A : Type*}
    [TopologicalSpace A] [FirstCountableTopology A] [LocallyCompactSpace A]
    {f₂ : A → ℝ → ℝ} {x₀ x : A → ℝ} (hf₂ : Continuous (Function.uncurry f₂))
    (hx₀ : Continuous x₀) (hx : Continuous x) :
    Continuous (fun a => weightedQuadraticFactor (f₂ a) (x₀ a) (x a)) := by
  let F (a : A) (v : ℝ) := (1 - v) * f₂ a (x₀ a + v * (x a - x₀ a))
  have hPath : Continuous (fun p : A × ℝ => (p.1, x₀ p.1 + p.2 * (x p.1 - x₀ p.1))) :=
    continuous_fst.prodMk ((hx₀.comp continuous_fst).add
      (continuous_snd.mul ((hx.sub hx₀).comp continuous_fst)))
  have hF : Continuous (Function.uncurry F) :=
    (continuous_const.sub continuous_snd).mul (hf₂.comp hPath)
  have hIntegral := continuous_parametric_integral_of_continuous
    (μ := volume) hF (s := Icc (0 : ℝ) 1) isCompact_Icc
  simpa only [weightedQuadraticFactor, F,
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    integral_Icc_eq_integral_Ioc] using hIntegral

theorem continuous_weightedQuadraticFactor {f₂ : ℝ → ℝ} (hf₂ : Continuous f₂) (x₀ : ℝ) :
    Continuous (weightedQuadraticFactor f₂ x₀) :=
  continuous_weightedQuadraticFactor_param (f₂ := fun (_ : ℝ) => f₂)
    (x₀ := fun _ => x₀) (x := id) (hf₂.comp continuous_snd) continuous_const continuous_id

/-- Taylor's formula at a stationary point, including equality of the two
arguments. The integral is the same quadratic factor used in Proposition 6.1. -/
theorem sub_eq_sq_mul_weightedQuadraticFactor_of_hasDerivAt {f f₁ f₂ : ℝ → ℝ}
    {x₀ x : ℝ} (hf₁ : ∀ y, HasDerivAt f (f₁ y) y)
    (hf₂ : ∀ y, HasDerivAt f₁ (f₂ y) y) (hCont : Continuous f₂) (hStationary : f₁ x₀ = 0) :
    f x - f x₀ = (x - x₀) ^ 2 * weightedQuadraticFactor f₂ x₀ x := by
  by_cases heq : x = x₀
  · subst x
    simp
  let g (t : ℝ) := f (x₀ + t) - f x₀
  let g₁ (t : ℝ) := f₁ (x₀ + t)
  let g₂ (t : ℝ) := f₂ (x₀ + t)
  have hD : ∀ t ∈ uIcc 0 (x - x₀), HasDerivAt g (g₁ t) t := by
    intro t _
    have ht := ((hf₁ (x₀ + t)).comp t ((hasDerivAt_id t).const_add x₀)).sub_const (f x₀)
    simpa only [g, g₁, Function.comp_apply, id_eq, mul_one] using ht
  have hD' : ∀ t ∈ uIcc 0 (x - x₀), HasDerivAt g₁ (g₂ t) t := by
    intro t _
    have hShift : HasDerivAt (fun y => x₀ + y) 1 t := (hasDerivAt_id t).const_add x₀
    have ht : HasDerivAt g₁ (g₂ t * 1) t := (hf₂ (x₀ + t)).comp t hShift
    simpa only [mul_one] using ht
  have hC : Continuous g₂ := hCont.comp (continuous_const.add continuous_id)
  have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr heq
  have hAverage := S06.Prop01Local.quadratic_factor_eq_average hne
    (show g 0 = 0 by simp [g]) (show g₁ 0 = 0 by simpa only [g₁, add_zero] using hStationary)
    hD hD' hC.continuousOn
  have hShift : x₀ + (x - x₀) = x := by ring
  have hAverage' : (f x - f x₀) / (x - x₀) ^ 2 = weightedQuadraticFactor f₂ x₀ x := by
    simpa only [g, g₂, hShift, weightedQuadraticFactor] using hAverage
  exact ((div_eq_iff (pow_ne_zero 2 hne)).mp hAverage').trans (mul_comm _ _)

/-- The Taylor factorization in the signed chart for a `C²` profile. -/
theorem sub_eq_sq_mul_weightedQuadraticFactor {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {x₀ : ℝ} (hStationary : deriv f x₀ = 0) (x : ℝ) :
    f x - f x₀ = (x - x₀) ^ 2 * weightedQuadraticFactor (deriv (deriv f)) x₀ x := by
  have hf' : ContDiff ℝ 1 (deriv f) := hf.deriv'
  exact sub_eq_sq_mul_weightedQuadraticFactor_of_hasDerivAt
    (fun y => (hf.differentiable (by norm_num) y).hasDerivAt)
    (fun y => (hf.differentiable_deriv_two y).hasDerivAt)
    hf'.continuous_deriv_one hStationary

end DropFormation.Manuscript.AppF.Lemma06Taylor
