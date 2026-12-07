import DropFormation.Manuscript.S04.Prop02Volterra
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition 4.2, material variation along a characteristic

The chart defect and its linear response satisfy a scalar equation along each
nonzero characteristic. An integrating factor controls its initial value
and the two source integrals.
-/

namespace DropFormation.Manuscript.S04.Prop02Variation

open Filter MeasureTheory Set

/-- The material derivatives of the inverse chart and the linear response
combine to give the equation for `F + B`. -/
theorem hasDerivAt_material_error {label chart response : ℝ → ℝ}
    {r γ p b W responseLabel : ℝ} (hLabelNe : label r ≠ 0)
    (hLabel : HasDerivAt label (γ * label r + p * label r * (1 + b)) r)
    (hChart : HasDerivAt chart ((γ + p) * chart r - W) r)
    (hResponse : HasDerivAt response (p * b + p * label r * (1 + b) * responseLabel) r) :
    HasDerivAt (fun u => chart u / label u - 1 + response u)
      (-(p * b) * (chart r / label r - 1 + response r) +
        (-(W / label r) + p * (b * response r + label r * (1 + b) * responseLabel))) r := by
  refine (((hChart.div hLabel hLabelNe).sub_const 1).add hResponse).congr_deriv ?_
  field_simp [hLabelNe]
  ring

/-- Variation of constants for the scalar material equation. -/
theorem variation_of_constants {value coeff source : ℝ → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hv : ContinuousOn value (Icc 0 σ)) (hc : ContinuousOn coeff (Icc 0 σ))
    (hs : ContinuousOn source (Icc 0 σ))
    (hd : ∀ r ∈ Ioo (0 : ℝ) σ, HasDerivAt value (-(coeff r) * value r + source r) r) :
    value σ = Real.exp (-(∫ r in 0..σ, coeff r)) * value 0 +
      ∫ r in 0..σ, Real.exp (-(∫ u in r..σ, coeff u)) * source r := by
  let A := fun r => ∫ u in (0 : ℝ)..r, coeff u
  have hAc : ContinuousOn A (Icc 0 σ) := by
    rw [← uIcc_of_le hσ]
    exact intervalIntegral.continuousOn_primitive_interval
      (show IntegrableOn coeff (uIcc 0 σ) by rw [uIcc_of_le hσ]; exact hc.integrableOn_Icc)
  have hExp : ContinuousOn (fun r => Real.exp (A r)) (Icc 0 σ) :=
    Real.continuous_exp.comp_continuousOn hAc
  have hDeriv (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) σ) :
      HasDerivAt (fun u => Real.exp (A u) * value u) (Real.exp (A r) * source r) r := by
    have hcI : IntervalIntegrable coeff volume 0 r :=
      (hc.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le
    have hcM := ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo
      (hc.mono Ioo_subset_Icc_self) r hr
    have hcAt := hc.continuousAt (mem_of_superset (Ioo_mem_nhds hr.1 hr.2) Ioo_subset_Icc_self)
    have hAd : HasDerivAt A (coeff r) r := intervalIntegral.integral_hasDerivAt_right hcI hcM hcAt
    exact (hAd.exp.mul (hd r hr)).congr_deriv (by ring)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hσ (hExp.mul hv) hDeriv
    ((hExp.mul hs).intervalIntegrable_of_Icc hσ)
  have hA₀ : A 0 = 0 := intervalIntegral.integral_same
  simp only [Pi.mul_apply, hA₀, Real.exp_zero, one_mul] at hFTC
  have hEnd : Real.exp (A σ) * value σ = value 0 + ∫ r in 0..σ, Real.exp (A r) * source r := by
    linarith only [hFTC]
  calc
    value σ = Real.exp (-A σ) * (Real.exp (A σ) * value σ) := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (-A σ) * value 0 +
        ∫ r in 0..σ, Real.exp (-A σ) * (Real.exp (A r) * source r) := by
      rw [hEnd, mul_add, intervalIntegral.integral_const_mul]
    _ = _ := by
      congr 1
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hσ]
      intro r hr
      have hFirst : IntervalIntegrable coeff volume 0 r :=
        (hc.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
      have hLast : IntervalIntegrable coeff volume r σ :=
        (hc.mono (Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc hr.2
      have hAr := intervalIntegral.integral_add_adjacent_intervals hFirst hLast
      change A r + (∫ u in r..σ, coeff u) = A σ at hAr
      change Real.exp (-A σ) * (Real.exp (A r) * source r) =
        Real.exp (-(∫ u in r..σ, coeff u)) * source r
      rw [← mul_assoc, ← Real.exp_add, show -A σ + A r = -(∫ u in r..σ, coeff u) by linarith]

/-- If the integral of the absolute coefficient is bounded by `cost`, the
same factor `exp cost` bounds both terms of the material evolution. -/
theorem abs_le_variation_of_constants {value coeff source : ℝ → ℝ} {σ cost : ℝ}
    (hσ : 0 ≤ σ) (hv : ContinuousOn value (Icc 0 σ)) (hc : ContinuousOn coeff (Icc 0 σ))
    (hs : ContinuousOn source (Icc 0 σ))
    (hd : ∀ r ∈ Ioo (0 : ℝ) σ, HasDerivAt value (-(coeff r) * value r + source r) r)
    (hCost : (∫ r in 0..σ, |coeff r|) ≤ cost) :
    |value σ| ≤ Real.exp cost * (|value 0| + ∫ r in 0..σ, |source r|) := by
  let E := fun r => Real.exp (-(∫ u in r..σ, coeff u))
  have hEc : ContinuousOn E (Icc 0 σ) := by
    rw [← uIcc_of_le hσ]
    exact Real.continuous_exp.comp_continuousOn
      (intervalIntegral.continuousOn_primitive_interval_left
        (show IntegrableOn coeff (uIcc 0 σ) by rw [uIcc_of_le hσ]; exact hc.integrableOn_Icc)).neg
  have hE (r : ℝ) (hr : r ∈ Icc (0 : ℝ) σ) : E r ≤ Real.exp cost := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ |∫ u in r..σ, coeff u| := neg_le_abs _
      _ ≤ ∫ u in r..σ, |coeff u| := intervalIntegral.abs_integral_le_integral_abs hr.2
      _ ≤ ∫ u in 0..σ, |coeff u| := by
        have hFirst : IntervalIntegrable (fun u => |coeff u|) volume 0 r :=
          (hc.abs.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
        have hLast : IntervalIntegrable (fun u => |coeff u|) volume r σ :=
          (hc.abs.mono (Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc hr.2
        have hEq := intervalIntegral.integral_add_adjacent_intervals hFirst hLast
        have hNonneg : 0 ≤ ∫ u in 0..r, |coeff u| :=
          intervalIntegral.integral_nonneg_of_forall hr.1 (fun _ => abs_nonneg _)
        linarith only [hEq, hNonneg]
      _ ≤ cost := hCost
  have hODE := variation_of_constants hσ hv hc hs hd
  change value σ = E 0 * value 0 + ∫ r in 0..σ, E r * source r at hODE
  rw [hODE]
  calc
    _ ≤ |E 0 * value 0| + |∫ r in 0..σ, E r * source r| := abs_add_le _ _
    _ ≤ E 0 * |value 0| + ∫ r in 0..σ, E r * |source r| := by
      rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      apply add_le_add (le_refl _)
      refine (intervalIntegral.abs_integral_le_integral_abs
        (μ := volume) (f := fun r => E r * source r) hσ).trans_eq ?_
      apply intervalIntegral.integral_congr
      intro r _
      change |E r * source r| = E r * |source r|
      rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    _ ≤ Real.exp cost * |value 0| + ∫ r in 0..σ, Real.exp cost * |source r| := by
      apply add_le_add (mul_le_mul_of_nonneg_right (hE 0 ⟨le_rfl, hσ⟩) (abs_nonneg _))
      exact intervalIntegral.integral_mono_on hσ
        ((hEc.mul hs.abs).intervalIntegrable_of_Icc hσ)
        ((continuousOn_const.mul hs.abs).intervalIntegrable_of_Icc hσ)
        (fun r hr => mul_le_mul_of_nonneg_right (hE r hr) (abs_nonneg _))
    _ = _ := by rw [intervalIntegral.integral_const_mul, mul_add]

private theorem integral_exp_decay_le {σ rate : ℝ} (hσ : 0 ≤ σ) (hRate : 0 < rate) :
    (∫ r in 0..σ, Real.exp (-rate * r)) ≤ 1 / rate := by
  rw [intervalIntegral.integral_of_le hσ]
  have hNeg := neg_lt_zero.mpr hRate
  calc
    _ ≤ ∫ r in Ioi (0 : ℝ), Real.exp (-rate * r) := by
      apply setIntegral_mono_set (integrableOn_exp_mul_Ioi hNeg 0)
      · exact ae_of_all _ (fun r => Real.exp_nonneg (-rate * r))
      · exact ae_of_all _ (fun _ hr => hr.1)
    _ = _ := by rw [integral_exp_mul_Ioi hNeg]; simp

/-- The coefficient `p b` has the bounded integral used for the material
integrating factor. For the selected profile, `modulationBound` is `δ₀ - 1`. -/
theorem integral_abs_tension_modulation_le {p b : ℝ → ℝ} {σ μ η modulationBound : ℝ}
    (hσ : 0 ≤ σ) (hμ : 0 < μ) (hη : 0 ≤ η) (hηSmall : η ≤ 3 * μ / 20)
    (hB : 0 ≤ modulationBound)
    (hpC : ContinuousOn p (Icc 0 σ)) (hbC : ContinuousOn b (Icc 0 σ))
    (hp : ∀ r ∈ Icc (0 : ℝ) σ, |p r| ≤ η * Real.exp (-μ * r))
    (hb : ∀ r ∈ Icc (0 : ℝ) σ, |b r| ≤ modulationBound) :
    (∫ r in 0..σ, |p r * b r|) ≤ 3 * modulationBound / 20 := by
  have hExp : Continuous (fun r : ℝ => Real.exp (-μ * r)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hpInt : IntervalIntegrable (fun r => |p r * b r|) volume 0 σ :=
    (hpC.mul hbC).abs.intervalIntegrable_of_Icc hσ
  have hMajor : IntervalIntegrable (fun r => (modulationBound * η) * Real.exp (-μ * r)) volume 0 σ :=
    (continuous_const.mul hExp).intervalIntegrable 0 σ
  calc
    _ ≤ ∫ r in 0..σ, (modulationBound * η) * Real.exp (-μ * r) := by
      refine intervalIntegral.integral_mono_on hσ hpInt hMajor (fun r hr => ?_)
      rw [abs_mul]
      calc
        _ ≤ (η * Real.exp (-μ * r)) * modulationBound :=
          mul_le_mul (hp r hr) (hb r hr) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    _ ≤ (modulationBound * η) * (1 / μ) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_exp_decay_le hσ hμ) (mul_nonneg hB hη)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hηSmall hB
      apply le_of_mul_le_mul_right ?_ hμ
      calc
        (modulationBound * η * (1 / μ)) * μ = modulationBound * η := by field_simp [hμ.ne']
        _ ≤ modulationBound * (3 * μ / 20) := h
        _ = _ := by ring


/-- The characteristic contraction transports a power of the label with the
common exponential weight. -/
theorem weighted_trajectory_power_le {r σ Λr Λ γ μ a power : ℝ}
    (hr : r ≤ σ) (hPower : 0 ≤ power) (hRate : μ ≤ γ * power)
    (hTrajectory : |Λr| ≤ Real.exp a * Real.exp (-γ * (σ - r)) * |Λ|) :
    Real.exp (-μ * r) * |Λr| ^ power ≤
      Real.exp (a * power) * Real.exp (-μ * σ) * |Λ| ^ power := by
  have hPowerBound := Real.rpow_le_rpow (abs_nonneg _) hTrajectory hPower
  rw [Real.mul_rpow (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (abs_nonneg _),
    Real.mul_rpow (Real.exp_nonneg _) (Real.exp_nonneg _), ← Real.exp_mul, ← Real.exp_mul] at hPowerBound
  have hExponent : -μ * r + (-γ * (σ - r)) * power ≤ -μ * σ := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hRate) (sub_nonneg.mpr hr)]
  calc
    _ ≤ Real.exp (-μ * r) * ((Real.exp (a * power) * Real.exp ((-γ * (σ - r)) * power)) * |Λ| ^ power) :=
      mul_le_mul_of_nonneg_left hPowerBound (Real.exp_nonneg _)
    _ = Real.exp (a * power) * Real.exp (-μ * r + (-γ * (σ - r)) * power) * |Λ| ^ power := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExponent) (Real.exp_nonneg _))
        (Real.rpow_nonneg (abs_nonneg _) _)

/-- The quadratic Volterra source is controlled by the common response
bound for `B` and `Λ B_Λ`. -/
theorem abs_quadratic_response_le {p b B Λ BΛ δ bound : ℝ}
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ δ - 1) (hBound : |B| + |Λ * BΛ| ≤ bound) :
    |p * (b * B + Λ * (1 + b) * BΛ)| ≤ |p| * (δ * bound) := by
  have hδ : 0 ≤ δ := by linarith
  have hProduct : |Λ * (1 + b) * BΛ| = (1 + b) * |Λ * BΛ| := by
    rw [show Λ * (1 + b) * BΛ = (1 + b) * (Λ * BΛ) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 1 + b)]
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc
    _ ≤ |b * B| + |Λ * (1 + b) * BΛ| := abs_add_le _ _
    _ = b * |B| + (1 + b) * |Λ * BΛ| := by rw [hProduct, abs_mul, abs_of_nonneg hb₀]
    _ ≤ δ * |B| + δ * |Λ * BΛ| := by
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    _ ≤ _ := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hBound hδ

/-- The small- and large-label regions give the two powers used for the
forcing term in the material variation estimate. -/
theorem forcing_weight_le (Λ : ℝ) {α ϑ θ : ℝ} (hϑ : 0 ≤ ϑ) (hα : ϑ ≤ α)
    (hθ : 0 ≤ θ) :
    min |Λ| 1 ^ α * (Real.sqrt (1 + Λ ^ 2)) ^ θ ≤
      (Real.sqrt 2) ^ θ * (|Λ| ^ ϑ + |Λ| ^ θ) := by
  by_cases hΛ : |Λ| ≤ 1
  · have hSq : Λ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg Λ]
    have hSqrt := Real.sqrt_le_sqrt (show 1 + Λ ^ 2 ≤ 2 by linarith)
    have hPow := Real.rpow_le_rpow (Real.sqrt_nonneg _) hSqrt hθ
    rw [min_eq_left hΛ]
    calc
      _ ≤ |Λ| ^ ϑ * (Real.sqrt 2) ^ θ :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hΛ hϑ hα)
          hPow (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
      _ ≤ _ := by
        rw [mul_comm (|Λ| ^ ϑ)]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
          (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  · have hΛ₁ : 1 ≤ |Λ| := le_of_not_ge hΛ
    have hSq : 1 ≤ Λ ^ 2 := by rw [← sq_abs]; nlinarith
    have hSqrt := Real.sqrt_le_sqrt (show 1 + Λ ^ 2 ≤ 2 * Λ ^ 2 by linarith)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq_eq_abs] at hSqrt
    rw [min_eq_right hΛ₁, Real.one_rpow, one_mul]
    calc
      _ ≤ (Real.sqrt 2 * |Λ|) ^ θ := Real.rpow_le_rpow (Real.sqrt_nonneg _) hSqrt hθ
      _ ≤ _ := by
        rw [Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _)]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _))
          (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

private theorem power_le_label_bracket (Λ : ℝ) {power θ : ℝ}
    (hPower : 0 ≤ power) (hle : power ≤ θ) :
    |Λ| ^ power ≤ (Real.sqrt (1 + Λ ^ 2)) ^ θ := by
  have hSqrt : |Λ| ≤ Real.sqrt (1 + Λ ^ 2) := by
    simpa only [Real.sqrt_sq_eq_abs] using
      Real.sqrt_le_sqrt (show Λ ^ 2 ≤ 1 + Λ ^ 2 by linarith)
  have hOne : 1 ≤ Real.sqrt (1 + Λ ^ 2) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1 ≤ 1 + Λ ^ 2 by linarith [sq_nonneg Λ])
  exact (Real.rpow_le_rpow (abs_nonneg _) hSqrt hPower).trans
    (Real.rpow_le_rpow_of_exponent_le hOne hle)

private theorem integral_abs_le_decay {f : ℝ → ℝ} {σ rate scale : ℝ}
    (hσ : 0 ≤ σ) (hr : 0 < rate) (hScale : 0 ≤ scale)
    (hf : ContinuousOn f (Icc 0 σ))
    (hBound : ∀ r ∈ Icc (0 : ℝ) σ, |f r| ≤ scale * Real.exp (-rate * r)) :
    (∫ r in 0..σ, |f r|) ≤ scale / rate := by
  have hExp : Continuous (fun r : ℝ => scale * Real.exp (-rate * r)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  calc
    _ ≤ ∫ r in 0..σ, scale * Real.exp (-rate * r) :=
      intervalIntegral.integral_mono_on hσ (hf.abs.intervalIntegrable_of_Icc hσ)
        (hExp.intervalIntegrable 0 σ) hBound
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul, div_eq_mul_inv, ← one_div]
      exact mul_le_mul_of_nonneg_left (integral_exp_decay_le hσ hr) hScale


/-- Integration of the material equation gives the two terms in the
variation estimate of Proposition 4.2. The quadratic constant is
independent of the forcing bounds and exponents. -/
theorem material_error_bound {value label coeff forcing quadratic : ℝ → ℝ}
    {σ a γ μ κ ϑ θ η d₀ εW cost Cq Cw : ℝ}
    (hσ : 0 ≤ σ) (hμ : 0 < μ) (hκ : μ < κ) (hϑ : 0 ≤ ϑ)
    (hθ : ϑ ≤ θ) (hRateϑ : μ ≤ γ * ϑ) (hRateθ : μ ≤ γ * θ)
    (hD₀ : 0 ≤ d₀) (hε : 0 ≤ εW) (hCq : 0 ≤ Cq) (hCw : 0 ≤ Cw)
    (hv : ContinuousOn value (Icc 0 σ)) (hc : ContinuousOn coeff (Icc 0 σ))
    (hf : ContinuousOn forcing (Icc 0 σ)) (hq : ContinuousOn quadratic (Icc 0 σ))
    (hd : ∀ r ∈ Ioo (0 : ℝ) σ,
      HasDerivAt value (-(coeff r) * value r + (forcing r + quadratic r)) r)
    (hCost : (∫ r in 0..σ, |coeff r|) ≤ cost)
    (hTrajectory : ∀ r ∈ Icc (0 : ℝ) σ,
      |label r| ≤ Real.exp a * Real.exp (-γ * (σ - r)) * |label σ|)
    (hInitial : |value 0| ≤ d₀ * |label 0| ^ ϑ)
    (hForce : ∀ r ∈ Icc (0 : ℝ) σ, |forcing r| ≤
      Cw * εW * Real.exp (-κ * r) * (|label r| ^ ϑ + |label r| ^ θ))
    (hQuadratic : ∀ r ∈ Icc (0 : ℝ) σ, |quadratic r| ≤
      Cq * η ^ 2 * Real.exp (-μ * r) * (Real.exp (-μ * r) * |label r| ^ ϑ)) :
    |value σ| ≤ Real.exp (-μ * σ) *
      ((Real.exp cost * (Cq * Real.exp (a * ϑ) / μ)) * η ^ 2 * |label σ| ^ ϑ +
        (Real.exp cost * (Real.exp (a * ϑ) + Cw * (Real.exp (a * ϑ) + Real.exp (a * θ)) / (κ - μ))) *
          (d₀ + εW) * (Real.sqrt (1 + label σ ^ 2)) ^ θ) := by
  let E := Real.exp (-μ * σ)
  let A := Real.exp (a * ϑ)
  let B := Real.exp (a * θ)
  let Y := |label σ| ^ ϑ
  let J := (Real.sqrt (1 + label σ ^ 2)) ^ θ
  let forceConstant := Cw * (A + B) / (κ - μ)
  have hθ₀ : 0 ≤ θ := hϑ.trans hθ
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hA : 0 ≤ A := Real.exp_nonneg _
  have hB : 0 ≤ B := Real.exp_nonneg _
  have hY : 0 ≤ Y := Real.rpow_nonneg (abs_nonneg _) _
  have hJ : 0 ≤ J := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hFC : 0 ≤ forceConstant := div_nonneg (mul_nonneg hCw (add_nonneg hA hB)) (sub_nonneg.mpr hκ.le)
  have hYJ : Y ≤ J := power_le_label_bracket (label σ) hϑ hθ
  have hϑBound (r : ℝ) (hr : r ∈ Icc (0 : ℝ) σ) :
      Real.exp (-μ * r) * |label r| ^ ϑ ≤ A * E * Y :=
    weighted_trajectory_power_le hr.2 hϑ hRateϑ (hTrajectory r hr)
  have hθBound (r : ℝ) (hr : r ∈ Icc (0 : ℝ) σ) :
      Real.exp (-μ * r) * |label r| ^ θ ≤ B * E * J := by
    exact (weighted_trajectory_power_le hr.2 hθ₀ hRateθ (hTrajectory r hr)).trans
      (mul_le_mul_of_nonneg_left (power_le_label_bracket (label σ) hθ₀ le_rfl) (mul_nonneg hB hE))
  have hInitialBound : |value 0| ≤ d₀ * (A * E * J) := by
    have h := hϑBound 0 ⟨le_rfl, hσ⟩
    simp only [mul_zero, Real.exp_zero, one_mul] at h
    exact hInitial.trans (mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_left hYJ (mul_nonneg hA hE))) hD₀)
  have hQuadBound : (∫ r in 0..σ, |quadratic r|) ≤ (Cq * η ^ 2 * A * E * Y) / μ := by
    refine integral_abs_le_decay hσ hμ (by positivity) hq (fun r hr => ?_)
    calc
      _ ≤ (Cq * η ^ 2 * Real.exp (-μ * r)) * (Real.exp (-μ * r) * |label r| ^ ϑ) := hQuadratic r hr
      _ ≤ (Cq * η ^ 2 * Real.exp (-μ * r)) * (A * E * Y) :=
        mul_le_mul_of_nonneg_left (hϑBound r hr) (by positivity)
      _ = _ := by ring
  have hForceBound : (∫ r in 0..σ, |forcing r|) ≤ (Cw * εW * (A + B) * E * J) / (κ - μ) := by
    refine integral_abs_le_decay hσ (sub_pos.mpr hκ) (by positivity) hf (fun r hr => ?_)
    have hExp : Real.exp (-κ * r) = Real.exp (-(κ - μ) * r) * Real.exp (-μ * r) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hMain := (hϑBound r hr).trans (mul_le_mul_of_nonneg_left hYJ (mul_nonneg hA hE))
    calc
      _ ≤ Cw * εW * Real.exp (-κ * r) * (|label r| ^ ϑ + |label r| ^ θ) := hForce r hr
      _ = (Cw * εW * Real.exp (-(κ - μ) * r)) *
          (Real.exp (-μ * r) * |label r| ^ ϑ + Real.exp (-μ * r) * |label r| ^ θ) := by
        rw [hExp]
        ring
      _ ≤ (Cw * εW * Real.exp (-(κ - μ) * r)) * (A * E * J + B * E * J) :=
        mul_le_mul_of_nonneg_left (add_le_add hMain (hθBound r hr)) (by positivity)
      _ = _ := by ring
  have hfInt : IntervalIntegrable (fun r => |forcing r|) volume 0 σ := hf.abs.intervalIntegrable_of_Icc hσ
  have hqInt : IntervalIntegrable (fun r => |quadratic r|) volume 0 σ := hq.abs.intervalIntegrable_of_Icc hσ
  have hSource : (∫ r in 0..σ, |forcing r + quadratic r|) ≤
      (∫ r in 0..σ, |forcing r|) + ∫ r in 0..σ, |quadratic r| := by
    rw [← intervalIntegral.integral_add hfInt hqInt]
    exact intervalIntegral.integral_mono_on hσ ((hf.add hq).abs.intervalIntegrable_of_Icc hσ)
      (hfInt.add hqInt) (fun r _ => abs_add_le _ _)
  have hData : A * d₀ + forceConstant * εW ≤ (A + forceConstant) * (d₀ + εW) := by
    nlinarith only [mul_nonneg hA hε, mul_nonneg hFC hD₀]
  calc
    _ ≤ Real.exp cost * (|value 0| + ∫ r in 0..σ, |forcing r + quadratic r|) :=
      abs_le_variation_of_constants hσ hv hc (hf.add hq) hd hCost
    _ ≤ Real.exp cost * (d₀ * (A * E * J) +
        ((Cw * εW * (A + B) * E * J) / (κ - μ) + (Cq * η ^ 2 * A * E * Y) / μ)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hInitialBound (hSource.trans (add_le_add hForceBound hQuadBound))) (Real.exp_nonneg _)
    _ = E * (Real.exp cost * (Cq * A / μ) * η ^ 2 * Y +
        Real.exp cost * (A * d₀ + forceConstant * εW) * J) := by
      dsimp [forceConstant]
      simp only [div_eq_mul_inv]
      ring
    _ ≤ E * (Real.exp cost * (Cq * A / μ) * η ^ 2 * Y +
        (Real.exp cost * ((A + forceConstant) * (d₀ + εW))) * J) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hData (Real.exp_nonneg _)) hJ)) hE
    _ = _ := by simp only [E, A, B, Y, J, forceConstant, mul_assoc]


/-- The normalized slope defect controls the initial ratio defect on either
side of the centre. -/
theorem initial_ratio_defect_le {chart slope : ℝ → ℝ} {Λ d₀ ϑ : ℝ}
    (hΛ : Λ ≠ 0) (hD₀ : 0 ≤ d₀) (hϑ : 0 ≤ ϑ) (hCenter : chart 0 = 0)
    (hSlopeCenter : slope 0 = 1)
    (hSlopeC : ContinuousOn slope (uIcc 0 Λ))
    (hDerivative : ∀ u ∈ uIcc (0 : ℝ) Λ, HasDerivAt chart (slope u) u)
    (hSlope : ∀ u ∈ uIcc (0 : ℝ) Λ, u ≠ 0 → |slope u - 1| ≤ d₀ * |u| ^ ϑ) :
    |chart Λ / Λ - 1| ≤ d₀ * |Λ| ^ ϑ := by
  have hDerivative' (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) Λ) :
      HasDerivAt (fun t => chart t - t) (slope u - 1) u :=
    (hDerivative u hu).sub (hasDerivAt_id u)
  have hInt : IntervalIntegrable (fun u => slope u - 1) volume 0 Λ :=
    (hSlopeC.sub continuousOn_const).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hDerivative' hInt
  simp only [hCenter, sub_zero] at hFTC
  have hAbs (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) Λ) : |u| ≤ |Λ| := by
    simpa only [Real.dist_eq, zero_sub, abs_neg] using Real.dist_left_le_of_mem_uIcc hu
  have hBound : |∫ u in 0..Λ, slope u - 1| ≤ (d₀ * |Λ| ^ ϑ) * |Λ| := by
    rw [← Real.norm_eq_abs]
    simpa only [sub_zero] using (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := Λ) (f := fun u => slope u - 1) (C := d₀ * |Λ| ^ ϑ) (fun u hu => by
        rw [Real.norm_eq_abs]
        by_cases huz : u = 0
        · rw [huz, hSlopeCenter, sub_self, abs_zero]
          exact mul_nonneg hD₀ (Real.rpow_nonneg (abs_nonneg _) _)
        · exact (hSlope u (uIoc_subset_uIcc hu) huz).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hAbs u (uIoc_subset_uIcc hu)) hϑ) hD₀)))
  rw [show chart Λ / Λ - 1 = (chart Λ - Λ) / Λ by rw [sub_div, div_self hΛ],
    abs_div, div_le_iff₀ (abs_pos.mpr hΛ), ← hFTC]
  exact hBound


/-- Dividing the prescribed physical forcing bound by a nonzero label gives
the forcing source used in the material equation. -/
theorem abs_forcing_div_label_le {W Λ εW κ r α ϑ θ : ℝ}
    (hΛ : Λ ≠ 0) (hε : 0 ≤ εW) (hϑ : 0 ≤ ϑ) (hα : ϑ ≤ α) (hθ : 0 ≤ θ)
    (hW : |W| ≤ εW * Real.exp (-κ * r) * |Λ| * min |Λ| 1 ^ α * (Real.sqrt (1 + Λ ^ 2)) ^ θ) :
    |-(W / Λ)| ≤ (Real.sqrt 2) ^ θ * εW * Real.exp (-κ * r) * (|Λ| ^ ϑ + |Λ| ^ θ) := by
  rw [abs_neg, abs_div, div_le_iff₀ (abs_pos.mpr hΛ)]
  calc
    _ ≤ εW * Real.exp (-κ * r) * |Λ| * min |Λ| 1 ^ α * (Real.sqrt (1 + Λ ^ 2)) ^ θ := hW
    _ = (εW * Real.exp (-κ * r) * |Λ|) * (min |Λ| 1 ^ α * (Real.sqrt (1 + Λ ^ 2)) ^ θ) := by ring
    _ ≤ (εW * Real.exp (-κ * r) * |Λ|) * ((Real.sqrt 2) ^ θ * (|Λ| ^ ϑ + |Λ| ^ θ)) :=
      mul_le_mul_of_nonneg_left (forcing_weight_le Λ hϑ hα hθ) (by positivity)
    _ = _ := by ring

/-- The weighted Volterra estimate and the tension bootstrap give the
quadratic source bound with a profile-dependent coefficient. -/
theorem abs_weighted_quadratic_response_le {p b B Λ BΛ δ Cb η μ r ϑ : ℝ}
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ δ - 1) (hCb : 0 ≤ Cb) (hη : 0 ≤ η)
    (hp : |p| ≤ η * Real.exp (-μ * r))
    (hB : |B| + |Λ * BΛ| ≤ Cb * η * Real.exp (-μ * r) * |Λ| ^ ϑ) :
    |p * (b * B + Λ * (1 + b) * BΛ)| ≤
      (δ * Cb) * η ^ 2 * Real.exp (-μ * r) * (Real.exp (-μ * r) * |Λ| ^ ϑ) := by
  have hδ : 0 ≤ δ := by linarith
  calc
    _ ≤ |p| * (δ * (Cb * η * Real.exp (-μ * r) * |Λ| ^ ϑ)) := abs_quadratic_response_le hb₀ hb₁ hB
    _ ≤ (η * Real.exp (-μ * r)) * (δ * (Cb * η * Real.exp (-μ * r) * |Λ| ^ ϑ)) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by ring


open DropFormation.Similarity
open DropFormation.Manuscript.S04.Prop02Volterra

private theorem response_along_continuity {δ σ : ℝ} (hδ : 2 < δ) {p label : ℝ → ℝ}
    (hp : Continuous p) (hLabel : Continuous label) :
    Continuous (fun t => chartLinearResponse δ hδ p t (label t)) ∧
      ContinuousOn (fun t => deriv (chartLinearResponse δ hδ p t) (label t)) (Icc 0 σ) := by
  let E (z : ℝ × ℝ) := Real.exp (-responseRate δ * (z.1 - z.2))
  let b := responseModulation δ hδ
  have hE : Continuous E := by unfold E; fun_prop
  have hArg : Continuous (fun z : ℝ × ℝ => E z * label z.1) := hE.mul (hLabel.comp continuous_fst)
  have hF : Continuous (fun z : ℝ × ℝ => p z.2 * b (E z * label z.1)) :=
    (hp.comp continuous_snd).mul ((continuous_responseModulation δ hδ).comp hArg)
  have hDb : Continuous (deriv b) :=
    continuous_iff_continuousAt.mpr (fun t => (responseModulation_analyticAt δ hδ t).deriv.continuousAt)
  have hF' : Continuous (fun z : ℝ × ℝ => p z.2 * (deriv b (E z * label z.1) * E z)) :=
    (hp.comp continuous_snd).mul ((hDb.comp hArg).mul hE)
  constructor
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun t r => p r * b (E (t, r) * label t)) (μ := volume) hF continuous_id
  · have hInt := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (a₀ := 0) (f := fun t r => p r * (deriv b (E (t, r) * label t) * E (t, r)))
        (μ := volume) hF' continuous_id
    refine hInt.continuousOn.congr fun r hr => ?_
    exact (hasDerivAt_chartLinearResponse hδ hr.1 hp (label r)).deriv

/-- The material error estimate with the actual Volterra response and the
prescribed forcing from the chart equation. -/
theorem variation_chartLinearResponse_bound {δ σ a μ κ α θ η d₀ εW : ℝ}
    (hδ : 2 < δ) (hσ : 0 ≤ σ) (hμ : 0 < μ) (hη : 0 ≤ η) (hηSmall : η ≤ 3 * μ / 20)
    (hD₀ : 0 ≤ d₀) (hε : 0 ≤ εW) (hϑTwo : μ / responseRate δ < 2)
    (hϑα : μ / responseRate δ ≤ α) (hϑθ : μ / responseRate δ ≤ θ)
    (hκ : θ * responseRate δ < κ) {p label chart W : ℝ → ℝ}
    (hpC : Continuous p) (hLabelC : Continuous label)
    (hChartC : ContinuousOn chart (Icc 0 σ)) (hWC : ContinuousOn W (Icc 0 σ))
    (hLabelNe : ∀ r ∈ Icc (0 : ℝ) σ, label r ≠ 0)
    (hLabel : ∀ r ∈ Ioo (0 : ℝ) σ, HasDerivAt label
      (responseRate δ * label r + p r * label r * (1 + responseModulation δ hδ (label r))) r)
    (hChart : ∀ r ∈ Ioo (0 : ℝ) σ,
      HasDerivAt chart ((responseRate δ + p r) * chart r - W r) r)
    (hTension : ∀ r ∈ Icc (0 : ℝ) σ, |p r| ≤ η * Real.exp (-μ * r))
    (hTrajectory : ∀ r ∈ Icc (0 : ℝ) σ,
      |label r| ≤ Real.exp a * Real.exp (-responseRate δ * (σ - r)) * |label σ|)
    (hInitial : |chart 0 / label 0 - 1| ≤ d₀ * |label 0| ^ (μ / responseRate δ))
    (hForcing : ∀ r ∈ Icc (0 : ℝ) σ, |W r| ≤
      εW * Real.exp (-κ * r) * |label r| * min |label r| 1 ^ α * (Real.sqrt (1 + label r ^ 2)) ^ θ) :
    let ϑ := μ / responseRate δ
    let Cb := 3 * (δ - 1) * (((2 - ϑ)⁻¹ + ϑ⁻¹) / responseRate δ)
    let cost := 3 * (δ - 1) / 20
    let C₀ := Real.exp cost * (δ * Cb * Real.exp (a * ϑ) / μ)
    let C := Real.exp cost * (Real.exp (a * ϑ) +
      (Real.sqrt 2) ^ θ * (Real.exp (a * ϑ) + Real.exp (a * θ)) / (κ - μ))
    |chart σ / label σ - 1 + chartLinearResponse δ hδ p σ (label σ)| ≤ Real.exp (-μ * σ) *
      (C₀ * η ^ 2 * |label σ| ^ ϑ + C * (d₀ + εW) * (Real.sqrt (1 + label σ ^ 2)) ^ θ) := by
  let ϑ := μ / responseRate δ
  let Cb := 3 * (δ - 1) * (((2 - ϑ)⁻¹ + ϑ⁻¹) / responseRate δ)
  let cost := 3 * (δ - 1) / 20
  let b := fun t => responseModulation δ hδ (label t)
  let B := fun t => chartLinearResponse δ hδ p t (label t)
  let BΛ := fun t => deriv (chartLinearResponse δ hδ p t) (label t)
  let value := fun t => chart t / label t - 1 + B t
  let coeff := fun t => p t * b t
  let forcing := fun t => -(W t / label t)
  let quadratic := fun t => p t * (b t * B t + label t * (1 + b t) * BΛ t)
  have hγ := responseRate_pos hδ
  have hϑ : 0 < ϑ := div_pos hμ hγ
  have hΘ : 0 ≤ θ := hϑ.le.trans hϑθ
  have hδ₁ : 0 ≤ δ - 1 := by linarith
  have hδ₀ : 0 ≤ δ := by linarith
  have hSmall : 0 < 2 - ϑ := sub_pos.mpr hϑTwo
  have hCb : 0 ≤ Cb := by dsimp only [Cb]; positivity
  have hRateϑ : μ = responseRate δ * ϑ := by
    dsimp only [ϑ]
    field_simp [hγ.ne']
  have hRateθ : μ ≤ responseRate δ * θ :=
    hRateϑ.le.trans (mul_le_mul_of_nonneg_left hϑθ hγ.le)
  have hDecay : μ < κ := hRateθ.trans_lt (by simpa only [mul_comm] using hκ)
  have hbC : Continuous b := (continuous_responseModulation δ hδ).comp hLabelC
  obtain ⟨hBC, hBΛC⟩ := response_along_continuity (σ := σ) hδ hpC hLabelC
  have hValueC : ContinuousOn value (Icc 0 σ) :=
    ((hChartC.div hLabelC.continuousOn hLabelNe).sub continuousOn_const).add hBC.continuousOn
  have hCoeffC : ContinuousOn coeff (Icc 0 σ) := (hpC.mul hbC).continuousOn
  have hForceC : ContinuousOn forcing (Icc 0 σ) := (hWC.div hLabelC.continuousOn hLabelNe).neg
  have hQuadC : ContinuousOn quadratic (Icc 0 σ) :=
    hpC.continuousOn.mul ((hbC.mul hBC).continuousOn.add
      ((hLabelC.mul (continuous_const.add hbC)).continuousOn.mul hBΛC))
  have hbCap (r : ℝ) : b r ≤ δ - 1 := by
    exact (responseModulation_le_cap δ hδ (label r)).trans
      (mul_le_of_le_one_right hδ₁ (min_le_left _ _))
  have hbNonneg (r : ℝ) : 0 ≤ b r := responseModulation_nonneg δ hδ (label r)
  have hCost : (∫ r in 0..σ, |coeff r|) ≤ cost :=
    integral_abs_tension_modulation_le hσ hμ hη hηSmall hδ₁ hpC.continuousOn hbC.continuousOn hTension
      (fun r _ => by rw [abs_of_nonneg (hbNonneg r)]; exact hbCap r)
  have hMaterial (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) σ) :
      HasDerivAt value (-(coeff r) * value r + (forcing r + quadratic r)) r :=
    hasDerivAt_material_error (hLabelNe r (Ioo_subset_Icc_self hr)) (hLabel r hr) (hChart r hr)
      (hasDerivAt_chartLinearResponse_along_transport hδ hr.1.le hpC hLabelC (hLabel r hr))
  have hInitial' : |value 0| ≤ d₀ * |label 0| ^ ϑ := by
    simpa only [value, B, chartLinearResponse_zero_time, add_zero] using hInitial
  have hQuadratic (r : ℝ) (hr : r ∈ Icc (0 : ℝ) σ) : |quadratic r| ≤
      (δ * Cb) * η ^ 2 * Real.exp (-μ * r) * (Real.exp (-μ * r) * |label r| ^ ϑ) := by
    have hVolterra := chartLinearResponse_and_deriv_le_time_rate hδ hμ hϑTwo hr.1 hη hpC
      (fun u hu => hTension u ⟨hu.1, hu.2.trans hr.2⟩) (label r)
    apply abs_weighted_quadratic_response_le (hbNonneg r) (hbCap r) hCb hη (hTension r hr)
    exact hVolterra.trans_eq (by dsimp only [Cb, ϑ]; ring)
  exact material_error_bound hσ hμ hDecay hϑ.le hϑθ hRateϑ.le hRateθ hD₀ hε
    (mul_nonneg hδ₀ hCb) (Real.rpow_nonneg (Real.sqrt_nonneg _) _) hValueC hCoeffC hForceC hQuadC
    hMaterial hCost hTrajectory hInitial'
    (fun r hr => abs_forcing_div_label_le (hLabelNe r hr) hε hϑ.le hϑα hΘ (hForcing r hr)) hQuadratic

end DropFormation.Manuscript.S04.Prop02Variation
