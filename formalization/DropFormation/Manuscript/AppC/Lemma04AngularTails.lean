import DropFormation.Manuscript.AppC.Lemma04AngularOffOrigin
import DropFormation.Manuscript.AppC.Lemma04KernelTailIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-!
# Integrated angular cylinder kernel tails

A positive frequency dilation rescales each differentiated off-zero tail.
The zeroth and first tails together give the bound for separated supports
in Lemma C.4.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace DropFormation.Manuscript.AppC.Lemma04AngularTails

open Lemma04AngularOffOrigin Lemma04OffZeroKernel

private theorem integrableOn_and_integral_norm_tail_of_dilate {a b d : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 < d) {F G : ℝ → ℂ}
    (hG : ∀ x : ℝ, x ≠ 0 → G x = b • F (x / a))
    (hF : IntegrableOn F {x : ℝ | d / a < |x|}) :
    IntegrableOn G {x : ℝ | d < |x|} ∧
      (∫ x : ℝ in {x : ℝ | d < |x|}, ‖G x‖) =
        (b * a) * ∫ x : ℝ in {x : ℝ | d / a < |x|}, ‖F x‖ := by
  let U : Set ℝ := {x | d < |x|}
  let V : Set ℝ := {x | d / a < |x|}
  have hU : MeasurableSet U :=
    measurableSet_lt continuous_const.measurable continuous_abs.measurable
  have hV : MeasurableSet V :=
    measurableSet_lt continuous_const.measurable continuous_abs.measurable
  have hUV (x : ℝ) : x ∈ U ↔ a⁻¹ * x ∈ V := by
    change d < |x| ↔ d / a < |a⁻¹ * x|
    rw [abs_mul, abs_of_pos (inv_pos.mpr ha), ← div_eq_inv_mul]
    exact (div_lt_div_iff_of_pos_right ha).symm
  have hindicator : U.indicator G = fun x : ℝ => b • V.indicator F (a⁻¹ * x) := by
    funext x
    by_cases hx : x ∈ U
    · have hx' : d < |x| := hx
      have hx₀ : x ≠ 0 := abs_ne_zero.mp (ne_of_gt (hd.trans hx'))
      rw [indicator_of_mem hx, indicator_of_mem ((hUV x).mp hx), hG x hx₀, div_eq_inv_mul]
    · rw [indicator_of_notMem hx,
        indicator_of_notMem (fun h => hx ((hUV x).mpr h)), smul_zero]
  have hI : Integrable (V.indicator F) := (integrable_indicator_iff hV).mpr hF
  have hGI : Integrable (U.indicator G) := by
    rw [hindicator]
    exact (hI.comp_mul_left' (inv_ne_zero ha.ne')).smul b
  refine ⟨(integrable_indicator_iff hU).mp hGI, ?_⟩
  have hnorm :
      (∫ x : ℝ, ‖U.indicator G x‖) = (b * a) * ∫ x : ℝ, ‖V.indicator F x‖ := by
    simp_rw [hindicator, norm_smul, Real.norm_of_nonneg hb]
    rw [integral_const_mul, Measure.integral_comp_inv_mul_left
      (fun x : ℝ => ‖V.indicator F x‖) a, abs_of_pos ha, smul_eq_mul]
    exact (mul_assoc b a _).symm
  rw [← integral_indicator hU, ← integral_indicator hV]
  simpa only [norm_indicator_eq_indicator_norm] using hnorm

/-- Each angular tail equals the corresponding raw tail at the rescaled
distance, with one inverse power of the frequency scale per derivative. -/
theorem cylinderAngularKernel_tailIntegral_eq {K R e d : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (hd : 0 < d) (j : ℕ)
    (hRaw : IntegrableOn (iteratedDeriv j (cylinderOffZero R e 0))
      {x : ℝ | d / (2 * Real.pi) < |x|}) :
    IntegrableOn (iteratedDeriv j (cylinderAngularOffZero R e)) {x : ℝ | d < |x|} ∧
      (∫ x : ℝ in {x : ℝ | d < |x|}, ‖iteratedDeriv j (cylinderAngularOffZero R e) x‖) =
        ((2 * Real.pi)⁻¹) ^ j *
          ∫ x : ℝ in {x : ℝ | d / (2 * Real.pi) < |x|},
            ‖iteratedDeriv j (cylinderOffZero R e 0) x‖ := by
  let a : ℝ := 2 * Real.pi
  have ha : 0 < a := mul_pos zero_lt_two Real.pi_pos
  have hG (x : ℝ) (hx : x ≠ 0) :
      iteratedDeriv j (cylinderAngularOffZero R e) x =
        a⁻¹ ^ (j + 1) • iteratedDeriv j (cylinderOffZero R e 0) (x / a) := by
    rw [iteratedDeriv_cylinderAngularOffZero hK hR he j hx,
      iteratedDeriv_cylinderOffZero hK hR he j (div_ne_zero hx ha.ne')]
  obtain ⟨hi, hmass⟩ := integrableOn_and_integral_norm_tail_of_dilate
    ha (pow_nonneg (inv_nonneg.mpr ha.le) (j + 1)) hd hG hRaw
  refine ⟨hi, ?_⟩
  have hfactor : a⁻¹ ^ (j + 1) * a = a⁻¹ ^ j := by
    rw [pow_succ, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]
  rw [hfactor] at hmass
  exact hmass

/-- Integrated angular tails of every classical derivative, uniformly in
the fixed-force parameters and the positive support gap. -/
theorem cylinderAngularKernel_uniform_tailIntegral {K : ℝ} (hK : 0 ≤ K) :
    ∃ c > 0, ∀ j : ℕ, ∃ C ≥ 0,
      ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K → ∀ d : ℝ, 0 < d →
        IntegrableOn (iteratedDeriv j (cylinderAngularOffZero R e)) {x : ℝ | d < |x|} ∧
          (∫ x : ℝ in {x : ℝ | d < |x|}, ‖iteratedDeriv j (cylinderAngularOffZero R e) x‖) ≤
            C * Real.exp (-c * d) / d ^ (j + 1) := by
  let a : ℝ := 2 * Real.pi
  have ha : 0 < a := mul_pos zero_lt_two Real.pi_pos
  obtain ⟨c, hc, hraw⟩ := cylinderKernel_uniform_tailIntegral hK
  refine ⟨c / a, div_pos hc ha, fun j => ?_⟩
  obtain ⟨C, hC, hj⟩ := hraw j
  refine ⟨a * C, mul_nonneg ha.le hC, fun R hR e he d hd => ?_⟩
  obtain ⟨hRint, hRbound⟩ := hj R hR e he (d / a) (div_pos hd ha)
  obtain ⟨hAngularInt, hmass⟩ := cylinderAngularKernel_tailIntegral_eq hK hR he hd j hRint
  refine ⟨hAngularInt, ?_⟩
  change _ = a⁻¹ ^ j *
    (∫ x : ℝ in {x : ℝ | d / a < |x|}, ‖iteratedDeriv j (cylinderOffZero R e 0) x‖) at hmass
  rw [hmass]
  calc
    _ ≤ a⁻¹ ^ j * (C * Real.exp (-c * (d / a)) / (d / a) ^ (j + 1)) :=
      mul_le_mul_of_nonneg_left hRbound (pow_nonneg (inv_nonneg.mpr ha.le) _)
    _ = (a * C) * Real.exp (-(c / a) * d) / d ^ (j + 1) := by
      rw [show -c * (d / a) = -(c / a) * d by ring, inv_pow, div_pow, pow_succ a j]
      field_simp [ha.ne', hd.ne']

/-- The combined angular tail needed for the separated-support commutator. -/
theorem cylinderAngularKernel_uniform_firstTail {K : ℝ} (hK : 0 ≤ K) :
    ∃ c > 0, ∃ C ≥ 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      ∀ d : ℝ, 0 < d →
        (∫ x : ℝ in {x : ℝ | d < |x|}, ‖cylinderAngularOffZero R e x‖) +
          (∫ x : ℝ in {x : ℝ | d < |x|}, ‖deriv (cylinderAngularOffZero R e) x‖) ≤
          C * (1 + d⁻¹ ^ 2) * Real.exp (-c * d) := by
  obtain ⟨c, hc, h⟩ := cylinderAngularKernel_uniform_tailIntegral hK
  obtain ⟨C₀, hC₀, h₀⟩ := h 0
  obtain ⟨C₁, hC₁, h₁⟩ := h 1
  refine ⟨c, hc, C₀ + C₁, add_nonneg hC₀ hC₁, fun R hR e he d hd => ?_⟩
  have h0 := (h₀ R hR e he d hd).2
  have h1 := (h₁ R hR e he d hd).2
  simp only [iteratedDeriv_zero, zero_add, pow_one] at h0
  simp only [iteratedDeriv_one] at h1
  have hFirst : d⁻¹ ≤ 1 + d⁻¹ ^ 2 := by
    nlinarith only [sq_nonneg (d⁻¹ - 1 / 2)]
  have hSecond : d⁻¹ ^ 2 ≤ 1 + d⁻¹ ^ 2 := le_add_of_nonneg_left zero_le_one
  let p := 1 + d⁻¹ ^ 2
  let E := Real.exp (-c * d)
  have h0' :
      (∫ x : ℝ in {x : ℝ | d < |x|}, ‖cylinderAngularOffZero R e x‖) ≤ C₀ * p * E := by
    calc
      _ ≤ C₀ * E / d := h0
      _ = C₀ * d⁻¹ * E := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFirst hC₀)
        (Real.exp_nonneg _)
  have h1' :
      (∫ x : ℝ in {x : ℝ | d < |x|}, ‖deriv (cylinderAngularOffZero R e) x‖) ≤ C₁ * p * E := by
    calc
      _ ≤ C₁ * E / d ^ 2 := h1
      _ = C₁ * d⁻¹ ^ 2 * E := by rw [div_eq_mul_inv, ← inv_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSecond hC₁)
        (Real.exp_nonneg _)
  exact (add_le_add h0' h1').trans_eq (by dsimp only [p, E]; ring)

end DropFormation.Manuscript.AppC.Lemma04AngularTails
