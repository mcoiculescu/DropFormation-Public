import DropFormation.Manuscript.S08.BootstrapCoreTaylor
import DropFormation.Manuscript.S03.Prop01
import DropFormation.Manuscript.S04.Prop02Variation

/-!
The central-neck damping coefficient and the time integration in the
third and fourth spatial derivatives of the normalized height.
-/

namespace DropFormation.Manuscript.S08.BootstrapCoreDamping

open MeasureTheory Set
open BootstrapCoreTaylor Similarity S03.Prop01

private theorem responseRate_eq_q_sub_half {δ : ℝ} (hδ : 2 < δ) :
    responseRate δ = qOfDelta δ - 1 / 2 := by
  unfold responseRate qOfDelta
  field_simp [show δ - 1 ≠ 0 by linarith]
  ring

private theorem nine_tenths_lt_selected_rate : (9 / 10 : ℝ) < responseRate deltaZero := by
  have hHigh : deltaZero < 9 / 4 := by linarith only [deltaZero_bounds.2]
  have hDen : 0 < 2 * (deltaZero - 1) := by linarith only [two_lt_deltaZero]
  rw [responseRate_eq_q_sub_half two_lt_deltaZero]
  unfold qOfDelta
  have h : (9 / 10 : ℝ) + 1 / 2 < (2 * deltaZero - 1) / (2 * (deltaZero - 1)) := by
    apply (lt_div_iff₀ hDen).mpr
    linarith only [hHigh]
  linarith only [h]

/-- The tension error bound of the scalar bootstrap leaves room for the
half-rate damping of the third and fourth spatial jets. -/
theorem three_fourths_lt_rate_add {p : ℝ} (hp : |p| ≤ 3 / 2000) :
    (3 / 4 : ℝ) < responseRate deltaZero + p := by
  linarith only [nine_tenths_lt_selected_rate, (abs_le.mp hp).1]

/-- The scalar bootstrap bound implies the pointwise tension tolerance
used in the core, since the exponential factor is at most one. -/
theorem tension_small_of_bootstrap {p η μ t : ℝ} (hη : 0 ≤ η) (hμ : 0 ≤ μ)
    (hμ₁ : μ ≤ 1 / 100) (hη₁ : η ≤ 3 * μ / 20) (ht : 0 ≤ t)
    (hp : |p| ≤ η * Real.exp (-μ * t)) : |p| ≤ 3 / 2000 := by
  have hExp : Real.exp (-μ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) ht)
  exact hp.trans ((mul_le_of_le_one_right hη hExp).trans (by linarith only [hμ₁, hη₁]))

/-- The literal upper bound on the coefficient in the differentiated core
equation. It uses `X ≥ 1` and the tension identity at the centre. -/
theorem coefficient_le {q X p e₀ M₁ j : ℝ} (hX : 1 ≤ X) (hq₀ : 0 ≤ q)
    (hq : q = qOfDelta deltaZero + p + e₀) :
    u1 q X - e₀ - j * (responseRate deltaZero + p + M₁) ≤
      -(j - 2) * (responseRate deltaZero + p) + e₀ - j * M₁ := by
  have hDiv : q / X ^ 2 ≤ q := div_le_self hq₀ (one_le_pow₀ hX)
  unfold u1
  calc
    _ ≤ q - 1 + q - e₀ - j * (responseRate deltaZero + p + M₁) := by linarith only [hDiv]
    _ = _ := by
      rw [responseRate_eq_q_sub_half two_lt_deltaZero, hq]
      ring

/-- The coefficient is at most `-1/2` for orders three and four when the
centre forcing and modulation have the stated smallness. -/
theorem coefficient_le_neg_half {q X p e₀ M₁ j : ℝ} (hX : 1 ≤ X) (hq₀ : 0 ≤ q)
    (hq : q = qOfDelta deltaZero + p + e₀) (hp : |p| ≤ 3 / 2000)
    (hj : 3 ≤ j) (hj₄ : j ≤ 4) (hSmall : |e₀| + 4 * |M₁| ≤ 1 / 4) :
    u1 q X - e₀ - j * (responseRate deltaZero + p + M₁) ≤ -(1 / 2) := by
  have hRate := three_fourths_lt_rate_add hp
  have hRate₀ : 0 ≤ responseRate deltaZero + p := by linarith only [hRate]
  have hDamp : responseRate deltaZero + p ≤ (j - 2) * (responseRate deltaZero + p) := by
    calc
      _ = 1 * (responseRate deltaZero + p) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hj]) hRate₀
  have hM : -j * M₁ ≤ 4 * |M₁| := by
    calc
      -j * M₁ = j * -M₁ := by ring
      _ ≤ j * |M₁| := mul_le_mul_of_nonneg_left (neg_le_abs _) (by linarith only [hj])
      _ ≤ 4 * |M₁| := mul_le_mul_of_nonneg_right hj₄ (abs_nonneg _)
  exact (coefficient_le hX hq₀ hq).trans (by
    linarith only [hRate, hDamp, hM, hSmall, le_abs_self e₀])

/-- The affine characteristic points outward at both ends of the core.
The smallness is supplied by the modulation estimate after the radius is fixed. -/
theorem drift_lt_rate_mul_radius {p M₀ M₁ r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (hp : |p| ≤ 3 / 2000) (hSmall : |M₀| + |M₁| ≤ r / 4) :
    |M₀| < (responseRate deltaZero + p + M₁) * r := by
  have hRate := three_fourths_lt_rate_add hp
  have hM₀ : |M₀| ≤ r / 4 := by linarith only [hSmall, abs_nonneg M₁]
  have hM₁ : -(1 / 4 : ℝ) ≤ M₁ := by
    linarith only [hSmall, hr₁, abs_nonneg M₀, (abs_le.mp (le_refl |M₁|)).1]
  calc
    |M₀| ≤ r / 4 := hM₀
    _ = (1 / 4) * r := by ring
    _ < _ := mul_lt_mul_of_pos_right (by linarith only [hRate, hM₁]) hr

private theorem integral_half_kernel (T : ℝ) :
    (∫ r in (0 : ℝ)..T, Real.exp ((r - T) / 2) / 2) = 1 - Real.exp (-T / 2) := by
  have hD (r : ℝ) : HasDerivAt (fun s : ℝ => Real.exp ((s - T) / 2))
      (Real.exp ((r - T) / 2) / 2) r := by
    have h := (((hasDerivAt_id r).sub_const T).div_const 2).exp
    simpa only [id_eq, div_eq_mul_inv, one_mul] using h
  have hc : Continuous (fun r : ℝ => Real.exp ((r - T) / 2) / 2) :=
    (Real.continuous_exp.comp ((continuous_id.sub continuous_const).div_const _)).div_const _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hD r) (hc.intervalIntegrable 0 T)]
  simp

/-- Variation of constants preserves the undoubled target when the damping
is at least `1/2` and the total source is at most half the target. -/
theorem abs_le_of_damped_source {v coeff source : ℝ → ℝ} {T A : ℝ}
    (hT : 0 ≤ T) (hv : ContinuousOn v (Icc 0 T))
    (hc : ContinuousOn coeff (Icc 0 T)) (hs : ContinuousOn source (Icc 0 T))
    (hd : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt v (-coeff t * v t + source t) t)
    (hCoeff : ∀ t ∈ Icc (0 : ℝ) T, (1 / 2 : ℝ) ≤ coeff t)
    (hSource : ∀ t ∈ Icc (0 : ℝ) T, |source t| ≤ A / 2) (hInit : |v 0| ≤ A) :
    |v T| ≤ A := by
  let E (t : ℝ) := Real.exp (-(∫ r in t..T, coeff r))
  let W (t : ℝ) := Real.exp ((t - T) / 2)
  have hE₀ (t : ℝ) : 0 ≤ E t := Real.exp_nonneg _
  have hEc : ContinuousOn E (Icc 0 T) := by
    rw [← uIcc_of_le hT]
    exact Real.continuous_exp.comp_continuousOn
      (intervalIntegral.continuousOn_primitive_interval_left
        (show IntegrableOn coeff (uIcc 0 T) by rw [uIcc_of_le hT]; exact hc.integrableOn_Icc)).neg
  have hWc : Continuous W := Real.continuous_exp.comp ((continuous_id.sub continuous_const).div_const _)
  have hEW (t : ℝ) (ht : t ∈ Icc 0 T) : E t ≤ W t := by
    apply Real.exp_le_exp.mpr
    have hI : Icc t T ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_left ht.1
    have hIntegral := intervalIntegral.integral_mono_on ht.2
      (continuous_const.intervalIntegrable t T : IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ)) volume t T)
      ((hc.mono hI).intervalIntegrable_of_Icc ht.2) (fun r hr => hCoeff r (hI hr))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hIntegral
    linarith only [hIntegral]
  have hI : (∫ r in (0 : ℝ)..T, W r * (A / 2)) = A * (1 - W 0) := by
    calc
      _ = ∫ r in (0 : ℝ)..T, A * (Real.exp ((r - T) / 2) / 2) := by
        apply intervalIntegral.integral_congr
        intro r _
        dsimp only [W]
        ring
      _ = A * (1 - W 0) := by
        rw [intervalIntegral.integral_const_mul, integral_half_kernel]
        simp only [W, zero_sub]
  have hODE := S04.Prop02Variation.variation_of_constants hT hv hc hs hd
  change v T = E 0 * v 0 + ∫ r in 0..T, E r * source r at hODE
  rw [hODE]
  calc
    _ ≤ |E 0 * v 0| + |∫ r in (0 : ℝ)..T, E r * source r| := abs_add_le _ _
    _ ≤ E 0 * |v 0| + ∫ r in (0 : ℝ)..T, E r * |source r| := by
      rw [abs_mul, abs_of_nonneg (hE₀ 0)]
      refine add_le_add le_rfl ((intervalIntegral.abs_integral_le_integral_abs
        (f := fun r => E r * source r) hT).trans_eq ?_)
      apply intervalIntegral.integral_congr
      intro r _
      change |E r * source r| = E r * |source r|
      rw [abs_mul, abs_of_nonneg (hE₀ r)]
    _ ≤ W 0 * A + ∫ r in (0 : ℝ)..T, W r * (A / 2) := by
      apply add_le_add (mul_le_mul (hEW 0 ⟨le_rfl, hT⟩) hInit (abs_nonneg _) (Real.exp_nonneg _))
      refine intervalIntegral.integral_mono_on hT ((hEc.mul hs.abs).intervalIntegrable_of_Icc hT)
        ((hWc.mul continuous_const).intervalIntegrable 0 T) ?_
      intro r hr
      exact mul_le_mul (hEW r hr) (hSource r hr) (abs_nonneg _) (Real.exp_nonneg _)
    _ = A := by rw [hI]; ring

end DropFormation.Manuscript.S08.BootstrapCoreDamping
