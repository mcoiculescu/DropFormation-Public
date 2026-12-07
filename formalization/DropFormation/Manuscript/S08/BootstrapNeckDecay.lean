import DropFormation.Manuscript.S03.Prop01
import DropFormation.Manuscript.S04.Prop02Asymptotics
import DropFormation.Manuscript.S04.Lemma01Decay
import DropFormation.Manuscript.S06.Prop01Tension

/-!
# Decay of the neck parameter and its signed endpoint weight
-/

namespace DropFormation.Manuscript.S08.BootstrapNeckDecay

open MeasureTheory Set
open Similarity
open S03.Prop01 (deltaZero two_lt_deltaZero deltaZero_bounds)
open S06.Prop01Tension (labelBracket)

/-- The decay rate of the neck parameter in logarithmic time. -/
noncomputable def gammaC : ℝ := (3 - deltaZero) * (qOfDelta deltaZero - 1)

theorem one_hundredth_lt_gammaC : (1 : ℝ) / 100 < gammaC := by
  have hδ : deltaZero < 9 / 4 := by linarith only [deltaZero_bounds.2]
  have hω : 3 / 4 < 3 - deltaZero := by linarith only [hδ]
  have hχ : (1 : ℝ) / 4 < qOfDelta deltaZero - 1 := by
    apply (lt_sub_iff_add_lt).2
    unfold qOfDelta
    apply (lt_div_iff₀ (show 0 < 2 * (deltaZero - 1) by linarith only [two_lt_deltaZero])).2
    linarith only [hδ]
  calc
    _ < (3 / 4 : ℝ) * (1 / 4 : ℝ) := by norm_num
    _ < (3 - deltaZero) * (1 / 4 : ℝ) := mul_lt_mul_of_pos_right hω (by norm_num)
    _ < gammaC := mul_lt_mul_of_pos_left hχ (by linarith only [hω])

theorem gammaC_pos : 0 < gammaC := (by norm_num : (0 : ℝ) < 1 / 100).trans one_hundredth_lt_gammaC

/-- The two provisional integral bounds cost exactly `4/5` in the neck scale. -/
theorem neck_parameter_decay {m l p M₁ : ℝ → ℝ} {χ δ σ : ℝ}
    (hσ : 0 ≤ σ) (hδ : 0 < δ)
    (hm : ∀ t ∈ Icc 0 σ, 0 < m t) (hl : ∀ t ∈ Icc 0 σ, 0 < l t)
    (hmc : ContinuousOn m (Icc 0 σ)) (hlc : ContinuousOn l (Icc 0 σ))
    (hmlog : ∀ t ∈ Ioo 0 σ, HasDerivAt (fun t => Real.log (m t)) (-χ - p t) t)
    (hllog : ∀ t ∈ Ioo 0 σ,
      HasDerivAt (fun t => Real.log (l t)) (-(δ * χ) - p t - M₁ t) t)
    (hp : IntervalIntegrable p volume 0 σ) (hM₁ : IntervalIntegrable M₁ volume 0 σ)
    (hP : (∫ t in (0 : ℝ)..σ, |p t|) ≤ 3 / 20)
    (hM : (∫ t in (0 : ℝ)..σ, |M₁ t|) ≤ 1 / 2) :
    m σ ^ 3 / l σ ≤ Real.exp (4 / 5) * (m 0 ^ 3 / l 0) *
      Real.exp (-((3 - δ) * χ) * σ) := by
  have hPabs := (intervalIntegral.abs_integral_le_integral_abs (f := p) hσ).trans hP
  have hMabs := (intervalIntegral.abs_integral_le_integral_abs (f := M₁) hσ).trans hM
  have hRatio : 0 ≤ m 0 ^ 3 / l 0 :=
    div_nonneg (pow_nonneg (hm 0 ⟨le_rfl, hσ⟩).le _) (hl 0 ⟨le_rfl, hσ⟩).le
  have hRate : (3 / δ - 1) * (δ * χ) = (3 - δ) * χ := by
    field_simp [hδ.ne']
  rw [S04.Prop02Asymptotics.mass_cubed_div_length hσ hδ.ne' hm hl hmc hlc hmlog hllog hp hM₁]
  calc
    _ ≤ (m 0 ^ 3 / l 0) * Real.exp (-((3 - δ) * χ) * σ + 4 / 5) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hRatio
      rw [neg_mul, hRate]
      linarith only [(abs_le.mp hPabs).1, (abs_le.mp hMabs).2]
    _ = _ := by rw [Real.exp_add]; ring

/-- Scaling the nonnegative signed radius by an exponential bounds the
corresponding growth of the Japanese bracket. -/
theorem labelBracket_le_exp_mul {L R A : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hScale : L ≤ Real.exp A * R) : labelBracket L ≤ Real.exp A * labelBracket R := by
  have hExpSq : (1 : ℝ) ≤ Real.exp A ^ (2 : ℕ) := by
    simpa only [one_pow] using
      (sq_le_sq₀ zero_le_one (Real.exp_nonneg A)).2 (Real.one_le_exp hA)
  have hLsq : L ^ (2 : ℕ) ≤ (Real.exp A * R) ^ (2 : ℕ) :=
    (sq_le_sq₀ hL (mul_nonneg (Real.exp_nonneg A) hR)).2 hScale
  have hSq : 1 + L ^ (2 : ℕ) ≤ Real.exp A ^ (2 : ℕ) * (1 + R ^ (2 : ℕ)) := by
    calc
      _ ≤ Real.exp A ^ (2 : ℕ) + (Real.exp A * R) ^ (2 : ℕ) := add_le_add hExpSq hLsq
      _ = _ := by rw [mul_pow, mul_add, mul_one]
  unfold labelBracket
  calc
    _ ≤ Real.sqrt (Real.exp A ^ (2 : ℕ) * (1 + R ^ (2 : ℕ))) := Real.sqrt_le_sqrt hSq
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg (Real.exp A)), Real.sqrt_sq (Real.exp_nonneg A)]

private theorem weighted_labelBracket_le {L R A v ν : ℝ}
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hA : 0 ≤ A) (hv : 0 ≤ v) (hν : 0 ≤ ν)
    (hScale : L ≤ Real.exp A * R) :
    v * labelBracket L ^ ν ≤ v * labelBracket R ^ ν * Real.exp (A * ν) := by
  have hPower := Real.rpow_le_rpow (show 0 ≤ labelBracket L from Real.sqrt_nonneg _)
    (labelBracket_le_exp_mul hL hR hA hScale) hν
  rw [Real.mul_rpow (Real.exp_nonneg A) (show 0 ≤ labelBracket R from Real.sqrt_nonneg _),
    ← Real.exp_mul] at hPower
  calc
    _ ≤ v * (Real.exp (A * ν) * labelBracket R ^ ν) := mul_le_mul_of_nonneg_left hPower hv
    _ = _ := by ring

/-- The signed endpoint weight grows at rate `(3 - δ) * χ` in logarithmic
time. -/
theorem weighted_endpoint_growth {δ χ σ L R v C ε : ℝ}
    (hδ : 0 < δ) (hδ₃ : δ < 3) (hχ : 0 ≤ χ) (hσ : 0 ≤ σ)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hv : 0 ≤ v)
    (hScale : L ≤ Real.exp (δ * χ * σ) * R)
    (hBudget : v * labelBracket R ^ ((3 - δ) / δ) ≤ C * ε) :
    v * labelBracket L ^ ((3 - δ) / δ) ≤ C * ε * Real.exp ((3 - δ) * χ * σ) := by
  have hν : 0 ≤ (3 - δ) / δ := div_nonneg (sub_nonneg.mpr hδ₃.le) hδ.le
  have hA : 0 ≤ δ * χ * σ := mul_nonneg (mul_nonneg hδ.le hχ) hσ
  have hRate : δ * χ * σ * ((3 - δ) / δ) = (3 - δ) * χ * σ := by
    calc
      _ = (δ * ((3 - δ) / δ)) * (χ * σ) := by ring
      _ = _ := by rw [mul_comm δ, div_mul_cancel₀ _ hδ.ne', mul_assoc]
  have hWeighted := weighted_labelBracket_le hL hR hA hv hν hScale
  rw [hRate] at hWeighted
  exact hWeighted.trans (mul_le_mul_of_nonneg_right hBudget (Real.exp_nonneg _))

/-- The fixed endpoint margin `a + 1` costs the factor
`exp ((a + 1) * ((3 - δ) / δ))` in the initial weighted bound. -/
theorem weighted_endpoint_growth_with_margin {δ χ σ a L R v C ε : ℝ}
    (hδ : 0 < δ) (hδ₃ : δ < 3) (hχ : 0 ≤ χ) (hσ : 0 ≤ σ) (ha : 0 ≤ a + 1)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hv : 0 ≤ v)
    (hScale : L ≤ Real.exp (δ * χ * σ + (a + 1)) * R)
    (hBudget : v * labelBracket R ^ ((3 - δ) / δ) ≤ C * ε) :
    v * labelBracket L ^ ((3 - δ) / δ) ≤
      (C * Real.exp ((a + 1) * ((3 - δ) / δ))) * ε * Real.exp ((3 - δ) * χ * σ) := by
  let R' := Real.exp (a + 1) * R
  have hR' : 0 ≤ R' := mul_nonneg (Real.exp_nonneg _) hR
  have hν : 0 ≤ (3 - δ) / δ := div_nonneg (sub_nonneg.mpr hδ₃.le) hδ.le
  have hScale' : L ≤ Real.exp (δ * χ * σ) * R' := by
    dsimp only [R']
    rwa [← mul_assoc, ← Real.exp_add]
  have hBudget' : v * labelBracket R' ^ ((3 - δ) / δ) ≤
      (C * Real.exp ((a + 1) * ((3 - δ) / δ))) * ε := by
    calc
      _ ≤ v * labelBracket R ^ ((3 - δ) / δ) *
          Real.exp ((a + 1) * ((3 - δ) / δ)) :=
        weighted_labelBracket_le hR' hR ha hv hν le_rfl
      _ ≤ (C * ε) * Real.exp ((a + 1) * ((3 - δ) / δ)) :=
        mul_le_mul_of_nonneg_right hBudget (Real.exp_nonneg _)
      _ = _ := by ring
  exact weighted_endpoint_growth hδ hδ₃ hχ hσ hL hR' hv hScale' hBudget'

/-- The finite exponential integral in the time-budget bounds of §8. -/
theorem integral_exp_decay_from_zero {κ σ : ℝ} (hκ : 0 < κ) :
    (∫ t in (0 : ℝ)..σ, Real.exp (-κ * t)) = (1 - Real.exp (-κ * σ)) / κ := by
  let F (t : ℝ) := (1 - Real.exp (-κ * t)) / κ
  have hDeriv (t : ℝ) : HasDerivAt F (Real.exp (-κ * t)) t := by
    have hExpDeriv := (hasDerivAt_const_mul (x := t) (-κ)).exp
    refine (((hasDerivAt_const t (1 : ℝ)).fun_sub hExpDeriv).div_const κ).congr_deriv ?_
    rw [zero_sub, mul_neg, neg_neg, mul_div_cancel_right₀ _ hκ.ne']
  have hExp : Continuous (fun t : ℝ => Real.exp (-κ * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDeriv t)
    (hExp.intervalIntegrable 0 σ)]
  simp only [F, mul_zero, Real.exp_zero, sub_self, zero_div, sub_zero]

/-- The finite exponential budget factor is nonnegative and strictly below one. -/
theorem exponential_budget_factor {κ σ : ℝ} (hσ : 0 ≤ σ) (hκ : 0 < κ) :
    0 ≤ 1 - Real.exp (-κ * σ) ∧ 1 - Real.exp (-κ * σ) < 1 :=
  ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) hσ)),
    sub_lt_self _ (Real.exp_pos _)⟩

/-- A finite time interval consumes the stated fraction of the full
exponential budget. -/
theorem integral_abs_le_exponential_budget {g : ℝ → ℝ} {A κ σ : ℝ}
    (hσ : 0 ≤ σ) (hκ : 0 < κ) (hg : ContinuousOn g (Icc 0 σ))
    (hBound : ∀ t ∈ Icc (0 : ℝ) σ, |g t| ≤ A * Real.exp (-κ * t)) :
    (∫ t in (0 : ℝ)..σ, |g t|) ≤ (1 - Real.exp (-κ * σ)) * (A / κ) := by
  have hExp : Continuous (fun t : ℝ => A * Real.exp (-κ * t)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul A
  calc
    _ ≤ ∫ t in (0 : ℝ)..σ, A * Real.exp (-κ * t) :=
      intervalIntegral.integral_mono_on hσ (hg.abs.intervalIntegrable_of_Icc hσ)
        (hExp.intervalIntegrable 0 σ) hBound
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_exp_decay_from_zero hκ]
      ring

/-- A positive full budget cannot be reached at a finite time. -/
theorem integral_abs_lt_exponential_budget {g : ℝ → ℝ} {A κ σ : ℝ}
    (hσ : 0 ≤ σ) (hκ : 0 < κ) (hA : 0 < A) (hg : ContinuousOn g (Icc 0 σ))
    (hBound : ∀ t ∈ Icc (0 : ℝ) σ, |g t| ≤ A * Real.exp (-κ * t)) :
    (∫ t in (0 : ℝ)..σ, |g t|) < A / κ :=
  (integral_abs_le_exponential_budget hσ hκ hg hBound).trans_lt
    (mul_lt_of_lt_one_left (div_pos hA hκ) (exponential_budget_factor hσ hκ).2)

/-- The prescribed tension tolerance gives the integral bound in the neck
scale equation. -/
theorem integral_abs_tension_le_three_twentieths {p : ℝ → ℝ} {η μ σ : ℝ}
    (hσ : 0 ≤ σ) (hμ : 0 < μ) (hη : η ≤ 3 * μ / 20) (hp : ContinuousOn p (Icc 0 σ))
    (hBound : ∀ t ∈ Icc (0 : ℝ) σ, |p t| ≤ η * Real.exp (-μ * t)) :
    (∫ t in (0 : ℝ)..σ, |p t|) ≤ 3 / 20 := by
  have hη₀ : 0 ≤ η := by
    have h := (abs_nonneg (p 0)).trans (hBound 0 ⟨le_rfl, hσ⟩)
    simpa only [mul_zero, Real.exp_zero, mul_one] using h
  calc
    _ ≤ (1 - Real.exp (-μ * σ)) * (η / μ) :=
      integral_abs_le_exponential_budget hσ hμ hp hBound
    _ ≤ η / μ := mul_le_of_le_one_left (div_nonneg hη₀ hμ.le) (exponential_budget_factor hσ hμ).2.le
    _ ≤ _ := (div_le_iff₀ hμ).mpr (by linarith only [hη])

/-- The combined modulation estimate gives the improved finite budget for
`M₁` in Proposition 8.1. -/
theorem integral_abs_modulation_one_le {M₀ M₁ : ℝ → ℝ} {εM κT σ : ℝ}
    (hσ : 0 ≤ σ) (hκT : 0 < κT) (hM₁ : ContinuousOn M₁ (Icc 0 σ))
    (hBound : ∀ t ∈ Icc (0 : ℝ) σ, |M₀ t| + |M₁ t| ≤ εM * Real.exp (-κT * t)) :
    (∫ t in (0 : ℝ)..σ, |M₁ t|) ≤ (1 - Real.exp (-κT * σ)) * (εM / κT) :=
  integral_abs_le_exponential_budget hσ hκT hM₁
    (fun t ht => (le_add_of_nonneg_left (abs_nonneg (M₀ t))).trans (hBound t ht))

/-- The total modulation cost in the neck scale estimate is at most `1/2`. -/
theorem integral_abs_modulation_one_le_half {M₀ M₁ : ℝ → ℝ} {εM κT σ : ℝ}
    (hσ : 0 ≤ σ) (hκT : 0 < κT) (hεM : εM ≤ κT / 2) (hM₁ : ContinuousOn M₁ (Icc 0 σ))
    (hBound : ∀ t ∈ Icc (0 : ℝ) σ, |M₀ t| + |M₁ t| ≤ εM * Real.exp (-κT * t)) :
    (∫ t in (0 : ℝ)..σ, |M₁ t|) ≤ 1 / 2 := by
  have hεM₀ : 0 ≤ εM := by
    have h := (add_nonneg (abs_nonneg (M₀ 0)) (abs_nonneg (M₁ 0))).trans (hBound 0 ⟨le_rfl, hσ⟩)
    simpa only [mul_zero, Real.exp_zero, mul_one] using h
  calc
    _ ≤ (1 - Real.exp (-κT * σ)) * (εM / κT) := integral_abs_modulation_one_le hσ hκT hM₁ hBound
    _ ≤ εM / κT := mul_le_of_le_one_left (div_nonneg hεM₀ hκT.le) (exponential_budget_factor hσ hκT).2.le
    _ ≤ _ := (div_le_iff₀ hκT).mpr (by linarith only [hεM])

end DropFormation.Manuscript.S08.BootstrapNeckDecay
