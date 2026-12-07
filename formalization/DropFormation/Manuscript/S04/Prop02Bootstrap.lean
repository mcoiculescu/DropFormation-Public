import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Proposition 4.2, the scalar bootstrap

Choose the tension tolerance using only the profile constants. The forcing
constant then determines a data threshold. The weighted tension estimate
improves strictly up to every putative first contact.
-/

namespace DropFormation.Manuscript.S04.Prop02Bootstrap

open Set

/-- Simultaneous bounds on the bootstrap quotient and the initial quotient.
The order of quantifiers keeps the tension tolerance independent of the
forcing constant. -/
theorem exists_tension_bootstrap_parameters {μ j gain C₀ : ℝ}
    (hμ : 0 < μ) (hj : 0 < j) (hGain₀ : 0 ≤ gain) (hGain : gain < 1) (hC₀ : 0 ≤ C₀) :
    ∃ η ∈ Ioc (0 : ℝ) (3 * μ / 20), ∀ C ≥ 0, ∃ dStar > 0,
      ∀ D ∈ Ico (0 : ℝ) dStar,
        0 < j - C₀ * η - C * D ∧
        (j * gain * η + C₀ * η ^ 2 + C * D) / (j - C₀ * η - C * D) <
          ((1 + gain) / 2) * η ∧
        0 < j - C * D ∧ C * D / (j - C * D) < ((1 + gain) / 2) * η := by
  let gap := j * (1 - gain)
  let θ := (1 + gain) / 2
  let η := min (3 * μ / 20) (min 1 (gap / (16 * (C₀ + 1))))
  have hGap : 0 < gap := mul_pos hj (sub_pos.mpr hGain)
  have hGapLe : gap ≤ j := mul_le_of_le_one_right hj.le (by linarith)
  have hTheta₁ : θ < 1 := by dsimp [θ]; linarith
  have hEta : 0 < η := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  have hEtaOne : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hC₀Eta : C₀ * η ≤ gap / 16 := by
    have h := (min_le_right (3 * μ / 20) (min 1 (gap / (16 * (C₀ + 1))))).trans
      (min_le_right 1 (gap / (16 * (C₀ + 1))))
    have h' := (le_div_iff₀ (show 0 < 16 * (C₀ + 1) by positivity)).mp h
    nlinarith only [h', hEta.le]
  have hGapBalance : j * θ * η = j * gain * η + gap * η / 2 := by
    dsimp [θ, gap]
    ring
  refine ⟨η, ⟨hEta, min_le_left _ _⟩, ?_⟩
  intro C hC
  let dStar := min (j / (4 * (C + 1))) (gap * η / (16 * (C + 1)))
  have hDStar : 0 < dStar := lt_min (by positivity) (by positivity)
  refine ⟨dStar, hDStar, ?_⟩
  intro D hD
  have hD₀ : 0 ≤ D := hD.1
  have hD₁ : C * D < j / 4 := by
    have h := hD.2.trans_le (min_le_left (j / (4 * (C + 1))) (gap * η / (16 * (C + 1))))
    have h' := (lt_div_iff₀ (show 0 < 4 * (C + 1) by positivity)).mp h
    nlinarith only [h', hD₀]
  have hD₂ : C * D < gap * η / 16 := by
    have h := hD.2.trans_le (min_le_right (j / (4 * (C + 1))) (gap * η / (16 * (C + 1))))
    have h' := (lt_div_iff₀ (show 0 < 16 * (C + 1) by positivity)).mp h
    nlinarith only [h', hD₀]
  have hDen : 0 < j - C₀ * η - C * D := by
    linarith only [hj, hGapLe, hC₀Eta, hD₁]
  have hInitialDen : 0 < j - C * D := by linarith only [hj, hD₁]
  have hQuadratic : C₀ * η ^ 2 ≤ gap * η / 16 := by
    nlinarith only [mul_le_mul_of_nonneg_right hC₀Eta hEta.le]
  have hLoss : θ * η * (C₀ * η + C * D) ≤ C₀ * η ^ 2 + C * D := by
    have hUnit : θ * η ≤ 1 :=
      (mul_le_of_le_one_left hEta.le hTheta₁.le).trans hEtaOne
    have hMain := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left hEta.le hTheta₁.le) (show 0 ≤ C₀ * η by positivity)
    have hData := mul_le_mul_of_nonneg_right hUnit (mul_nonneg hC hD₀)
    nlinarith only [hMain, hData]
  have hStrict : j * gain * η + C₀ * η ^ 2 + C * D < θ * η * (j - C₀ * η - C * D) := by
    nlinarith only [hLoss, hGapBalance, hQuadratic, hD₂, mul_pos hGap hEta]
  have hInitial : C * D / (j - C * D) ≤
      (j * gain * η + C₀ * η ^ 2 + C * D) / (j - C₀ * η - C * D) := by
    calc
      _ ≤ C * D / (j - C₀ * η - C * D) :=
        div_le_div_of_nonneg_left (mul_nonneg hC hD₀) hDen (by nlinarith only [mul_nonneg hC₀ hEta.le])
      _ ≤ _ := (div_le_div_iff_of_pos_right hDen).mpr (by
        have hLinear : 0 ≤ j * gain * η := by positivity
        have hQuad : 0 ≤ C₀ * η ^ 2 := by positivity
        linarith only [hLinear, hQuad])
  have hQuotient := (div_lt_iff₀ hDen).mpr hStrict
  exact ⟨hDen, hQuotient, hInitialDen, hInitial.trans_lt hQuotient⟩

/-- A strict improvement under the bound on a time prefix excludes a first
contact with the bootstrap threshold. -/
theorem continuous_first_contact {f : ℝ → ℝ} {η : ℝ}
    (hf : ContinuousOn f (Ici 0)) (hInitial : f 0 < η)
    (hImprove : ∀ t ≥ 0, (∀ r ∈ Icc (0 : ℝ) t, f r ≤ η) → f t < η) :
    ∀ t ≥ 0, f t < η := by
  intro t ht
  by_contra! hEntry
  let bad := Icc (0 : ℝ) t ∩ f ⁻¹' Ici η
  have hDomain (s : ℝ) : Icc (0 : ℝ) s ⊆ Ici 0 := fun _ hs => hs.1
  have hClosed : IsClosed bad :=
    (hf.mono (hDomain t)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hCompact : IsCompact bad :=
    isCompact_Icc.of_isClosed_subset hClosed inter_subset_left
  obtain ⟨t₀, hFirst⟩ := hCompact.exists_isLeast ⟨t, ⟨ht, le_rfl⟩, hEntry⟩
  have ht₀ : t₀ ∈ Icc 0 t := hFirst.1.1
  obtain ⟨r₀, hr₀, hrEq⟩ := intermediate_value_Icc ht₀.1 (hf.mono (hDomain t₀))
    (show η ∈ Icc (f 0) (f t₀) from ⟨hInitial.le, hFirst.1.2⟩)
  have hrBad : r₀ ∈ bad := ⟨⟨hr₀.1, hr₀.2.trans ht₀.2⟩, hrEq.ge⟩
  have hEq : f t₀ = η := (le_antisymm (hFirst.2 hrBad) hr₀.2) ▸ hrEq
  apply (ne_of_lt (hImprove t₀ ht₀.1 ?_)) hEq
  intro r hr
  rcases eq_or_lt_of_le hr.2 with h | h
  · exact h ▸ hEq.le
  · by_contra! hOver
    exact h.not_ge (hFirst.2 ⟨⟨hr.1, h.le.trans ht₀.2⟩, hOver.le⟩)

private theorem weighted_abs_le_iff {μ t x c : ℝ} :
    Real.exp (μ * t) * |x| ≤ c ↔ |x| ≤ c * Real.exp (-μ * t) := by
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm |x|]

/-- A bound on the weighted numerator and a positive lower bound on the
period denominator control the weighted tension quotient. -/
theorem weighted_period_ratio_le {weight numerator denominator numeratorBound denominatorBound : ℝ}
    (hWeight : 0 ≤ weight) (hLower : 0 < denominatorBound)
    (hDenominator : denominatorBound ≤ denominator)
    (hNumerator : weight * |numerator| ≤ numeratorBound) :
    weight * |numerator / denominator| ≤ numeratorBound / denominatorBound := by
  have hDen : 0 < denominator := hLower.trans_le hDenominator
  have hNum : 0 ≤ numeratorBound := (mul_nonneg hWeight (abs_nonneg _)).trans hNumerator
  calc
    _ = (weight * |numerator|) / denominator := by
      rw [abs_div, abs_of_pos hDen, mul_div_assoc]
    _ ≤ numeratorBound / denominator := (div_le_div_iff_of_pos_right hDen).mpr hNumerator
    _ ≤ _ := div_le_div_of_nonneg_left hNum hLower hDenominator

/-- The exact quotient estimate from the tension identity closes the bound
on the entire half-line, given the estimates on each bootstrap prefix. -/
theorem tension_bootstrap {p : ℝ → ℝ} {μ j gain C₀ C η D : ℝ}
    (hp : ContinuousOn p (Ici 0)) (hEta : 0 < η) (hGain : gain < 1)
    (hInitialQuotient : C * D / (j - C * D) < ((1 + gain) / 2) * η)
    (hQuotient : (j * gain * η + C₀ * η ^ 2 + C * D) / (j - C₀ * η - C * D) <
      ((1 + gain) / 2) * η)
    (hInitial : |p 0| ≤ C * D / (j - C * D))
    (hPrefix : ∀ t ≥ 0, (∀ r ∈ Icc (0 : ℝ) t, |p r| ≤ η * Real.exp (-μ * r)) →
      Real.exp (μ * t) * |p t| ≤
        (j * gain * η + C₀ * η ^ 2 + C * D) / (j - C₀ * η - C * D)) :
    ∀ t ≥ 0, |p t| ≤ ((1 + gain) / 2) * η * Real.exp (-μ * t) := by
  let f := fun t => Real.exp (μ * t) * |p t|
  have hContinuous : ContinuousOn f (Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hp.abs
  have hStrict : ((1 + gain) / 2) * η < η := by
    have h : (1 + gain) / 2 < 1 := by linarith
    nlinarith only [mul_lt_mul_of_pos_right h hEta]
  have hInitial' : f 0 < η := by
    dsimp [f]
    simp only [mul_zero, Real.exp_zero, one_mul]
    exact (hInitial.trans_lt hInitialQuotient).trans hStrict
  have hAll := continuous_first_contact hContinuous hInitial' (fun t ht hBound =>
    ((hPrefix t ht (fun r hr => weighted_abs_le_iff.mp (hBound r hr))).trans_lt hQuotient).trans hStrict)
  intro t ht
  apply weighted_abs_le_iff.mp
  exact (hPrefix t ht (fun r hr => weighted_abs_le_iff.mp (hAll r hr.1).le)).trans hQuotient.le

end DropFormation.Manuscript.S04.Prop02Bootstrap
