import DropFormation.Manuscript.S04.Prop02Bootstrap

/-!
# Proposition 4.2, closure on a time prefix

The weighted tension estimate holds on the interval where the chart
hypotheses apply. At a fixed terminal time, the weighted amplitude can be
extended by its terminal value to use the half-line first-contact lemma.
-/

namespace DropFormation.Manuscript.S04.Prop02Closure

open Set Prop02Bootstrap

/-- The strict scalar bootstrap closes on each prefix of the chart domain. -/
theorem tension_bootstrap_on_prefix {times : Set ℝ} {p : ℝ → ℝ}
    {μ j gain C₀ C η D : ℝ}
    (_hZero : (0 : ℝ) ∈ times) (hTimeNonneg : times ⊆ Ici 0)
    (hTimePrefix : ∀ t ∈ times, Icc (0 : ℝ) t ⊆ times)
    (hp : ContinuousOn p times) (hEta : 0 < η) (hGain : gain < 1)
    (hInitialQuotient : C * D / (j - C * D) < ((1 + gain) / 2) * η)
    (hQuotient : (j * gain * η + C₀ * η ^ 2 + C * D) / (j - C₀ * η - C * D) <
      ((1 + gain) / 2) * η)
    (hInitial : |p 0| ≤ C * D / (j - C * D))
    (hPrefix : ∀ t ∈ times, (∀ r ∈ Icc (0 : ℝ) t, |p r| ≤ η * Real.exp (-μ * r)) →
      Real.exp (μ * t) * |p t| ≤
        (j * gain * η + C₀ * η ^ 2 + C * D) / (j - C₀ * η - C * D)) :
    ∀ t ∈ times, |p t| ≤ ((1 + gain) / 2) * η * Real.exp (-μ * t) := by
  intro t ht
  have ht₀ : 0 ≤ t := hTimeNonneg ht
  let clamp (r : ℝ) := min r t
  let extended (r : ℝ) := Real.exp (-μ * (r - clamp r)) * p (clamp r)
  have hClampC : Continuous clamp := continuous_id.min continuous_const
  have hClampMaps : MapsTo clamp (Ici 0) times := fun r hr =>
    hTimePrefix t ht ⟨le_min hr ht₀, min_le_right _ _⟩
  have hFactorC : Continuous (fun r => Real.exp (-μ * (r - clamp r))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub hClampC))
  have hExtended : ContinuousOn extended (Ici 0) :=
    hFactorC.continuousOn.mul (hp.comp hClampC.continuousOn hClampMaps)
  have hEq (r : ℝ) (hr : r ≤ t) : extended r = p r := by
    simp [extended, clamp, min_eq_left hr]
  have hWeighted (r : ℝ) :
      Real.exp (μ * r) * |extended r| = Real.exp (μ * clamp r) * |p (clamp r)| := by
    simp only [extended, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [← mul_assoc, ← Real.exp_add, show μ * r + -μ * (r - clamp r) = μ * clamp r by ring]
  have hInitial' : |extended 0| ≤ C * D / (j - C * D) := by
    simpa only [hEq 0 ht₀] using hInitial
  have hPrefix' (r : ℝ) (hr : 0 ≤ r)
      (hBound : ∀ u ∈ Icc (0 : ℝ) r, |extended u| ≤ η * Real.exp (-μ * u)) :
      Real.exp (μ * r) * |extended r| ≤
        (j * gain * η + C₀ * η ^ 2 + C * D) / (j - C₀ * η - C * D) := by
    rw [hWeighted]
    apply hPrefix (clamp r) (hClampMaps hr)
    intro u hu
    have hu_t : u ≤ t := hu.2.trans (min_le_right r t)
    have hu_r : u ≤ r := hu.2.trans (min_le_left r t)
    rw [← hEq u hu_t]
    exact hBound u ⟨hu.1, hu_r⟩
  simpa only [hEq t le_rfl] using
    tension_bootstrap hExtended hEta hGain hInitialQuotient hQuotient hInitial' hPrefix' t ht₀

/-- A period identity and its numerator and denominator bounds give the
closed tension estimate throughout the chart's time domain. -/
theorem tension_bootstrap_of_period_ratio_on_prefix {times : Set ℝ}
    {p numerator denominator : ℝ → ℝ} {μ j gain C₀ C η D : ℝ}
    (hZero : (0 : ℝ) ∈ times) (hTimeNonneg : times ⊆ Ici 0)
    (hTimePrefix : ∀ t ∈ times, Icc (0 : ℝ) t ⊆ times)
    (hp : ContinuousOn p times) (hEta : 0 < η) (hGain : gain < 1)
    (hInitialLower : 0 < j - C * D) (hLower : 0 < j - C₀ * η - C * D)
    (hInitialQuotient : C * D / (j - C * D) < ((1 + gain) / 2) * η)
    (hQuotient : (j * gain * η + C₀ * η ^ 2 + C * D) / (j - C₀ * η - C * D) <
      ((1 + gain) / 2) * η)
    (hRatio : ∀ t ∈ times, p t = numerator t / denominator t)
    (hInitialNumerator : |numerator 0| ≤ C * D)
    (hInitialDenominator : j - C * D ≤ denominator 0)
    (hBounds : ∀ t ∈ times, (∀ r ∈ Icc (0 : ℝ) t, |p r| ≤ η * Real.exp (-μ * r)) →
      Real.exp (μ * t) * |numerator t| ≤ j * gain * η + C₀ * η ^ 2 + C * D ∧
        j - C₀ * η - C * D ≤ denominator t) :
    ∀ t ∈ times, |p t| ≤ ((1 + gain) / 2) * η * Real.exp (-μ * t) := by
  apply tension_bootstrap_on_prefix hZero hTimeNonneg hTimePrefix hp hEta hGain
    hInitialQuotient hQuotient
  · rw [hRatio 0 hZero]
    have hNum : (1 : ℝ) * |numerator 0| ≤ C * D := by simpa only [one_mul] using hInitialNumerator
    simpa only [one_mul] using
      weighted_period_ratio_le (zero_le_one : (0 : ℝ) ≤ 1) hInitialLower hInitialDenominator hNum
  · intro t ht hPrior
    obtain ⟨hNum, hDen⟩ := hBounds t ht hPrior
    rw [hRatio t ht]
    exact weighted_period_ratio_le (Real.exp_nonneg _) hLower hDen hNum

end DropFormation.Manuscript.S04.Prop02Closure
