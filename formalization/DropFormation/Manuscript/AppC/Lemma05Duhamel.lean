import DropFormation.Manuscript.AppC.Lemma05HighSynthesis
import DropFormation.Manuscript.AppC.Lemma05LowDuhamel

/-!
# One derivative of smoothing for the cylindrical Duhamel integral

The actual low block and the sum of the actual high blocks combine
to give bounded spatial first derivatives and their Hölder increments.
-/

namespace DropFormation.Manuscript.AppC.Lemma05Duhamel

open MeasureTheory Set
open scoped ContDiff
open Lemma05HighSynthesis Lemma05LowDuhamel

/-- The line Duhamel integral reconstructed from its low and high frequency blocks. -/
noncomputable def cylindricalWindowDuhamel (R e scale : ℝ → ℝ) (s t : ℝ) (F : ℝ → ℝ → ℝ) : ℝ → ℂ :=
  cylindricalWindowLowDuhamel R e scale s t F + cylindricalWindowHighDuhamel R e scale s t F

@[simp] theorem cylindricalWindowDuhamel_diagonal (R e scale : ℝ → ℝ) (s : ℝ) (F : ℝ → ℝ → ℝ) :
    cylindricalWindowDuhamel R e scale s s F = 0 := by
  funext x
  simp [cylindricalWindowDuhamel, cylindricalWindowLowDuhamel, cylindricalWindowHighDuhamel]

/-- The moving-window Duhamel term maps bounded C^σ forcing to bounded C^(1+σ). -/
theorem cylindricalWindowDuhamel_holder {K lo hi σ : ℝ}
    (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) (hσ : 0 < σ) (hσ₁ : σ < 1) :
    ∃ C > 0, ∀ {R e scale : ℝ → ℝ} {s t : ℝ}, s ≤ t → t - s ≤ 1 →
      Measurable R → Measurable e → Measurable scale →
      (∀ r ∈ Icc s t, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi) →
      ∀ {F : ℝ → ℝ → ℝ} {H : ℝ}, 0 ≤ H →
      (∀ x, Measurable (fun r => F r x)) →
      (∀ r x, |F r x| ≤ H) → (∀ r x y, |F r x - F r y| ≤ H * |x - y| ^ σ) →
      let u := cylindricalWindowDuhamel R e scale s t F
      ContDiff ℝ 1 u ∧ (∀ j ≤ (1 : ℕ), ∀ x, ‖iteratedDeriv j u x‖ ≤ C * H) ∧
        (∀ x y, ‖deriv u x - deriv u y‖ ≤ (C * H) * |x - y| ^ σ) := by
  obtain ⟨C₀, hC₀, hLow⟩ := cylindricalWindowLowDuhamel_holder hK hlo hhi hσ hσ₁
  obtain ⟨C₁, hC₁, hHigh⟩ := cylindricalWindowHighDuhamel_holder hK hlo hhi hσ hσ₁
  refine ⟨C₀ + C₁, add_pos hC₀ hC₁, ?_⟩
  intro R e scale s t hst hLength hR he hScale hParams F H hH hTime hBound hHolder
  obtain ⟨hLc, hLNorm, hLInc⟩ := hLow hst hLength hR he hScale hParams hH hTime hBound hHolder
  obtain ⟨hHc, hHNorm, hHInc⟩ := hHigh hst hLength hR he hScale hParams hH hTime hBound hHolder
  let low := cylindricalWindowLowDuhamel R e scale s t F
  let high := cylindricalWindowHighDuhamel R e scale s t F
  let u := cylindricalWindowDuhamel R e scale s t F
  have hDeriv (x : ℝ) : deriv u x = deriv low x + deriv high x := by
    exact ((hLc.differentiable_one x).hasDerivAt.fun_add (hHc.differentiable_one x).hasDerivAt).deriv
  refine ⟨hLc.add hHc, ?_, ?_⟩
  · intro j hj x
    interval_cases j
    · rw [iteratedDeriv_zero]
      change ‖low x + high x‖ ≤ _
      apply (norm_add_le _ _).trans
      have hL := hLNorm 0 (by decide) x
      have hH' := hHNorm 0 (by decide) x
      simp only [iteratedDeriv_zero] at hL hH'
      exact (add_le_add hL hH').trans_eq (by ring)
    · rw [iteratedDeriv_one, hDeriv]
      apply (norm_add_le _ _).trans
      have hL := hLNorm 1 le_rfl x
      have hH' := hHNorm 1 le_rfl x
      simp only [iteratedDeriv_one] at hL hH'
      exact (add_le_add hL hH').trans_eq (by ring)
  · intro x y
    rw [hDeriv, hDeriv]
    have hEq : (deriv low x + deriv high x) - (deriv low y + deriv high y) =
        (deriv low x - deriv low y) + (deriv high x - deriv high y) := by ring
    rw [hEq]
    exact ((norm_add_le _ _).trans (add_le_add (hLInc x y) (hHInc x y))).trans_eq (by ring)

end DropFormation.Manuscript.AppC.Lemma05Duhamel
