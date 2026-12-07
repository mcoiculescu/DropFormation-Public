import DropFormation.Manuscript.S08.BootstrapForcingPrefix
import DropFormation.Manuscript.S08.BootstrapScalarParameters

/-!
# The scalar improvements on a bootstrap prefix

The forcing budgets supply the last three fields of the signed stability
hypotheses. The remaining chart fields come from the physical chart on
the bootstrap interval.
-/

open MeasureTheory Set

namespace DropFormation.Manuscript.S08.BootstrapScalarImprovement

open Similarity
open S03.Prop01 (deltaZero)
open S04.Prop02 (Chart ChartHypotheses InitialHypotheses signed_physical_edge_bounds)
open S04.Prop02Selected (weight gain weight_spec)
open S06.Prop01 (neckParameter signedRadius)
open S06.Prop01Tension (labelBracket)
open BootstrapNeckDecay (gammaC integral_abs_modulation_one_le)
open BootstrapForcingPrefix (ForcingBounds ProvisionalPrefix)
open BootstrapScalarParameters (thetaW parameters)

/-- The signed endpoint estimate on each of the two fixed labels gives
an estimate for the largest absolute signed radius. -/
theorem signed_radius_bound {C : Chart} {η σ : ℝ}
    (hI : InitialHypotheses (μ := weight) C)
    (h : ChartHypotheses C parameters (Icc 0 σ)) (hσ : 0 ≤ σ)
    (hη : η ≤ 3 * weight / 20) (hAw : C.endpointBudget parameters < 1)
    (hp : ∀ t ∈ Icc 0 σ, |C.tension t| ≤ η * Real.exp (-weight * t)) :
    ∀ t ∈ Icc 0 σ, signedRadius C t ≤ Real.exp
      (responseRate deltaZero * t + 3 * deltaZero / 20 + C.endpointBudget parameters) * C.Lb := by
  have hLh : 0 < C.Lh := (Real.exp_pos _).trans_le hI.core_lower
  have hOrder : -C.Lh ≤ C.Lh := by linarith only [hLh]
  have hDomOrder (t : ℝ) (ht : t ∈ Icc 0 σ) : C.left t ≤ C.right t :=
    (h.left_negative t ht).le.trans (h.right_positive t ht).le
  have hLeft (t : ℝ) (ht : t ∈ Icc 0 σ) : C.left t ∈ C.domain t := ⟨le_rfl, hDomOrder t ht⟩
  have hRight (t : ℝ) (ht : t ∈ Icc 0 σ) : C.right t ∈ C.domain t := ⟨hDomOrder t ht, le_rfl⟩
  have hLeftInitial : C.Lh ≤ |C.left 0| := by
    rw [abs_of_neg (h.left_negative 0 h.zero_mem)]
    linarith only [(hI.initial_core ⟨le_rfl, hOrder⟩).1]
  have hRightInitial : C.Lh ≤ |C.right 0| :=
    (hI.initial_core ⟨hOrder, le_rfl⟩).2.trans (le_abs_self _)
  have hLeftBox := abs_le.mpr (hI.initial_box (hLeft 0 h.zero_mem))
  have hRightBox := abs_le.mpr (hI.initial_box (hRight 0 h.zero_mem))
  have hLeftBound := signed_physical_edge_bounds hI h weight_spec.1 hη hAw
    (show σ ∈ Icc 0 σ from ⟨hσ, le_rfl⟩) hp h.left_continuous h.left_differentiable
    hLeft h.chart_left_edge hLeftInitial hLeftBox
  have hRightBound := signed_physical_edge_bounds hI h weight_spec.1 hη hAw
    (show σ ∈ Icc 0 σ from ⟨hσ, le_rfl⟩) hp h.right_continuous h.right_differentiable
    hRight h.chart_right_edge hRightInitial hRightBox
  exact fun t ht => max_le (hLeftBound t ht).2 (hRightBound t ht).2

/-- The three conclusions in item 2 of Proposition 8.1. The chart
constructor takes the modulation, moment, and signed velocity estimates
from Proposition 6.1, and supplies the remaining chart hypotheses. -/
theorem result :
    ∃ η ∈ Ioc (0 : ℝ) (3 * weight / 20), ∃ dStar > 0,
    ∀ (C : Chart) {σ CF ε : ℝ},
      InitialHypotheses (μ := weight) C → ProvisionalPrefix C σ weight η →
      (∀ t ∈ Icc 0 σ, ForcingBounds C CF ε t) →
      C.εM = CF * neckParameter C 0 ^ (2 : ℕ) →
      C.εW = CF * neckParameter C 0 ^ (2 : ℕ) →
      C.εI = CF * ε * neckParameter C 0 →
      C.εM ≤ (2 * gammaC) / 2 → C.endpointBudget parameters < 1 → C.smallness weight < dStar →
      ((∀ t ∈ Icc 0 σ, |C.M₀ t| + |C.M₁ t| ≤ C.εM * Real.exp (-(2 * gammaC) * t)) →
        (∀ t ∈ Icc 0 σ, |C.forceMoment t| / C.l t ≤ C.εI * Real.exp (-gammaC * t)) →
        (∀ t ∈ Icc 0 σ, ∀ y ∈ C.domain t, |C.W t y| ≤ C.εW * Real.exp (-(2 * gammaC) * t) *
          |y| * min |y| 1 ^ (1 / 2 : ℝ) * labelBracket y ^ thetaW) →
        ChartHypotheses C parameters (Icc 0 σ)) →
      (∀ t ∈ Icc 0 σ, |C.tension t| ≤ ((1 + gain) / 2) * η * Real.exp (-weight * t)) ∧
      (∀ t ∈ Icc 0 σ, |C.M₀ t| + |C.M₁ t| ≤ C.εM * Real.exp (-(2 * gammaC) * t)) ∧
      (∀ t ∈ Icc 0 σ, (∫ r in (0 : ℝ)..t, |C.M₁ r|) ≤
        (1 - Real.exp (-(2 * gammaC) * t)) * (C.εM / (2 * gammaC))) ∧
      (∀ t ∈ Icc 0 σ, signedRadius C t ≤ Real.exp (C.endpointBudget parameters - 1) *
        (Real.exp (responseRate deltaZero * t + 3 * deltaZero / 20 + 1) * C.Lb)) := by
  obtain ⟨η, hη, hStable⟩ := S04.Prop02Selected.result
  obtain ⟨dStar, hdStar, hStable⟩ := hStable parameters
  refine ⟨η, hη, dStar, hdStar, ?_⟩
  intro C σ CF ε hI hP hForce hM hW hIForce hεM hAw hSmall hChart
  have hMod (t : ℝ) (ht : t ∈ Icc 0 σ) : |C.M₀ t| + |C.M₁ t| ≤
      C.εM * Real.exp (-(2 * gammaC) * t) := by
    rw [hM]
    exact (hForce t ht).1
  have hMoment (t : ℝ) (ht : t ∈ Icc 0 σ) : |C.forceMoment t| / C.l t ≤
      C.εI * Real.exp (-gammaC * t) := by
    rw [hIForce]
    exact (hForce t ht).2.2
  have hWindow (t : ℝ) (ht : t ∈ Icc 0 σ) (y : ℝ) (hy : y ∈ C.domain t) :
      |C.W t y| ≤ C.εW * Real.exp (-(2 * gammaC) * t) *
        |y| * min |y| 1 ^ (1 / 2 : ℝ) * labelBracket y ^ thetaW := by
    rw [hW]
    exact (hForce t ht).2.1 y hy
  have hGeom := hChart hMod hMoment hWindow
  have hTension := (hStable C (Icc 0 σ) hI hGeom hεM hAw hSmall).1
  have hRadius := signed_radius_bound hI hGeom hP.time_nonnegative hη.2 hAw hP.tension_bound
  refine ⟨hTension, hMod, ?_, ?_⟩
  · intro t ht
    have hSub : Icc 0 t ⊆ Icc 0 σ := Icc_subset_Icc_right ht.2
    exact integral_abs_modulation_one_le ht.1 (mul_pos (by norm_num) BootstrapNeckDecay.gammaC_pos)
      (hP.modulation_continuous.mono hSub) (fun r hr => hMod r (hSub hr))
  · intro t ht
    rw [← mul_assoc, ← Real.exp_add]
    have hExponent : C.endpointBudget parameters - 1 +
        (responseRate deltaZero * t + 3 * deltaZero / 20 + 1) =
        responseRate deltaZero * t + 3 * deltaZero / 20 + C.endpointBudget parameters := by ring
    rw [hExponent]
    exact hRadius t ht

end DropFormation.Manuscript.S08.BootstrapScalarImprovement
