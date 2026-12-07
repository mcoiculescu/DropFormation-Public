import DropFormation.Manuscript.AppF.Prop01ModelChartAgreement
import DropFormation.Manuscript.AppF.Prop01ModelTension
import DropFormation.Manuscript.AppF.Prop01PhysicalTension

/-!
# Initial tension of the selected model in the scalar chart
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01Model

open Set MeasureTheory
open DropFormation.Manuscript.S03.Prop01 (deltaZero two_lt_deltaZero selectedTension)
open DropFormation.Manuscript.S04.Prop02 (Chart)
open Prop01ModelTension Prop01PhysicalTension

theorem MatchesModelAtZero.uncorrectedTension_eq_model {C : Chart} {S m c₀ : ℝ}
    (data : MatchesModelAtZero C S m c₀) (hS : 0 < S) :
    uncorrectedTension C = initialTension S m deltaZero two_lt_deltaZero := by
  simp only [uncorrectedTension, data.periodSet_eq, data.mass, data.height,
    initialTension, modelLabelMoment_eq_integral_Icc hS two_lt_deltaZero]

theorem MatchesModelAtZero.initialPhysicalPeriod {C : Chart} {S m c₀ : ℝ}
    (data : MatchesModelAtZero C S m c₀) (hS : 0 < S) (hm : 0 < m)
    (hE : AEMeasurable (C.E 0) (volume.restrict C.periodSet))
    (hPeriod : C.T 0 =
      (∫ s in C.periodSet, (C.H 0 s + C.E 0 s) * (C.H 0 s ^ (4 : ℕ))⁻¹) /
        (∫ s in C.periodSet, (C.H 0 s ^ (4 : ℕ))⁻¹)) :
    InitialPhysicalPeriod C := by
  refine ⟨?_, ?_, ?_, ?_, hE, hPeriod⟩
  · rwa [data.period]
  · rwa [data.mass]
  · rw [data.height]
    have hLift : Continuous (labelLift S m deltaZero two_lt_deltaZero) :=
      (contDiff_lift_modelRadius m deltaZero two_lt_deltaZero).continuous.comp
        (continuous_id.div_const S)
    exact hLift.continuousOn
  · intro s _
    rw [data.height]
    exact modelRadius_pos hm deltaZero two_lt_deltaZero ((s / S : ℝ) : AddCircle (1 : ℝ))

/-- The exact model moment ratio and a quadratic relative physical closure error
give both initial tension margins for the selected forward problem. -/
theorem exists_model_strict_initial_physical_tension {M η : ℝ}
    (hM : 0 ≤ M) (hη : 0 < η) (hηU : η ≤ 1 / 4) :
    ∃ mStar εStar : ℝ, 0 < mStar ∧ 0 < εStar ∧
      ∀ {S m c₀ ε : ℝ} {C : Chart}, 0 < S → 0 < m → m < mStar →
        0 < ε → ε < εStar → MatchesModelAtZero C S m c₀ →
        AEMeasurable (C.E 0) (volume.restrict C.periodSet) →
        C.T 0 = (∫ s in C.periodSet, (C.H 0 s + C.E 0 s) * (C.H 0 s ^ (4 : ℕ))⁻¹) /
          (∫ s in C.periodSet, (C.H 0 s ^ (4 : ℕ))⁻¹) →
        (∀ s ∈ C.periodSet, |C.E 0 s / C.H 0 s| ≤ M * ε ^ (2 : ℕ)) →
        1 < C.T 0 / C.m 0 ∧ C.T 0 / C.m 0 < 2 ∧ |C.tension 0| < η / 2 := by
  obtain ⟨mStar, hmStar, hClose⟩ := selected_initialTension_close hη
  obtain ⟨εStar, hεStar, hTension⟩ := exists_strict_initial_physical_tension_of_quadratic_error
    hM hη hηU
  refine ⟨mStar, εStar, hmStar, hεStar, ?_⟩
  intro S m c₀ ε C hS hm hmSmall hε hεSmall data hE hPeriod hRelative
  have hPhysical := data.initialPhysicalPeriod hS hm hE hPeriod
  have hCentre : C.centre 0 ∈ C.periodSet := by
    rw [data.centre, data.periodSet_eq]
    exact ⟨by linarith, by linarith⟩
  have hCentreHeight : C.H 0 (C.centre 0) = C.m 0 := by
    rw [data.centre, data.height, data.mass, labelLift_zero]
  have hSelected : |uncorrectedTension C - selectedTension| < η / 4 := by
    rw [data.uncorrectedTension_eq_model hS]
    exact hClose hm hmSmall hS
  exact hTension hε hεSmall hPhysical hRelative hCentre hCentreHeight hSelected

end DropFormation.Manuscript.AppF.Prop01Model
