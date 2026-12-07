import DropFormation.Manuscript.AppF.Prop01PhysicalTension
import DropFormation.Manuscript.S08.BootstrapScalarBounds

/-!
# Initial error and tension margins from the period law
-/

namespace DropFormation.Manuscript.S08.BootstrapInitialMargins

open Set MeasureTheory Similarity
open AppF.Prop01PhysicalTension
open S04.Prop02 (Chart)
open S03.Prop01 (deltaZero)

/-- The normalized period identity in Proposition 2.1 gives the initial
period identity on the lift used by the signed chart. -/
theorem initialPhysicalPeriod_of_label_period {C : Chart}
    (hS : 0 < C.period) (hm : 0 < C.m 0) (hH : Continuous (C.H 0))
    (hHpos : ∀ s, 0 < C.H 0 s) (hE : Continuous (C.E 0))
    (hHper : Function.Periodic (C.H 0) C.period)
    (hEper : Function.Periodic (C.E 0) C.period)
    (hT : C.T 0 = ((∫ s in 0..C.period, (C.H 0 s ^ (3 : ℕ))⁻¹) +
      ∫ s in 0..C.period, C.E 0 s * (C.H 0 s ^ (4 : ℕ))⁻¹) /
      ∫ s in 0..C.period, (C.H 0 s ^ (4 : ℕ))⁻¹) :
    InitialPhysicalPeriod C := by
  refine ⟨hS, hm, hH.continuousOn, fun s _ => hHpos s, hE.aemeasurable, ?_⟩
  let w (k : ℕ) (s : ℝ) := (C.H 0 s ^ k)⁻¹
  let err (s : ℝ) := C.E 0 s * w 4 s
  have hw (k : ℕ) : Continuous (w k) :=
    (hH.pow k).inv₀ fun s => pow_ne_zero k (hHpos s).ne'
  have he : Continuous err := hE.mul (hw 4)
  have hwper (k : ℕ) : Function.Periodic (w k) C.period := by
    intro s
    simp only [w, hHper s]
  have heper : Function.Periodic err C.period := by
    intro s
    simp only [err, hEper s, hwper 4 s]
  have hSet (f : ℝ → ℝ) (hf : Function.Periodic f C.period) :
      (∫ s in C.periodSet, f s) = ∫ s in 0..C.period, f s := by
    rw [Chart.periodSet, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hS.le),
      hf.intervalIntegral_add_eq C.periodStart 0, zero_add]
  have hReduce (s : ℝ) : (C.H 0 s + C.E 0 s) * w 4 s = w 3 s + err s := by
    rw [add_mul]
    congr 1
    change C.H 0 s * (C.H 0 s ^ (3 + 1 : ℕ))⁻¹ = (C.H 0 s ^ (3 : ℕ))⁻¹
    rw [pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (hHpos s).ne', one_mul]
  have hNum : (∫ s in C.periodSet, (C.H 0 s + C.E 0 s) * w 4 s) =
      (∫ s in 0..C.period, w 3 s) + ∫ s in 0..C.period, err s := by
    have hCompact : IsCompact C.periodSet := isCompact_Icc
    have hw₃ : IntegrableOn (w 3) C.periodSet := (hw 3).continuousOn.integrableOn_compact hCompact
    have herr : IntegrableOn err C.periodSet := he.continuousOn.integrableOn_compact hCompact
    simp only [hReduce]
    rw [integral_add hw₃ herr, hSet _ (hwper 3), hSet _ heper]
  change C.T 0 = (∫ s in C.periodSet, (C.H 0 s + C.E 0 s) * w 4 s) /
    ∫ s in C.periodSet, w 4 s
  rw [hNum, hSet _ (hwper 4)]
  exact hT

/-- At the initial time the relaxed pointwise closure estimate and the
exact period law give both strict scalar margins used to start §8. -/
theorem initial_margins {C : Chart} {b η : ℝ}
    (hPeriod : InitialPhysicalPeriod C)
    (hE : ContinuousOn (C.E 0) C.periodSet)
    (hCentre : C.centre 0 ∈ C.periodSet) (hCentreHeight : C.H 0 (C.centre 0) = C.m 0)
    (hb : 0 ≤ b) (hbSmall : b ≤ 1 / 1000) (hbη : b ≤ η / 32)
    (hqUpper : uncorrectedTension C < 3 / 2)
    (hqNear : |uncorrectedTension C - qOfDelta deltaZero| < η / 4)
    (hClosure : ∀ s ∈ C.periodSet,
      |C.E 0 s / C.H 0 s| ≤ b * (1 + |C.T 0 / C.m 0|)) :
    |C.T 0 / C.m 0| < 2 ∧
      (∀ s ∈ C.periodSet, |C.E 0 s / C.H 0 s| ≤ 3 * b) ∧
      |C.tension 0| < η / 2 := by
  let e (s : ℝ) := C.E 0 s / C.H 0 s
  have he : ContinuousOn (fun s => |e s|) C.periodSet :=
    (hE.div hPeriod.height_continuous fun s hs => (hPeriod.height_pos s hs).ne').abs
  obtain ⟨sMax, hsMax, hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨C.centre 0, hCentre⟩ he
  have hDom (s : ℝ) (hs : s ∈ C.periodSet) : |e s| ≤ |e sMax| := hMax hs
  have hEdom (s : ℝ) (hs : s ∈ C.periodSet) : |C.E 0 s| ≤ |e sMax| * C.H 0 s := by
    have h := hDom s hs
    rw [show e s = C.E 0 s / C.H 0 s from rfl, abs_div, abs_of_pos (hPeriod.height_pos s hs)] at h
    exact (div_le_iff₀ (hPeriod.height_pos s hs)).mp h
  have hT := abs_physicalTension_sub_uncorrected_le hPeriod hEdom
  have hp : C.tension 0 = C.T 0 / C.m 0 - qOfDelta deltaZero - e (C.centre 0) := by
    simp only [Chart.tension, e, hCentreHeight, sub_div]
    ring
  obtain ⟨hRaw, hError, hP⟩ := BootstrapScalarBounds.initial_tension_absorption
    hb hbSmall hbη (uncorrectedTension_pos hPeriod).le hqUpper (hClosure _ hsMax)
    (hT.trans_eq (mul_comm _ _)) hqNear (hDom _ hCentre) hp
  exact ⟨hRaw, fun s hs => (hDom s hs).trans hError, hP⟩

end DropFormation.Manuscript.S08.BootstrapInitialMargins
