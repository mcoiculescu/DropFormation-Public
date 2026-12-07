import DropFormation.Manuscript.S08.BootstrapContinuationScalar
import DropFormation.Manuscript.S08.BootstrapInitialMargins

/-!
# The strict scalar inequalities at the start of the bootstrap
-/

namespace DropFormation.Manuscript.S08.BootstrapInitialScalarStart

open Set Similarity BootstrapContinuationScalar
open AppF.Prop01PhysicalTension
open S04.Prop02 (Chart)
open S03.Prop01 (deltaZero)

/-- The initial-data tension margin and the certified exact bracket for
the selected tension give the upper bound needed in the absorption. -/
theorem initial_uncorrectedTension_lt_three_halves {C : Chart} {η : ℝ}
    (hη : η ≤ 3 / 200)
    (hNear : |uncorrectedTension C - qOfDelta deltaZero| < η / 4) :
    uncorrectedTension C < 3 / 2 := by
  have hSelected : qOfDelta deltaZero < 1.42557838420 := by
    rw [qOfDelta_deltaZero_eq_selectedTension]
    exact S03.Prop01.result.choose_spec.choose_spec.2.2.2.1
  linarith only [(abs_lt.mp hNear).2, hη, hSelected]

/-- The initial period absorption, the zero modulation integral and the
strict initial endpoint margin give the four scalar inequalities in §8. -/
theorem strict_initial_scalar_bounds {C : Chart}
    {b η μ κT γ₀ a Λbar : ℝ} {σ Λhat : ℝ → ℝ}
    (hPeriod : InitialPhysicalPeriod C)
    (hE : ContinuousOn (C.E 0) C.periodSet)
    (hCentre : C.centre 0 ∈ C.periodSet) (hCentreHeight : C.H 0 (C.centre 0) = C.m 0)
    (hb : 0 ≤ b) (hbSmall : b ≤ 1 / 1000) (hbη : b ≤ η / 32) (hη : 0 < η)
    (hqUpper : uncorrectedTension C < 3 / 2)
    (hqNear : |uncorrectedTension C - qOfDelta deltaZero| < η / 4)
    (hClosure : ∀ s ∈ C.periodSet,
      |C.E 0 s / C.H 0 s| ≤ b * (1 + |C.T 0 / C.m 0|))
    (hClock : σ 0 = 0) (hBudget : 0 < C.εM / κT)
    (ha : 0 ≤ a) (hΛbar : 0 < Λbar) (hEndpoint : Λhat 0 ≤ Λbar) :
    ScalarBounds (· < ·) η μ (3 / 200) C.εM κT γ₀ a Λbar σ
      (fun t => C.tension (σ t)) (fun t s => C.E (σ t) s / C.H (σ t) s)
      Λhat C.M₁ C.periodSet 0 := by
  have ⟨_, hErr, hp⟩ := BootstrapInitialMargins.initial_margins hPeriod hE hCentre
    hCentreHeight hb hbSmall hbη hqUpper hqNear hClosure
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [hClock, mul_zero, Real.exp_zero, mul_one] using hp.trans (half_lt_self hη)
  · intro s hs
    simp only [hClock]
    exact (hErr s hs).trans_lt (by linarith only [hbSmall])
  · simpa only [hClock, modulationIntegral, intervalIntegral.integral_same] using hBudget
  · simp only [hClock, mul_zero, zero_add]
    have hExp : 1 < Real.exp (a + 1) := Real.one_lt_exp_iff.mpr (by linarith only [ha])
    exact hEndpoint.trans_lt (by simpa only [one_mul] using mul_lt_mul_of_pos_right hExp hΛbar)

end DropFormation.Manuscript.S08.BootstrapInitialScalarStart
