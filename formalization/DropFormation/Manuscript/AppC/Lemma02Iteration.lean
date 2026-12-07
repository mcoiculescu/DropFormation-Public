import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The strain-energy iteration in Lemma C.2

The two enlarged ramps give the three-unit step. The estimate starts at
depth one, so a real depth gives the floor exponent in the manuscript.
-/

namespace DropFormation.Manuscript.AppC.Lemma02Iteration

noncomputable def rampDecayFactor (C : ℝ) : ℝ := C / (2 + C)

theorem rampDecayFactor_mem_Ioo {C : ℝ} (hC : 0 < C) :
    rampDecayFactor C ∈ Set.Ioo (0 : ℝ) 1 := by
  have hDenom : 0 < 2 + C := by positivity
  exact ⟨div_pos hC hDenom, (div_lt_one hDenom).mpr (by linarith)⟩

theorem energy_le_three_steps {C before after : ℝ} (hC : 0 < C)
    (hRamp : 2 * after ≤ C * (before - after)) :
    after ≤ (C / (2 + C)) * before := by
  have hDenom : 0 < 2 + C := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hDenom]
  linarith only [hRamp]

/-- The contraction factor depends only on the common ramp estimate. -/
theorem strainEnergy_le_floor_of_ramp_factor {C halfLength : ℝ} (hC : 0 < C) {E : ℝ → ℝ}
    (hMono : Antitone E)
    (hRamp : ∀ r, 2 ≤ r → r + 2 ≤ halfLength →
      2 * E (r + 2) ≤ C * (E (r - 1) - E (r + 2))) :
    ∀ d, 1 ≤ d → d ≤ halfLength →
      E d ≤ rampDecayFactor C ^ ⌊(d - 1) / 3⌋ * E 0 := by
  let θ := rampDecayFactor C
  have hθ : 0 < θ := (rampDecayFactor_mem_Ioo hC).1
  have hInduction (n : ℕ) : 1 + 3 * (n : ℝ) ≤ halfLength →
      E (1 + 3 * (n : ℝ)) ≤ θ ^ n * E 0 := by
    induction n with
    | zero =>
      intro _
      simpa only [Nat.cast_zero, mul_zero, add_zero, pow_zero, one_mul] using
        hMono (show (0 : ℝ) ≤ 1 by norm_num)
    | succ n ih =>
      intro hDepth
      have hDepth' : 4 + 3 * (n : ℝ) ≤ halfLength := by
        rw [Nat.cast_succ] at hDepth
        linarith only [hDepth]
      have hr : 2 ≤ 2 + 3 * (n : ℝ) := le_add_of_nonneg_right (by positivity)
      have hrDepth : 2 + 3 * (n : ℝ) + 2 ≤ halfLength := by linarith only [hDepth']
      have hStep := energy_le_three_steps hC (hRamp (2 + 3 * (n : ℝ)) hr hrDepth)
      rw [show 2 + 3 * (n : ℝ) + 2 = 4 + 3 * (n : ℝ) by linarith,
        show 2 + 3 * (n : ℝ) - 1 = 1 + 3 * (n : ℝ) by linarith] at hStep
      have hPrevious := ih (by linarith only [hDepth'])
      rw [Nat.cast_succ, show 1 + 3 * ((n : ℝ) + 1) = 4 + 3 * (n : ℝ) by linarith]
      calc
        E (4 + 3 * (n : ℝ)) ≤ θ * E (1 + 3 * (n : ℝ)) := hStep
        _ ≤ θ * (θ ^ n * E 0) := mul_le_mul_of_nonneg_left hPrevious hθ.le
        _ = θ ^ n.succ * E 0 := by rw [← mul_assoc, ← pow_succ']
  intro d hd hdLength
  let n := ⌊(d - 1) / 3⌋₊
  have hNonneg : 0 ≤ (d - 1) / 3 := div_nonneg (sub_nonneg.mpr hd) (by norm_num)
  have hFloor : (n : ℝ) ≤ (d - 1) / 3 := Nat.floor_le hNonneg
  have hDepth : 1 + 3 * (n : ℝ) ≤ d := by linarith only [hFloor]
  rw [← Int.natCast_floor_eq_floor hNonneg, zpow_natCast]
  exact (hMono hDepth).trans (hInduction n (hDepth.trans hdLength))

theorem strainEnergy_le_floor_of_ramp {C halfLength : ℝ} (hC : 0 < C) {E : ℝ → ℝ}
    (hMono : Antitone E)
    (hRamp : ∀ r, 2 ≤ r → r + 2 ≤ halfLength →
      2 * E (r + 2) ≤ C * (E (r - 1) - E (r + 2))) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ d, 1 ≤ d → d ≤ halfLength →
      E d ≤ θ ^ ⌊(d - 1) / 3⌋ * E 0 :=
  ⟨rampDecayFactor C, (rampDecayFactor_mem_Ioo hC).1, (rampDecayFactor_mem_Ioo hC).2,
    strainEnergy_le_floor_of_ramp_factor hC hMono hRamp⟩

end DropFormation.Manuscript.AppC.Lemma02Iteration
