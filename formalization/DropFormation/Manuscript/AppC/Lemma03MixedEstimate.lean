import DropFormation.Manuscript.S07.Lemma02Variational

/-!
# Estimate for a lifted divergence constraint

Testing the velocity minus its divergence lift gives an energy bound.
Testing with the lift of the pressure gives the pressure bound.
-/

namespace DropFormation.Manuscript.AppC.Lemma03MixedEstimate

open ContinuousLinearMap
open scoped InnerProductSpace

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

private theorem apply_apply_le (a : V →L[ℝ] V →L[ℝ] ℝ) (u v : V) :
    |a u v| ≤ ‖a‖ * ‖u‖ * ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact ((a u).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (a.le_opNorm u) (norm_nonneg v))

/-- Quantitative estimates for the Riesz velocity and the recovered pressure. -/
theorem norm_le_of_weak_eq (a : V →L[ℝ] V →L[ℝ] ℝ) (B : V →L[ℝ] Q)
    (E : Q →L[ℝ] V) (hE : Function.RightInverse E B) {c : ℝ} (hc : 0 < c)
    (ha : ∀ v : V, B v = 0 → c * ‖v‖ * ‖v‖ ≤ a v v)
    {L : V →L[ℝ] ℝ} {d : Q} {u : V} {p : Q}
    (hu : B u = d) (hweak : ∀ v : V, a u v - ⟪p, B v⟫_ℝ = L v) :
    ‖u‖ ≤ (‖L‖ + ‖a‖ * (‖E‖ * ‖d‖)) / c + ‖E‖ * ‖d‖ ∧
    ‖p‖ ≤ (‖a‖ * ‖u‖ + ‖L‖) * ‖E‖ := by
  let w := u - E d
  have hw : B w = 0 := by rw [show w = u - E d from rfl, map_sub, hu, hE, sub_self]
  have hL (v : V) : |L v| ≤ ‖L‖ * ‖v‖ := by simpa only [Real.norm_eq_abs] using L.le_opNorm v
  have hv : u = w + E d := (sub_add_cancel u (E d)).symm
  have htest := hweak w
  rw [hw, inner_zero_right, sub_zero] at htest
  have htest' : a w w = L w - a (E d) w := by
    nth_rw 1 [hv] at htest
    rw [map_add, add_apply] at htest
    linarith only [htest]
  have hw₀ : c * ‖w‖ * ‖w‖ ≤ (‖L‖ + ‖a‖ * (‖E‖ * ‖d‖)) * ‖w‖ := by
    calc
      _ ≤ a w w := ha w hw
      _ ≤ |L w| + |a (E d) w| := by
        rw [htest']
        linarith only [le_abs_self (L w), neg_le_abs (a (E d) w)]
      _ ≤ ‖L‖ * ‖w‖ + ‖a‖ * ‖E d‖ * ‖w‖ := add_le_add (hL _) (apply_apply_le a _ _)
      _ ≤ _ := by
        rw [add_mul]
        gcongr
        exact E.le_opNorm d
  have hw₁ : ‖w‖ ≤ (‖L‖ + ‖a‖ * (‖E‖ * ‖d‖)) / c := by
    by_cases hz : w = 0
    · rw [hz, norm_zero]
      positivity
    have hc' := le_of_mul_le_mul_right hw₀ (norm_pos_iff.mpr hz)
    rw [mul_comm c] at hc'
    exact (le_div_iff₀ hc).2 hc'
  constructor
  · calc
      ‖u‖ = ‖w + E d‖ := congrArg norm hv
      _ ≤ ‖w‖ + ‖E d‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hw₁ (E.le_opNorm d)
  · by_cases hp : p = 0
    · rw [hp, norm_zero]
      positivity
    have htest := hweak (E p)
    rw [hE, real_inner_self_eq_norm_sq] at htest
    have hest : ‖p‖ * ‖p‖ ≤ ((‖a‖ * ‖u‖ + ‖L‖) * ‖E‖) * ‖p‖ := by
      calc
        _ = a u (E p) - L (E p) := by rw [← sq]; linarith only [htest]
        _ ≤ |a u (E p)| + |L (E p)| := by
          linarith only [le_abs_self (a u (E p)), neg_le_abs (L (E p))]
        _ ≤ (‖a‖ * ‖u‖ + ‖L‖) * ‖E p‖ := by
          rw [add_mul]
          exact add_le_add (apply_apply_le a _ _) (hL _)
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (E.le_opNorm p) (by positivity)
    exact le_of_mul_le_mul_right hest (norm_pos_iff.mpr hp)

end DropFormation.Manuscript.AppC.Lemma03MixedEstimate
