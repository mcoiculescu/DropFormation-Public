import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The normal-fibre estimate for the boundary strip in the compactness
argument of Lemma A.2.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace DropFormation.Manuscript.AppA.Lemma02LipschitzFiber

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The squared mass of a differentiable normal fibre in its first
`δ` units is bounded by `δ` times its full squared fibre norm and
squared normal-derivative norm with the displayed coefficients. -/
theorem fibre_mass_le {v d : ℝ → F} {δ R : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ)
    (hδR : δ ≤ R / 2) (hv : ∀ t, HasDerivAt v (d t) t) (hd : Continuous d) :
    (∫ t in (0 : ℝ)..δ, ‖v t‖ ^ 2) ≤
      δ * ((2 / R + 1) * (∫ t in (0 : ℝ)..R, ‖v t‖ ^ 2) +
        (∫ t in (0 : ℝ)..R, ‖d t‖ ^ 2)) := by
  let H : ℝ → ℝ := fun t => ‖v t‖ ^ 2
  let G : ℝ → ℝ := fun t => ‖d t‖ ^ 2
  let A := ∫ t in (0 : ℝ)..R, H t
  let B := ∫ t in (0 : ℝ)..R, G t
  let C := (2 / R + 1) * A + B
  have hvCont : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  have hH : Continuous H := hvCont.norm.pow 2
  have hG : Continuous G := hd.norm.pow 2
  have hInner : Continuous (fun t => 2 * ⟪v t, d t⟫_ℝ) :=
    continuous_const.mul (hvCont.inner hd)
  have hHalfR : R / 2 ≤ R := (half_lt_self hR).le
  have hPoint (r : ℝ) : -(2 * ⟪v r, d r⟫_ℝ) ≤ H r + G r := by
    have hCS : -⟪v r, d r⟫_ℝ ≤ ‖v r‖ * ‖d r‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    change -(2 * ⟪v r, d r⟫_ℝ) ≤ ‖v r‖ ^ 2 + ‖d r‖ ^ 2
    nlinarith only [hCS, sq_nonneg (‖v r‖ - ‖d r‖)]
  have hDifference (s : ℝ) (hs : s ∈ Icc 0 δ) (t : ℝ) (ht : t ∈ Icc (R / 2) R) :
      H s - H t ≤ A + B := by
    have hst : s ≤ t := hs.2.trans (hδR.trans ht.1)
    have hFTC : (∫ r in s..t, 2 * ⟪v r, d r⟫_ℝ) = H t - H s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => (hv r).norm_sq)
        (hInner.intervalIntegrable s t)
    calc
      H s - H t = ∫ r in s..t, -(2 * ⟪v r, d r⟫_ℝ) := by
        rw [intervalIntegral.integral_neg, hFTC]
        ring
      _ ≤ ∫ r in s..t, H r + G r :=
        intervalIntegral.integral_mono hst (hInner.intervalIntegrable s t).neg
          ((hH.add hG).intervalIntegrable s t) hPoint
      _ ≤ ∫ r in (0 : ℝ)..R, H r + G r :=
        intervalIntegral.integral_mono_interval hs.1 hst ht.2
          (Filter.Eventually.of_forall fun r => add_nonneg (sq_nonneg ‖v r‖) (sq_nonneg ‖d r‖))
          ((hH.add hG).intervalIntegrable 0 R)
      _ = A + B := intervalIntegral.integral_add (hH.intervalIntegrable 0 R)
        (hG.intervalIntegrable 0 R)
  have hUniform (s : ℝ) (hs : s ∈ Icc 0 δ) : H s ≤ C := by
    have hAverage : (R / 2) * (H s - (A + B)) ≤ A := by
      calc
        _ = ∫ _ in (R / 2)..R, H s - (A + B) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
        _ ≤ ∫ t in (R / 2)..R, H t := by
          apply intervalIntegral.integral_mono_on hHalfR
            (continuous_const.intervalIntegrable (R / 2) R) (hH.intervalIntegrable (R / 2) R)
          intro t ht
          linarith only [hDifference s hs t ht]
        _ ≤ A :=
          intervalIntegral.integral_mono_interval (half_pos hR).le hHalfR le_rfl
            (Filter.Eventually.of_forall fun t => sq_nonneg ‖v t‖) (hH.intervalIntegrable 0 R)
    have hCancel : 2 / R * (R / 2) = 1 := by
      rw [div_mul_div_cancel₀ hR.ne', div_self two_ne_zero]
    have hScaled := mul_le_mul_of_nonneg_left hAverage (div_nonneg zero_le_two hR.le)
    rw [← mul_assoc, hCancel, one_mul] at hScaled
    calc
      H s = (H s - (A + B)) + (A + B) := by ring
      _ ≤ (2 / R) * A + (A + B) := add_le_add hScaled le_rfl
      _ = C := by
        dsimp only [C]
        ring
  change (∫ t in (0 : ℝ)..δ, H t) ≤ δ * C
  calc
    _ ≤ ∫ _ in (0 : ℝ)..δ, C :=
      intervalIntegral.integral_mono_on hδ (hH.intervalIntegrable 0 δ)
        (continuous_const.intervalIntegrable 0 δ) hUniform
    _ = δ * C := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

end DropFormation.Manuscript.AppA.Lemma02LipschitzFiber
