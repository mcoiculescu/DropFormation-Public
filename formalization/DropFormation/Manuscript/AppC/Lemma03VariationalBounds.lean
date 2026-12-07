import DropFormation.Manuscript.AppC.Lemma03MixedEstimate
import DropFormation.Manuscript.AppC.Lemma03PhysicalStrainSpace

/-!
# Gradient and pressure bounds for the strain solve

The solenoidal correction is tested against itself. The residual is tested
against the lift of the pressure. Combining their bounds with Korn's
inequality gives the two terms in the infinite-tube energy estimate.
-/

namespace DropFormation.Manuscript.AppC.Lemma03VariationalBounds

open ContinuousLinearMap
open Lemma03MixedEstimate (norm_le_of_weak_eq)
open Lemma03PhysicalStrainSpace (strainForm strainForm_apply strainForm_quadratic)
open scoped InnerProductSpace

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

private theorem norm_strainForm_le_two : ‖(strainForm : V →L[ℝ] V →L[ℝ] ℝ)‖ ≤ 2 := by
  apply opNorm_le_bound _ (by norm_num)
  intro v
  apply opNorm_le_bound _ (by positivity)
  intro w
  rw [strainForm_apply, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm v w) (by norm_num)

theorem norm_gradient_add_pressure_le
    (B : V →L[ℝ] Q) (E : Q →L[ℝ] V) (hE : Function.RightInverse E B)
    {C K G : ℝ} (hC : 0 ≤ C) (hK : ‖E‖ ≤ K)
    {L : V →L[ℝ] ℝ} {d : Q} {u : V} {p : Q}
    (hu : B u = d) (hweak : ∀ v : V, strainForm u v - ⟪p, B v⟫_ℝ = L v)
    (hGrad : G ≤ C * ‖u‖) :
    G + ‖p‖ ≤ (C / 2 + 2 * K) * ‖L‖ + (2 * C * K + 4 * K ^ 2) * ‖d‖ := by
  have hK₀ : 0 ≤ K := (norm_nonneg E).trans hK
  obtain ⟨hVel, hPress⟩ := norm_le_of_weak_eq (strainForm : V →L[ℝ] V →L[ℝ] ℝ) B E hE
    (show (0 : ℝ) < 2 by norm_num) (fun v _ => (strainForm_quadratic v).ge) hu hweak
  have hD : ‖E‖ * ‖d‖ ≤ K * ‖d‖ := mul_le_mul_of_nonneg_right hK (norm_nonneg d)
  have hVel' : ‖u‖ ≤ ‖L‖ / 2 + 2 * K * ‖d‖ := by
    calc
      _ ≤ (‖L‖ + ‖(strainForm : V →L[ℝ] V →L[ℝ] ℝ)‖ * (‖E‖ * ‖d‖)) / 2 + ‖E‖ * ‖d‖ := hVel
      _ ≤ (‖L‖ + 2 * (K * ‖d‖)) / 2 + K * ‖d‖ := by
        have h := mul_le_mul (norm_strainForm_le_two (V := V)) hD (by positivity) (by norm_num)
        exact add_le_add (div_le_div_of_nonneg_right (add_le_add le_rfl h) (by norm_num)) hD
      _ = _ := by ring
  have hPress' : ‖p‖ ≤ 2 * K * ‖L‖ + 4 * K ^ 2 * ‖d‖ := by
    calc
      _ ≤ (‖(strainForm : V →L[ℝ] V →L[ℝ] ℝ)‖ * ‖u‖ + ‖L‖) * ‖E‖ := hPress
      _ ≤ (2 * (‖L‖ / 2 + 2 * K * ‖d‖) + ‖L‖) * K := by
        have h := mul_le_mul (norm_strainForm_le_two (V := V)) hVel' (norm_nonneg u) (by norm_num)
        exact mul_le_mul (add_le_add h le_rfl) hK (norm_nonneg E) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ C * (‖L‖ / 2 + 2 * K * ‖d‖) + (2 * K * ‖L‖ + 4 * K ^ 2 * ‖d‖) :=
      add_le_add (hGrad.trans (mul_le_mul_of_nonneg_left hVel' hC)) hPress'
    _ = _ := by ring

end DropFormation.Manuscript.AppC.Lemma03VariationalBounds
