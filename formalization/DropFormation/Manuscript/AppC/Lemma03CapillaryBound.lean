import DropFormation.Manuscript.AppC.Prop01GraphBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Capillary load on the straight-ended tube

Lemma C.3 uses the unit cylinder as the background. The physical traction
has a capillary part `(1 - κ) n` and the axial part `-(T - 1) n_z e_z`.
The pullback multiplies this traction by `h N` in the unit cylinder wall
measure.
-/

namespace DropFormation.Manuscript.AppC.Lemma03CapillaryBound

open Prop01GraphBoundary

noncomputable section

private theorem normalFactor_bounds (h : ℝ → ℝ) (z : ℝ) :
    1 ≤ normalFactor h z ∧ normalFactor h z ≤ 1 + |deriv h z| := by
  unfold normalFactor
  constructor
  · apply (Real.le_sqrt (by norm_num) (by positivity)).2
    linarith only [sq_nonneg (deriv h z)]
  · apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    nlinarith only [abs_nonneg (deriv h z), sq_abs (deriv h z)]

/-- The deviation of the curvature from the unit cylinder is controlled by the three
pointwise terms of the `C²` norm. -/
theorem abs_one_sub_graphCurvature_le {h : ℝ → ℝ} {z δ : ℝ}
    (hLower : 1 / 2 ≤ h z) (hRadius : |h z - 1| ≤ δ)
    (hSlope : |deriv h z| ≤ δ) (hSecond : |deriv (deriv h) z| ≤ δ) :
    |1 - graphCurvature h z| ≤ 5 * δ := by
  let N := normalFactor h z
  have hh : 0 < h z := by linarith
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hSlope
  have hN : 1 ≤ N := (normalFactor_bounds h z).1
  have hNpos : 0 < N := normalFactor_pos h z
  have hNdiff : 0 ≤ N - 1 := sub_nonneg.mpr hN
  have hNdiff_le : N - 1 ≤ δ := by
    have hUpper : N ≤ 1 + |deriv h z| := (normalFactor_bounds h z).2
    linarith only [hUpper, hSlope]
  have hNormal : |(N - 1) / N| ≤ δ := by
    rw [abs_of_nonneg (div_nonneg hNdiff hNpos.le)]
    exact (div_le_self hNdiff hN).trans hNdiff_le
  have hRadial_eq : 1 - 1 / (h z * N) = ((h z - 1) + (N - 1) / N) / h z := by
    field_simp [hh.ne', hNpos.ne']
    ring
  have hRadial : |1 - 1 / (h z * N)| ≤ 4 * δ := by
    rw [hRadial_eq, abs_div, abs_of_pos hh, div_le_iff₀ hh]
    calc
      _ ≤ |h z - 1| + |(N - 1) / N| := abs_add_le _ _
      _ ≤ δ + δ := add_le_add hRadius hNormal
      _ ≤ 4 * δ * h z := by
        nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hLower)]
  have hAxial : |deriv (deriv h) z / N ^ 3| ≤ δ := by
    rw [abs_div, abs_of_pos (pow_pos hNpos _)]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ hN)).trans hSecond
  change |1 - (1 / (h z * N) - deriv (deriv h) z / N ^ 3)| ≤ 5 * δ
  rw [show 1 - (1 / (h z * N) - deriv (deriv h) z / N ^ 3) =
    (1 - 1 / (h z * N)) + deriv (deriv h) z / N ^ 3 by ring]
  calc
    _ ≤ |1 - 1 / (h z * N)| + |deriv (deriv h) z / N ^ 3| := abs_add_le _ _
    _ ≤ 4 * δ + δ := add_le_add hRadial hAxial
    _ = 5 * δ := by ring

/-- The traction after subtraction of the unit-cylinder stretching stress. -/
def capillaryResidual (T : ℝ) (h : ℝ → ℝ) (θ z : ℝ) : Cartesian :=
  (1 - graphCurvature h z) • wallNormal h θ z -
    ((T - 1) * wallNormal h θ z 2) • axialVector

theorem wallLoad_eq_density_smul_capillaryResidual (T : ℝ) (h : ℝ → ℝ) (θ z : ℝ) :
    wallLoad 1 ((T - 1) / 3) h θ z = (h z * normalFactor h z) • capillaryResidual T h θ z := by
  have hCap : -graphCurvature h z - (-1) = 1 - graphCurvature h z := by ring
  have hStretch : 3 * ((T - 1) / 3) = T - 1 := by ring
  simp only [wallLoad, stretchStress, capillaryResidual, div_one, _root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.id_apply, axialProjection_apply,
    smul_smul, sub_add_eq_sub_sub, ← sub_smul, hCap, hStretch]

theorem norm_capillaryResidual_le {h : ℝ → ℝ} {z δ : ℝ} (T θ : ℝ)
    (hLower : 1 / 2 ≤ h z) (hRadius : |h z - 1| ≤ δ)
    (hSlope : |deriv h z| ≤ δ) (hSecond : |deriv (deriv h) z| ≤ δ) :
    ‖capillaryResidual T h θ z‖ ≤ 6 * (1 + |T|) * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hSlope
  have hNormal : ‖wallNormal h θ z‖ = 1 := by
    obtain hPos | hNeg := sq_eq_one_iff.mp (wallNormal_norm_sq h θ z)
    · exact hPos
    · linarith only [norm_nonneg (wallNormal h θ z), hNeg]
  have hAxialUnit : ‖axialVector‖ = 1 := by simp [axialVector, PiLp.norm_single]
  have hAxial : |wallNormal h θ z 2| ≤ δ := by
    rw [wallNormal_axial, abs_div, abs_neg, abs_of_pos (normalFactor_pos h z)]
    exact (div_le_self (abs_nonneg _) (normalFactor_bounds h z).1).trans hSlope
  have hT : |T - 1| ≤ 1 + |T| := by
    rw [sub_eq_add_neg]
    calc
      _ ≤ |T| + |(-1 : ℝ)| := abs_add_le _ _
      _ = _ := by rw [abs_neg, abs_one, add_comm]
  unfold capillaryResidual
  calc
    _ ≤ ‖(1 - graphCurvature h z) • wallNormal h θ z‖ +
        ‖((T - 1) * wallNormal h θ z 2) • axialVector‖ := norm_sub_le _ _
    _ = |1 - graphCurvature h z| + |T - 1| * |wallNormal h θ z 2| := by
      simp only [norm_smul, hNormal, hAxialUnit, mul_one, Real.norm_eq_abs, abs_mul]
    _ ≤ 5 * δ + (1 + |T|) * δ :=
      add_le_add (abs_one_sub_graphCurvature_le hLower hRadius hSlope hSecond)
        (mul_le_mul hT hAxial (abs_nonneg _) (by positivity))
    _ ≤ 6 * (1 + |T|) * δ := by
      nlinarith only [mul_nonneg (abs_nonneg T) hδ]

/-- The same pointwise estimate for the load measured in the unit cylinder coordinates. -/
theorem norm_wallLoad_one_le {h : ℝ → ℝ} {z δ : ℝ} (T θ : ℝ)
    (hLower : 1 / 2 ≤ h z) (hUpper : h z ≤ 3 / 2) (hSlopeSmall : |deriv h z| ≤ 1)
    (hRadius : |h z - 1| ≤ δ) (hSlope : |deriv h z| ≤ δ)
    (hSecond : |deriv (deriv h) z| ≤ δ) :
    ‖wallLoad 1 ((T - 1) / 3) h θ z‖ ≤ 18 * (1 + |T|) * δ := by
  have hh : 0 ≤ h z := by linarith
  have hNpos : 0 < normalFactor h z := normalFactor_pos h z
  have hN : normalFactor h z ≤ 2 := by
    linarith only [(normalFactor_bounds h z).2, hSlopeSmall]
  have hDensity : h z * normalFactor h z ≤ 3 := by
    calc
      _ ≤ (3 / 2) * 2 := mul_le_mul hUpper hN hNpos.le (by positivity)
      _ = _ := by norm_num
  let B := 6 * (1 + |T|) * δ
  have hB : ‖capillaryResidual T h θ z‖ ≤ B :=
    norm_capillaryResidual_le T θ hLower hRadius hSlope hSecond
  rw [wallLoad_eq_density_smul_capillaryResidual, norm_smul,
    Real.norm_of_nonneg (mul_nonneg hh hNpos.le)]
  calc
    _ ≤ 3 * B := mul_le_mul hDensity hB (norm_nonneg _) (by norm_num)
    _ = _ := by dsimp [B]; ring

end

end DropFormation.Manuscript.AppC.Lemma03CapillaryBound
