import DropFormation.Definitions.AxisymmetricDivergence
import DropFormation.Manuscript.AppB.ScreenedPressureSlab
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Axial mean subtraction in the unit slab

The axial translation removes the axial mean on the actual Cartesian slab.
It preserves the classical derivative and Cartesian rotation equivariance.
-/

namespace DropFormation.Manuscript.AppB.Lemma01MeanSubtraction

open MeasureTheory Set
open ScreenedPressureSlab
open scoped ENNReal

noncomputable section

/-- The Cartesian unit vector in the axial direction. -/
def axialUnit : Cartesian := EuclideanSpace.single 2 1

/-- The axial volume mean on the actual unit slab. -/
def slabAxialMean (h : ℝ → ℝ) (a : ℝ) (W : Cartesian → Cartesian) : ℝ :=
  (∫ x in unitSlab h a, W x 2) / volume.real (unitSlab h a)

def subtractSlabAxialMean (h : ℝ → ℝ) (a : ℝ) (W : Cartesian → Cartesian) (x : Cartesian) :
    Cartesian := W x - slabAxialMean h a W • axialUnit

theorem unitSlab_volume_pos_lt_top {h : ℝ → ℝ} {a : ℝ}
    (haLower : (1 / 2 : ℝ) ≤ a) (haUpper : a ≤ 3 / 2)
    (hLower : ∀ z ∈ Ioo (-a) a, (9 / 10 : ℝ) ≤ h z)
    (hUpper : ∀ z ∈ Ioo (-a) a, h z ≤ (11 / 10 : ℝ)) :
    0 < volume (unitSlab h a) ∧ volume (unitSlab h a) < ∞ := by
  have hBall : 0 < volume (Metric.ball (0 : Cartesian) (1 / 4)) :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (by norm_num)⟩
  exact ⟨hBall.trans_le (measure_mono (Metric.ball_subset_closedBall.trans
      (closedBall_subset_unitSlab haLower hLower))),
    (isBounded_unitSlab haUpper hUpper).measure_lt_top⟩

theorem axialComponent_integrableOn_unitSlab {h : ℝ → ℝ} {a : ℝ} {W : Cartesian → Cartesian}
    (hFinite : volume (unitSlab h a) < ∞)
    (hW : MemLp W 2 (volume.restrict (unitSlab h a))) :
    IntegrableOn (fun x => W x 2) (unitSlab h a) := by
  let _ : IsFiniteMeasure (volume.restrict (unitSlab h a)) :=
    isFiniteMeasure_restrict.mpr hFinite.ne
  let axial : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj 2
  exact (axial.comp_memLp' hW).integrable (by norm_num)

theorem axialComponent_subtractSlabAxialMean (h : ℝ → ℝ) (a : ℝ) (W : Cartesian → Cartesian)
    (x : Cartesian) : subtractSlabAxialMean h a W x 2 = W x 2 - slabAxialMean h a W := by
  simp [subtractSlabAxialMean, axialUnit, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]

/-- Subtracting the axial volume mean gives zero axial integral. -/
theorem integral_axialComponent_subtractSlabAxialMean {h : ℝ → ℝ} {a : ℝ}
    {W : Cartesian → Cartesian} (hPos : 0 < volume (unitSlab h a))
    (hFinite : volume (unitSlab h a) < ∞) (hW : MemLp W 2 (volume.restrict (unitSlab h a))) :
    (∫ x in unitSlab h a, subtractSlabAxialMean h a W x 2) = 0 := by
  let _ : IsFiniteMeasure (volume.restrict (unitSlab h a)) :=
    isFiniteMeasure_restrict.mpr hFinite.ne
  have hReal : 0 < volume.real (unitSlab h a) := ENNReal.toReal_pos hPos.ne' hFinite.ne
  have hMean : volume.real (unitSlab h a) * slabAxialMean h a W =
      ∫ x in unitSlab h a, W x 2 := by
    rw [slabAxialMean, mul_comm, div_mul_cancel₀ _ hReal.ne']
  simp only [axialComponent_subtractSlabAxialMean]
  rw [integral_sub (axialComponent_integrableOn_unitSlab hFinite hW) (integrable_const _),
    setIntegral_const, smul_eq_mul, hMean, sub_self]

theorem fderiv_subtractSlabAxialMean (h : ℝ → ℝ) (a : ℝ) (W : Cartesian → Cartesian)
    (x : Cartesian) : fderiv ℝ (subtractSlabAxialMean h a W) x = fderiv ℝ W x :=
  fderiv_sub_const _

theorem strain_subtractSlabAxialMean (h : ℝ → ℝ) (a : ℝ) (W : Cartesian → Cartesian)
    (x : Cartesian) : strain (fderiv ℝ (subtractSlabAxialMean h a W) x) = strain (fderiv ℝ W x) := by
  rw [fderiv_subtractSlabAxialMean]

theorem divergence_subtractSlabAxialMean (h : ℝ → ℝ) (a : ℝ) (W : Cartesian → Cartesian)
    (x : Cartesian) : divergenceOf (fderiv ℝ (subtractSlabAxialMean h a W) x) =
      divergenceOf (fderiv ℝ W x) := by
  rw [fderiv_subtractSlabAxialMean]

theorem totalStress_subtractSlabAxialMean (h : ℝ → ℝ) (a : ℝ) (W : Cartesian → Cartesian)
    (η p : ℝ) (Φ : Cartesian →L[ℝ] Cartesian) (x : Cartesian) :
    stress η p (fderiv ℝ (subtractSlabAxialMean h a W) x) + Φ =
      stress η p (fderiv ℝ W x) + Φ := by
  rw [fderiv_subtractSlabAxialMean]

/-- An axial translation preserves Cartesian rotation equivariance on the slab. -/
theorem cartesianAxisymmetric_subtractSlabAxialMean {h : ℝ → ℝ} {a : ℝ}
    {W : Cartesian → Cartesian} (hW : CartesianAxisymmetricOn (unitSlab h a) W) :
    CartesianAxisymmetricOn (unitSlab h a) (subtractSlabAxialMean h a W) := by
  intro x hx θ
  simp only [subtractSlabAxialMean, hW x hx θ]
  ext i
  fin_cases i <;> simp [rotateCartesian, axialUnit, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]

end

end DropFormation.Manuscript.AppB.Lemma01MeanSubtraction
