import DropFormation.Manuscript.AppC.Prop01GraphChange
import DropFormation.Manuscript.S02.Prop01

/-!
# Fixed-cylinder formula for the mean velocity in Lemma F.5

Axisymmetry reduces the physical section flux to a meridian integral.
Rescaling the radial variable cancels the section area in the mean.
-/

namespace DropFormation.Manuscript.AppF.Lemma05MeanVelocityFormula

open MeasureTheory Set
open DropFormation.Manuscript.AppC.Prop01GraphChange (radialMap)
open DropFormation.Manuscript.S02.Prop01 (flux meanVelocity)
open DropFormation.Manuscript.S02.Prop01Balance (sectionFlux_eq_disc sectionPoint)
open DropFormation.Manuscript.S02.Prop01Slab (integral_radialEuclideanDisc)

/-- The reduction's section mean is the radial average of the axial
velocity pulled back by the graph chart from the unit cylinder. -/
theorem meanVelocity_eq_fixedCylinder_integral {L : ℝ} {h : ℝ → AddCircle L → ℝ}
    {u : ℝ → Velocity L} (z t : ℝ) (hPos : 0 < liftCircle L (h t) z)
    (hAxis : AxisymmetricOn (closure (tube (h t))) (u t)) :
    meanVelocity (fun x τ => liftCircle L (h τ) x) (flux h u) z t =
      2 * ∫ r in (0 : ℝ)..1, r *
        liftField L (u t) (radialMap (liftCircle L (h t)) (meridianPoint r z)) 2 := by
  let a := liftCircle L (h t) z
  let f (r : ℝ) := liftField L (u t) (meridianPoint r z) 2
  have ha : 0 < a := hPos
  have hLiftAxis : CartesianAxisymmetricOn (liftedTube (h t)) (liftField L (u t)) :=
    fun x hx θ => liftField_cartesianAxisymmetricOn hAxis x (subset_closure hx) θ
  have hDisc : (∫ x in Metric.ball (0 : Transverse) a, axialVelocity (u t) (x, (z : AddCircle L))) =
      ∫ x in Metric.ball (0 : Transverse) a, f ‖x‖ := by
    apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
    intro x hx
    have hNorm : ‖x‖ < a := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hMeridian : meridianPoint ‖x‖ z ∈ liftedTube (h t) := by
      change ‖(periodicProjection L (meridianPoint ‖x‖ z)).1‖ < a
      rwa [norm_transverse_meridian, abs_of_nonneg (norm_nonneg x)]
    have hProj : periodicProjection L (sectionPoint x z) = (x, (z : AddCircle L)) := by
      apply Prod.ext
      · ext i
        fin_cases i <;> rfl
      · rfl
    have hValue : liftField L (u t) (sectionPoint x z) 2 = f ‖x‖ :=
      cartesianAxisymmetric_axial_eq_meridian hLiftAxis hMeridian
    simpa only [axialVelocity, liftField, Function.comp_apply, hProj] using hValue
  have hRescale : (∫ r in (0 : ℝ)..a, r * f r) =
      a ^ 2 * ∫ r in (0 : ℝ)..1, r * f (a * r) := by
    calc
      _ = a * (∫ r in (0 : ℝ)..1, (a * r) * f (a * r)) := by
        symm
        simpa only [smul_eq_mul, mul_zero, mul_one] using
          intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun r => r * f r) a
      _ = _ := by
        simp only [mul_assoc, intervalIntegral.integral_const_mul, pow_two]
  have hMap (r : ℝ) : radialMap (liftCircle L (h t)) (meridianPoint r z) =
      meridianPoint (a * r) z := by
    ext i
    fin_cases i
    · rfl
    · change a * 0 = 0
      exact mul_zero _
    · rfl
  calc
    _ = 2 * (∫ r in (0 : ℝ)..1, r * f (a * r)) := by
      rw [meanVelocity, flux, sectionFlux_eq_disc, hDisc, integral_radialEuclideanDisc f ha.le,
        hRescale]
      let J := ∫ r in (0 : ℝ)..1, r * f (a * r)
      change (2 * Real.pi) * (a ^ 2 * J) / (Real.pi * a ^ 2) = 2 * J
      rw [show (2 * Real.pi) * (a ^ 2 * J) = (2 * J) * (Real.pi * a ^ 2) by ring,
        mul_div_cancel_right₀ _ (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 ha.ne'))]
    _ = _ := by
      apply congrArg (fun v : ℝ => 2 * v)
      apply intervalIntegral.integral_congr
      intro r _
      simp only [f, hMap]

end DropFormation.Manuscript.AppF.Lemma05MeanVelocityFormula
