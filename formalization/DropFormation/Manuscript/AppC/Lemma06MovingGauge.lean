import DropFormation.Manuscript.AppC.Lemma06Kinematics
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The central sectional gauge in the moving window

The change of radius coordinates carries the central disc to the physical
section on the centre path. The axial translation subtracts the physical
sectional mean, so the transformed field has zero central sectional mean.
-/

namespace DropFormation.Manuscript.AppC.Lemma06MovingGauge

open MeasureTheory Set
open scoped Pointwise
open Lemma02RampCancellation (rampSlab)
open Lemma06Kinematics (sectionAxialMean sectionAxialMean_eq_disc)
open Lemma06MovingFrame
open S02.Prop01Balance (sectionPoint)

private theorem dilate_sectionPoint_zero (h₀ z : ℝ) (x : Transverse) :
    h₀ • sectionPoint x 0 + EuclideanSpace.single 2 z = sectionPoint (h₀ • x) z := by
  ext i
  fin_cases i <;> simp [sectionPoint, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]

private theorem movingVelocity_axisymmetric_centre {L t₀ h₀ s : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {Z V : ℝ → ℝ} (hScale : 0 < h₀)
    (hAxis : AxisymmetricOn (closure (tube (h (windowTime t₀ h₀ s)))) (u (windowTime t₀ h₀ s))) :
    CartesianAxisymmetricOn (rampSlab (movingRadius h Z t₀ h₀ s) {0})
      (movingVelocity u Z V t₀ h₀ s) := by
  let t := windowTime t₀ h₀ s
  let P := fun x : Cartesian => h₀ • x + EuclideanSpace.single 2 (Z t)
  intro x hx θ
  have hz : x 2 = 0 := hx.1
  have hAxial : P x 2 = Z t := by
    simp [P, PiLp.add_apply, PiLp.smul_apply, hz]
  have hTransverse : (periodicProjection L (P x)).1 =
      h₀ • (WithLp.toLp 2 ![x 0, x 1] : Transverse) := by
    ext i
    fin_cases i <;> simp [P, periodicProjection, PiLp.add_apply, PiLp.smul_apply]
  have hPhysical : periodicProjection L (P x) ∈ tube (h t) := by
    change ‖(periodicProjection L (P x)).1‖ < liftCircle L (h t) (P x 2)
    rw [hTransverse, hAxial, norm_smul, Real.norm_eq_abs, abs_of_pos hScale, mul_comm h₀]
    apply (lt_div_iff₀ hScale).mp
    have hInside := hx.2
    rw [hz] at hInside
    simpa only [movingRadius, t, mul_zero, add_zero] using hInside
  have hRotate : P (rotateCartesian θ x) = rotateCartesian θ (P x) := by
    ext i
    fin_cases i <;> simp [P, rotateCartesian, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  change liftField L (u t) (P (rotateCartesian θ x)) - EuclideanSpace.single 2 (V t) =
    rotateCartesian θ (liftField L (u t) (P x) - EuclideanSpace.single 2 (V t))
  rw [hRotate, liftField_cartesianAxisymmetricOn hAxis _ (subset_closure hPhysical) θ]
  ext i
  fin_cases i <;> simp [rotateCartesian, PiLp.sub_apply, t]

/-- With the sectional mean as centre speed, the velocity in the moving
coordinates has zero axial mean on its central disc. -/
theorem sectionAxialMean_movingVelocity_zero {L t₀ h₀ s : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {Z : ℝ → ℝ}
    (hScale : 0 < h₀)
    (hRadius : 0 < liftCircle L (h (windowTime t₀ h₀ s)) (Z (windowTime t₀ h₀ s)))
    (hAxis : AxisymmetricOn (closure (tube (h (windowTime t₀ h₀ s)))) (u (windowTime t₀ h₀ s)))
    (hSection : ContinuousOn (fun y : Transverse =>
      liftField L (u (windowTime t₀ h₀ s)) (sectionPoint y (Z (windowTime t₀ h₀ s))) 2)
      (Metric.closedBall 0 (liftCircle L (h (windowTime t₀ h₀ s)) (Z (windowTime t₀ h₀ s))))) :
    sectionAxialMean (movingRadius h Z t₀ h₀ s) (movingVelocity u Z (centreSpeed h u Z) t₀ h₀ s) 0 = 0 := by
  let t := windowTime t₀ h₀ s
  let a := liftCircle L (h t) (Z t)
  let b := movingRadius h Z t₀ h₀ s
  let c := centreSpeed h u Z t
  let v := movingVelocity u Z (centreSpeed h u Z) t₀ h₀ s
  let f := fun y : Transverse => liftField L (u t) (sectionPoint y (Z t)) 2
  have hb : b 0 = a / h₀ := by simp only [b, movingRadius, t, a, mul_zero, add_zero]
  have hbPos : 0 < b 0 := hb.symm ▸ div_pos hRadius hScale
  have hAxisMoving : CartesianAxisymmetricOn (rampSlab b {0}) v :=
    movingVelocity_axisymmetric_centre hScale hAxis
  have hArea : volume.real (Metric.ball (0 : Transverse) a) = Real.pi * a ^ 2 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hRadius.le, ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]
  have hFinite : (volume : Measure Transverse) (Metric.ball 0 a) < ⊤ :=
    Metric.isBounded_ball.measure_lt_top
  let _ : IsFiniteMeasure ((volume : Measure Transverse).restrict (Metric.ball 0 a)) :=
    isFiniteMeasure_restrict.mpr hFinite.ne
  have hIntegrable : IntegrableOn f (Metric.ball 0 a) := hSection.integrableOn_of_subset_isCompact
    (isCompact_closedBall _ _) Metric.isOpen_ball.measurableSet Metric.ball_subset_closedBall hFinite.ne
  have hC : c = (∫ y in Metric.ball 0 a, f y) / (Real.pi * a ^ 2) := rfl
  have hDenom : Real.pi * a ^ 2 ≠ 0 := mul_ne_zero Real.pi_ne_zero (pow_ne_zero _ hRadius.ne')
  have hCancels : (∫ y in Metric.ball 0 a, f y - c) = 0 := by
    have hProduct : (Real.pi * a ^ 2) * c = ∫ y in Metric.ball 0 a, f y := by
      rw [hC, mul_comm (Real.pi * a ^ 2), div_mul_cancel₀ _ hDenom]
    rw [integral_sub hIntegrable (integrable_const c), setIntegral_const, smul_eq_mul,
      hArea, hProduct, sub_self]
  have hBall : h₀ • Metric.ball (0 : Transverse) (b 0) = Metric.ball 0 a := by
    rw [smul_ball hScale.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hScale, hb,
      mul_comm h₀, div_mul_cancel₀ _ hScale.ne']
  have hIntegral : (∫ x in Metric.ball 0 (b 0), v (sectionPoint x 0) 2) = 0 := by
    calc
      _ = ∫ x in Metric.ball 0 (b 0), f (h₀ • x) - c := by
        apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
        intro x _
        change ((liftField L (u t) (h₀ • sectionPoint x 0 + EuclideanSpace.single 2 (Z t)) -
          EuclideanSpace.single 2 c : Cartesian) 2) = f (h₀ • x) - c
        simp [dilate_sectionPoint_zero, PiLp.sub_apply, f]
      _ = (h₀ ^ Module.finrank ℝ Transverse)⁻¹ • ∫ y in h₀ • Metric.ball 0 (b 0), f y - c :=
        Measure.setIntegral_comp_smul_of_pos volume (fun y => f y - c) _ hScale
      _ = 0 := by rw [hBall, hCancels, smul_zero]
  change sectionAxialMean b v 0 = 0
  rw [sectionAxialMean_eq_disc (mem_singleton 0) hbPos hAxisMoving, hIntegral, zero_div]

private theorem continuous_sectionPoint (z : ℝ) : Continuous (fun x : Transverse => sectionPoint x z) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  · exact continuous_const

private theorem sectionPoint_mem_liftedClosedTube {L : ℝ} {h : AddCircle L → ℝ} {z : ℝ}
    (hRadius : 0 < liftCircle L h z) {x : Transverse}
    (hx : x ∈ Metric.closedBall 0 (liftCircle L h z)) : sectionPoint x z ∈ liftedClosedTube h := by
  have hMap : MapsTo (fun y : Transverse => (y, (z : AddCircle L)))
      (Metric.ball 0 (liftCircle L h z)) (tube h) := by
    intro y hy
    change ‖y‖ < liftCircle L h z
    simpa only [Metric.mem_ball, dist_zero_right] using hy
  have hClosure : x ∈ closure (Metric.ball 0 (liftCircle L h z)) := by
    rwa [closure_ball _ hRadius.ne']
  have hProjection : periodicProjection L (sectionPoint x z) = (x, (z : AddCircle L)) := by
    apply Prod.ext
    · ext i
      fin_cases i <;> rfl
    · rfl
  change periodicProjection L (sectionPoint x z) ∈ closure (tube h)
  rw [hProjection]
  exact hMap.closure (continuous_id.prodMk continuous_const) hClosure

/-- Classical Stokes supplies the sectional continuity and rotation
equivariance needed for the moving central gauge. -/
theorem sectionAxialMean_movingVelocity_zero_of_stokes {L η γ t₀ h₀ s : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {p : ℝ → Pressure L} {Z : ℝ → ℝ}
    (hScale : 0 < h₀)
    (hRadius : 0 < liftCircle L (h (windowTime t₀ h₀ s)) (Z (windowTime t₀ h₀ s)))
    (hStokes : ClassicalStokes η γ (h (windowTime t₀ h₀ s))
      (u (windowTime t₀ h₀ s)) (p (windowTime t₀ h₀ s))) :
    sectionAxialMean (movingRadius h Z t₀ h₀ s) (movingVelocity u Z (centreSpeed h u Z) t₀ h₀ s) 0 = 0 := by
  apply sectionAxialMean_movingVelocity_zero hScale hRadius hStokes.axisymmetric
  exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp_continuousOn
    (hStokes.velocityClosure.continuousOn.comp (continuous_sectionPoint _).continuousOn
      (fun _ hx => sectionPoint_mem_liftedClosedTube hRadius hx))

end DropFormation.Manuscript.AppC.Lemma06MovingGauge
