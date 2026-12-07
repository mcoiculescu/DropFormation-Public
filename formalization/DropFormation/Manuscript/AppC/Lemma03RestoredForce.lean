import DropFormation.Manuscript.AppC.Lemma03CapillaryForceFromWeak
import DropFormation.Manuscript.AppC.Lemma06MatchedStress

/-!
# Restoring the background sectional stress

On each cross section the stretching field contributes a constant axial
stress. Adding it to the disturbance stress gives the physical fluid
part of the total force used in the matched-window calculation.
-/

namespace DropFormation.Manuscript.AppC.Lemma03RestoredForce

open Filter MeasureTheory Set ContinuousLinearMap
open Lemma02DecayFromSlabs (stressColumn)
open Lemma02RampCancellation (rampSlab)
open Lemma03CapillaryForce (forceCorrection)
open Lemma03CapillaryForceFromWeak (restored_total_force_eq_of_disturbance)
open Lemma03SectionalL2 (ae_integrableOn_sections sectionalIntegral)
open Lemma03WeakUniqueness (memLp_axialStress)
open Lemma06MatchedStress (diskStressFlux totalAxialForce)
open Prop01GraphBoundary
open S02.Prop01Balance (sectionPoint)
open scoped ENNReal

noncomputable section

private theorem stress_add (p q : ℝ) (A B : Cartesian →L[ℝ] Cartesian) :
    stress 1 (p + q) (A + B) = stress 1 p A + stress 1 q B := by
  ext v i
  simp only [stress, strain, map_add, add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

private theorem stressColumn_add_background (T : ℝ) (p : Cartesian → ℝ)
    (A : Cartesian → Cartesian →L[ℝ] Cartesian) (x : Cartesian) :
    stressColumn (fun y => p y + (1 - (T - 1) / 3))
      (fun y => A y + stretchGradient ((T - 1) / 3)) x 2 = stressColumn p A x 2 + (T - 2) := by
  let e := (T - 1) / 3
  have hBg : stress 1 (1 - e) (stretchGradient e) = stretchStress 1 e := by
    simpa only [div_one] using (stretchStress_eq_stress 1 e).symm
  have hEntry : stretchStress 1 e (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = T - 2 := by
    rw [stretchStress_axial, PiLp.single_eq_same, div_one, mul_one]
    dsimp only [e]
    ring
  unfold stressColumn
  change (stress 1 (p x + (1 - e)) (A x + stretchGradient e)) (EuclideanSpace.single 2 1) 2 = _
  rw [stress_add, add_apply, PiLp.add_apply, hBg, hEntry]

theorem diskStressFlux_add_background {h : ℝ → ℝ} {z : ℝ} (hPos : 0 < h z)
    (T : ℝ) (p : Cartesian → ℝ) (A : Cartesian → Cartesian →L[ℝ] Cartesian)
    (hI : IntegrableOn (fun y => stressColumn p A (sectionPoint y z) 2)
      (Metric.ball (0 : Transverse) (h z))) :
    diskStressFlux h (fun x => p x + (1 - (T - 1) / 3))
      (fun x => A x + stretchGradient ((T - 1) / 3)) z =
      sectionalIntegral h (fun x => stressColumn p A x 2) z + Real.pi * h z ^ 2 * (T - 2) := by
  let D := Metric.ball (0 : Transverse) (h z)
  have hFin : (volume : Measure Transverse) D < ∞ := Metric.isBounded_ball.measure_lt_top
  let _ : IsFiniteMeasure ((volume : Measure Transverse).restrict D) := isFiniteMeasure_restrict.mpr hFin.ne
  have hArea : (volume : Measure Transverse).real D = Real.pi * h z ^ 2 := by
    rw [show D = Metric.ball 0 (h z) from rfl, measureReal_def, EuclideanSpace.volume_ball_fin_two,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hPos.le,
      ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]
  unfold diskStressFlux sectionalIntegral
  simp_rw [stressColumn_add_background T p A]
  rw [integral_add hI (integrable_const _), setIntegral_const, smul_eq_mul, hArea]

theorem totalAxialForce_ae_eq_of_disturbance {h : ℝ → ℝ} (hPos : ∀ z, 0 < h z)
    (T : ℝ) (p : Cartesian → ℝ) (A : Cartesian → Cartesian →L[ℝ] Cartesian)
    (hI : ∀ᵐ z ∂(volume : Measure ℝ), IntegrableOn (fun y => stressColumn p A (sectionPoint y z) 2)
      (Metric.ball (0 : Transverse) (h z)))
    (hF : sectionalIntegral h (fun x => stressColumn p A x 2) =ᵐ[volume]
      -forceCorrection ((T - 1) / 3) h) :
    ∀ᵐ z ∂(volume : Measure ℝ), totalAxialForce h (fun x => p x + (1 - (T - 1) / 3))
      (fun x => A x + stretchGradient ((T - 1) / 3)) z = Real.pi * T := by
  filter_upwards [hI, restored_total_force_eq_of_disturbance T hF] with z hz hForce
  rw [totalAxialForce, diskStressFlux_add_background (hPos z) T p A hz]
  exact hForce

theorem totalAxialForce_ae_eq_of_weak_disturbance {h : ℝ → ℝ} (hh : Measurable h) (hPos : ∀ z, 0 < h z)
    (T : ℝ) {p : Cartesian → ℝ} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hp : MemLp p 2 (volume.restrict (rampSlab h univ)))
    (hA : MemLp A 2 (volume.restrict (rampSlab h univ)))
    (hF : sectionalIntegral h (fun x => stressColumn p A x 2) =ᵐ[volume]
      -forceCorrection ((T - 1) / 3) h) :
    ∀ᵐ z ∂(volume : Measure ℝ), totalAxialForce h (fun x => p x + (1 - (T - 1) / 3))
      (fun x => A x + stretchGradient ((T - 1) / 3)) z = Real.pi * T :=
  totalAxialForce_ae_eq_of_disturbance hPos T p A (ae_integrableOn_sections hh (memLp_axialStress hp hA)) hF

theorem totalAxialForce_eq_of_continuous_weak_disturbance {h : ℝ → ℝ}
    (hh : Measurable h) (hPos : ∀ z, 0 < h z) (T : ℝ)
    {p : Cartesian → ℝ} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hp : MemLp p 2 (volume.restrict (rampSlab h univ)))
    (hA : MemLp A 2 (volume.restrict (rampSlab h univ)))
    (hF : sectionalIntegral h (fun x => stressColumn p A x 2) =ᵐ[volume]
      -forceCorrection ((T - 1) / 3) h)
    (hc : Continuous (totalAxialForce h (fun x => p x + (1 - (T - 1) / 3))
      (fun x => A x + stretchGradient ((T - 1) / 3)))) :
    ∀ z, totalAxialForce h (fun x => p x + (1 - (T - 1) / 3))
      (fun x => A x + stretchGradient ((T - 1) / 3)) z = Real.pi * T := by
  intro z
  exact congrFun (Measure.eq_of_ae_eq (totalAxialForce_ae_eq_of_weak_disturbance hh hPos T hp hA hF)
    hc continuous_const) z

end

end DropFormation.Manuscript.AppC.Lemma03RestoredForce
