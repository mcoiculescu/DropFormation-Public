import DropFormation.Manuscript.AppC.Lemma06DilationSections

/-!
# The homogeneous pair in central-radius coordinates
-/

open Filter MeasureTheory Set

namespace DropFormation.Manuscript.AppC.Lemma06DilationPair

open AppA.Lemma01Dilation AppA.Lemma03LocalMollify
open Lemma02Dilation Lemma02DecayFromSlabs Lemma02EnergyGeometry Lemma02RadiusSlab
open Lemma02RampCancellation Lemma02Stress Lemma02TubeDecay
open Lemma06DilationSections Lemma06DilationTraction S08.ParameterDilation
open S02.Prop01Balance (sectionPoint)

/-- Dilation preserves the homogeneous traction and zero-force weak pair and
its Cartesian symmetries. -/
theorem homogeneousPair_radiusDilation {R a b : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hh : Measurable h)
    {w : Cartesian → Cartesian} {p : Cartesian → ℝ} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hWeak : WeakDerivative volume (rampSlab h (Icc a b)) w A)
    (hw : MemLp w 2 (volume.restrict (rampSlab h (Icc a b))))
    (hp : MemLp p 2 (volume.restrict (rampSlab h (Icc a b))))
    (hA : MemLp A 2 (volume.restrict (rampSlab h (Icc a b))))
    (hRot : ∀ θ : ℝ, ∀ᵐ x ∂volume.restrict (rampSlab h (Icc a b)),
      w (rotateCartesian θ x) = rotateCartesian θ (w x))
    (hNoSwirl : ∀ᵐ x ∂volume.restrict (rampSlab h (Icc a b)), -x 1 * w x 0 + x 0 * w x 1 = 0)
    (hDiv : ∀ᵐ x ∂volume.restrict (rampSlab h (Icc a b)), divergenceOf (A x) = 0)
    (hForce : ∀ᵐ z ∂volume.restrict (Icc a b),
      (∫ y in Metric.ball (0 : Transverse) (h z), stressColumn p A (sectionPoint y z) 2) = 0)
    (hTraction : EndSupportedWeakTraction (rampSlab h (Icc a b)) a b p A) :
    let H (z : ℝ) := h (R * z) / R
    let Ω := rampSlab H (Icc (a / R) (b / R))
    let F := dilation (0 : Cartesian) R hR.ne'
    let W := w ∘ F
    let P (x : Cartesian) := R * p (F x)
    let D (x : Cartesian) := R • A (F x)
    WeakDerivative volume Ω W D ∧ MemLp W 2 (volume.restrict Ω) ∧
      MemLp P 2 (volume.restrict Ω) ∧ MemLp D 2 (volume.restrict Ω) ∧
      (∀ θ : ℝ, ∀ᵐ x ∂volume.restrict Ω, W (rotateCartesian θ x) = rotateCartesian θ (W x)) ∧
      (∀ᵐ x ∂volume.restrict Ω, -x 1 * W x 0 + x 0 * W x 1 = 0) ∧
      (∀ᵐ x ∂volume.restrict Ω, divergenceOf (D x) = 0) ∧
      (∀ᵐ z ∂volume.restrict (Icc (a / R) (b / R)),
        (∫ y in Metric.ball (0 : Transverse) (H z), stressColumn P D (sectionPoint y z) 2) = 0) ∧
      EndSupportedWeakTraction Ω (a / R) (b / R) P D := by
  intro H Ω F W P D
  let S := rampSlab h (Icc a b)
  have hS : MeasurableSet S := measurableSet_rampSlab hh measurableSet_Icc
  have hΩ : normalizedDomain 0 R hR.ne' S = Ω := normalizedDomain_rampSlab_dilation hR h
  have hWP := weakDerivative_dilation 0 hR hS hWeak
  have hwP := memLp_comp_dilation 0 hR hS hw
  have hpP := (memLp_comp_dilation 0 hR hS hp).const_smul R
  have hAP := (memLp_comp_dilation 0 hR hS hA).const_smul R
  have hTP := endSupportedWeakTraction_radiusDilation hR hS hTraction
  have hAE := dilation_quasiMeasurePreserving 0 hR hS
  rw [hΩ] at hWP hwP hpP hAP hAE hTP
  refine ⟨hWP, hwP, hpP, hAP, ?_, ?_, ?_, zeroSectionalForce_radiusDilation hR hForce, hTP⟩
  · intro θ
    filter_upwards [hAE.ae (hRot θ)] with x hx
    change w (F (rotateCartesian θ x)) = rotateCartesian θ (w (F x))
    have hComm : F (rotateCartesian θ x) = rotateCartesian θ (F x) := by
      ext i
      fin_cases i <;> simp [F, dilation_apply, rotateCartesian, PiLp.smul_apply, smul_eq_mul] <;> ring
    rwa [hComm]
  · filter_upwards [hAE.ae hNoSwirl] with x hx
    change -(F x) 1 * w (F x) 0 + (F x) 0 * w (F x) 1 = 0 at hx
    simp only [F, dilation_apply, add_zero, PiLp.smul_apply, smul_eq_mul] at hx
    have h₀ : R * (-x 1 * W x 0 + x 0 * W x 1) = 0 := by
      simp only [W, Function.comp_apply, F, dilation_apply, add_zero]
      linear_combination hx
    exact (mul_eq_zero.mp h₀).resolve_left hR.ne'
  · filter_upwards [hAE.ae hDiv] with x hx
    dsimp only [D, F]
    rw [divergenceOf_smul, hx, mul_zero]

/-- The radius change multiplies each squared strain energy by `R⁻¹`. -/
theorem strainEnergy_radiusDilation {R a b d : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hh : Measurable h)
    (A : Cartesian → Cartesian →L[ℝ] Cartesian) :
    let H (z : ℝ) := h (R * z) / R
    let F := dilation (0 : Cartesian) R hR.ne'
    energy H (fun x => strainDensity (R • A (F x))) (a / R) (b / R) (d / R) =
      R⁻¹ * energy h (fun x => strainDensity (A x)) a b d := by
  intro H F
  let S := rampSlab h (Icc (a + d) (b - d))
  have hS : MeasurableSet S := measurableSet_rampSlab hh measurableSet_Icc
  have hDom := normalizedDomain_rampSlab_dilation (a := a + d) (b := b - d) hR h
  rw [add_div, sub_div] at hDom
  change (∫ x in rampSlab H (Icc (a / R + d / R) (b / R - d / R)), strainDensity (R • A (F x))) =
    R⁻¹ * ∫ x in S, strainDensity (A x)
  simp only [strainDensity_smul, integral_const_mul]
  rw [← hDom, integral_dilation_on hS 0 hR (fun x => strainDensity (A x)), ← mul_assoc]
  have hFactor : R ^ 2 * (R ^ 3)⁻¹ = R⁻¹ := by
    simpa only [div_eq_mul_inv, ← pow_succ] using (div_mul_cancel_left₀ (pow_ne_zero 2 hR.ne') R)
  rw [hFactor]

end DropFormation.Manuscript.AppC.Lemma06DilationPair
