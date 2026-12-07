import DropFormation.Manuscript.AppB.Lemma01MeanSubtractionH1
import DropFormation.Manuscript.AppC.Lemma02HeightClass
import DropFormation.Manuscript.AppC.Lemma02KornMean
import DropFormation.Manuscript.AppC.Lemma02KornScale
import DropFormation.Manuscript.AppC.Lemma02NormalizedH1
import DropFormation.Manuscript.AppC.Lemma02NormalizedSymmetry
import DropFormation.Manuscript.AppC.Lemma02PressureNorm
import DropFormation.Manuscript.AppC.Lemma02RadiusBounds
import DropFormation.Manuscript.AppC.Lemma02TubeIntegrability

/-!
# The normalized Korn estimate in physical slab coordinates
-/

open Filter MeasureTheory Set

namespace DropFormation.Manuscript.AppC.Lemma02RadiusSlab

open AppA.Lemma01Dilation AppA.Lemma02SlabSymmetry AppA.Lemma02ZeroTrace AppA.Lemma03LocalMollify
open AppB.Lemma01MeanSubtraction AppB.ScreenedPressureSlab
open Lemma02EnergyGeometry Lemma02LpPressure Lemma02Stress Lemma02TubeDecay

/-- Apply the mean-zero Korn estimate in normalized coordinates and scale the
mean-subtracted velocity estimate back to the radius slab. -/
theorem physicalRadiusSlab_Korn_velocity_of_normalized {h : ℝ → ℝ} (hh : Continuous h)
    (hHeight : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40) (hDiff : Differentiable ℝ h) {c B : ℝ} (hB : 0 ≤ B)
    {w : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hw : MemLp w 2 (volume.restrict (radiusSlab h c)))
    (hA : MemLp A 2 (volume.restrict (radiusSlab h c)))
    (hWeak : WeakDerivative volume (radiusSlab h c) w A)
    (hRot : ∀ θ : ℝ, ∀ᵐ x ∂volume.restrict (radiusSlab h c),
      w (rotateCartesian θ x) = rotateCartesian θ (w x))
    (hNoSwirl : ∀ᵐ x ∂volume.restrict (radiusSlab h c), -x 1 * w x 0 + x 0 * w x 1 = 0)
    (hKorn : let H := normalizedHeight h c
      let U := unitSlab H 1
      ∀ {v : Cartesian → Cartesian} {D : Cartesian → Cartesian →L[ℝ] Cartesian}
      (hv : MemLp v 2 (volume.restrict U)) (hD : MemLp D 2 (volume.restrict U)),
      WeakDerivative volume U v D → SlabSymmetric H 1 v → (∫ x in U, v x 2) = 0 →
      ‖hv.toLp v‖ ≤ B * ‖strainLp U (hD.toLp D)‖) :
    ∃ m : ℝ, IntegrableOn (fun x => ‖w x - m • EuclideanSpace.single 2 1‖ ^ 2) (radiusSlab h c) ∧
      (∫ x in radiusSlab h c, ‖w x - m • EuclideanSpace.single 2 1‖ ^ 2) ≤
        (81 * B ^ 2 * (11 / 10 : ℝ) ^ 2) * (∫ x in radiusSlab h c, strainDensity (A x)) := by
  let S := radiusSlab h c
  have hc : 0 < h c := by linarith only [(hHeight c).1]
  let F := dilation (axialShift c) (h c) hc.ne'
  let W := w ∘ F
  let D (x : Cartesian) := h c • A (F x)
  let H := normalizedHeight h c
  let U := unitSlab H 1
  let m := slabAxialMean H 1 W
  let v := subtractSlabAxialMean H 1 W
  have hHrange (z : ℝ) (hz : z ∈ Ioo (-1 : ℝ) 1) : (9 / 10 : ℝ) ≤ H z ∧ H z ≤ 11 / 10 := by
    have h := normalizedHeight_bounds_on_unitSlab hc.ne' hDiff hSlope ((abs_lt.mpr hz).le)
    exact ⟨(by norm_num : (9 / 10 : ℝ) ≤ 39 / 40).trans h.1, h.2.trans (by norm_num)⟩
  obtain ⟨hUpos, hUfin⟩ := unitSlab_volume_pos_lt_top (h := H) (a := 1) (by norm_num) (by norm_num)
    (fun z hz => (hHrange z hz).1) (fun z hz => (hHrange z hz).2)
  let _ : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUfin.ne
  obtain ⟨hWweak, hW, hD⟩ := weakH1_normalizedRadiusSlab hh hc hWeak hw hA
  have hSym : SlabSymmetric H 1 W := normalizedRadiusSlab_symmetric hh.measurable hc hRot hNoSwirl
  obtain ⟨hv, hVweak⟩ := weakDerivative_subtractSlabAxialMean hUfin hW hD hWweak
  have hVsym : SlabSymmetric H 1 v := slabSymmetric_subtractSlabAxialMean hSym
  have hZero : (∫ x in U, v x 2) = 0 := integral_axialComponent_subtractSlabAxialMean hUpos hUfin hW
  have hNorm : ‖hv.toLp v‖ ≤ B * ‖strainLp U (hD.toLp D)‖ := hKorn hv hD hVweak hVsym hZero
  have hSquared := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mpr hNorm
  rw [sq_norm_toLp_eq_integral hv, mul_pow] at hSquared
  have hEIt : IntegrableOn (fun x => strainDensity (D x)) U := by
    have hp : MemLp (fun _ : Cartesian => (0 : ℝ)) 2 (volume.restrict U) := memLp_const 0
    exact (ramp_integrability hW hp hD).1
  have hEn := strainLp_sq_norm_le_strainEnergy U hD hEIt
  have hBefore : (∫ x in U, ‖v x‖ ^ 2) ≤ (81 * B ^ 2) * ∫ x in U, strainDensity (D x) := by
    calc
      _ ≤ B ^ 2 * ‖strainLp U (hD.toLp D)‖ ^ 2 := hSquared
      _ ≤ B ^ 2 * (81 * ∫ x in U, strainDensity (D x)) := mul_le_mul_of_nonneg_left hEn (sq_nonneg _)
      _ = _ := by ring
  have hAfter := normalized_Korn_velocity_to_physical hh.measurable hc
    (w := w) (A := A) (m := m) (K := 81 * B ^ 2)
    (show (∫ x in U, ‖W x - m • EuclideanSpace.single 2 1‖ ^ 2) ≤
        (81 * B ^ 2) * ∫ x in U, strainDensity (D x) from hBefore)
  obtain ⟨_, _, J, hJfin, hJ⟩ := exists_uniform_radiusSlab_bounds
  have hVol := (hJ h c ((hHeight c).2.trans (by norm_num)) (fun z _ => (hHeight z).2)).2
  let _ : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr (hVol.trans_lt hJfin).ne
  let e : Cartesian := EuclideanSpace.single 2 1
  have hConstant : MemLp (fun _ : Cartesian => m • e) 2 (volume.restrict S) := memLp_const _
  have hTranslated := hw.sub hConstant
  have hTranslatedInt := (memLp_two_iff_integrable_sq_norm hTranslated.aestronglyMeasurable).mp hTranslated
  have hCompare : h c ^ 2 ≤ (11 / 10 : ℝ) ^ 2 :=
    (sq_le_sq₀ hc.le (by norm_num)).mpr (hHeight c).2
  have hNonneg : 0 ≤ ∫ x in S, strainDensity (A x) :=
    integral_nonneg fun x => strainDensity_nonneg (A x)
  exact ⟨m, hTranslatedInt, hAfter.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCompare (by positivity)) hNonneg)⟩

end DropFormation.Manuscript.AppC.Lemma02RadiusSlab
