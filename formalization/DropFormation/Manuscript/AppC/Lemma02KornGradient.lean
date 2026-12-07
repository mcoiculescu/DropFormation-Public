import DropFormation.Manuscript.AppB.Lemma01MeanSubtractionH1
import DropFormation.Manuscript.AppC.Lemma02KornMean
import DropFormation.Manuscript.AppC.Lemma02KornScale
import DropFormation.Manuscript.AppC.Lemma02NormalizedH1
import DropFormation.Manuscript.AppC.Lemma02NormalizedSymmetry
import DropFormation.Manuscript.AppC.Lemma02PressureNorm
import DropFormation.Manuscript.AppC.Lemma02TubeIntegrability

/-!
# The gradient term in the physical local Korn estimate
-/

open Filter MeasureTheory Set

namespace DropFormation.Manuscript.AppC.Lemma02RadiusSlab

open AppA.Lemma01Dilation AppA.Lemma02SlabSymmetry AppA.Lemma02ZeroTrace AppA.Lemma03LocalMollify
open AppB.Lemma01MeanSubtraction AppB.ScreenedPressureSlab
open Lemma02EnergyGeometry Lemma02LpPressure Lemma02RampCancellation Lemma02Stress Lemma02TubeDecay

private theorem gradientDensity_smul (ρ : ℝ) (A : Cartesian →L[ℝ] Cartesian) :
    gradientDensity (ρ • A) = ρ ^ 2 * gradientDensity A := by
  simp only [gradientDensity, smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

/-- The three Cartesian column norms are bounded in terms of the Euclidean operator norm. -/
theorem integral_gradientDensity_le_three_sq_norm {Ω : Set Cartesian}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian} (hA : MemLp A 2 (volume.restrict Ω)) :
    IntegrableOn (fun x => gradientDensity (A x)) Ω ∧
      (∫ x in Ω, gradientDensity (A x)) ≤ 3 * ‖hA.toLp A‖ ^ 2 := by
  let e (j : Fin 3) : Cartesian := EuclideanSpace.single j 1
  let μ := volume.restrict Ω
  have hCol (j : Fin 3) : MemLp (fun x => A x (e j)) 2 μ :=
    (ContinuousLinearMap.apply ℝ Cartesian (e j)).comp_memLp' hA
  have hGrad : IntegrableOn (fun x => gradientDensity (A x)) Ω := by
    change Integrable (fun x => ∑ j : Fin 3, ‖A x (e j)‖ ^ 2) μ
    exact integrable_finsetSum _ fun j _ =>
      (memLp_two_iff_integrable_sq_norm (hCol j).aestronglyMeasurable).mp (hCol j)
  have hOp : Integrable (fun x => ‖A x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hA.aestronglyMeasurable).mp hA
  have hPoint (x : Cartesian) : gradientDensity (A x) ≤ 3 * ‖A x‖ ^ 2 := by
    have hNorm (j : Fin 3) : ‖e j‖ = 1 := by
      change ‖(PiLp.single 2 j (1 : ℝ) : Cartesian)‖ = 1
      rw [PiLp.norm_single, norm_one]
    change (∑ j : Fin 3, ‖A x (e j)‖ ^ 2) ≤ _
    calc
      _ ≤ ∑ _j : Fin 3, ‖A x‖ ^ 2 := Finset.sum_le_sum fun j _ => by
        apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        simpa only [hNorm j, mul_one] using (A x).le_opNorm (e j)
      _ = _ := by simp [nsmul_eq_mul]
  refine ⟨hGrad, ?_⟩
  rw [sq_norm_toLp_eq_integral hA, ← integral_const_mul]
  exact integral_mono_ae hGrad (hOp.const_mul 3) (Eventually.of_forall hPoint)

/-- The physical gradient and strain energies have the same scaling factor. -/
theorem normalized_Korn_gradient_to_physical {h : ℝ → ℝ} (hh : Measurable h) {c : ℝ}
    (hc : 0 < h c) {A : Cartesian → Cartesian →L[ℝ] Cartesian} {K : ℝ}
    (hNormalized :
      let F := dilation (axialShift c) (h c) hc.ne'
      (∫ y in unitSlab (normalizedHeight h c) 1, gradientDensity (h c • A (F y))) ≤
        K * (∫ y in unitSlab (normalizedHeight h c) 1, strainDensity (h c • A (F y)))) :
    (∫ x in radiusSlab h c, gradientDensity (A x)) ≤
      K * (∫ x in radiusSlab h c, strainDensity (A x)) := by
  let S := radiusSlab h c
  let ρ := h c
  let F := dilation (axialShift c) ρ hc.ne'
  let U := unitSlab (normalizedHeight h c) 1
  let G (x : Cartesian) := gradientDensity (A x)
  let E (x : Cartesian) := strainDensity (A x)
  let k : ℝ := ρ ^ 2 * (ρ ^ 3)⁻¹
  have hk : 0 < k := mul_pos (pow_pos hc _) (inv_pos.mpr (pow_pos hc _))
  have hS : MeasurableSet S := measurableSet_rampSlab hh measurableSet_Ioo
  have hTransport (f : Cartesian → ℝ) : (∫ y in U, f (F y)) = (ρ ^ 3)⁻¹ * ∫ x in S, f x := by
    change (∫ y in unitSlab (normalizedHeight h c) 1, f (F y)) = _
    rw [← normalizedDomain_radiusSlab hc]
    exact integral_dilation_on hS (axialShift c) hc f
  have hGrad : (∫ y in U, gradientDensity (ρ • A (F y))) = k * ∫ x in S, G x := by
    simp only [gradientDensity_smul, integral_const_mul]
    change ρ ^ 2 * (∫ y in U, G (F y)) = _
    rw [hTransport G, ← mul_assoc]
  have hStrain : (∫ y in U, strainDensity (ρ • A (F y))) = k * ∫ x in S, E x := by
    simp only [strainDensity_smul, integral_const_mul]
    change ρ ^ 2 * (∫ y in U, E (F y)) = _
    rw [hTransport E, ← mul_assoc]
  change (∫ y in U, gradientDensity (ρ • A (F y))) ≤
    K * (∫ y in U, strainDensity (ρ • A (F y))) at hNormalized
  rw [hGrad, hStrain, mul_left_comm K k] at hNormalized
  exact le_of_mul_le_mul_left hNormalized hk

/-- The gradient part of the normalized Korn bound transfers with no radius loss. -/
theorem physicalRadiusSlab_Korn_gradient_of_normalized {h : ℝ → ℝ} (hh : Continuous h)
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
      (_ : MemLp v 2 (volume.restrict U)) (hD : MemLp D 2 (volume.restrict U)),
      WeakDerivative volume U v D → SlabSymmetric H 1 v → (∫ x in U, v x 2) = 0 →
      ‖hD.toLp D‖ ≤ B * ‖strainLp U (hD.toLp D)‖) :
    IntegrableOn (fun x => gradientDensity (A x)) (radiusSlab h c) ∧
      (∫ x in radiusSlab h c, gradientDensity (A x)) ≤
        (243 * B ^ 2) * (∫ x in radiusSlab h c, strainDensity (A x)) := by
  have hc : 0 < h c := by linarith only [(hHeight c).1]
  let F := dilation (axialShift c) (h c) hc.ne'
  let W := w ∘ F
  let D (x : Cartesian) := h c • A (F x)
  let H := normalizedHeight h c
  let U := unitSlab H 1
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
  have hNorm : ‖hD.toLp D‖ ≤ B * ‖strainLp U (hD.toLp D)‖ := hKorn hv hD hVweak hVsym hZero
  have hSquared := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mpr hNorm
  rw [mul_pow] at hSquared
  have hEIt : IntegrableOn (fun x => strainDensity (D x)) U := by
    have hp : MemLp (fun _ : Cartesian => (0 : ℝ)) 2 (volume.restrict U) := memLp_const 0
    exact (ramp_integrability hW hp hD).1
  have hEn := strainLp_sq_norm_le_strainEnergy U hD hEIt
  have hBefore : (∫ x in U, gradientDensity (D x)) ≤ (243 * B ^ 2) * ∫ x in U, strainDensity (D x) := by
    calc
      _ ≤ 3 * ‖hD.toLp D‖ ^ 2 := (integral_gradientDensity_le_three_sq_norm hD).2
      _ ≤ 3 * (B ^ 2 * ‖strainLp U (hD.toLp D)‖ ^ 2) := mul_le_mul_of_nonneg_left hSquared (by norm_num)
      _ ≤ 3 * (B ^ 2 * (81 * ∫ x in U, strainDensity (D x))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEn (sq_nonneg _)) (by norm_num)
      _ = _ := by ring
  exact ⟨(integral_gradientDensity_le_three_sq_norm hA).1,
    normalized_Korn_gradient_to_physical hh.measurable hc (A := A) (K := 243 * B ^ 2) hBefore⟩

end DropFormation.Manuscript.AppC.Lemma02RadiusSlab
