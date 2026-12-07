import DropFormation.Manuscript.AppC.Lemma03CapillaryForce
import DropFormation.Manuscript.AppC.Lemma03PhysicalCapillaryLoad
import DropFormation.Manuscript.AppC.Lemma03PhysicalWeakTests
import DropFormation.Manuscript.AppC.Lemma03WeakTestEndExtension
import DropFormation.Manuscript.AppC.Lemma03WeakUniqueness
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The sectional force from the weak equation

The equivariant test `φ(z)e_z` gives the distributional identity between
the sectional fluid stress and the capillary traction.
-/

namespace DropFormation.Manuscript.AppC.Lemma03CapillaryForceFromWeak

open Filter MeasureTheory Set
open AppA.Lemma02ZeroTrace (GradientLp ScalarLp divergenceLp divergenceLp_ae)
open AppA.Lemma03LocalMollify (WeakDerivative)
open AppA.Lemma03PhysicalH1 (weakDerivative_congr)
open AppA.Lemma03WeakClosure (weakDerivative_fderiv)
open AppB.Lemma01OrthogonalAction
open AppB.ScreenedPressureSlab (unitSlab)
open Lemma02DecayFromSlabs (stressColumn)
open Lemma02RampCancellation Lemma02Stress
open Lemma03CapillaryBound Lemma03CapillaryForce
open Lemma03GlobalKorn (TubeRep window memLp_window)
open Lemma03PhysicalCapillaryLoad Lemma03PhysicalWeakTests Lemma03PhysicalWallLoad
open Lemma03PhysicalStrainSpace Lemma03SectionalL2 Lemma03StrainHilbert Lemma03StrainRange
open Lemma03WallPolar (radialBaseMeasure)
open Lemma03WeakTestEndExtension Lemma03WeakUniqueness
open Prop01GraphBoundary Prop01GraphSurfaceMeasure
open Prop01GraphChange (graphTube)
open S02.Prop01Balance (sectionPoint)
open scoped ContDiff InnerProductSpace Topology

noncomputable section

private theorem rampSlab_univ_eq_graphTube (h : ℝ → ℝ) : rampSlab h univ = graphTube h := by
  ext x
  change (x 2 ∈ (univ : Set ℝ) ∧ ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < h (x 2)) ↔
    ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < h (x 2)
  simp

private theorem rotation_axialVector (θ : Real.Angle) : rotation θ axialVector = axialVector := by
  ext i
  fin_cases i <;> simp [rotation_apply, axialVector]

private theorem reflection_axialVector : reflection axialVector = axialVector := by
  ext i
  fin_cases i <;> simp [reflection_apply, axialVector]

private theorem axialTest_memLp_graphTube {h : ℝ → ℝ} (hh : Continuous h)
    (hUp : ∀ z, h z ≤ (11 / 10 : ℝ)) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφK : HasCompactSupport φ) :
    MemLp (axialTest φ) 2 (volume.restrict (graphTube h)) ∧
      MemLp (fderiv ℝ (axialTest φ)) 2 (volume.restrict (graphTube h)) ∧
      MemLp (fun x : Cartesian => deriv φ (x 2)) 2 (volume.restrict (graphTube h)) := by
  obtain ⟨B, hB⟩ := hφK.exists_bound_of_continuousOn (continuous_id : Continuous (id : ℝ → ℝ)).continuousOn
  let R := max B 0 + 1
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hSupp : tsupport φ ⊆ Ioo (-R) R := by
    intro z hz
    have hzB : |z| ≤ B := by simpa only [id_eq, Real.norm_eq_abs] using hB z hz
    exact abs_lt.mp (hzB.trans_lt (by dsimp only [R]; linarith only [le_max_left B 0]))
  have hC := contDiff_axialTest hφ
  have hV (x : Cartesian) (hx : x 2 ∉ tsupport φ) : axialTest φ x = 0 := by
    simp only [axialTest, image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hA (x : Cartesian) (hx : x 2 ∉ tsupport φ) : fderiv ℝ (axialTest φ) x = 0 := by
    rw [fderiv_axialTest hφ x, deriv_of_notMem_tsupport hx]
    exact zero_smul ℝ axialProjection
  exact ⟨memLp_graphTube_of_endSupport hh hSupp hV
      (memLp_continuous_on_boundedSlab hh.measurable hR hUp hC.continuous),
    memLp_graphTube_of_endSupport hh hSupp hA
      (memLp_continuous_on_boundedSlab hh.measurable hR hUp (hC.continuous_fderiv one_ne_zero)),
    memLp_graphTube_of_endSupport hh hSupp (fun _ hx => deriv_of_notMem_tsupport hx)
      (memLp_continuous_on_boundedSlab hh.measurable hR hUp
        (hφ.continuous_deriv_one.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))⟩

private theorem integral_axial_weight_sectional {h : ℝ → ℝ} (hh : Measurable h)
    {F : Cartesian → ℝ} {ψ : ℝ → ℝ} (hI : IntegrableOn (fun x => ψ (x 2) * F x) (graphTube h)) :
    (∫ x in graphTube h, ψ (x 2) * F x) = ∫ z, ψ z * sectionalIntegral h F z := by
  have hI' : IntegrableOn (fun x => ψ (x 2) * F x) (rampSlab h univ) := by
    rwa [rampSlab_univ_eq_graphTube]
  calc
    _ = ∫ z in (univ : Set ℝ), ∫ y in Metric.ball (0 : Transverse) (h z), ψ z * F (sectionPoint y z) := by
      rw [← rampSlab_univ_eq_graphTube]
      exact setIntegral_rampSlab_eq_iterated hh MeasurableSet.univ hI'
    _ = _ := by simp only [setIntegral_univ, integral_const_mul, sectionalIntegral]

private theorem physicalWallCut_eq {h : ℝ → ℝ} (hPos : ∀ z, 0 < h z) {J : Set ℝ}
    (hJ : MeasurableSet J) : wallCutMeasure h J =
      (((volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))).prod ((volume : Measure ℝ).restrict J)).withDensity
        (fun q => ENNReal.ofReal (h q.2 * normalFactor h q.2)) := by
  have hRect : Prod.snd ⁻¹' J = (univ : Set ℝ) ×ˢ J := by ext q; simp
  rw [wallCutMeasure, graphWallMeasure_eq_withDensity_reference (R := 1) zero_lt_one (fun z => (hPos z).le),
    restrict_withDensity (hJ.preimage measurable_snd), hRect, referenceWallMeasure, ENNReal.ofReal_one,
    one_smul, wallParameters, ← Measure.prod_restrict, Measure.restrict_univ]
  simp only [div_one]

/-- The axial wall load tested against a function of height alone. -/
theorem integral_physicalCapillaryLoad_axial_mul {M : ℝ} (T : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hPos : ∀ z, 0 < h z) (hFlat : ∀ z ∉ Icc (-M) M, h z = 1) (φ : ℝ → ℝ) :
    (∫ q, φ q.2 * physicalCapillaryLoad T h q 2 ∂wallCutMeasure h (Icc (-M) M)) =
      ∫ z, φ z * ((2 * Real.pi) * axialDensity 1 ((T - 1) / 3) h z) := by
  let J := Icc (-M) M
  let μθ := (volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))
  let ν := μθ.prod ((volume : Measure ℝ).restrict J)
  let c (q : ℝ × ℝ) := h q.2 * normalFactor h q.2
  let a := axialDensity 1 ((T - 1) / 3) h
  have hDeriv : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv (n := 1)).mp hh |>.2.2
  have hN : Continuous (normalFactor h) := (continuous_const.add (hDeriv.continuous.pow 2)).sqrt
  have hc : Continuous c := (hh.continuous.mul hN).comp continuous_snd
  have hD : Measurable (fun p => ENNReal.ofReal (c p)) := hc.measurable.ennreal_ofReal
  have hC (p : ℝ × ℝ) : 0 ≤ c p := mul_nonneg (hPos p.2).le (normalFactor_pos h p.2).le
  have hAx (q : ℝ × ℝ) : c q * physicalCapillaryLoad T h q 2 = a q.2 := by
    have he := wallLoad_axial (R := 1) (by norm_num) ((T - 1) / 3) h q.1 q.2
    simpa only [one_mul, wallLoad_eq_density_smul_capillaryResidual, PiLp.smul_apply, smul_eq_mul,
      c, physicalCapillaryLoad, a] using he
  have hOutside (z : ℝ) (hz : z ∉ J) : φ z * ((2 * Real.pi) * a z) = 0 := by
    have hz0 : a z = 0 := by
      calc
        _ = c (0, z) * physicalCapillaryLoad T h (0, z) 2 := (hAx (0, z)).symm
        _ = _ := by
          rw [physicalCapillaryLoad_eq_zero_off_band T hFlat (p := (0, z)) hz, PiLp.zero_apply, mul_zero]
    rw [hz0, mul_zero, mul_zero]
  have hMass : μθ.real univ = 2 * Real.pi := by
    change (((volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))).real univ) = _
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by positivity), sub_zero]
  calc
    _ = ∫ q, c q * (φ q.2 * physicalCapillaryLoad T h q 2) ∂ν := by
      rw [physicalWallCut_eq hPos measurableSet_Icc,
        integral_withDensity_eq_integral_toReal_smul hD (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      exact Eventually.of_forall fun q => by dsimp only; rw [ENNReal.toReal_ofReal (hC q), smul_eq_mul]
    _ = ∫ q, φ q.2 * a q.2 ∂ν := by
      apply integral_congr_ae
      exact Eventually.of_forall fun q => by dsimp only; rw [mul_left_comm, hAx]
    _ = ∫ z in J, φ z * ((2 * Real.pi) * a z) := by
      have hSnd : (∫ q, (fun z => φ z * a z) q.2 ∂μθ.prod (volume.restrict J)) =
          μθ.real univ • ∫ z in J, φ z * a z :=
        integral_fun_snd (μ := μθ) (ν := volume.restrict J) (fun z => φ z * a z)
      change (∫ q, (fun z => φ z * a z) q.2 ∂μθ.prod (volume.restrict J)) = _
      rw [hSnd, hMass, smul_eq_mul, ← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by dsimp only; rw [mul_left_comm]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero hOutside

set_option maxHeartbeats 900000 in
/-- The normalized physical weak capillary solution has the prescribed sectional disturbance force. -/
theorem sectionalStress_eq_neg_correction_of_physical_weak_solution {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hRadius : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) (hSlope : ∀ z, |deriv h z| ≤ 1 / 40)
    {M : ℝ} (hM : 0 ≤ M) (T : ℝ) (hFlat : ∀ z ∉ Icc (-M) M, h z = 1)
    {hFinite : volume (unitSlab h 1) < ⊤} (u : TubeRep h hh.continuous hFinite)
    (p : ScalarLp (graphTube h))
    (hL : MemLp (physicalCapillaryLoad T h) 2 (wallCutMeasure h (Icc (-M) M)))
    (hDiv : divergenceLp (graphTube h) u.gradient = 0)
    (hEquation : ∀ w : TubeRep h hh.continuous hFinite,
      2 * ⟪strainCoordinates (graphTube h) u.gradient, strainCoordinates (graphTube h) w.gradient⟫_ℝ -
        ⟪p, divergenceLp (graphTube h) w.gradient⟫_ℝ =
          ∫ q, ⟪hL.toLp (physicalCapillaryLoad T h) q, radialTraceValue (wallJetOfRep w M) q⟫_ℝ
            ∂wallCutMeasure h (Icc (-M) M)) :
    sectionalIntegral h (fun x => stressColumn p u.gradient x 2) =ᵐ[volume] -forceCorrection ((T - 1) / 3) h := by
  let Ω := graphTube h
  let μ := volume.restrict Ω
  let ν := wallCutMeasure h (Icc (-M) M)
  let F (x : Cartesian) := stressColumn p u.gradient x 2
  let G := hL.toLp (physicalCapillaryLoad T h)
  have hh₁ : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hLo (z : ℝ) : (9 / 10 : ℝ) ≤ h z := (hRadius z).1
  have hUp (z : ℝ) : h z ≤ 11 / 10 := (hRadius z).2
  have hPos (z : ℝ) : 0 < h z := by linarith only [hLo z]
  have hF : MemLp F 2 μ := memLp_axialStress (Lp.memLp p) (Lp.memLp u.gradient)
  have hSection : MemLp (sectionalIntegral h F) 2 (volume : Measure ℝ) :=
    memLp_sectionalIntegral hh.continuous.measurable hUp (by rwa [rampSlab_univ_eq_graphTube])
  have hDiv₀ : ∀ᵐ x ∂μ, divergenceOf (u.gradient x) = 0 := by
    have he := divergenceLp_ae Ω u.gradient
    rw [hDiv] at he
    exact he.symm.trans (Lp.coeFn_zero ℝ 2 μ)
  have hBodyZero : (∫ x in window h M, (0 : VelocityLp (window h M)) x 2) = 0 := by
    have hAE := (Lp.coeFn_zero Cartesian 2 (volume.restrict (window h M))).mono
      (fun _ hx => congrArg (fun v : Cartesian => v 2) hx)
    exact (integral_congr_ae hAE).trans (by simp)
  have hCompatible : (∫ x in window h M, (0 : VelocityLp (window h M)) x 2) +
      (∫ q, G q 2 ∂ν) = 0 := by
    rw [hBodyZero, zero_add]
    exact integral_physicalCapillaryLoad_toLp_axial_zero T hM hh hPos hFlat hL
  apply sectionalForce_eq_neg_correction ((T - 1) / 3) hh hPos hFlat hSection
  intro φ hφ hφK
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  let v := axialTest φ
  obtain ⟨hv, hD, hWeight⟩ := axialTest_memLp_graphTube hh.continuous hUp hφ₁ hφK
  let D : GradientLp Ω := hD.toLp (fderiv ℝ v)
  have hDAE : D =ᵐ[μ] fderiv ℝ v := hD.coeFn_toLp
  have hvC : ContDiff ℝ 1 v := contDiff_axialTest hφ₁
  have hWeak : WeakDerivative volume Ω v D :=
    weakDerivative_congr (weakDerivative_fderiv hvC) EventuallyEq.rfl hDAE.symm
  have hRot (θ : Real.Angle) : ∀ᵐ x ∂μ, v (rotation θ x) = rotation θ (v x) :=
    Eventually.of_forall fun x => by simp only [v, axialTest, rotation_axial, map_smul, rotation_axialVector]
  have hRef : ∀ᵐ x ∂μ, v (reflection x) = reflection (v x) :=
    Eventually.of_forall fun x => by simp only [v, axialTest, reflection_axial, map_smul, reflection_axialVector]
  have hTest := physical_weak_identity_on_equivariant_tests hh₁ hLo hUp hSlope hM u p 0 G 0
    hCompatible (fun w => by
      rw [hEquation w]
      simp only [inner_zero_left, zero_add, sub_zero]
      rfl) hv hWeak hRot hRef
  simp only [inner_zero_left, zero_add, sub_zero] at hTest
  have hVolume : (∫ z, deriv φ z * sectionalIntegral h F z) =
      2 * ⟪strainCoordinates Ω u.gradient, strainCoordinates Ω D⟫_ℝ - ⟪p, divergenceLp Ω D⟫_ℝ := by
    calc
      _ = ∫ x in Ω, deriv φ (x 2) * F x :=
        (integral_axial_weight_sectional hh.continuous.measurable (hWeight.integrable_mul hF)).symm
      _ = ∫ x in Ω, frobeniusPairing (stress 1 (p x) (u.gradient x)) (D x) := by
        apply integral_congr_ae
        filter_upwards [hDAE, hDiv₀] with x hDx hDivx
        rw [hDx, stress_pairing_axialTest hφ₁ x hDivx]
      _ = _ := integral_stress_pairing_eq_energy Ω p u.gradient D
  let j := wallJetOfWeakTest hv D M
  let μM := volume.restrict (window h M)
  have hSub : window h M ⊆ Ω := fun _ hx => hx.2
  have hμ : μM ≤ μ := Measure.restrict_mono_set volume hSub
  have hjU : j.1 =ᵐ[μM] v := (hv.mono_measure hμ).coeFn_toLp
  have hjD : j.2 =ᵐ[μM] fderiv ℝ v :=
    (((Lp.memLp D).mono_measure hμ).coeFn_toLp).trans (hDAE.filter_mono (ae_mono hμ))
  let : IsFiniteMeasure (radialBaseMeasure h (Icc (-M) M)) := isFiniteMeasure_radialBase hLo hUp M
  have hTrace := physicalWallTrace_classical hh₁ measurableSet_Icc hLo hSlope hvC j hjU hjD
  have hWallEq : (∫ q, ⟪G q, radialTraceValue j q⟫_ℝ ∂ν) =
      ∫ q, φ q.2 * physicalCapillaryLoad T h q 2 ∂ν := by
    apply integral_congr_ae
    filter_upwards [hTrace, hL.coeFn_toLp] with q hq hGq
    rw [hq, hGq]
    change ⟪physicalCapillaryLoad T h q, φ q.2 • axialVector⟫_ℝ = _
    simp only [real_inner_smul_right, axialVector, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
  exact hVolume.trans (hTest.trans (hWallEq.trans (integral_physicalCapillaryLoad_axial_mul T hh hPos hFlat φ)))

/-- Adding the background fluid stress and the exact surface-tension contribution gives the prescribed force. -/
theorem restored_total_force_eq_of_disturbance {h F : ℝ → ℝ} (T : ℝ)
    (hF : F =ᵐ[volume] -forceCorrection ((T - 1) / 3) h) :
    ∀ᵐ z ∂(volume : Measure ℝ),
      F z + Real.pi * h z ^ 2 * (T - 2) + (2 * Real.pi) * (h z / normalFactor h z) =
        Real.pi * T := by
  filter_upwards [hF] with z hz
  have hBase : axialPrimitive 1 ((T - 1) / 3) (fun _ => 1) z = T / 2 := by
    simp only [axialPrimitive, normalFactor, deriv_const, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      add_zero, Real.sqrt_one, div_one, one_pow, mul_one]
    ring
  change F z = -forceCorrection ((T - 1) / 3) h z at hz
  rw [hz, forceCorrection, hBase]
  simp only [axialPrimitive, div_one]
  ring

end

end DropFormation.Manuscript.AppC.Lemma03CapillaryForceFromWeak
