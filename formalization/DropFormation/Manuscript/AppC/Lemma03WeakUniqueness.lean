import DropFormation.Manuscript.AppA.Lemma03EndExtension
import DropFormation.Manuscript.AppA.Lemma03PhysicalGradient
import DropFormation.Manuscript.AppC.Lemma02DecayFromKorn
import DropFormation.Manuscript.AppC.Lemma02PressureUniqueness
import DropFormation.Manuscript.AppC.Lemma03SectionalForce
import DropFormation.Manuscript.AppC.Lemma03SectionalL2
import DropFormation.Manuscript.AppC.Lemma03SlabMean
import DropFormation.Manuscript.AppC.Lemma03StrainHilbert
import DropFormation.Manuscript.AppC.Prop01GraphBoundary

/-!
# Uniqueness of the weak tube disturbance

Axial tests make the sectional stress independent of the axial variable.
Square integrability fixes the constant to zero. The uniform C.2 decay
on expanding slabs then gives zero strain and zero pressure.
-/

namespace DropFormation.Manuscript.AppC.Lemma03WeakUniqueness

open Filter MeasureTheory Set
open AppA.Lemma02ZeroTrace (strainLp strainLp_ae)
open AppA.Lemma03EndExtension (weakDerivative_restrict)
open AppA.Lemma03LocalMollify (WeakDerivative)
open AppA.Lemma03PhysicalGradient (cartesianFrobenius cartesianFrobenius_apply memLp_cartesianFrobenius_iff)
open AppA.Lemma03WeakClosure (weakDerivative_fderiv)
open Lemma02DecayFromSlabs Lemma02EnergyGeometry Lemma02PressureUniqueness
open Lemma02RampCancellation Lemma02SlabTraction Lemma02Stress Lemma02TubeDecay
open Lemma03SectionalForce Lemma03SectionalL2 Lemma03StrainHilbert
open Lemma03SlabMean (adjacent_translation_sq_le global_gradient_sq_le_from_slabs)
open Prop01GraphBoundary (axialProjection axialProjection_apply axialVector)
open S02.Prop01Balance (sectionPoint)
open scoped ContDiff ENNReal InnerProductSpace Topology

noncomputable section

private theorem memLp_strain {Ω : Set Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hA : MemLp A 2 (volume.restrict Ω)) : MemLp (fun x => strain (A x)) 2 (volume.restrict Ω) := by
  apply (Lp.memLp (strainLp Ω (hA.toLp A))).ae_eq
  filter_upwards [strainLp_ae Ω (hA.toLp A), hA.coeFn_toLp] with x hx hy
  rw [hx, hy]

private theorem integrable_strainDensity {Ω : Set Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hA : MemLp A 2 (volume.restrict Ω)) : IntegrableOn (fun x => strainDensity (A x)) Ω := by
  have hC := columns.comp_memLp' (memLp_strain hA)
  simpa only [IntegrableOn, Function.comp_apply, norm_columns_strain_sq] using
    (memLp_two_iff_integrable_sq_norm hC.aestronglyMeasurable).mp hC

private theorem norm_cartesianFrobenius_sq (T : Cartesian →L[ℝ] Cartesian) :
    ‖cartesianFrobenius T‖ ^ 2 = gradientDensity T := by
  change ‖cartesianFrobenius T‖ ^ 2 = ∑ j : Fin 3, ‖T (EuclideanSpace.single j 1)‖ ^ 2
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp_rw [cartesianFrobenius_apply, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_comm

/-- Finite strain and the local Korn gradient estimates give a square-integrable
gradient on the full tube. -/
theorem memLp_gradient_of_finite_strain_and_local_Korn {h : ℝ → ℝ} (hh : Measurable h)
    (hRadius : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hStrain : IntegrableOn (fun x => strainDensity (A x)) (rampSlab h univ))
    (hA : ∀ c : ℝ, MemLp A 2 (volume.restrict (radiusSlab h c)))
    {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ c : ℝ, (∫ x in radiusSlab h c, gradientDensity (A x)) ≤
      C * (∫ x in radiusSlab h c, strainDensity (A x))) : MemLp A 2 (volume.restrict (rampSlab h univ)) := by
  let Ω := rampSlab h univ
  let f := Ω.indicator (fun x => strainDensity (A x))
  have hΩ : MeasurableSet Ω := measurableSet_rampSlab hh MeasurableSet.univ
  have hF : Integrable f volume := (integrable_indicator_iff hΩ).2 hStrain
  have hF₀ (x : Cartesian) : 0 ≤ f x := by
    by_cases hx : x ∈ Ω <;> simp [f, hx, strainDensity_nonneg]
  have hG₀ (x : Cartesian) : 0 ≤ gradientDensity (A x) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hG (c : ℝ) : IntegrableOn (fun x => gradientDensity (A x)) (radiusSlab h c) := by
    have hCol := columns.comp_memLp' (hA c)
    simpa only [IntegrableOn, Function.comp_apply, norm_columns_sq] using
      (memLp_two_iff_integrable_sq_norm hCol.aestronglyMeasurable).mp hCol
  have hLocal (c : ℝ) : (∫ x in radiusSlab h c, gradientDensity (A x)) ≤
      C * (∫ x in radiusSlab h c, f x) := by
    have hSub : radiusSlab h c ⊆ Ω := rampSlab_mono h (subset_univ _)
    have hf : (∫ x in radiusSlab h c, f x) = ∫ x in radiusSlab h c, strainDensity (A x) := by
      apply setIntegral_congr_fun (measurableSet_rampSlab hh measurableSet_Ioo)
      intro x hx
      exact indicator_of_mem (hSub hx) _
    rw [hf]
    exact hK c
  have hGΩ := (global_gradient_sq_le_from_slabs hh (fun z => (hRadius z).1) (fun z => (hRadius z).2)
    0 hF hF₀ hG₀ hC (fun j => hG (0 + (j : ℝ) / 2)) (fun j => hLocal (0 + (j : ℝ) / 2))).1
  have hMeasA : AEStronglyMeasurable A (volume.restrict Ω) := by
    change AEStronglyMeasurable A (volume.restrict (rampSlab h univ))
    rw [← iUnion_radiusSlab_halfInteger (fun z => (hRadius z).1)]
    exact AEStronglyMeasurable.iUnion fun j => (hA ((j : ℝ) / 2)).aestronglyMeasurable
  apply memLp_cartesianFrobenius_iff.mp
  apply (memLp_two_iff_integrable_sq_norm (cartesianFrobenius.continuous.comp_aestronglyMeasurable hMeasA)).2
  simpa only [IntegrableOn, Function.comp_apply, norm_cartesianFrobenius_sq] using hGΩ

theorem memLp_axialStress {Ω : Set Cartesian} {p : Cartesian → ℝ}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian} (hp : MemLp p 2 (volume.restrict Ω))
    (hA : MemLp A 2 (volume.restrict Ω)) :
    MemLp (fun x => stressColumn p A x 2) 2 (volume.restrict Ω) := by
  let μ := volume.restrict Ω
  let e : Cartesian := EuclideanSpace.single 2 1
  have hCol : MemLp (fun x => strain (A x) e) 2 μ :=
    (ContinuousLinearMap.apply ℝ Cartesian e).comp_memLp' (memLp_strain hA)
  have hpVec : MemLp (fun x => p x • e) 2 μ :=
    (ContinuousLinearMap.toSpanSingleton ℝ e).comp_memLp' hp
  have hS : MemLp (stressColumn p A) 2 μ := by
    refine ((hCol.const_smul (2 : ℝ)).sub hpVec).ae_eq ?_
    exact Eventually.of_forall fun x => by simp [stressColumn, stress, e, sub_eq_add_neg, add_comm]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp_memLp' hS

private theorem rampSlab_subset_closedBall {h : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hUp : ∀ z, h z ≤ (11 / 10 : ℝ)) :
    rampSlab h (Icc (-R) R) ⊆ Metric.closedBall (0 : Cartesian) (R + 2) := by
  intro x hx
  let y : Transverse := WithLp.toLp 2 ![x 0, x 1]
  have hY : ‖y‖ ≤ (11 / 10 : ℝ) := hx.2.le.trans (hUp (x 2))
  have hX : |x 2| ≤ R := abs_le.mpr hx.1
  have hSplit : ‖x‖ ^ 2 = ‖y‖ ^ 2 + (x 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp [y, Fin.sum_univ_three, Fin.sum_univ_two]
  have hy := (sq_le_sq₀ (norm_nonneg y) (by norm_num : (0 : ℝ) ≤ 11 / 10)).mpr hY
  have hx₂ := (sq_le_sq₀ (abs_nonneg _) hR).mpr hX
  rw [sq_abs] at hx₂
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg x) (by positivity), hSplit]
  nlinarith only [hy, hx₂, hR]

theorem memLp_continuous_on_boundedSlab {E : Type*} [NormedAddCommGroup E]
    {h : ℝ → ℝ} (hh : Measurable h) {R : ℝ} (hR : 0 ≤ R) (hUp : ∀ z, h z ≤ (11 / 10 : ℝ))
    {f : Cartesian → E} (hf : Continuous f) : MemLp f 2 (volume.restrict (rampSlab h (Icc (-R) R))) := by
  let Ω := rampSlab h (Icc (-R) R)
  let K := Metric.closedBall (0 : Cartesian) (R + 2)
  have hSub : Ω ⊆ K := rampSlab_subset_closedBall hR hUp
  have hFin : volume Ω < ⊤ := ((Metric.isBounded_closedBall (x := (0 : Cartesian))
    (r := R + 2)).subset hSub).measure_lt_top
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hFin.ne
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Cartesian) (R + 2)).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem (measurableSet_rampSlab hh measurableSet_Icc)).mono fun x hx => hC x (hSub hx))

def axialTest (φ : ℝ → ℝ) (x : Cartesian) : Cartesian := φ (x 2) • axialVector

theorem contDiff_axialTest {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) : ContDiff ℝ 1 (axialTest φ) :=
  (hφ.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).smul contDiff_const

theorem fderiv_axialTest {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (x : Cartesian) :
    fderiv ℝ (axialTest φ) x = deriv φ (x 2) • axialProjection := by
  let axial : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hScalar : HasFDerivAt (fun y : Cartesian => φ (y 2)) (deriv φ (x 2) • axial) x :=
    (hφ.differentiable_one (x 2)).hasDerivAt.comp_hasFDerivAt (f := axial) x axial.hasFDerivAt
  have hRank : (deriv φ (x 2) • axial).smulRight axialVector = deriv φ (x 2) • axialProjection := by
    apply ContinuousLinearMap.ext
    intro y
    simp [axial, axialProjection_apply, smul_smul]
  exact ((hScalar.smul_const axialVector).congr_fderiv hRank).fderiv

theorem stress_pairing_axialTest {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {p : Cartesian → ℝ}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian} (x : Cartesian) (hDiv : divergenceOf (A x) = 0) :
    frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ (axialTest φ) x) =
      deriv φ (x 2) * stressColumn p A x 2 := by
  have hTest : fderiv ℝ (axialTest φ) x = rampTestGradient 0 (deriv φ (x 2)) axialVector (A x) := by
    rw [fderiv_axialTest hφ x]
    ext y
    simp [rampTestGradient, axialProjection_apply, smul_smul]
  rw [hTest, stress_pairing_rampTestGradient _ _ _ _ _ hDiv]
  simp [axialVector, stressColumn, EuclideanSpace.inner_single_right]

/-- The physical sectional stress of the homogeneous pair is zero almost everywhere. -/
theorem zero_sectionalStress_of_endSupported_traction {h : ℝ → ℝ} (hh : Measurable h)
    (hUp : ∀ z, h z ≤ (11 / 10 : ℝ)) {p : Cartesian → ℝ}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hp : MemLp p 2 (volume.restrict (rampSlab h univ)))
    (hA : MemLp A 2 (volume.restrict (rampSlab h univ)))
    (hDiv : ∀ᵐ x ∂volume.restrict (rampSlab h univ), divergenceOf (A x) = 0)
    (hWeak : ∀ R : ℝ, 0 < R → EndSupportedWeakTraction (rampSlab h (Icc (-R) R)) (-R) R p A) :
    ∀ᵐ z ∂(volume : Measure ℝ), sectionalIntegral h (fun x => stressColumn p A x 2) z = 0 := by
  have hStress := memLp_axialStress hp hA
  refine sectionalForce_ae_zero (memLp_sectionalIntegral hh hUp hStress) ?_
  intro φ hφ hφK
  obtain ⟨B, hB⟩ := hφK.exists_bound_of_continuousOn (continuous_id : Continuous (id : ℝ → ℝ)).continuousOn
  let R := max B 0 + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  have hSupport : tsupport φ ⊆ Ioo (-R) R := by
    intro z hz
    have hzB : |z| ≤ B := by simpa only [id_eq, Real.norm_eq_abs] using hB z hz
    exact abs_lt.mp (hzB.trans_lt (by dsimp only [R]; linarith only [le_max_left B 0]))
  let Ω := rampSlab h (Icc (-R) R)
  have hSub : Ω ⊆ rampSlab h univ := rampSlab_mono h (subset_univ _)
  have hMeas := Measure.restrict_mono_set volume hSub
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hTest := contDiff_axialTest hφ₁
  have hTestLp : MemLp (axialTest φ) 2 (volume.restrict Ω) :=
    memLp_continuous_on_boundedSlab hh hR.le hUp hTest.continuous
  have hGradLp : MemLp (fderiv ℝ (axialTest φ)) 2 (volume.restrict Ω) :=
    memLp_continuous_on_boundedSlab hh hR.le hUp (hTest.continuous_fderiv one_ne_zero)
  have hSupportTest (x : Cartesian) (hx : x 2 ∉ tsupport φ) :
      axialTest φ x = 0 ∧ fderiv ℝ (axialTest φ) x = 0 := by
    constructor
    · simp only [axialTest, image_eq_zero_of_notMem_tsupport hx, zero_smul]
    · rw [fderiv_axialTest hφ₁ x, deriv_of_notMem_tsupport hx]
      exact zero_smul ℝ axialProjection
  have hTestEq := hWeak R hR (axialTest φ) (fderiv ℝ (axialTest φ))
    (weakDerivative_fderiv hTest) hTestLp hGradLp ⟨tsupport φ, hφK, hSupport, hSupportTest⟩
  have hEq : (fun x => frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ (axialTest φ) x))
      =ᵐ[volume.restrict Ω] fun x => deriv φ (x 2) * stressColumn p A x 2 :=
    (hDiv.filter_mono (ae_mono hMeas)).mono fun x hx => stress_pairing_axialTest hφ₁ x hx
  have hφd : Continuous (fun x : Cartesian => deriv φ (x 2)) :=
    (hφ₁.continuous_deriv_one).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have hφdLp : MemLp (fun x => deriv φ (x 2)) 2 (volume.restrict Ω) :=
    memLp_continuous_on_boundedSlab hh hR.le hUp hφd
  have hI : IntegrableOn (fun x => deriv φ (x 2) * stressColumn p A x 2) Ω :=
    hφdLp.integrable_mul (hStress.mono_measure hMeas)
  rw [integral_congr_ae hEq, setIntegral_rampSlab_eq_iterated hh measurableSet_Icc hI] at hTestEq
  have hSectionEq : (∫ z in Icc (-R) R, deriv φ z * sectionalIntegral h (fun x => stressColumn p A x 2) z) = 0 := by
    convert hTestEq using 1
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    change deriv φ z * (∫ y in Metric.ball (0 : Transverse) (h z), stressColumn p A (sectionPoint y z) 2) =
      ∫ y in Metric.ball (0 : Transverse) (h z), deriv φ z * stressColumn p A (sectionPoint y z) 2
    rw [integral_const_mul]
  have hOutside (z : ℝ) (hz : z ∉ Icc (-R) R) :
      deriv φ z * sectionalIntegral h (fun x => stressColumn p A x 2) z = 0 := by
    have hNot : z ∉ tsupport φ := fun hzK => hz (Ioo_subset_Icc_self (hSupport hzK))
    rw [deriv_of_notMem_tsupport hNot, zero_mul]
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero hOutside] at hSectionEq

/-- A homogeneous physical weak pair with square-integrable gradient and pressure has zero strain
and pressure. The local Korn input is uniform over the physical radius slabs. -/
theorem strain_pressure_ae_zero_of_homogeneous_traction {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hRadius : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) (hSlope : ∀ z, |deriv h z| ≤ 1 / 40)
    {w : Cartesian → Cartesian} {p : Cartesian → ℝ} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hGrad : WeakDerivative volume (rampSlab h univ) w A)
    (hw : ∀ R : ℝ, 0 < R → MemLp w 2 (volume.restrict (rampSlab h (Icc (-R) R))))
    (hp : MemLp p 2 (volume.restrict (rampSlab h univ)))
    (hA : MemLp A 2 (volume.restrict (rampSlab h univ)))
    (hDiv : ∀ᵐ x ∂volume.restrict (rampSlab h univ), divergenceOf (A x) = 0)
    (hWeak : ∀ R : ℝ, 0 < R → EndSupportedWeakTraction (rampSlab h (Icc (-R) R)) (-R) R p A)
    {V : ℝ} (hV : 0 ≤ V) (hKorn : ∀ c : ℝ, ∃ m : ℝ,
      IntegrableOn (fun x => ‖w x - m • EuclideanSpace.single 2 1‖ ^ 2) (radiusSlab h c) ∧
      (∫ x in radiusSlab h c, ‖w x - m • EuclideanSpace.single 2 1‖ ^ 2) ≤
        V * (∫ x in radiusSlab h c, strainDensity (A x))) :
    (∀ᵐ x ∂volume.restrict (rampSlab h univ), strain (A x) = 0) ∧
      (∀ᵐ x ∂volume.restrict (rampSlab h univ), p x = 0) := by
  let Ω := rampSlab h univ
  have hForce := zero_sectionalStress_of_endSupported_traction hh.continuous.measurable
    (fun z => (hRadius z).2) hp hA hDiv hWeak
  obtain ⟨θ, hθ, hDecay⟩ := exists_decay_of_uniform_radiusSlab_Korn hV
  have hEnergy : IntegrableOn (fun x => strainDensity (A x)) Ω := integrable_strainDensity hA
  have hZero : ∀ᵐ x ∂volume.restrict Ω, strainDensity (A x) = 0 := by
    apply ae_zero_of_uniform_slab_decay hθ.1 hθ.2 hEnergy (fun x => strainDensity_nonneg (A x))
    intro R hR d hd hdR
    have hSub : rampSlab h (Icc (-R) R) ⊆ Ω := rampSlab_mono h (subset_univ _)
    have hMeas := Measure.restrict_mono_set volume hSub
    have hd' : d ≤ (R - -R) / 2 := by linarith only [hdR]
    exact hDecay h (-R) R hh hRadius hSlope w p A (weakDerivative_restrict hSub hGrad)
      (hw R hR) (hp.mono_measure hMeas) (hA.mono_measure hMeas)
      (hDiv.filter_mono (ae_mono hMeas)) (ae_restrict_of_ae hForce) (hWeak R hR)
      (fun c _ => hKorn c) d hd hd'
  obtain ⟨P, _, hPressure⟩ := exists_uniform_radiusSlab_pressure
  have hLocal : HasRadiusSlabEstimates h Ω w p A (max P V) := by
    intro c hS
    let R := |c| + 2
    have hR : 0 < R := by dsimp only [R]; positivity
    have hSub : radiusSlab h c ⊆ rampSlab h (Icc (-R) R) := by
      apply rampSlab_mono
      intro z hz
      have hcl := neg_abs_le c
      have hcu := le_abs_self c
      have hhUp := (hRadius c).2
      exact ⟨by dsimp only [R]; linarith only [hz.1, hcl, hhUp],
        by dsimp only [R]; linarith only [hz.2, hcu, hhUp]⟩
    have hMeas := Measure.restrict_mono_set volume hS
    have hBound := hPressure h (-R) R c hh hRadius hSlope hSub p A
      (hp.mono_measure hMeas) (hA.mono_measure hMeas) (hEnergy.mono_set hS) (hWeak R hR)
    have hNonneg : 0 ≤ ∫ x in radiusSlab h c, strainDensity (A x) :=
      integral_nonneg fun x => strainDensity_nonneg (A x)
    obtain ⟨m, hm, hmBound⟩ := hKorn c
    exact ⟨m, hm, hBound.trans (mul_le_mul_of_nonneg_right (le_max_left P V) hNonneg),
      hmBound.trans (mul_le_mul_of_nonneg_right (le_max_right P V) hNonneg)⟩
  exact ⟨hZero.mono fun _ hx => strain_eq_zero_of_strainDensity_eq_zero hx,
    ae_pressure_zero_of_strain_zero (fun z => (hRadius z).1) hLocal hp.integrable_sq hZero⟩

/-- If strain vanishes, the local Korn estimates give one axial translation on the whole tube. -/
theorem velocity_ae_eq_axial_translation_of_zero_strain {h : ℝ → ℝ}
    (hLow : ∀ z, (9 / 10 : ℝ) ≤ h z) {w : Cartesian → Cartesian}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian} {V : ℝ}
    (hZero : ∀ᵐ x ∂volume.restrict (rampSlab h univ), strain (A x) = 0)
    (hKorn : ∀ c : ℝ, ∃ m : ℝ,
      IntegrableOn (fun x => ‖w x - m • EuclideanSpace.single 2 1‖ ^ 2) (radiusSlab h c) ∧
      (∫ x in radiusSlab h c, ‖w x - m • EuclideanSpace.single 2 1‖ ^ 2) ≤
        V * (∫ x in radiusSlab h c, strainDensity (A x))) :
    ∃ m : ℝ, ∀ᵐ x ∂volume.restrict (rampSlab h univ), w x = m • EuclideanSpace.single 2 1 := by
  let S (j : ℤ) := radiusSlab h ((j : ℝ) / 2)
  choose m hInt hK using fun j : ℤ => hKorn ((j : ℝ) / 2)
  let a (j : ℤ) : Cartesian := m j • EuclideanSpace.single 2 1
  have hZeroD : ∀ᵐ x ∂volume.restrict (rampSlab h univ), strainDensity (A x) = 0 := by
    filter_upwards [hZero] with x hx
    simp [strainDensity, gradientDensity, hx]
  have hLocal (j : ℤ) : IntegrableOn (fun x => dist (w x) (a j) ^ 2) (S j) := by
    simpa only [S, a, dist_eq_norm] using hInt j
  have hEnergy (j : ℤ) : (∫ x in S j, dist (w x) (a j) ^ 2) = 0 := by
    have hSub : S j ⊆ rampSlab h univ := rampSlab_mono h (subset_univ _)
    have hSZero : (∫ x in S j, strainDensity (A x)) = 0 := by
      rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hSub hZeroD), integral_zero]
    have hb : (∫ x in S j, dist (w x) (a j) ^ 2) ≤ V * (∫ x in S j, strainDensity (A x)) := by
      simpa only [S, a, dist_eq_norm] using hK j
    rw [hSZero, mul_zero] at hb
    exact le_antisymm hb (integral_nonneg fun _ => sq_nonneg _)
  have hAdjacent (j : ℤ) : a j = a (j + 1) := by
    have hCenter : ((j + 1 : ℤ) : ℝ) / 2 = (j : ℝ) / 2 + 1 / 2 := by
      push_cast
      ring
    have hAside : IntegrableOn (fun x => dist (w x) (a (j + 1)) ^ 2)
        (radiusSlab h ((j : ℝ) / 2 + 1 / 2)) := by
      simpa only [S, hCenter] using hLocal (j + 1)
    have hBound := adjacent_translation_sq_le hLow ((j : ℝ) / 2) (hLocal j) hAside
    rw [← hCenter] at hBound
    change dist (a j) (a (j + 1)) ^ 2 ≤ (96 / Real.pi) *
      ((∫ x in S j, dist (w x) (a j) ^ 2) + ∫ x in S (j + 1), dist (w x) (a (j + 1)) ^ 2) at hBound
    rw [hEnergy j, hEnergy (j + 1), zero_add, mul_zero] at hBound
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hBound (sq_nonneg _)))
  have hConstant (j : ℤ) : a j = a 0 := by
    induction j using Int.induction_on with
    | zero => rfl
    | succ i ih => exact (hAdjacent (i : ℤ)).symm.trans ih
    | pred i ih =>
      have hs := hAdjacent (-(i : ℤ) - 1)
      rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by omega] at hs
      exact hs.trans ih
  refine ⟨m 0, ?_⟩
  rw [← iUnion_radiusSlab_halfInteger hLow]
  apply (ae_restrict_iUnion_iff S _).mpr
  intro j
  have hAe := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    (hLocal j)).mp (hEnergy j)
  exact hAe.mono fun _ hx => (dist_eq_zero.mp (sq_eq_zero_iff.mp hx)).trans (hConstant j)

/-- Weak pairs whose difference has the homogeneous traction law agree in their
strain and pressure, and their velocity difference is an axial translation. -/
theorem strain_pressure_ae_eq_of_homogeneous_difference {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hRadius : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) (hSlope : ∀ z, |deriv h z| ≤ 1 / 40)
    {w w' : Cartesian → Cartesian} {p p' : Cartesian → ℝ}
    {A A' : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hGrad : WeakDerivative volume (rampSlab h univ) (w - w') (A - A'))
    (hw : ∀ R : ℝ, 0 < R → MemLp (w - w') 2 (volume.restrict (rampSlab h (Icc (-R) R))))
    (hp : MemLp p 2 (volume.restrict (rampSlab h univ)))
    (hp' : MemLp p' 2 (volume.restrict (rampSlab h univ)))
    (hA : MemLp A 2 (volume.restrict (rampSlab h univ)))
    (hA' : MemLp A' 2 (volume.restrict (rampSlab h univ)))
    (hDiv : ∀ᵐ x ∂volume.restrict (rampSlab h univ), divergenceOf (A x) = divergenceOf (A' x))
    (hWeak : ∀ R : ℝ, 0 < R →
      EndSupportedWeakTraction (rampSlab h (Icc (-R) R)) (-R) R (p - p') (A - A'))
    {V : ℝ} (hV : 0 ≤ V) (hKorn : ∀ c : ℝ, ∃ m : ℝ,
      IntegrableOn (fun x => ‖(w - w') x - m • EuclideanSpace.single 2 1‖ ^ 2) (radiusSlab h c) ∧
      (∫ x in radiusSlab h c, ‖(w - w') x - m • EuclideanSpace.single 2 1‖ ^ 2) ≤
        V * (∫ x in radiusSlab h c, strainDensity ((A - A') x))) :
    (∀ᵐ x ∂volume.restrict (rampSlab h univ), strain (A x) = strain (A' x)) ∧
      (∀ᵐ x ∂volume.restrict (rampSlab h univ), p x = p' x) ∧
      ∃ m : ℝ, ∀ᵐ x ∂volume.restrict (rampSlab h univ), w x - w' x = m • EuclideanSpace.single 2 1 := by
  have hDiff : ∀ᵐ x ∂volume.restrict (rampSlab h univ), divergenceOf ((A - A') x) = 0 := by
    filter_upwards [hDiv] with x hx
    simp only [divergenceOf] at hx ⊢
    rw [Pi.sub_apply]
    simp only [sub_apply, PiLp.sub_apply, Finset.sum_sub_distrib, hx, sub_self]
  obtain ⟨hD, hP⟩ := strain_pressure_ae_zero_of_homogeneous_traction hh hRadius hSlope hGrad hw
    (hp.sub hp') (hA.sub hA') hDiff hWeak hV hKorn
  refine ⟨hD.mono fun x hx => ?_, hP.mono fun _ hx => sub_eq_zero.mp hx,
    velocity_ae_eq_axial_translation_of_zero_strain (fun z => (hRadius z).1) hD hKorn⟩
  have hLinear (T S : Cartesian →L[ℝ] Cartesian) : strain (T - S) = strain T - strain S := by
    simp only [strain, map_sub, smul_add, smul_sub]
    abel
  exact sub_eq_zero.mp (by simpa only [Pi.sub_apply, hLinear] using hx)

end

end DropFormation.Manuscript.AppC.Lemma03WeakUniqueness
