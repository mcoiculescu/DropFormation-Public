import DropFormation.Manuscript.AppA.Lemma03WeakClosure
import DropFormation.Manuscript.AppC.Lemma02LpPressure
import DropFormation.Manuscript.AppC.Lemma02MeanLift
import DropFormation.Manuscript.AppC.Lemma02MeanLiftBounds
import DropFormation.Manuscript.AppC.Lemma02PressureNorm
import DropFormation.Manuscript.AppC.Lemma02RadiusBounds
import DropFormation.Manuscript.AppC.Lemma02RadiusSlab
import DropFormation.Manuscript.AppC.Lemma02TubeDecay
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Restricting homogeneous traction to tests supported away from the slab ends
-/

open Filter MeasureTheory Set
open scoped Topology

namespace DropFormation.Manuscript.AppC.Lemma02SlabTraction

open AppA.Lemma02ZeroTrace AppA.Lemma03LocalMollify AppA.Lemma03WeakClosure
open Lemma02EnergyGeometry Lemma02LpPressure Lemma02RampCancellation Lemma02Stress Lemma02TubeDecay

/-- Restrict the stress identity to an interior axial slab for tests whose entire gradient
vanishes outside the slab's axial interval. -/
theorem stress_identity_on_axialSlab {h : ℝ → ℝ} (hh : Measurable h) {a b : ℝ} {J : Set ℝ}
    (hJ : MeasurableSet J) (hJsub : J ⊆ Ioo a b) {p : Cartesian → ℝ}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hWeak : EndSupportedWeakTraction (rampSlab h (Icc a b)) a b p A)
    {φ : Cartesian → Cartesian} {B : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hφ : WeakDerivative volume (rampSlab h (Icc a b)) φ B)
    (hφ₂ : MemLp φ 2 (volume.restrict (rampSlab h (Icc a b))))
    (hB₂ : MemLp B 2 (volume.restrict (rampSlab h (Icc a b))))
    {K : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J)
    (hSupp : ∀ x, x 2 ∉ K → φ x = 0 ∧ B x = 0) :
    (∫ x in rampSlab h J, frobeniusPairing (stress 1 (p x) (A x)) (B x)) = 0 := by
  let Ω := rampSlab h (Icc a b)
  let S := rampSlab h J
  let f (x : Cartesian) := frobeniusPairing (stress 1 (p x) (A x)) (B x)
  have hS : MeasurableSet S := measurableSet_rampSlab hh hJ
  have hSsub : S ⊆ Ω := rampSlab_mono h (hJsub.trans Ioo_subset_Icc_self)
  have hZero : (∫ x in Ω, f x) = 0 := hWeak φ B hφ hφ₂ hB₂ ⟨K, hK, hKJ.trans hJsub, hSupp⟩
  have hInd : f =ᵐ[volume.restrict Ω] S.indicator f := by
    filter_upwards [ae_restrict_mem (measurableSet_rampSlab hh measurableSet_Icc)] with x hx
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS]
    · have hn : x 2 ∉ K := fun hxK => hxS ⟨hKJ hxK, hx.2⟩
      rw [indicator_of_notMem hxS]
      simp [f, (hSupp x hn).2, frobeniusPairing]
  have hEq : (∫ x in Ω, f x) = ∫ x in S, f x := by
    rw [integral_congr_ae hInd, integral_indicator hS, Measure.restrict_restrict hS,
      inter_eq_left.mpr hSsub]
  exact hEq.symm.trans hZero

/-- Interior smooth gradients on the local slab are admissible tests of the physical pair. -/
theorem stress_identity_for_smoothTestGradients {h : ℝ → ℝ} (hh : Measurable h) {a b : ℝ}
    {J : Set ℝ} (hJ : MeasurableSet J) (hJsub : J ⊆ Ioo a b) {p : Cartesian → ℝ}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hWeak : EndSupportedWeakTraction (rampSlab h (Icc a b)) a b p A)
    (hp : MemLp p 2 (volume.restrict (rampSlab h J)))
    (hA : MemLp A 2 (volume.restrict (rampSlab h J)))
    {G : GradientLp (rampSlab h J)} (hG : G ∈ smoothTestGradients (rampSlab h J)) :
    slabStressPairing (rampSlab h J) (hp.toLp p) (strainLp _ (hA.toLp A)) G = 0 := by
  let Ω := rampSlab h (Icc a b)
  let S := rampSlab h J
  let axial : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  obtain ⟨φ, hφ, hφc, hφin, hG₀⟩ := hG
  let K : Set ℝ := axial '' tsupport φ
  have hK : IsCompact K := IsCompact.image hφc axial.continuous
  have hKJ : K ⊆ J := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hφin hx).1
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hB : Continuous (fderiv ℝ φ) := hφ₁.continuous_fderiv (by simp)
  have hφ₂ : MemLp φ 2 (volume.restrict Ω) := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hB₂ : MemLp (fderiv ℝ φ) 2 (volume.restrict Ω) :=
    hB.memLp_of_hasCompactSupport (hφc.fderiv ℝ)
  have hSupp : ∀ x, x 2 ∉ K → φ x = 0 ∧ fderiv ℝ φ x = 0 := by
    intro x hx
    have hn : x ∉ tsupport φ := fun h => hx ⟨x, h, rfl⟩
    exact ⟨image_eq_zero_of_notMem_tsupport hn,
      fderiv_of_notMem_tsupport ℝ hn⟩
  have hTest := stress_identity_on_axialSlab hh hJ hJsub hWeak
    (weakDerivative_fderiv hφ₁) hφ₂ hB₂ hK hKJ hSupp
  rw [slabStressPairing_eq_integral]
  have hGae : G =ᵐ[volume.restrict S] fderiv ℝ φ := by rw [hG₀]; exact MemLp.coeFn_toLp _
  apply Eq.trans (integral_congr_ae ?_) hTest
  filter_upwards [hp.coeFn_toLp, hA.coeFn_toLp, hGae] with x hp₀ hA₀ hG₁
  rw [hp₀, hA₀, hG₁]

end DropFormation.Manuscript.AppC.Lemma02SlabTraction

open Filter MeasureTheory Set

namespace DropFormation.Manuscript.AppC.Lemma02SlabTraction

open AppA.Lemma02ZeroTrace AppA.Lemma02WeakKorn AppA.Lemma03WeakClosure
open Lemma02LpPressure Lemma02RampCancellation Lemma02TubeDecay

/-- The homogeneous weak traction law supplies both tests in the pressure estimate. -/
theorem pressure_norm_of_endSupported_traction {h : ℝ → ℝ} (hh : Measurable h)
    {a b B : ℝ} (hB : 0 ≤ B) {J : Set ℝ} (hJ : MeasurableSet J) (hJsub : J ⊆ Ioo a b)
    [IsFiniteMeasure (volume.restrict (rampSlab h J))]
    {p : Cartesian → ℝ} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hWeak : EndSupportedWeakTraction (rampSlab h (Icc a b)) a b p A)
    (hp : MemLp p 2 (volume.restrict (rampSlab h J)))
    (hA : MemLp A 2 (volume.restrict (rampSlab h J)))
    (hLift : HasZeroTraceDivergenceLift (rampSlab h J) B)
    {φ : Cartesian → Cartesian} (hφ : ContDiff ℝ 1 φ)
    (hφ₂ : MemLp φ 2 (volume.restrict (rampSlab h (Icc a b))))
    (hD₂ : MemLp (fderiv ℝ φ) 2 (volume.restrict (rampSlab h (Icc a b))))
    {K : Set ℝ} (hK : IsCompact K) (hKJ : K ⊆ J)
    (hSupp : ∀ x, x 2 ∉ K → φ x = 0 ∧ fderiv ℝ φ x = 0)
    (hG₂ : MemLp (fderiv ℝ φ) 2 (volume.restrict (rampSlab h J)))
    (hMean : (∫ x in rampSlab h J, divergenceLp _ (hG₂.toLp (fderiv ℝ φ)) x) = 1) :
    ‖hp.toLp p‖ ≤ 18 *
      (B * (1 + ‖oneLp (rampSlab h J)‖ * ‖divergenceLp _ (hG₂.toLp (fderiv ℝ φ))‖) +
        ‖oneLp (rampSlab h J)‖ * ‖hG₂.toLp (fderiv ℝ φ)‖) *
      ‖strainLp _ (hA.toLp A)‖ := by
  have hTest := stress_identity_on_axialSlab hh hJ hJsub hWeak
    (weakDerivative_fderiv hφ) hφ₂ hD₂ hK hKJ hSupp
  refine pressure_norm_le_of_zeroTrace_and_meanLift hB hLift
    (fun _ hG => stress_identity_for_smoothTestGradients hh hJ hJsub hWeak hp hA hG) hMean ?_
  rw [slabStressPairing_eq_integral]
  refine (integral_congr_ae ?_).trans hTest
  filter_upwards [hp.coeFn_toLp, hA.coeFn_toLp, hG₂.coeFn_toLp] with x hp₀ hA₀ hG₀
  rw [hp₀, hA₀, hG₀]

end DropFormation.Manuscript.AppC.Lemma02SlabTraction

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DropFormation.Manuscript.AppC.Lemma02SlabTraction

open AppA.Lemma02ZeroTrace AppA.Lemma02WeakKorn
open Lemma02LpPressure Lemma02MeanLift Lemma02EnergyGeometry Lemma02RadiusSlab
open Lemma02RampCancellation Lemma02Stress Lemma02TubeDecay

private theorem memLp_of_supported_in_subslab {F : Type*} [NormedAddCommGroup F]
    {S Ω : Set Cartesian} (hS : MeasurableSet S) (hΩ : MeasurableSet Ω) (hSub : S ⊆ Ω)
    {f : Cartesian → F} (hf : MemLp f 2 (volume.restrict S))
    (hSupp : ∀ x ∈ Ω, x ∉ S → f x = 0) : MemLp f 2 (volume.restrict Ω) := by
  have hFi : MemLp (S.indicator f) 2 (volume.restrict Ω) := by
    apply (memLp_indicator_iff_restrict hS).2
    rw [Measure.restrict_restrict_of_subset hSub]
    exact hf
  apply hFi.ae_eq
  filter_upwards [ae_restrict_mem hΩ] with x hx
  by_cases hxS : x ∈ S
  · exact indicator_of_mem hxS _
  · rw [indicator_of_notMem hxS, hSupp x hx hxS]

private theorem norm_divergenceLp_le_three (Ω : Set Cartesian) (G : GradientLp Ω) :
    ‖divergenceLp Ω G‖ ≤ 3 * ‖G‖ := by
  rw [divergenceLp, sum_apply]
  calc
    _ ≤ ∑ j : Fin 3, ‖entryLp Ω j j G‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, ‖G‖ := Finset.sum_le_sum fun j _ => norm_entryLp_le Ω j j G
    _ = _ := by simp [nsmul_eq_mul]

/-- A common bound for the homogeneous pressure on the physical radius slabs. -/
theorem exists_uniform_pressure_bound_of_zeroTraceLift (B : ℝ) (hB : 0 ≤ B) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (h : ℝ → ℝ) (a b c : ℝ),
      ContDiff ℝ 1 h → (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
      (∀ z, |deriv h z| ≤ 1 / 40) →
      Ioo (c - h c) (c + h c) ⊆ Ioo a b →
      ∀ [IsFiniteMeasure (volume.restrict (radiusSlab h c))],
      HasZeroTraceDivergenceLift (radiusSlab h c) B →
      ∀ (p : Cartesian → ℝ) (A : Cartesian → Cartesian →L[ℝ] Cartesian),
      MemLp p 2 (volume.restrict (radiusSlab h c)) →
      MemLp A 2 (volume.restrict (radiusSlab h c)) →
      IntegrableOn (fun x => strainDensity (A x)) (radiusSlab h c) →
      EndSupportedWeakTraction (rampSlab h (Icc a b)) a b p A →
      (∫ x in radiusSlab h c, p x ^ 2) ≤ P * (∫ x in radiusSlab h c, strainDensity (A x)) := by
  obtain ⟨C, hC, hMeanLift⟩ := exists_uniform_meanLift
  obtain ⟨_, _, V, hV, hSBound⟩ := exists_uniform_radiusSlab_bounds
  let σ : ℝ := V.toReal ^ (1 / 2 : ℝ)
  let L := 18 * (B * (1 + σ * (3 * C)) + σ * C)
  have hσ : 0 ≤ σ := by dsimp only [σ]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨81 * L ^ 2, by positivity, ?_⟩
  intro h a b c hh hRadius hSlope hJsub hInst hLift p A hp hA hDensity hWeak
  let J := Ioo (c - h c) (c + h c)
  let S := radiusSlab h c
  let Ω := rampSlab h (Icc a b)
  let K := Icc (c - 1 / 8) (c + 1 / 8)
  let _ : IsFiniteMeasure (volume.restrict (rampSlab h J)) := hInst
  have hS : MeasurableSet S := measurableSet_rampSlab hh.continuous.measurable measurableSet_Ioo
  have hΩ : MeasurableSet Ω := measurableSet_rampSlab hh.continuous.measurable measurableSet_Icc
  have hSub : S ⊆ Ω := rampSlab_mono h (hJsub.trans Ioo_subset_Icc_self)
  have hKJ : K ⊆ J := by
    intro z hz
    exact ⟨by linarith only [hz.1, (hRadius c).1], by linarith only [hz.2, (hRadius c).1]⟩
  obtain ⟨ζ, hζ, hζSupp, hv, hG, hGrad, hMean⟩ := hMeanLift h c hh hRadius hSlope
  let φ := bumpLift h ζ
  have hφ : ContDiff ℝ 1 φ := contDiff_bumpLift hh (hζ.of_le (by simp))
    (fun z => by linarith only [(hRadius z).1])
  have hSupp (x : Cartesian) (hx : x 2 ∉ K) : φ x = 0 ∧ fderiv ℝ φ x = 0 :=
    bumpLift_endSupport (fun h => hx (hζSupp h))
  have hOutside (x : Cartesian) (hx : x ∈ Ω) (hxS : x ∉ S) : x 2 ∉ K :=
    fun hxK => hxS ⟨hKJ hxK, hx.2⟩
  have hv₂ := memLp_of_supported_in_subslab hS hΩ hSub hv fun x hx hxS => (hSupp x (hOutside x hx hxS)).1
  have hD₂ := memLp_of_supported_in_subslab hS hΩ hSub hG fun x hx hxS => (hSupp x (hOutside x hx hxS)).2
  have hP := pressure_norm_of_endSupported_traction hh.continuous.measurable hB measurableSet_Ioo
    hJsub hWeak hp hA hLift hφ hv₂ hD₂ (isCompact_Icc (a := c - 1 / 8) (b := c + 1 / 8))
    hKJ hSupp hG hMean
  have hVol := (hSBound h c ((hRadius c).2.trans (by norm_num)) (fun z _ => (hRadius z).2)).2
  have hOne : ‖oneLp S‖ ≤ σ := by
    have hLp : MemLp (fun _ : Cartesian => (1 : ℝ)) 2 (volume.restrict S) := memLp_const 1
    simpa only [oneLp, σ, mul_one] using norm_toLp_le_of_bound hLp hV
      (by simpa only [Measure.restrict_apply_univ] using hVol) zero_le_one
      (Eventually.of_forall fun _ => by simp)
  have hDiv : ‖divergenceLp S (hG.toLp (fderiv ℝ φ))‖ ≤ 3 * C :=
    (norm_divergenceLp_le_three S _).trans (mul_le_mul_of_nonneg_left hGrad (by norm_num))
  have hMeanTerm : ‖oneLp S‖ * ‖divergenceLp S (hG.toLp (fderiv ℝ φ))‖ ≤ σ * (3 * C) :=
    mul_le_mul hOne hDiv (norm_nonneg _) hσ
  have hVTerm : ‖oneLp S‖ * ‖hG.toLp (fderiv ℝ φ)‖ ≤ σ * C :=
    mul_le_mul hOne hGrad (norm_nonneg _) hσ
  have hCoeff := add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (le_rfl : (1 : ℝ) ≤ 1) hMeanTerm) hB) hVTerm
  have hP' : ‖hp.toLp p‖ ≤ L * ‖strainLp S (hA.toLp A)‖ :=
    hP.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCoeff (by norm_num)) (norm_nonneg _))
  have hSq : ‖hp.toLp p‖ ^ 2 ≤ L ^ 2 * ‖strainLp S (hA.toLp A)‖ ^ 2 := by
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hP'
  rw [sq_norm_toLp_eq_integral hp] at hSq
  simp only [Real.norm_eq_abs, sq_abs] at hSq
  calc
    _ ≤ L ^ 2 * ‖strainLp S (hA.toLp A)‖ ^ 2 := hSq
    _ ≤ L ^ 2 * (81 * ∫ x in S, strainDensity (A x)) :=
      mul_le_mul_of_nonneg_left (strainLp_sq_norm_le_strainEnergy S hA hDensity) (sq_nonneg _)
    _ = _ := by ring

end DropFormation.Manuscript.AppC.Lemma02SlabTraction
