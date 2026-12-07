import DropFormation.Definitions.Stokes
import DropFormation.Manuscript.AppA.Lemma02SlabSymmetry
import DropFormation.Manuscript.AppA.Lemma03LocalMollify
import DropFormation.Manuscript.AppB.Lemma01LateralMeasure
import DropFormation.Manuscript.AppB.Lemma01MeanSubtraction
import DropFormation.Manuscript.AppB.Lemma01MeanSubtractionH1
import DropFormation.Manuscript.AppB.Lemma01OrthogonalAction
import DropFormation.Manuscript.AppB.Lemma01PolarAverage
import DropFormation.Manuscript.AppB.Lemma01Statement
import DropFormation.Manuscript.AppB.Lemma01WeakSymmetry
import DropFormation.Manuscript.AppB.ScreenedOverlap
import DropFormation.Manuscript.AppB.ScreenedPressureSlab
import DropFormation.Manuscript.AppB.ScreenedStrain
import DropFormation.Manuscript.AppB.ScreenedTiling
import DropFormation.Manuscript.AppB.ScreenedTubeTiles
import DropFormation.Manuscript.AppB.ScreenedWeight
import DropFormation.Manuscript.AppB.ScreenedWeightIntegral
import DropFormation.Manuscript.AppC.Lemma02RampCancellation
import DropFormation.Manuscript.AppC.Lemma02Stress
import DropFormation.Manuscript.AppF.Lemma03WeakBalance
import DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm
import DropFormation.Manuscript.AppF.Lemma04ClosureBounds
import DropFormation.Manuscript.S02.Prop01
import DropFormation.Manuscript.S05.Prop01ComparisonField
import DropFormation.Manuscript.S05.Prop01ComparisonResiduals
import DropFormation.Manuscript.S05.Prop01Rate
import DropFormation.Manuscript.S05.Prop01ScreenedIdentity
import DropFormation.Manuscript.S05.Prop01SlabBounds
import DropFormation.Manuscript.S05.Prop01Statement
import DropFormation.Manuscript.S05.Prop01WeightedClosure
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Screened local strain energy estimate for Proposition 5.1

Combines the global screened energy identity of `Prop01ScreenedIdentity`, the
variable-radius tiling and absorption lemmas of Appendix B (`ScreenedTiling`,
`ScreenedStrain`, `ScreenedWeightIntegral`), the uniform unit-slab Korn/pressure/trace
bounds (`Prop01SlabBounds`, `Prop01Rate`), and the global pointwise residual bounds
(`Prop01ComparisonResiduals`) to bound the local comparison-difference strain energy
on any radius-length slab in terms of `μ ^ (-1) * screenedJetSup ^ 2`.
-/

namespace DropFormation.Manuscript.S05.Prop01ScreenedEnergy

open Bornology ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace Interval Pointwise Topology

open DropFormation.Manuscript.AppA.Lemma02SlabSymmetry (SlabSymmetric)
open DropFormation.Manuscript.AppA.Lemma03LocalMollify (WeakDerivative)
open DropFormation.Manuscript.AppA.Lemma05Statement (l2Norm)
open DropFormation.Manuscript.AppB.Lemma01LateralMeasure
  (lateralAxialMeasure lateralMeasure)
open DropFormation.Manuscript.AppB.Lemma01MeanSubtraction
  (integral_axialComponent_subtractSlabAxialMean slabAxialMean subtractSlabAxialMean
    unitSlab_volume_pos_lt_top)
open DropFormation.Manuscript.AppB.Lemma01OrthogonalAction (angleHaar)
open DropFormation.Manuscript.AppB.Lemma01PolarAverage (wallPoint wallPoint_eq)
open DropFormation.Manuscript.AppB.Lemma01Statement (EndSupportedTest)
open DropFormation.Manuscript.AppB.Lemma01WeakSymmetry
  (SlabWeakIdentity lateralAreaDensity lateralPairing)
open DropFormation.Manuscript.AppB.ScreenedPressureSlab
  (isBounded_unitSlab isOpen_unitSlab transversePart unitSlab)
open DropFormation.Manuscript.AppB.ScreenedStrain
  (hasSum_innerSlab_weak_contributions strainEnergy_le_of_radius_tiling tileWeight)
open DropFormation.Manuscript.AppB.ScreenedTiling
  (RadiusTiling doubledSlab doubledTile exists_periodic_tiling_of_deriv innerSlab innerTile
    measurableSet_doubledSlab measurableSet_innerSlab radius_lipschitz_of_deriv)
open DropFormation.Manuscript.AppB.ScreenedWeakBalance (rampSlab_liftCircle)
open DropFormation.Manuscript.AppB.ScreenedWeight
  (abs_deriv_screeningWeight local_strainEnergy_le screeningWeight)
open DropFormation.Manuscript.AppC.Lemma02RampCancellation
  (ae_axial_ne measurableSet_rampSlab rampSlab setIntegral_rampSlab_eq_iterated)
open DropFormation.Manuscript.AppC.Lemma02Stress
  (frobeniusPairing gradientDensity strainDensity strainDensity_nonneg)
open DropFormation.Manuscript.AppF.Lemma03WeakBalance
  (frameRadius frameVelocity framePressure frame_axialForce_eq frame_classicalStokes
    globalWallMeasure liftCircle_frameRadius liftField_frameVelocity)
open DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm
  (frame_distance naturalDistance radiusFrame)
open DropFormation.Manuscript.AppF.Lemma04ClosureBounds (screenedJetSup)
open DropFormation.Manuscript.S05.Prop01ComparisonField
  (comparisonBodyForce comparisonPressure comparisonVelocity comparisonWallTraction
    comparisonVelocity_rotation comparisonVelocity_swirlFree
    contDiff_comparisonPressure contDiff_comparisonVelocity continuous_comparisonBodyForce
    continuous_comparisonWallTraction rSq)
open DropFormation.Manuscript.S05.Prop01ComparisonResiduals
  (exists_comparison_global_pointwise_bounds scaleProfile)
open DropFormation.Manuscript.S05.Prop01JetIdentities (forceRatio jet)
open DropFormation.Manuscript.S05.Prop01JetScale (abs_jet_le jetScale jetScale_nonneg)
open DropFormation.Manuscript.S05.Prop01Rate
  (le_absorption_of_le_μC localWeakConstant μC μC_le_inv400 μC_pos unitSlabKornConstant
    unitSlabKornConstant_pos unitSlabKornConstant_spec unitSlabPressureConstant
    unitSlabPressureConstant_pos unitSlabPressureConstant_spec)
open DropFormation.Manuscript.S05.Prop01ScreenedIdentity
  (comparisonDiffScreenedEnergyIdentity comparisonDiffSliceAxialResidualEqZero
    comparisonDiffWeakCompact comparisonSliceMomentumSubTractionEqZero
    comparisonWallTraction_wall_axial_eq continuous_stress_one eAxial
    mem_liftedClosedTube_iff_transverse mem_liftedTube_iff)
open DropFormation.Manuscript.S05.Prop01SlabBounds
  (norm_strain_sq_le_strainDensity unitSlab_lateral_trace_le)
open DropFormation.Manuscript.S05.Prop01Statement (stokesTension)

noncomputable section

private def realAdjointCLM : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
  LinearMap.mkContinuous
    { toFun := ContinuousLinearMap.adjoint
      map_add' := fun A B => by
        apply ContinuousLinearMap.ext
        intro v
        apply ext_inner_left ℝ
        intro u
        rw [ContinuousLinearMap.adjoint_inner_right, add_apply, add_apply,
          inner_add_left, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
          ContinuousLinearMap.adjoint_inner_right]
      map_smul' := fun c A => by
        apply ContinuousLinearMap.ext
        intro v
        apply ext_inner_left ℝ
        intro u
        rw [ContinuousLinearMap.adjoint_inner_right, smul_apply, smul_apply,
          RingHom.id_apply, real_inner_smul_left, real_inner_smul_right,
          ContinuousLinearMap.adjoint_inner_right] }
    1
    fun A => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v => ?_
      by_cases hv : A.adjoint v = 0
      · change ‖A.adjoint v‖ ≤ ‖A‖ * ‖v‖; rw [hv, norm_zero]; positivity
      have hSq : ‖A.adjoint v‖ ^ 2 ≤ (‖A‖ * ‖v‖) * ‖A.adjoint v‖ := by
        calc
          ‖A.adjoint v‖ ^ 2 = ⟪A.adjoint v, A.adjoint v⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
          _ = ⟪A (A.adjoint v), v⟫_ℝ := ContinuousLinearMap.adjoint_inner_right A (A.adjoint v) v
          _ = ⟪v, A (A.adjoint v)⟫_ℝ := real_inner_comm _ _
          _ ≤ ‖v‖ * ‖A (A.adjoint v)‖ := real_inner_le_norm _ _
          _ ≤ ‖v‖ * (‖A‖ * ‖A.adjoint v‖) := by gcongr; exact A.le_opNorm _
          _ = (‖A‖ * ‖v‖) * ‖A.adjoint v‖ := by ring
      exact le_of_mul_le_mul_right (by simpa [sq] using hSq) (norm_pos_iff.mpr hv)

/-! ### Elementary Cauchy-Schwarz, affine scaling, and local weak-derivative helpers -/

private theorem integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {f g : Ω → ℝ}
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (hfM : AEStronglyMeasurable f ν) (hgM : AEStronglyMeasurable g ν)
    (hf2 : Integrable (fun x => f x ^ 2) ν) (hg2 : Integrable (fun x => g x ^ 2) ν) :
    Integrable (fun x => f x * g x) ν ∧
      (∫ x, f x * g x ∂ν) ≤ √(∫ x, f x ^ 2 ∂ν) * √(∫ x, g x ^ 2 ∂ν) := by
  have hIntProd : Integrable (fun x => f x * g x) ν := by
    refine Integrable.mono' (hf2.add hg2) (hfM.mul hgM) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf₀ x) (hg₀ x))]
    change f x * g x ≤ f x ^ 2 + g x ^ 2
    nlinarith [sq_nonneg (f x - g x)]
  refine ⟨hIntProd, ?_⟩
  let A := √(∫ x, f x ^ 2 ∂ν)
  let B := √(∫ x, g x ^ 2 ∂ν)
  have hIf0 : 0 ≤ ∫ x, f x ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg (f x)
  have hIg0 : 0 ≤ ∫ x, g x ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg (g x)
  by_cases hA : A = 0
  · have hSq0 : ∫ x, f x ^ 2 ∂ν = 0 := by
      have := congrArg (· ^ 2) hA
      simpa only [A, Real.sq_sqrt hIf0, zero_pow two_ne_zero] using this
    have hAe0 : (fun x => f x ^ 2) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f x)) hf2).mp hSq0
    have hFAe0 : f =ᵐ[ν] 0 := hAe0.mono fun x hx => sq_eq_zero_iff.mp hx
    have hProd0 : (fun x => f x * g x) =ᵐ[ν] fun _ => 0 := hFAe0.mono fun x hx => by simp [hx]
    change (∫ x, f x * g x ∂ν) ≤ A * B
    rw [integral_congr_ae hProd0, integral_zero, hA, zero_mul]
  · by_cases hB : B = 0
    · have hSq0 : ∫ x, g x ^ 2 ∂ν = 0 := by
        have := congrArg (· ^ 2) hB
        simpa only [B, Real.sq_sqrt hIg0, zero_pow two_ne_zero] using this
      have hAe0 : (fun x => g x ^ 2) =ᵐ[ν] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (g x)) hg2).mp hSq0
      have hGAe0 : g =ᵐ[ν] 0 := hAe0.mono fun x hx => sq_eq_zero_iff.mp hx
      have hProd0 : (fun x => f x * g x) =ᵐ[ν] fun _ => 0 := hGAe0.mono fun x hx => by simp [hx]
      change (∫ x, f x * g x ∂ν) ≤ A * B
      rw [integral_congr_ae hProd0, integral_zero, hB, mul_zero]
    · have hApos : 0 < A := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA)
      have hBpos : 0 < B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hB)
      have hABpos : 0 < A * B := mul_pos hApos hBpos
      have hPt : ∀ x, (2 / (A * B)) * (f x * g x) ≤ f x ^ 2 / A ^ 2 + g x ^ 2 / B ^ 2 := fun x => by
        have hsq : 0 ≤ (f x / A - g x / B) ^ 2 := sq_nonneg _
        have hEq1 : (f x / A - g x / B) ^ 2 =
            f x ^ 2 / A ^ 2 + g x ^ 2 / B ^ 2 - (2 / (A * B)) * (f x * g x) := by
          field_simp [hApos.ne', hBpos.ne']
          ring
        linarith [hsq, hEq1]
      have hInt : ∫ x, (2 / (A * B)) * (f x * g x) ∂ν ≤
          ∫ x, (f x ^ 2 / A ^ 2 + g x ^ 2 / B ^ 2) ∂ν :=
        integral_mono (hIntProd.const_mul _) ((hf2.div_const _).add (hg2.div_const _)) hPt
      rw [integral_const_mul, integral_add (hf2.div_const _) (hg2.div_const _),
        integral_div, integral_div] at hInt
      have hA2 : (∫ x, f x ^ 2 ∂ν) / A ^ 2 = 1 := by
        dsimp only [A]
        rw [Real.sq_sqrt hIf0, div_self (fun h0 => hA (by simp [A, h0]))]
      have hB2 : (∫ x, g x ^ 2 ∂ν) / B ^ 2 = 1 := by
        dsimp only [B]
        rw [Real.sq_sqrt hIg0, div_self (fun h0 => hB (by simp [B, h0]))]
      rw [hA2, hB2] at hInt
      have hMul := mul_le_mul_of_nonneg_left hInt (div_nonneg hABpos.le (by positivity : (0 : ℝ) ≤ 2))
      have hCancel : (A * B / 2) * (2 / (A * B) * ∫ x, f x * g x ∂ν) = ∫ x, f x * g x ∂ν := by
        field_simp [hABpos.ne']
      rw [hCancel] at hMul
      linarith

def affineMap (R c : ℝ) (y : Cartesian) : Cartesian := R • y + c • eAxial

private def affineEquiv (R : ℝ) (hR : R ≠ 0) (c : ℝ) : Cartesian ≃ᵐ Cartesian :=
  ((Homeomorph.smulOfNeZero R hR).trans (Homeomorph.addRight (c • eAxial))).toMeasurableEquiv

private theorem measurePreserving_affineEquiv {R : ℝ} (hR : 0 < R) (c : ℝ) :
    MeasurePreserving (affineEquiv R hR.ne' c) (ENNReal.ofReal (R ^ 3) • volume) volume := by
  have hS : Measure.map (fun y : Cartesian => R • y) volume =
      ENNReal.ofReal (R⁻¹ ^ 3) • volume := by
    refine Measure.ext fun s hs => ?_
    have hPre : (fun y : Cartesian => R • y) ⁻¹' s = R⁻¹ • s := by
      ext y
      rw [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hR.ne'), inv_inv]
    rw [Measure.map_apply (continuous_const_smul R).measurable hs, hPre, Measure.addHaar_smul,
      finrank_euclideanSpace_fin, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hR.le) 3)]
    rfl
  have hMapVol : Measure.map (affineEquiv R hR.ne' c) volume =
      ENNReal.ofReal (R⁻¹ ^ 3) • volume := by
    have hComp : (affineEquiv R hR.ne' c : Cartesian → Cartesian) =
        (fun x => x + c • eAxial) ∘ (fun y => R • y) := rfl
    rw [hComp, ← Measure.map_map (continuous_add_const (c • eAxial)).measurable
      (continuous_const_smul R).measurable, hS, Measure.map_smul,
      (measurePreserving_add_right (volume : Measure Cartesian) (c • eAxial)).map_eq]
  refine ⟨(affineEquiv R hR.ne' c).measurable, ?_⟩
  rw [Measure.map_smul, hMapVol, smul_smul, ← ENNReal.ofReal_mul (pow_nonneg hR.le 3),
    show R ^ 3 * (R⁻¹ ^ 3) = 1 by field_simp [hR.ne'], ENNReal.ofReal_one, one_smul]

private theorem setIntegral_affineMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : ℝ} (hR : 0 < R) (c : ℝ) (s : Set Cartesian) (f : Cartesian → F) :
    (IntegrableOn f s ↔ IntegrableOn (fun y => f (affineMap R c y)) (affineMap R c ⁻¹' s)) ∧
      (∫ x in s, f x) = R ^ 3 • ∫ y in affineMap R c ⁻¹' s, f (affineMap R c y) := by
  let e := affineEquiv R hR.ne' c
  have hMP := measurePreserving_affineEquiv hR c
  have hEmb := e.measurableEmbedding
  have hPre : e ⁻¹' s = affineMap R c ⁻¹' s := rfl
  have hInt : IntegrableOn f s ↔
      IntegrableOn (fun y => f (affineMap R c y)) (affineMap R c ⁻¹' s) := by
    have h1 := hMP.integrableOn_comp_preimage hEmb (f := f) (s := s)
    rw [hPre] at h1
    refine h1.symm.trans ?_
    change IntegrableOn (fun y => f (affineMap R c y)) (affineMap R c ⁻¹' s)
        (ENNReal.ofReal (R ^ 3) • volume) ↔ _
    rw [IntegrableOn, IntegrableOn, Measure.restrict_smul]
    exact integrable_smul_measure (ENNReal.ofReal_pos.mpr (pow_pos hR 3)).ne' ENNReal.ofReal_ne_top
  have hVal : (∫ x in s, f x) = R ^ 3 • ∫ y in affineMap R c ⁻¹' s, f (affineMap R c y) := by
    have h1 := hMP.setIntegral_preimage_emb hEmb f s
    rw [hPre] at h1
    rw [← h1]
    change ∫ y in affineMap R c ⁻¹' s, f (affineMap R c y) ∂(ENNReal.ofReal (R ^ 3) • volume) = _
    rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hR.le 3)]
  exact ⟨hInt, hVal⟩

private def realAffineEquiv (R : ℝ) (hR : R ≠ 0) (c : ℝ) : ℝ ≃ᵐ ℝ :=
  ((Homeomorph.smulOfNeZero R hR).trans (Homeomorph.addRight c)).toMeasurableEquiv

private theorem measurePreserving_realAffineEquiv {R : ℝ} (hR : 0 < R) (c : ℝ) :
    MeasurePreserving (realAffineEquiv R hR.ne' c) (ENNReal.ofReal R • volume) volume := by
  have hS : Measure.map (fun s : ℝ => R * s) volume = ENNReal.ofReal R⁻¹ • volume := by
    refine Measure.ext fun s hs => ?_
    have hPre : (fun t : ℝ => R * t) ⁻¹' s = R⁻¹ • s := by
      ext t
      rw [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hR.ne'), inv_inv,
        smul_eq_mul]
    rw [Measure.map_apply (continuous_const_mul R).measurable hs, hPre, Measure.addHaar_smul,
      Module.finrank_self ℝ, pow_one, abs_of_nonneg (inv_nonneg.mpr hR.le)]
    rfl
  have hMapVol : Measure.map (realAffineEquiv R hR.ne' c) volume = ENNReal.ofReal R⁻¹ • volume := by
    have hComp : (realAffineEquiv R hR.ne' c : ℝ → ℝ) = (fun x => x + c) ∘ (fun t => R * t) := by
      ext t; simp [realAffineEquiv, smul_eq_mul]
    rw [hComp, ← Measure.map_map (continuous_add_const c).measurable (continuous_const_mul R).measurable,
      hS, Measure.map_smul, (measurePreserving_add_right (volume : Measure ℝ) c).map_eq]
  refine ⟨(realAffineEquiv R hR.ne' c).measurable, ?_⟩
  rw [Measure.map_smul, hMapVol, smul_smul, ← ENNReal.ofReal_mul hR.le, mul_inv_cancel₀ hR.ne',
    ENNReal.ofReal_one, one_smul]

private theorem setIntegral_realAffine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : ℝ} (hR : 0 < R) (c : ℝ) (s : Set ℝ) (f : ℝ → F) :
    (∫ z in s, f z) = R • ∫ t in (fun t => c + R * t) ⁻¹' s, f (c + R * t) := by
  let e := realAffineEquiv R hR.ne' c
  have hMP := measurePreserving_realAffineEquiv hR c
  have hAffEq : ∀ t : ℝ, e t = c + R * t := fun t => by
    simp [e, realAffineEquiv, smul_eq_mul, add_comm]
  have h1 := hMP.setIntegral_preimage_emb e.measurableEmbedding f s
  have hPre : e ⁻¹' s = (fun t => c + R * t) ⁻¹' s := by
    ext t; simp [hAffEq t]
  rw [hPre] at h1
  rw [← h1]
  change ∫ t in (fun t => c + R * t) ⁻¹' s, f (e t) ∂(ENNReal.ofReal R • volume) = _
  simp_rw [hAffEq]
  rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hR.le]

private theorem transverse_ball_volume_real (r : ℝ) (hr : 0 ≤ r) :
    volume.real (Metric.ball (0 : Transverse) r) = r ^ 2 * volume.real (Metric.ball (0 : Transverse) 1) := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hBall : Metric.ball (0 : Transverse) r = r • Metric.ball (0 : Transverse) 1 := by
      ext y
      simp only [Metric.mem_ball, dist_zero_right, Set.mem_smul_set_iff_inv_smul_mem₀ hr0,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr)]
      constructor
      · intro h; rw [inv_mul_lt_iff₀ hrp]; simpa using h
      · intro h; rw [inv_mul_lt_iff₀ hrp] at h; simpa using h
    rw [hBall, measureReal_def, Measure.addHaar_smul, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (pow_nonneg hr 2)]
    rfl

private theorem weakDerivative_of_contDiffOn {U : Set Cartesian} (hU : IsOpen U)
    {w : Cartesian → Cartesian} (hw : ContDiffOn ℝ 1 w U) :
    WeakDerivative volume U w (fderiv ℝ w) := by
  intro e ψ hψ hψc hψU
  classical
  obtain ⟨R₀, hR₀⟩ := hψc.isBounded.subset_ball (0 : Cartesian)
  let R := max R₀ 1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let χ : ContDiffBump (0 : Cartesian) := ⟨R + 1, R + 2, by positivity, by linarith⟩
  have hSubBall : tsupport ψ ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
  let g : Cartesian → Cartesian := fun y => ψ y • w y
  have hDiffG : ∀ y, HasFDerivAt g
      (ψ y • fderiv ℝ w y + (fderiv ℝ ψ y).smulRight (w y)) y := fun y => by
    by_cases hyU : y ∈ U
    · have hwD : HasFDerivAt w (fderiv ℝ w y) y :=
        ((hw.differentiableOn one_ne_zero y hyU).differentiableAt (hU.mem_nhds hyU)).hasFDerivAt
      have hψD : HasFDerivAt ψ (fderiv ℝ ψ y) y :=
        (hψ.differentiable (by simp) y).hasFDerivAt
      exact hψD.smul hwD
    · have hyNot : y ∉ tsupport ψ := fun hm => hyU (hψU hm)
      have hOpenNot : (tsupport ψ)ᶜ ∈ 𝓝 y :=
        (isOpen_compl_iff.mpr (isClosed_tsupport (f := ψ))).mem_nhds hyNot
      have hZero : g =ᶠ[𝓝 y] fun _ => (0 : Cartesian) := by
        filter_upwards [hOpenNot] with z hz
        simp [g, image_eq_zero_of_notMem_tsupport hz]
      have hfdψ0 : fderiv ℝ ψ y = 0 := fderiv_of_notMem_tsupport ℝ hyNot
      have hψ0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hyNot
      have hZeroD : ψ y • fderiv ℝ w y + (fderiv ℝ ψ y).smulRight (w y) = 0 := by
        ext v; simp [hfdψ0, hψ0]
      rw [hZeroD]
      exact (hasFDerivAt_const (0 : Cartesian) y).congr_of_eventuallyEq hZero
  have hgCont : Continuous g := continuous_iff_continuousAt.mpr fun y => (hDiffG y).continuousAt
  have hgSupp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact hψc.isCompact fun y hy => by
      by_contra hnot
      exact hy (by simp [g, image_eq_zero_of_notMem_tsupport hnot])
  have hgDCont : Continuous (fun y => fderiv ℝ g y e) := by
    have hg1 : ContDiffOn ℝ 1 g univ := by
      rw [show (univ : Set Cartesian) = U ∪ (tsupport ψ)ᶜ by ext y; simp; tauto]
      refine ContDiffOn.union_of_isOpen ((hψ.of_le (by simp)).contDiffOn.smul hw) ?_ hU
        (isOpen_compl_iff.mpr (isClosed_tsupport (f := ψ)))
      refine (contDiffOn_const (c := (0 : Cartesian))).congr fun y hy => ?_
      simp [g, image_eq_zero_of_notMem_tsupport hy]
    exact ((contDiffOn_univ.mp hg1).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hχCont : Continuous (fun y => (χ y : ℝ)) := χ.continuous
  have hχDCont : Continuous (fun y => fderiv ℝ (χ : Cartesian → ℝ) y e) :=
    ((χ.contDiff : ContDiff ℝ 1 (χ : Cartesian → ℝ)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const
  have hLeft : Integrable (fun y => fderiv ℝ (χ : Cartesian → ℝ) y e • g y) volume :=
    (hχDCont.smul hgCont).integrable_of_hasCompactSupport hgSupp.smul_left
  have hRight : Integrable (fun y => (χ y : ℝ) • fderiv ℝ g y e) volume :=
    (hχCont.smul hgDCont).integrable_of_hasCompactSupport (hgSupp.fderiv_apply ℝ e).smul_left
  have hVal : Integrable (fun y => (χ y : ℝ) • g y) volume :=
    (hχCont.smul hgCont).integrable_of_hasCompactSupport hgSupp.smul_left
  have hIBP := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hLeft hRight hVal
    (fun y _ => (χ.contDiff.differentiable one_ne_zero y))
    (fun y _ => (hDiffG y).differentiableAt)
  have hLeftZero : ∀ y, fderiv ℝ (χ : Cartesian → ℝ) y e • g y = 0 := fun y => by
    by_cases hy : y ∈ tsupport ψ
    · have hEv : (χ : Cartesian → ℝ) =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
        have hOpen : IsOpen (Metric.ball (0 : Cartesian) (R + 1 / 2)) := Metric.isOpen_ball
        have hIn : y ∈ Metric.ball (0 : Cartesian) (R + 1 / 2) := by
          have := Metric.mem_closedBall.mp (hSubBall hy)
          rw [Metric.mem_ball]; linarith
        filter_upwards [hOpen.mem_nhds hIn] with z hz
        exact χ.one_of_mem_closedBall (Metric.mem_closedBall.mpr (by
          rw [Metric.mem_ball] at hz; dsimp [χ]; linarith))
      rw [hEv.fderiv_eq, (hasFDerivAt_const (1 : ℝ) y).fderiv]; simp
    · simp [g, image_eq_zero_of_notMem_tsupport hy]
  have hRightEq : ∀ y, (χ y : ℝ) • fderiv ℝ g y e =
      if y ∈ U then fderiv ℝ ψ y e • w y + ψ y • fderiv ℝ w y e else 0 := fun y => by
    by_cases hy : y ∈ tsupport ψ
    · have hχ1 : (χ y : ℝ) = 1 := χ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall
        (by dsimp [χ]; linarith) (hSubBall hy))
      have hyU : y ∈ U := hψU hy
      simp only [hyU, ↓reduceIte, hχ1, one_smul, (hDiffG y).fderiv,
        add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, add_comm]
    · have hEv : g =ᶠ[𝓝 y] fun _ => (0 : Cartesian) := by
        filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport (f := ψ))).mem_nhds hy] with z hz
        simp [g, image_eq_zero_of_notMem_tsupport hz]
      rw [hEv.fderiv_eq, (hasFDerivAt_const (0 : Cartesian) y).fderiv]
      simp only [zero_apply, smul_zero]
      split_ifs
      · simp [fderiv_of_notMem_tsupport ℝ hy, image_eq_zero_of_notMem_tsupport hy]
      · rfl
  have hEq0 : (∫ y in U, (fderiv ℝ ψ y e • w y + ψ y • fderiv ℝ w y e)) = 0 := by
    rw [← integral_indicator hU.measurableSet]
    have hFun : (U.indicator fun y => fderiv ℝ ψ y e • w y + ψ y • fderiv ℝ w y e) =
        fun y => (χ y : ℝ) • fderiv ℝ g y e := by
      funext y; rw [hRightEq y]; by_cases hyU : y ∈ U <;> simp [hyU]
    rw [hFun]
    dsimp only
    simp_rw [hLeftZero, integral_zero, neg_zero] at hIBP
    exact hIBP
  have hInt1 : IntegrableOn (fun y => fderiv ℝ ψ y e • w y) U := by
    have h1 : Integrable (U.indicator fun y => fderiv ℝ ψ y e • w y) := by
      have hSupp1 : HasCompactSupport (U.indicator fun y => fderiv ℝ ψ y e • w y) :=
        HasCompactSupport.of_support_subset_isCompact hψc.isCompact fun y hy => by
          by_contra hnot
          have h0 : fderiv ℝ ψ y = 0 := fderiv_of_notMem_tsupport ℝ hnot
          apply hy
          by_cases hyU : y ∈ U <;> simp [hyU, h0]
      have hCont1 : Continuous (U.indicator fun y => fderiv ℝ ψ y e • w y) := by
        refine continuous_iff_continuousAt.mpr fun y => ?_
        by_cases hy : y ∈ tsupport ψ
        · have hyU : y ∈ U := hψU hy
          have hC : ContinuousOn (fun z => fderiv ℝ ψ z e • w z) U :=
            ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.smul
              hw.continuousOn
          exact ((hC y hyU).continuousAt (hU.mem_nhds hyU)).congr
            (eventually_of_mem (hU.mem_nhds hyU) fun z hz =>
              (Set.indicator_of_mem hz fun y => fderiv ℝ ψ y e • w y).symm)
        · have hEv : (U.indicator fun z => fderiv ℝ ψ z e • w z) =ᶠ[𝓝 y] fun _ => (0 : Cartesian) := by
            filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport (f := ψ))).mem_nhds hy] with z hz
            have hz0 : fderiv ℝ ψ z = 0 := fderiv_of_notMem_tsupport ℝ hz
            rw [Set.indicator_apply]
            split_ifs <;> simp [hz0]
          exact continuousAt_const.congr hEv.symm
      exact hCont1.integrable_of_hasCompactSupport hSupp1
    exact (integrable_indicator_iff hU.measurableSet).mp h1
  have hInt2 : IntegrableOn (fun y => ψ y • fderiv ℝ w y e) U := by
    have h2 : Integrable (U.indicator fun y => ψ y • fderiv ℝ w y e) := by
      have hSupp2 : HasCompactSupport (U.indicator fun y => ψ y • fderiv ℝ w y e) :=
        HasCompactSupport.of_support_subset_isCompact hψc.isCompact fun y hy => by
          by_contra hnot
          have h0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hnot
          apply hy
          by_cases hyU : y ∈ U <;> simp [hyU, h0]
      have hCont2 : Continuous (U.indicator fun y => ψ y • fderiv ℝ w y e) := by
        refine continuous_iff_continuousAt.mpr fun y => ?_
        by_cases hy : y ∈ tsupport ψ
        · have hyU : y ∈ U := hψU hy
          have hwD : ContinuousOn (fderiv ℝ w) U := by
            have hCl := hw.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl
            exact hCl.congr fun z hz => (fderivWithin_of_isOpen hU hz).symm
          have hC : ContinuousOn (fun z => ψ z • fderiv ℝ w z e) U :=
            hψ.continuous.continuousOn.smul (hwD.clm_apply continuousOn_const)
          exact ((hC y hyU).continuousAt (hU.mem_nhds hyU)).congr
            (eventually_of_mem (hU.mem_nhds hyU) fun z hz =>
              (Set.indicator_of_mem hz fun y => ψ y • fderiv ℝ w y e).symm)
        · have hEv : (U.indicator fun z => ψ z • fderiv ℝ w z e) =ᶠ[𝓝 y] fun _ => (0 : Cartesian) := by
            filter_upwards [(isOpen_compl_iff.mpr (isClosed_tsupport (f := ψ))).mem_nhds hy] with z hz
            have hz0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
            rw [Set.indicator_apply]
            split_ifs <;> simp [hz0]
          exact continuousAt_const.congr hEv.symm
      exact hCont2.integrable_of_hasCompactSupport hSupp2
    exact (integrable_indicator_iff hU.measurableSet).mp h2
  rw [integral_add hInt1 hInt2] at hEq0
  exact eq_neg_of_add_eq_zero_left hEq0

/-! ### Jet bounds and rescaled doubled-tile profile geometry -/

theorem deriv_abs_le_of_jetScale_le {ν δ₀ : ℝ} (hν : 4 < ν)
    {h : ℝ → ℝ} (_hh : ContDiff ℝ 6 h) (hJet : ∀ z, jetScale ν 6 (fun k => jet h k z) ≤ δ₀)
    (z : ℝ) : |deriv h z| ≤ δ₀ := by
  have h1 := abs_jet_le (ν := ν) (a := fun k => jet h k z) (k := 6) (j := 1)
    (by linarith) le_rfl (by decide)
  have hMin : min ((1 : ℕ) : ℝ) ν = 1 := by
    rw [Nat.cast_one, min_eq_left (by linarith)]
  have hJ1 : jet h 1 z = deriv h z := by
    simp [jet, iteratedDeriv_one]
  rw [hJ1, hMin, Real.rpow_one] at h1
  exact h1.trans (hJet z)

theorem jet2_abs_le_of_jetScale_le {ν δ₀ : ℝ} (hν : 4 < ν) (hδ₀ : 0 ≤ δ₀)
    {h : ℝ → ℝ} (_hh : ContDiff ℝ 6 h) (hJet : ∀ z, jetScale ν 6 (fun k => jet h k z) ≤ δ₀)
    (z : ℝ) : |h z * deriv (deriv h) z| ≤ δ₀ ^ 2 := by
  have h2 := abs_jet_le (ν := ν) (a := fun k => jet h k z) (k := 6) (j := 2)
    (by linarith) (by decide) (by decide)
  have hMin : min ((2 : ℕ) : ℝ) ν = 2 := by
    rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, min_eq_left (by linarith)]
  have hJ2 : jet h 2 z = h z * deriv (deriv h) z := by
    simp [jet, iteratedDeriv_succ]
  rw [hJ2, hMin, Real.rpow_two] at h2
  exact h2.trans (sq_le_sq₀ (jetScale_nonneg _ _ _) hδ₀ |>.mpr (hJet z))

private theorem continuous_jetScale {ν : ℝ} (hν : 4 < ν) {hl : ℝ → ℝ} (hh : ContDiff ℝ 6 hl) :
    Continuous (fun z => jetScale ν 6 (fun k => jet hl k z)) := by
  unfold jetScale
  let gfn : ℕ → ℝ → NNReal := fun k z => Real.toNNReal (|jet hl k z| ^ (1 / min (k : ℝ) ν))
  have hg : ∀ k ∈ Finset.Icc 1 6, Continuous (gfn k) := fun k hk => by
    have hk6 : k ≤ 6 := (Finset.mem_Icc.mp hk).2
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hJetC : Continuous (fun z => jet hl k z) := by
      unfold jet
      exact (hh.continuous.pow _).mul (hh.continuous_iteratedDeriv k (by exact_mod_cast hk6))
    exact continuous_real_toNNReal.comp
      (hJetC.abs.rpow_const fun _ => Or.inr (one_div_nonneg.mpr (le_min (by linarith) (by linarith))))
  have hSup : ∀ s : Finset ℕ, (∀ k ∈ s, k ∈ Finset.Icc 1 6) →
      Continuous (fun z => s.sup fun k => gfn k z) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sup_empty]
      exact continuous_const
    | @insert a s _ ih =>
      have hIns : (fun z => (insert a s).sup fun k => gfn k z) =
          fun z => max (gfn a z) (s.sup fun k => gfn k z) := by
        funext z; exact Finset.sup_insert
      rw [hIns]
      exact (hg a (hs a (Finset.mem_insert_self a s))).max
        (ih fun k hk => hs k (Finset.mem_insert_of_mem hk))
  exact NNReal.continuous_coe.comp (hSup (Finset.Icc 1 6) fun _ hk => hk)

theorem frame_jet_of_contDiff {h : ℝ → ℝ} {Z ρ : ℝ} (hh : ContDiff ℝ 6 h)
    (hρ : 0 < ρ) {j : ℕ} (hj : 1 ≤ j) (hj6 : j ≤ 6) (x : ℝ) :
    jet (radiusFrame h Z ρ) j x = jet h j (Z + ρ * x) := by
  have hhj : ContDiff ℝ j h := hh.of_le (by exact_mod_cast hj6)
  have hhshift : ContDiff ℝ j (fun z => h (Z + z)) :=
    hhj.comp (contDiff_const.add contDiff_id)
  have hscale :
      iteratedDeriv j (radiusFrame h Z ρ) x =
        ρ ^ (j - 1) * iteratedDeriv j h (Z + ρ * x) := by
    unfold radiusFrame
    rw [iteratedDeriv_div_const]
    have heq := congrFun (iteratedDeriv_comp_const_mul hhshift ρ) x
    change iteratedDeriv j (fun t => h (Z + ρ * t)) x =
      ρ ^ j * iteratedDeriv j (fun t => h (Z + t)) (ρ * x) at heq
    rw [heq, iteratedDeriv_comp_const_add]
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    change ρ ^ (k + 1) * iteratedDeriv (k + 1) h (Z + ρ * x) / ρ =
      ρ ^ k * iteratedDeriv (k + 1) h (Z + ρ * x)
    rw [pow_succ, mul_right_comm (ρ ^ k) ρ, mul_div_cancel_right₀ _ hρ.ne']
  unfold jet
  rw [hscale]
  unfold radiusFrame
  rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hρ.ne')]

private theorem doubledTile_profile_bounds {hl : ℝ → ℝ} {δ₀ : ℝ}
    (hh : ContDiff ℝ 2 hl) (hpos : ∀ z, 0 < hl z) (hδ₀ : 0 ≤ δ₀) (hδ₁ : δ₀ ≤ 1 / 100)
    (hSlope : ∀ z, |deriv hl z| ≤ δ₀) (hJet2 : ∀ z, |hl z * deriv (deriv hl) z| ≤ δ₀ ^ 2)
    (c : ℝ) :
    let R := hl c
    let b := radiusFrame hl c R
    ContDiff ℝ 2 b ∧ (∀ s, 0 < b s) ∧
      (∀ s ∈ Ioo (-1 : ℝ) 1, 9 / 10 ≤ b s ∧ b s ≤ 11 / 10) ∧
      (∀ s ∈ Ioo (-1 : ℝ) 1, |deriv b s| ≤ 1 / 20) ∧
      (∀ s ∈ Ioo (-1 : ℝ) 1, |deriv (deriv b) s| ≤ 1 / 20) := by
  intro R b
  have hR : 0 < R := hpos c
  have hLip := radius_lipschitz_of_deriv (hh.differentiable (by decide)) hSlope
  have hCd : ContDiff ℝ 2 b :=
    (hh.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const R
  have hPos : ∀ s, 0 < b s := fun s => div_pos (hpos _) hR
  have hBand : ∀ s ∈ Ioo (-1 : ℝ) 1, 9 / 10 ≤ b s ∧ b s ≤ 11 / 10 := fun s hs => by
    have hDiff := hLip (c + R * s) c
    have hs1 : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hDist : |c + R * s - c| ≤ R := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hR]
      exact mul_le_of_le_one_right hR.le hs1
    have hBound : |hl (c + R * s) - R| ≤ δ₀ * R :=
      hDiff.trans (mul_le_mul_of_nonneg_left hDist hδ₀)
    have hLo : (1 - δ₀) * R ≤ hl (c + R * s) := by linarith [(abs_le.mp hBound).1]
    have hHi : hl (c + R * s) ≤ (1 + δ₀) * R := by linarith [(abs_le.mp hBound).2]
    constructor
    · exact (by linarith : (9 / 10 : ℝ) ≤ 1 - δ₀).trans ((le_div_iff₀ hR).mpr hLo)
    · exact ((div_le_iff₀ hR).mpr hHi).trans (by linarith)
  have hD1 : ∀ s : ℝ, deriv b s = deriv hl (c + R * s) := fun s => by
    have h1 : HasDerivAt (fun t => hl (c + R * t)) (R * deriv hl (c + R * s)) s := by
      have hLin : HasDerivAt (fun t => c + R * t) R s := by
        simpa using ((hasDerivAt_id s).const_mul R).const_add c
      exact ((hh.differentiable (by decide) _).hasDerivAt.comp s hLin).congr_deriv (mul_comm _ _)
    have h2 : HasDerivAt b (deriv hl (c + R * s)) s := by
      refine (h1.div_const R).congr_deriv ?_
      field_simp [hR.ne']
    exact h2.deriv
  have hD2 : ∀ s : ℝ, deriv (deriv b) s = R * deriv (deriv hl) (c + R * s) := fun s => by
    have hEq : deriv b = fun t => deriv hl (c + R * t) := funext hD1
    rw [hEq]
    have hLin : HasDerivAt (fun t => c + R * t) R s := by
      simpa using ((hasDerivAt_id s).const_mul R).const_add c
    have hh2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) hl := hh.of_le (by norm_num)
    have hdDiff : DifferentiableAt ℝ (deriv hl) (c + R * s) :=
      ((contDiff_succ_iff_deriv.mp hh2).2.2.differentiable one_ne_zero) (c + R * s)
    exact ((hdDiff.hasDerivAt.comp s hLin).congr_deriv (mul_comm _ _)).deriv
  refine ⟨hCd, hPos, hBand, fun s _ => ?_, fun s hs => ?_⟩
  · rw [hD1 s]
    exact (hSlope _).trans (hδ₁.trans (by norm_num))
  · rw [hD2 s, abs_mul, abs_of_pos hR]
    have hBandS := (hBand s hs).1
    have hRle : R ≤ (10 / 9 : ℝ) * hl (c + R * s) := by
      have h1 : (9 / 10 : ℝ) * R ≤ hl (c + R * s) := (le_div_iff₀ hR).mp hBandS
      linarith
    have hProd : R * |deriv (deriv hl) (c + R * s)| ≤
        (10 / 9 : ℝ) * |hl (c + R * s) * deriv (deriv hl) (c + R * s)| := by
      calc
        R * |deriv (deriv hl) (c + R * s)|
            ≤ ((10 / 9 : ℝ) * hl (c + R * s)) * |deriv (deriv hl) (c + R * s)| :=
              mul_le_mul_of_nonneg_right hRle (abs_nonneg _)
        _ = (10 / 9 : ℝ) * (|hl (c + R * s)| * |deriv (deriv hl) (c + R * s)|) := by
              rw [abs_of_pos (hpos _), mul_assoc]
        _ = (10 / 9 : ℝ) * |hl (c + R * s) * deriv (deriv hl) (c + R * s)| := by
              rw [abs_mul]
    have hδsq : δ₀ ^ 2 ≤ (1 / 100 : ℝ) ^ 2 :=
      sq_le_sq₀ hδ₀ (by norm_num) |>.mpr hδ₁
    calc
      R * |deriv (deriv hl) (c + R * s)|
          ≤ (10 / 9 : ℝ) * |hl (c + R * s) * deriv (deriv hl) (c + R * s)| := hProd
      _ ≤ (10 / 9 : ℝ) * δ₀ ^ 2 := mul_le_mul_of_nonneg_left (hJet2 _) (by positivity)
      _ ≤ (10 / 9 : ℝ) * (1 / 100 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hδsq (by positivity)
      _ ≤ 1 / 20 := by norm_num

private theorem preimage_doubledSlab_eq_unitSlab {L : ℝ} {h : AddCircle L → ℝ}
    (hp : ∀ z, 0 < h z) (c : ℝ) :
    let hl := liftCircle L h
    let R := hl c
    let b := radiusFrame hl c R
    affineMap R c ⁻¹' rampSlab hl (Ioo (c - R) (c + R)) = unitSlab b 1 := by
  intro hl R b
  have hR : 0 < R := hp (c : AddCircle L)
  ext y
  rw [rampSlab_liftCircle]
  simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, unitSlab]
  have hAx : (affineMap R c y) 2 = c + R * y 2 := by
    simp [affineMap, eAxial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hAxIff : (affineMap R c y) 2 ∈ Ioo (c - R) (c + R) ↔ |y 2| < 1 := by
    rw [hAx, mem_Ioo, abs_lt]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
  have hTubeIff : affineMap R c y ∈ liftedTube h ↔ ‖transversePart y‖ < b (y 2) := by
    rw [mem_liftedTube_iff hp]
    have hProj : (periodicProjection L (affineMap R c y)).1 = R • transversePart y := by
      ext i; fin_cases i <;> simp [periodicProjection, affineMap, eAxial, transversePart,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hNorm : ‖(periodicProjection L (affineMap R c y)).1‖ = R * ‖transversePart y‖ := by
      rw [hProj, norm_smul, Real.norm_of_nonneg hR.le]
    have hRHS : liftCircle L h ((affineMap R c y) 2) = R * b (y 2) := by
      change hl ((affineMap R c y) 2) = R * (hl (c + R * y 2) / R)
      rw [hAx, mul_div_cancel₀ _ hR.ne']
    rw [hNorm, hRHS, mul_lt_mul_iff_right₀ hR]
  rw [and_comm]
  exact and_congr hAxIff hTubeIff

private theorem continuousOn_unitSlab_memLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ → ℝ} (hb : ∀ s ∈ Ioo (-1 : ℝ) 1, ContinuousAt b s)
    (hUpper : ∀ s ∈ Ioo (-1 : ℝ) 1, b s ≤ (11 / 10 : ℝ))
    {f : Cartesian → E} (hf : ContinuousOn f (closure (unitSlab b 1))) :
    MemLp f 2 (volume.restrict (unitSlab b 1)) := by
  have hBound : IsBounded (unitSlab b 1) := isBounded_unitSlab (by norm_num) hUpper
  have hCp : IsCompact (closure (unitSlab b 1)) := hBound.isCompact_closure
  have hInt : IntegrableOn (fun y => ‖f y‖ ^ 2) (unitSlab b 1) :=
    ((hf.norm.pow 2).integrableOn_compact hCp).mono_set subset_closure
  exact (memLp_two_iff_integrable_sq_norm
    ((hf.mono subset_closure).aestronglyMeasurable (isOpen_unitSlab hb).measurableSet)).mpr hInt

private theorem wallPoint_affineMap {hl : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (c : ℝ)
    (θ : Real.Angle) (s : ℝ) :
    wallPoint hl θ (c + R * s) = affineMap R c (wallPoint (radiusFrame hl c R) θ s) := by
  rw [wallPoint_eq, wallPoint_eq]
  ext i
  fin_cases i
  · simp [affineMap, eAxial, radiusFrame, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hR.ne']
  · simp [affineMap, eAxial, radiusFrame, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hR.ne']
  · simp [affineMap, eAxial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private theorem lateralAreaDensity_radiusFrame {hl : ℝ → ℝ} (hh1 : Differentiable ℝ hl)
    {R : ℝ} (hR : 0 < R) (c s : ℝ) :
    lateralAreaDensity hl (c + R * s) = R * lateralAreaDensity (radiusFrame hl c R) s := by
  have hD1 : deriv (radiusFrame hl c R) s = deriv hl (c + R * s) := by
    have h1 : HasDerivAt (fun t => hl (c + R * t)) (R * deriv hl (c + R * s)) s := by
      have hLin : HasDerivAt (fun t => c + R * t) R s := by
        simpa using ((hasDerivAt_id s).const_mul R).const_add c
      exact ((hh1 _).hasDerivAt.comp s hLin).congr_deriv (mul_comm _ _)
    have h2 : HasDerivAt (radiusFrame hl c R) (deriv hl (c + R * s)) s := by
      refine (h1.div_const R).congr_deriv ?_
      field_simp [hR.ne']
    exact h2.deriv
  unfold lateralAreaDensity
  rw [hD1]
  unfold radiusFrame
  have h1 : 2 * Real.pi * hl (c + R * s) = R * (2 * Real.pi * (hl (c + R * s) / R)) := by
    field_simp [hR.ne']
  rw [h1, mul_assoc]

/-! ### Local weak identity and single-tile estimate -/

theorem unitSlab_weakIdentity_of_comparisonDiff {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ 6 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {u : Velocity L} {p : Pressure L} (hs : ClassicalStokes 1 1 h u p) (c : ℝ) :
    let hl := liftCircle L h
    let T := stokesTension h u p
    let R := hl c
    let b := radiusFrame hl c R
    let W := fun x => liftField L u x - comparisonVelocity hl T x
    let Q := fun x => liftField L p x - comparisonPressure hl T x
    let w := subtractSlabAxialMean b 1 fun y => W (affineMap R c y)
    let q := fun y => R * Q (affineMap R c y)
    let F_t := fun y => R ^ 2 • (-comparisonBodyForce hl T (affineMap R c y))
    let g_t := fun y => R • (-comparisonWallTraction hl T (affineMap R c y))
    ∀ v : Cartesian → Cartesian, ContDiff ℝ 1 v → EndSupportedTest v →
      SlabWeakIdentity b 1 (fun y => stress 1 (q y) (fderiv ℝ w y)) 0 F_t
        (fun θ s => g_t (wallPoint b θ s)) v := by
  intro hl T R b W Q w q F_t g_t v hv1 hvEnd
  have hp' : ∀ z : ℝ, 0 < hl z := fun z => hp (z : AddCircle L)
  have hR : 0 < R := hp' c
  have hcb : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  have hOpenU : IsOpen (liftedTube h) := isOpen_liftedTube hcb
  have hSubU : liftedTube h ⊆ liftedClosedTube h := fun _ hx => subset_closure hx
  have hv2_comp : ContDiff ℝ 2 (comparisonVelocity hl T) := contDiff_comparisonVelocity hh hp' T
  have hW1 : ContDiffOn ℝ 1 W (liftedClosedTube h) :=
    hs.velocityClosure.sub (hv2_comp.of_le (by norm_num)).contDiffOn
  have hW_fderiv (y : Cartesian) (hy : y ∈ unitSlab b 1) :
      fderiv ℝ w y = R • fderiv ℝ W (affineMap R c y) := by
    have hAffIn : affineMap R c y ∈ rampSlab hl (Ioo (c - R) (c + R)) := by
      rw [← Set.mem_preimage, preimage_doubledSlab_eq_unitSlab hp c]
      exact hy
    rw [rampSlab_liftCircle] at hAffIn
    have hxTube : affineMap R c y ∈ liftedTube h := hAffIn.1
    have hWD : HasFDerivAt W (fderiv ℝ W (affineMap R c y)) (affineMap R c y) :=
      (((hW1.mono hSubU).differentiableOn one_ne_zero _ hxTube).differentiableAt
        (hOpenU.mem_nhds hxTube)).hasFDerivAt
    have hAffD : HasFDerivAt (affineMap R c) (R • ContinuousLinearMap.id ℝ Cartesian) y := by
      change HasFDerivAt (fun z => (R • ContinuousLinearMap.id ℝ Cartesian) z + c • eAxial)
        (R • ContinuousLinearMap.id ℝ Cartesian) y
      exact (R • ContinuousLinearMap.id ℝ Cartesian).hasFDerivAt.add_const (c • eAxial)
    have hComp : HasFDerivAt (fun z => W (affineMap R c z))
        (R • fderiv ℝ W (affineMap R c y)) y := by
      refine (hWD.comp y hAffD).congr_fderiv ?_
      ext z i; simp
    change fderiv ℝ (fun z => W (affineMap R c z) - slabAxialMean b 1 (fun z => W (affineMap R c z)) •
        AppB.Lemma01MeanSubtraction.axialUnit) y = _
    rw [fderiv_sub_const, hComp.fderiv]
  let v_phys : Cartesian → Cartesian := fun x => v (R⁻¹ • (x - c • eAxial))
  have hv_phys1 : ContDiff ℝ 1 v_phys := by
    have hInv : ContDiff ℝ 1 (fun x : Cartesian => R⁻¹ • (x - c • eAxial)) :=
      (contDiff_id.sub contDiff_const).const_smul R⁻¹
    exact hv1.comp hInv
  have hv_phys_supp : ∀ x ∈ liftedClosedTube h, x 2 ∉ Ioo (c - R) (c + R) → v_phys x = 0 := by
    intro x _ hxOut
    rcases hvEnd with ⟨J, _, hJSub, hJZero⟩
    have hyOut : (R⁻¹ • (x - c • eAxial)) 2 ∉ J := fun hm => by
      have hmIoo := hJSub hm
      have hAx : (R⁻¹ • (x - c • eAxial)) 2 = (x 2 - c) / R := by
        simp [eAxial, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, div_eq_inv_mul]
      rw [hAx, mem_Ioo, lt_div_iff₀ hR, div_lt_iff₀ hR] at hmIoo
      exact hxOut ⟨by linarith, by linarith⟩
    exact (hJZero _ hyOut).1
  have hWeak := comparisonDiffWeakCompact hh hp hs (by linarith : c - R ≤ c + R)
    hv_phys1.contDiffOn hv_phys_supp
  dsimp only at hWeak
  have hV_eq (y : Cartesian) : v_phys (affineMap R c y) = v y := by
    simp [v_phys, affineMap, inv_smul_smul₀ hR.ne']
  have hDV_eq (y : Cartesian) : fderiv ℝ v_phys (affineMap R c y) = R⁻¹ • fderiv ℝ v y := by
    have h1 : HasFDerivAt v (fderiv ℝ v y) (R⁻¹ • (affineMap R c y - c • eAxial)) := by
      have hEq : R⁻¹ • (affineMap R c y - c • eAxial) = y := by
        simp [affineMap, inv_smul_smul₀ hR.ne']
      rw [hEq]
      exact (hv1.differentiable one_ne_zero y).hasFDerivAt
    have h2 : HasFDerivAt (fun x => R⁻¹ • (x - c • eAxial))
        (R⁻¹ • ContinuousLinearMap.id ℝ Cartesian) (affineMap R c y) := by
      change HasFDerivAt (fun x => (R⁻¹ • ContinuousLinearMap.id ℝ Cartesian) (x - c • eAxial)) _
        (affineMap R c y)
      exact (R⁻¹ • ContinuousLinearMap.id ℝ Cartesian).hasFDerivAt.comp _
        ((hasFDerivAt_id (affineMap R c y)).sub_const (c • eAxial))
    have hComp : HasFDerivAt v_phys (fderiv ℝ v y ∘SL (R⁻¹ • ContinuousLinearMap.id ℝ Cartesian))
        (affineMap R c y) := h1.comp (affineMap R c y) h2
    rw [hComp.fderiv]
    ext z i; simp
  have hLHS_eq :
      (∫ x in rampSlab hl (Ioo (c - R) (c + R)),
        frobeniusPairing (stress 1 (Q x) (fderiv ℝ W x)) (fderiv ℝ v_phys x)) =
      R * ∫ y in unitSlab b 1,
        frobeniusPairing (stress 1 (q y) (fderiv ℝ w y)) (fderiv ℝ v y) := by
    rw [(setIntegral_affineMap hR c (rampSlab hl (Ioo (c - R) (c + R))) _).2,
      preimage_doubledSlab_eq_unitSlab hp c, smul_eq_mul]
    have hFun : ∀ y ∈ unitSlab b 1,
        frobeniusPairing (stress 1 (Q (affineMap R c y)) (fderiv ℝ W (affineMap R c y)))
          (fderiv ℝ v_phys (affineMap R c y)) =
        (R ^ 2)⁻¹ * frobeniusPairing (stress 1 (q y) (fderiv ℝ w y)) (fderiv ℝ v y) := by
      intro y hy
      rw [hDV_eq y]
      have hStress : stress 1 (Q (affineMap R c y)) (fderiv ℝ W (affineMap R c y)) =
          R⁻¹ • stress 1 (q y) (fderiv ℝ w y) := by
        have hQ1 : Q (affineMap R c y) = R⁻¹ * q y := by
          dsimp [q]; field_simp [hR.ne']
        have hWfd : fderiv ℝ W (affineMap R c y) = R⁻¹ • fderiv ℝ w y := by
          rw [hW_fderiv y hy, inv_smul_smul₀ hR.ne']
        rw [hQ1, hWfd]
        ext z i
        have hadj : (R⁻¹ • fderiv ℝ w y).adjoint z i = R⁻¹ * (fderiv ℝ w y).adjoint z i :=
          congrArg (fun M : Cartesian →L[ℝ] Cartesian => M z i) (map_smul realAdjointCLM R⁻¹ (fderiv ℝ w y))
        simp only [stress, strain, smul_apply, add_apply, ContinuousLinearMap.id_apply,
          PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hadj]
        ring
      rw [hStress]
      simp only [frobeniusPairing, smul_apply, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, ← Finset.mul_sum]
      ring
    have hOpenB : IsOpen (unitSlab b 1) := isOpen_unitSlab fun _ _ =>
      ((hh.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).div_const R).continuousAt
    rw [setIntegral_congr_fun hOpenB.measurableSet hFun, integral_const_mul]
    field_simp [hR.ne']
  have hBulk_eq :
      (∫ x in rampSlab hl (Ioo (c - R) (c + R)), ⟪-comparisonBodyForce hl T x, v_phys x⟫_ℝ) =
      R * ∫ y in unitSlab b 1, ⟪F_t y, v y⟫_ℝ := by
    rw [(setIntegral_affineMap hR c (rampSlab hl (Ioo (c - R) (c + R))) _).2,
      preimage_doubledSlab_eq_unitSlab hp c, smul_eq_mul]
    have hFun (y : Cartesian) :
        ⟪-comparisonBodyForce hl T (affineMap R c y), v_phys (affineMap R c y)⟫_ℝ =
        (R ^ 2)⁻¹ * ⟪F_t y, v y⟫_ℝ := by
      rw [hV_eq y]
      dsimp only [F_t]
      rw [real_inner_smul_left]
      field_simp [hR.ne']
    simp_rw [hFun, integral_const_mul]
    field_simp [hR.ne']
    ring
  have hWall_eq :
      (∫ q_w in Ioo (c - R) (c + R) ×ˢ univ,
        ⟪-comparisonWallTraction hl T (wallPoint hl q_w.2 q_w.1), v_phys (wallPoint hl q_w.2 q_w.1)⟫_ℝ
          ∂globalWallMeasure hl) =
      R * lateralPairing b 1 v (fun θ s => g_t (wallPoint b θ s)) := by
    have hh1 : ContDiff ℝ 1 hl := hh.of_le (by norm_num)
    have hDensCont : Continuous (lateralAreaDensity hl) := by
      unfold lateralAreaDensity
      exact (continuous_const.mul hh.continuous).mul
        (Real.continuous_sqrt.comp (continuous_const.add (hh1.continuous_deriv_one.pow 2)))
    let νJ : Measure ℝ := (volume.restrict (Ioo (c - R) (c + R))).withDensity
      (fun z => ENNReal.ofReal (lateralAreaDensity hl z))
    have hRestr : (globalWallMeasure hl).restrict (Ioo (c - R) (c + R) ×ˢ univ) = νJ.prod angleHaar := by
      unfold globalWallMeasure
      dsimp only [νJ]
      rw [← Measure.prod_restrict, ← restrict_withDensity measurableSet_Ioo, Measure.restrict_univ]
    have hFinJ : IsFiniteMeasure νJ := by
      obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := c - R) (b := c + R)).exists_bound_of_continuousOn
        hDensCont.continuousOn
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      calc
        ∫⁻ z in Ioo (c - R) (c + R), ENNReal.ofReal (lateralAreaDensity hl z)
            ≤ ∫⁻ _z in Ioo (c - R) (c + R), ENNReal.ofReal (max Mp 0) := by
              refine setLIntegral_mono' measurableSet_Ioo fun z hz => ENNReal.ofReal_le_ofReal ?_
              have hNn : 0 ≤ lateralAreaDensity hl z := by
                unfold lateralAreaDensity
                exact mul_nonneg (mul_nonneg (by positivity) (hp' z).le) (Real.sqrt_nonneg _)
              exact ((Real.norm_of_nonneg hNn).symm.trans_le
                (hMp z (Ioo_subset_Icc_self hz))).trans (le_max_left _ _)
        _ = ENNReal.ofReal (max Mp 0) * volume (Ioo (c - R) (c + R)) := setLIntegral_const _ _
        _ < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hΦCont : Continuous (fun q_w : ℝ × Real.Angle =>
        ⟪-comparisonWallTraction hl T (wallPoint hl q_w.2 q_w.1),
          v_phys (wallPoint hl q_w.2 q_w.1)⟫_ℝ) :=
      ((continuous_comparisonWallTraction hh hp' T).neg.comp
        (AppB.Lemma01LateralMeasure.continuous_wallPoint hh.continuous)).inner
        (hv_phys1.continuous.comp (AppB.Lemma01LateralMeasure.continuous_wallPoint hh.continuous))
    have hIntWall : Integrable (fun q_w : ℝ × Real.Angle =>
        ⟪-comparisonWallTraction hl T (wallPoint hl q_w.2 q_w.1),
          v_phys (wallPoint hl q_w.2 q_w.1)⟫_ℝ) (νJ.prod angleHaar) := by
      obtain ⟨Mb, hMb⟩ := ((isCompact_Icc (a := c - R) (b := c + R)).prod
        (CompactSpace.isCompact_univ : IsCompact (univ : Set Real.Angle))).exists_bound_of_continuousOn
        hΦCont.continuousOn
      refine Integrable.of_bound hΦCont.aestronglyMeasurable (max Mb 0) ?_
      have h1 : νJ {z | z ∉ Ioo (c - R) (c + R)} = 0 := by
        rw [← ae_iff]
        dsimp only [νJ]
        exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
      have h2 : (νJ.prod angleHaar) {q_w | q_w.1 ∉ Ioo (c - R) (c + R)} = 0 := by
        have hSetEq : {q_w : ℝ × Real.Angle | q_w.1 ∉ Ioo (c - R) (c + R)} =
            Prod.fst ⁻¹' (Ioo (c - R) (c + R))ᶜ := rfl
        rw [hSetEq, Measure.prod_apply_symm (measurableSet_Ioo.compl.preimage measurable_fst)]
        simp_rw [show ∀ y : Real.Angle, ((fun x => (x, y)) ⁻¹' Prod.fst ⁻¹' (Ioo (c - R) (c + R))ᶜ) =
          {z | z ∉ Ioo (c - R) (c + R)} from fun _ => rfl, h1, lintegral_zero]
      filter_upwards [ae_iff.mp h2] with q_w hq_w
      exact (hMb q_w ⟨Ioo_subset_Icc_self hq_w, trivial⟩).trans (le_max_left _ _)
    rw [hRestr, integral_prod _ hIntWall]
    dsimp only [νJ]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hDensCont.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hPreIoo : (fun t => c + R * t) ⁻¹' Ioo (c - R) (c + R) = Ioo (-1 : ℝ) 1 := by
      ext t; simp only [mem_preimage, mem_Ioo]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by nlinarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by nlinarith⟩
    rw [setIntegral_realAffine hR c (Ioo (c - R) (c + R)), hPreIoo, smul_eq_mul]
    unfold lateralPairing
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
    have hNonneg : 0 ≤ lateralAreaDensity hl (c + R * s) := by
      unfold lateralAreaDensity
      exact mul_nonneg (mul_nonneg (by positivity) (hp' _).le) (Real.sqrt_nonneg _)
    rw [smul_eq_mul, ENNReal.toReal_ofReal hNonneg,
      lateralAreaDensity_radiusFrame (hh1.differentiable one_ne_zero) hR c s]
    have hAng (θ : Real.Angle) :
        ⟪-comparisonWallTraction hl T (wallPoint hl θ (c + R * s)),
          v_phys (wallPoint hl θ (c + R * s))⟫_ℝ =
        R⁻¹ * ⟪v (wallPoint b θ s), g_t (wallPoint b θ s)⟫_ℝ := by
      rw [wallPoint_affineMap hR c θ s, hV_eq]
      dsimp only [g_t, b]
      rw [real_inner_comm, real_inner_smul_right]
      field_simp [hR.ne']
    simp_rw [hAng, integral_const_mul]
    dsimp only [b]
    field_simp [hR.ne']
  unfold SlabWeakIdentity
  have hZero : (∫ x in unitSlab b 1, frobeniusPairing ((0 : Cartesian → Cartesian →L[ℝ] Cartesian) x)
      (fderiv ℝ v x)) = 0 := by
    simp [frobeniusPairing]
  rw [hZero, add_zero]
  change (∫ x in rampSlab hl (Ioo (c - R) (c + R)),
        frobeniusPairing (stress 1 (Q x) (fderiv ℝ W x)) (fderiv ℝ v_phys x)) =
      (∫ x in rampSlab hl (Ioo (c - R) (c + R)), ⟪-comparisonBodyForce hl T x, v_phys x⟫_ℝ) +
        ∫ q_w in Ioo (c - R) (c + R) ×ˢ univ,
          ⟪-comparisonWallTraction hl T (wallPoint hl q_w.2 q_w.1), v_phys (wallPoint hl q_w.2 q_w.1)⟫_ℝ
            ∂globalWallMeasure hl at hWeak
  rw [hLHS_eq, hBulk_eq, hWall_eq, ← mul_add] at hWeak
  exact mul_left_cancel₀ hR.ne' hWeak

private theorem isCompact_closedBox {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hcb : Continuous h) (hp : ∀ z, 0 < h z) (c R : ℝ) :
    IsCompact ({x : Cartesian | x 2 ∈ Icc (c - R) (c + R)} ∩ liftedClosedTube h) := by
  let hl := liftCircle L h
  have hContHl : Continuous hl := hcb.comp continuous_quotient_mk'
  obtain ⟨M_r, hMr⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hContHl.continuousOn : ContinuousOn hl (Icc (c - R) (c + R)))
  let Bd := 2 * max M_r 0 + (|c - R| + |c + R|) + 1
  refine (isCompact_closedBall (0 : Cartesian) Bd).of_isClosed_subset
    ((isClosed_Icc.preimage (EuclideanSpace.proj 2).continuous).inter
      (isClosed_closure.preimage (continuous_periodicProjection L))) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hxRad : ‖transversePart x‖ ≤ hl (x 2) := (mem_liftedClosedTube_iff_transverse hcb hp).1 hx.2
  have hhlLe : hl (x 2) ≤ max M_r 0 :=
    ((Real.norm_of_nonneg (hp (x 2 : AddCircle L)).le).symm.trans_le (hMr _ hx.1)).trans
      (le_max_left _ _)
  have hSq : x 0 ^ 2 + x 1 ^ 2 = ‖transversePart x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
  have hr : ‖transversePart x‖ ≤ max M_r 0 := hxRad.trans hhlLe
  have h0 : |x 0| ≤ max M_r 0 :=
    ((sq_le_sq₀ (abs_nonneg (x 0)) (norm_nonneg _)).mp
      (by rw [sq_abs, ← hSq]; linarith [sq_nonneg (x 1)])).trans hr
  have h1 : |x 1| ≤ max M_r 0 :=
    ((sq_le_sq₀ (abs_nonneg (x 1)) (norm_nonneg _)).mp
      (by rw [sq_abs, ← hSq]; linarith [sq_nonneg (x 0)])).trans hr
  have h2 : |x 2| ≤ |c - R| + |c + R| := by
    rw [abs_le]
    exact ⟨by linarith [hx.1.1, neg_abs_le (c - R), abs_nonneg (c + R)],
      by linarith [hx.1.2, le_abs_self (c + R), abs_nonneg (c - R)]⟩
  have h3 : ‖x‖ ≤ |x 0| + |x 1| + |x 2| := by
    have hsq : ‖x‖ ^ 2 ≤ (|x 0| + |x 1| + |x 2|) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2),
        sq_abs (x 0), sq_abs (x 1), sq_abs (x 2)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  linarith [h3, h0, h1, h2]

private theorem continuousOn_stress_one {s : Set Cartesian} {q : Cartesian → ℝ}
    {G : Cartesian → AppA.Lemma05Statement.Tensor}
    (hq : ContinuousOn q s) (hG : ContinuousOn G s) :
    ContinuousOn (fun x => stress 1 (q x) (G x)) s := by
  have hStr : (fun x => stress 1 (q x) (G x)) =
      fun x => (-q x) • ContinuousLinearMap.id ℝ Cartesian +
        (2 * (1 : ℝ)) • ((1 / 2 : ℝ) • (G x + realAdjointCLM (G x))) := rfl
  rw [hStr]
  exact (hq.neg.smul continuousOn_const).add
    (((hG.add (realAdjointCLM.continuous.comp_continuousOn hG)).const_smul
      (1 / 2 : ℝ)).const_smul (2 * (1 : ℝ)))

set_option maxHeartbeats 800000 in
private theorem tile_local_weak_estimate {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 6 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {u : Velocity L} {p : Pressure L} (hs : ClassicalStokes 1 1 h u p)
    {ν δ₀ μ : ℝ} (hν4 : 4 < ν) (hδ₀ : 0 < δ₀) (hδ_bd : δ₀ ≤ 1 / 100)
    (hJet : ∀ z, jetScale ν 6 (fun k => jet (liftCircle L h) k z) ≤ δ₀)
    (hμ₀ : 0 < μ)
    {C_pt C_res : ℝ} (hCpt : 0 < C_pt)
    (hForcePt : ∀ x, rSq x ≤ liftCircle L h (x 2) ^ 2 →
      ‖comparisonBodyForce (liftCircle L h) (stokesTension h u p) x‖ ≤
        C_pt * (liftCircle L h (x 2))⁻¹ ^ 2 *
          ((1 + |stokesTension h u p / liftCircle L h (x 2)|) *
            jetScale ν 6 (fun k => jet (liftCircle L h) k (x 2)) ^ ν))
    (hWallPt : ∀ q : ℝ × Real.Angle,
      ‖comparisonWallTraction (liftCircle L h) (stokesTension h u p)
          (wallPoint (liftCircle L h) q.2 q.1)‖ ≤
        C_pt * (liftCircle L h q.1)⁻¹ *
          ((1 + |stokesTension h u p / liftCircle L h q.1|) *
            jetScale ν 6 (fun k => jet (liftCircle L h) k q.1) ^ ν))
    (hC1_le : C_pt * (10 / 9 : ℝ) ^ 2 * (11 / 10 : ℝ) * √(volume.real (Metric.ball (0 : Transverse) 1)) ≤ C_res)
    (hC2_le : C_pt * (10 / 9 : ℝ) * √(2 * Real.pi * (11 / 10 : ℝ) * √(1 + (1 / 100 : ℝ) ^ 2)) ≤ C_res)
    (hCres : 0 < C_res)
    (T_tile : RadiusTiling (liftCircle L h)) (z₀ : ℝ) (j : ℤ) :
    let hl := liftCircle L h
    let T := stokesTension h u p
    let W := fun x => liftField L u x - comparisonVelocity hl T x
    let Q := fun x => liftField L p x - comparisonPressure hl T x
    let DW := fun x => fderiv ℝ W x
    let φ := screeningWeight hl μ z₀
    let F := fun x => -comparisonBodyForce hl T x
    let g := fun q : ℝ × Real.Angle => comparisonWallTraction hl T (wallPoint hl q.2 q.1)
    let P := fun x => deriv φ (x 2) * ⟪AppB.ScreenedWeakBalance.axialStressColumn Q DW x, W x⟫_ℝ
    let res := fun z => C_res * ((1 + |T / hl z|) * jetScale ν 6 (fun k => jet hl k z) ^ ν)
    let U_j := innerSlab T_tile (fun x : Cartesian => x 2) (liftedTube h) j
    let V_j := innerSlab T_tile (fun q : ℝ × Real.Angle => q.1) univ j
    let D_j := doubledSlab T_tile (fun x : Cartesian => x 2) (liftedTube h) j
    let E_j := doubledTile hl (T_tile.centre j)
    let X := √(∫ x in D_j, strainDensity (DW x))
    let Y := √(∫ z in E_j, res z ^ 2)
    (∫ x in U_j, φ (x 2) * ⟪F x, W x⟫_ℝ) -
        (∫ q in V_j, φ q.1 * ⟪g q, W (wallPoint hl q.2 q.1)⟫_ℝ ∂globalWallMeasure hl) -
        (∫ x in U_j, P x) ≤
      localWeakConstant * tileWeight hl μ z₀ (T_tile.centre j) * (X * Y + μ * X * (X + Y)) := by
  intro hl T W Q DW φ F g P res U_j V_j D_j E_j X Y
  have hp' : ∀ z : ℝ, 0 < hl z := fun z => hp (z : AddCircle L)
  have hcb : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  have hOpenU : IsOpen (liftedTube h) := isOpen_liftedTube hcb
  have hSubU : liftedTube h ⊆ liftedClosedTube h := fun _ hx => subset_closure hx
  have hv2_comp : ContDiff ℝ 2 (comparisonVelocity hl T) := contDiff_comparisonVelocity hh hp' T
  have hp2_comp : ContDiff ℝ 2 (comparisonPressure hl T) := contDiff_comparisonPressure hh hp' T
  have hW1 : ContDiffOn ℝ 1 W (liftedClosedTube h) :=
    hs.velocityClosure.sub (hv2_comp.of_le (by norm_num)).contDiffOn
  have hUniqueCl := uniqueDiffOn_liftedClosedTube hcb hp
    (hh.of_le (by norm_num)).differentiable_one
  have hDWCl : ContinuousOn (fderivWithin ℝ W (liftedClosedTube h)) (liftedClosedTube h) :=
    hW1.continuousOn_fderivWithin hUniqueCl le_rfl
  have hQ0 : ContinuousOn Q (liftedClosedTube h) :=
    hs.pressureClosure.sub hp2_comp.continuous.continuousOn
  have hSlope : ∀ z, |deriv hl z| ≤ δ₀ := fun z => deriv_abs_le_of_jetScale_le hν4 hh hJet z
  have hJet2 : ∀ z, |hl z * deriv (deriv hl) z| ≤ δ₀ ^ 2 :=
    fun z => jet2_abs_le_of_jetScale_le hν4 hδ₀.le hh hJet z
  let c := T_tile.centre j
  let R := hl c
  have hR : 0 < R := hp' c
  let b := radiusFrame hl c R
  obtain ⟨hb2, hbPos, hbBand, hbSlope, hbCurv⟩ :=
    doubledTile_profile_bounds (hh.of_le (by norm_num)) hp' hδ₀.le hδ_bd hSlope hJet2 c
  have hbContAt : ∀ s ∈ Ioo (-1 : ℝ) 1, ContinuousAt b s := fun s _ => hb2.continuous.continuousAt
  have hOpenB : IsOpen (unitSlab b 1) := isOpen_unitSlab hbContAt
  have hBoundB : IsBounded (unitSlab b 1) := isBounded_unitSlab (by norm_num) fun s hs => (hbBand s hs).2
  have hVolB := unitSlab_volume_pos_lt_top (by norm_num) (by norm_num)
    (fun s hs => (hbBand s hs).1) (fun s hs => (hbBand s hs).2)
  have hD_eq : D_j = rampSlab hl (Ioo (c - R) (c + R)) := by
    dsimp [D_j, doubledSlab, doubledTile, c, R]
    rw [rampSlab_liftCircle]; rfl
  have hU_eq : U_j = rampSlab hl (innerTile hl c) := by
    dsimp [U_j, innerSlab, c]
    rw [rampSlab_liftCircle]; rfl
  have hE_eq : E_j = Ioo (c - R) (c + R) := rfl
  have hInner_sub : innerTile hl c ⊆ E_j := fun z hz => by
    have hDist := abs_le.mp (AppB.ScreenedTiling.abs_sub_le_of_mem_innerTile hz)
    exact ⟨by linarith [hR], by linarith [hR]⟩
  have hU_sub_D : U_j ⊆ D_j := fun x hx => ⟨hx.1, hInner_sub hx.2⟩
  have hTileW_nn : 0 ≤ tileWeight hl μ z₀ c := AppB.ScreenedStrain.tileWeight_nonneg hμ₀.le hR
  have hTileW_ge : ∀ z ∈ innerTile hl c, φ z ≤ tileWeight hl μ z₀ c := fun z hz => by
    refine le_csSup ⟨1, ?_⟩ ⟨z, hz, rfl⟩
    rintro _ ⟨w, _, rfl⟩
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ₀.le) (abs_nonneg _))
  have hR_band_E : ∀ z ∈ Icc (c - R) (c + R), (9 / 10 : ℝ) * R ≤ hl z ∧ hl z ≤ (11 / 10 : ℝ) * R := by
    intro z hz
    have hLip := radius_lipschitz_of_deriv (hh.differentiable (by decide)) hSlope z c
    have hAbs : |z - c| ≤ R := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hBd := hLip.trans (mul_le_mul_of_nonneg_left hAbs hδ₀.le)
    exact ⟨by nlinarith [(abs_le.mp hBd).1, hδ_bd, hR], by nlinarith [(abs_le.mp hBd).2, hδ_bd, hR]⟩
  let w₀ : Cartesian → Cartesian := fun y => W (affineMap R c y)
  let m : ℝ := slabAxialMean b 1 w₀
  let w : Cartesian → Cartesian := subtractSlabAxialMean b 1 w₀
  let W_shift : Cartesian → Cartesian := fun x => W x - m • eAxial
  let q : Cartesian → ℝ := fun y => R * Q (affineMap R c y)
  let F_t : Cartesian → Cartesian := fun y => R ^ 2 • (-comparisonBodyForce hl T (affineMap R c y))
  let g_t : Cartesian → Cartesian := fun y => R • (-comparisonWallTraction hl T (affineMap R c y))
  have hDW_eq : ∀ y ∈ unitSlab b 1, fderiv ℝ w y = R • DW (affineMap R c y) := fun y hy => by
    have hAffIn : affineMap R c y ∈ rampSlab hl (Ioo (c - R) (c + R)) := by
      rw [← Set.mem_preimage, preimage_doubledSlab_eq_unitSlab hp c]; exact hy
    rw [rampSlab_liftCircle] at hAffIn
    have hWD : HasFDerivAt W (DW (affineMap R c y)) (affineMap R c y) :=
      (((hW1.mono hSubU).differentiableOn one_ne_zero _ hAffIn.1).differentiableAt
        (hOpenU.mem_nhds hAffIn.1)).hasFDerivAt
    have hAffD : HasFDerivAt (affineMap R c) (R • ContinuousLinearMap.id ℝ Cartesian) y := by
      change HasFDerivAt (fun z => (R • ContinuousLinearMap.id ℝ Cartesian) z + c • eAxial)
        (R • ContinuousLinearMap.id ℝ Cartesian) y
      exact (R • ContinuousLinearMap.id ℝ Cartesian).hasFDerivAt.add_const (c • eAxial)
    have hComp : HasFDerivAt w₀ (R • DW (affineMap R c y)) y := by
      refine (hWD.comp y hAffD).congr_fderiv ?_
      ext z i; simp
    change fderiv ℝ (fun z => w₀ z - m • AppB.Lemma01MeanSubtraction.axialUnit) y = _
    rw [fderiv_sub_const, hComp.fderiv]
  have hW_shift_eq (y : Cartesian) : W_shift (affineMap R c y) = w y := rfl
  have hClosedBoxCp : IsCompact ({x : Cartesian | x 2 ∈ Icc (c - R) (c + R)} ∩ liftedClosedTube h) :=
    isCompact_closedBox hcb hp c R
  have hD_int_cont : ∀ {E_t : Type} [NormedAddCommGroup E_t] [NormedSpace ℝ E_t]
      {fn : Cartesian → E_t}, ContinuousOn fn ({x : Cartesian | x 2 ∈ Icc (c - R) (c + R)} ∩ liftedClosedTube h) →
      IntegrableOn fn D_j := fun {_ _ _ fn} hfn => by
    refine (hfn.integrableOn_compact hClosedBoxCp).mono_set fun x hx => ?_
    rw [hD_eq, rampSlab_liftCircle] at hx
    exact ⟨Ioo_subset_Icc_self hx.2, hSubU hx.1⟩
  have hAff_closure : ∀ y ∈ closure (unitSlab b 1),
      affineMap R c y ∈ {x : Cartesian | x 2 ∈ Icc (c - R) (c + R)} ∩ liftedClosedTube h := fun y hy => by
    have hContAff : Continuous (affineMap R c) := (continuous_const_smul R).add continuous_const
    have hPre : affineMap R c y ∈ closure (rampSlab hl (Ioo (c - R) (c + R))) := by
      have hIm : affineMap R c '' unitSlab b 1 ⊆ rampSlab hl (Ioo (c - R) (c + R)) := by
        rintro _ ⟨z, hz, rfl⟩
        rw [← Set.mem_preimage, preimage_doubledSlab_eq_unitSlab hp c]
        exact hz
      exact (closure_mono hIm) (image_closure_subset_closure_image hContAff (mem_image_of_mem _ hy))
    have hSub1 : closure (rampSlab hl (Ioo (c - R) (c + R))) ⊆ {x : Cartesian | x 2 ∈ Icc (c - R) (c + R)} := by
      rw [rampSlab_liftCircle]
      exact closure_minimal (inter_subset_right.trans (fun _ hx => Ioo_subset_Icc_self hx))
        (isClosed_Icc.preimage (EuclideanSpace.proj 2).continuous)
    have hSub2 : closure (rampSlab hl (Ioo (c - R) (c + R))) ⊆ liftedClosedTube h := by
      rw [rampSlab_liftCircle]
      exact closure_minimal (inter_subset_left.trans hSubU)
        (isClosed_closure.preimage (continuous_periodicProjection L))
    exact ⟨hSub1 hPre, hSub2 hPre⟩
  have hW_memLp : MemLp w₀ 2 (volume.restrict (unitSlab b 1)) := by
    refine continuousOn_unitSlab_memLp hbContAt (fun s hs => (hbBand s hs).2) ?_
    exact hW1.continuousOn.comp (continuous_const_smul R |>.add continuous_const).continuousOn
      (fun y hy => (hAff_closure y hy).2)
  have hW_shift_memLp : MemLp w 2 (volume.restrict (unitSlab b 1)) := by
    let cFun : Cartesian → Cartesian := fun _ => -(m • AppB.Lemma01MeanSubtraction.axialUnit)
    have hc2 : MemLp cFun 2 (volume.restrict (unitSlab b 1)) := by
      have : IsFiniteMeasure (volume.restrict (unitSlab b 1)) := isFiniteMeasure_restrict.mpr hVolB.2.ne
      exact memLp_const _
    have hEq : w = w₀ + cFun := funext fun y => by
      dsimp [w, cFun, subtractSlabAxialMean, m]
      rw [sub_eq_add_neg]
    rw [hEq]
    exact hW_memLp.add hc2
  have hwContCl : ContinuousOn w (closure (unitSlab b 1)) :=
    (hW1.continuousOn.comp (continuous_const_smul R |>.add continuous_const).continuousOn
      (fun y hy => (hAff_closure y hy).2)).sub continuousOn_const
  have hwDiffOn : ContDiffOn ℝ 1 w (unitSlab b 1) := by
    refine ContDiffOn.sub ?_ contDiffOn_const
    have hCdAff : ContDiff ℝ 1 (affineMap R c) :=
      ((R • ContinuousLinearMap.id ℝ Cartesian).contDiff).add contDiff_const
    refine hW1.comp hCdAff.contDiffOn ?_
    intro y hy
    rw [← preimage_doubledSlab_eq_unitSlab hp c, Set.mem_preimage, rampSlab_liftCircle] at hy
    exact hSubU hy.1
  have hDW_cl : ContinuousOn (fun y => R • fderivWithin ℝ W (liftedClosedTube h) (affineMap R c y))
      (closure (unitSlab b 1)) := by
    have hContAff : Continuous (affineMap R c) := (continuous_const_smul R).add continuous_const
    exact (hDWCl.comp hContAff.continuousOn fun y hy => (hAff_closure y hy).2).const_smul R
  have hDW_eq_cl : ∀ y ∈ unitSlab b 1,
      fderiv ℝ w y = R • fderivWithin ℝ W (liftedClosedTube h) (affineMap R c y) := fun y hy => by
    have hy' := hy
    rw [← preimage_doubledSlab_eq_unitSlab hp c, rampSlab_liftCircle] at hy'
    rw [hDW_eq y hy]
    have hfd : fderivWithin ℝ W (liftedClosedTube h) (affineMap R c y) = DW (affineMap R c y) :=
      (fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hy'.1)
        (hW1.differentiableOn one_ne_zero _ (hSubU hy'.1))).symm.trans
        (fderivWithin_of_isOpen hOpenU hy'.1)
    rw [hfd]
  have hDW_memLp : MemLp (fderiv ℝ w) 2 (volume.restrict (unitSlab b 1)) := by
    refine (continuousOn_unitSlab_memLp hbContAt (fun s hs => (hbBand s hs).2) hDW_cl).ae_eq ?_
    filter_upwards [ae_restrict_mem hOpenB.measurableSet] with y hy
    exact (hDW_eq_cl y hy).symm
  have hGrad_bd : ∃ M, ∀ y ∈ unitSlab b 1, ‖fderiv ℝ w y‖ ≤ M := by
    obtain ⟨M, hM⟩ := hBoundB.isCompact_closure.exists_bound_of_continuousOn hDW_cl
    exact ⟨max M 0, fun y hy => by
      rw [hDW_eq_cl y hy]
      exact (hM y (subset_closure hy)).trans (le_max_left _ _)⟩
  have hwWeak : WeakDerivative volume (unitSlab b 1) w (fderiv ℝ w) :=
    weakDerivative_of_contDiffOn hOpenB hwDiffOn
  have hwSym : SlabSymmetric b 1 w := by
    have hRot0 : CartesianAxisymmetricOn (unitSlab b 1) w₀ := by
      intro y hy θ
      have hy' := hy
      rw [← preimage_doubledSlab_eq_unitSlab hp c, rampSlab_liftCircle] at hy'
      have hxMem : periodicProjection L (affineMap R c y) ∈ closure (tube h) := subset_closure hy'.1
      have hRotAff : affineMap R c (rotateCartesian θ y) = rotateCartesian θ (affineMap R c y) := by
        ext i; fin_cases i <;> simp [affineMap, rotateCartesian, eAxial, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul] <;> ring
      have hAxU := hs.axisymmetric (periodicProjection L (affineMap R c y)) hxMem θ
      have hRotComp := comparisonVelocity_rotation hl T θ (affineMap R c y)
      have hLiftRot : liftField L u (rotateCartesian θ (affineMap R c y)) =
          rotateCartesian θ (liftField L u (affineMap R c y)) := by
        have hProjRot : periodicProjection L (rotateCartesian θ (affineMap R c y)) =
            (rotateTransverse θ (periodicProjection L (affineMap R c y)).1,
              (periodicProjection L (affineMap R c y)).2) := by
          apply Prod.ext
          · ext i; fin_cases i <;> rfl
          · simp [periodicProjection, rotateCartesian]
        change u (periodicProjection L (rotateCartesian θ (affineMap R c y))) = _
        rw [hProjRot]
        exact hAxU
      dsimp only [w₀]
      rw [hRotAff]
      change liftField L u (rotateCartesian θ (affineMap R c y)) -
          comparisonVelocity hl T (rotateCartesian θ (affineMap R c y)) =
        rotateCartesian θ (liftField L u (affineMap R c y) -
          comparisonVelocity hl T (affineMap R c y))
      rw [hLiftRot, hRotComp]
      ext i; fin_cases i <;> simp [rotateCartesian, PiLp.sub_apply] <;> ring
    have hRotW := AppB.Lemma01MeanSubtraction.cartesianAxisymmetric_subtractSlabAxialMean hRot0
    refine ⟨fun θ => ?_, ?_⟩
    · filter_upwards [ae_restrict_mem hOpenB.measurableSet] with y hy
      rw [← AppB.Lemma01OrthogonalAction.rotation_real]
      exact hRotW y hy θ
    · filter_upwards [ae_restrict_mem hOpenB.measurableSet] with y hy
      have hy' := hy
      rw [← preimage_doubledSlab_eq_unitSlab hp c, rampSlab_liftCircle] at hy'
      have hxMem : periodicProjection L (affineMap R c y) ∈ closure (tube h) := subset_closure hy'.1
      have hSwU := hs.swirlFree (periodicProjection L (affineMap R c y)) hxMem
      have hSwC := comparisonVelocity_swirlFree hl T (affineMap R c y)
      have h0 : (affineMap R c y) 0 = R * y 0 := by
        simp [affineMap, eAxial, PiLp.add_apply, PiLp.smul_apply]
      have h1 : (affineMap R c y) 1 = R * y 1 := by
        simp [affineMap, eAxial, PiLp.add_apply, PiLp.smul_apply]
      have hw0_1 : w y 0 = (liftField L u (affineMap R c y)).ofLp 0 -
          (comparisonVelocity hl T (affineMap R c y)).ofLp 0 := by
        simp [w, subtractSlabAxialMean, AppB.Lemma01MeanSubtraction.axialUnit, w₀, W]
      have hw0_2 : w y 1 = (liftField L u (affineMap R c y)).ofLp 1 -
          (comparisonVelocity hl T (affineMap R c y)).ofLp 1 := by
        simp [w, subtractSlabAxialMean, AppB.Lemma01MeanSubtraction.axialUnit, w₀, W]
      rw [hw0_1, hw0_2]
      have hSwU' : -y 1 * (liftField L u (affineMap R c y)).ofLp 0 +
          y 0 * (liftField L u (affineMap R c y)).ofLp 1 = 0 := by
        dsimp only [liftField, Function.comp_apply] at hSwU ⊢
        change -(periodicProjection L (affineMap R c y)).1.ofLp 1 *
            (u (periodicProjection L (affineMap R c y))).ofLp 0 +
            (periodicProjection L (affineMap R c y)).1.ofLp 0 *
            (u (periodicProjection L (affineMap R c y))).ofLp 1 = 0 at hSwU
        have hP0 : (periodicProjection L (affineMap R c y)).1 0 = R * y 0 := h0
        have hP1 : (periodicProjection L (affineMap R c y)).1 1 = R * y 1 := h1
        rw [hP0, hP1] at hSwU
        exact mul_left_cancel₀ hR.ne' (by linear_combination hSwU)
      have hSwC' : -y 1 * (comparisonVelocity hl T (affineMap R c y)).ofLp 0 +
          y 0 * (comparisonVelocity hl T (affineMap R c y)).ofLp 1 = 0 := by
        rw [h0, h1] at hSwC
        exact mul_left_cancel₀ hR.ne' (by linear_combination hSwC)
      dsimp only [liftField, Function.comp_apply] at hSwU' ⊢
      linear_combination hSwU' - hSwC'
  have hMean0 : (∫ y in unitSlab b 1, w y 2) = 0 :=
    integral_axialComponent_subtractSlabAxialMean hVolB.1 hVolB.2 hW_memLp
  have hKorn := unitSlabKornConstant_spec hb2 hbPos hbBand hbSlope hbCurv hwWeak
    hW_shift_memLp hDW_memLp hwSym hMean0
  have hTrace := unitSlab_lateral_trace_le hb2 hbPos hbBand hbSlope hwContCl hwDiffOn hGrad_bd
  -- Pressure bound
  have hDensB : Continuous (lateralAreaDensity b) := by
    unfold lateralAreaDensity
    exact (continuous_const.mul hb2.continuous).mul
      (Real.continuous_sqrt.comp (continuous_const.add ((hb2.of_le (by norm_num)).continuous_deriv_one.pow 2)))
  have hFinAx : IsFiniteMeasure (lateralAxialMeasure b 1) := by
    obtain ⟨Md, hMd⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hDensB.continuousOn
    refine ⟨?_⟩
    unfold lateralAxialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    calc
      ∫⁻ s in Ioo (-1 : ℝ) 1, ENNReal.ofReal (lateralAreaDensity b s)
          ≤ ∫⁻ _s in Ioo (-1 : ℝ) 1, ENNReal.ofReal (max Md 0) := by
            refine setLIntegral_mono' measurableSet_Ioo fun s hs => ENNReal.ofReal_le_ofReal ?_
            have hNn : 0 ≤ lateralAreaDensity b s := by
              unfold lateralAreaDensity
              exact mul_nonneg (mul_nonneg (by positivity) (hbPos _).le) (Real.sqrt_nonneg _)
            exact ((Real.norm_of_nonneg hNn).symm.trans_le
              (hMd s (Ioo_subset_Icc_self hs))).trans (le_max_left _ _)
      _ = ENNReal.ofReal (max Md 0) * volume (Ioo (-1 : ℝ) 1) := setLIntegral_const _ _
      _ < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hQ_memLp : MemLp q 2 (volume.restrict (unitSlab b 1)) := by
    refine continuousOn_unitSlab_memLp hbContAt (fun s hs => (hbBand s hs).2) ?_
    have hContAff : Continuous (affineMap R c) := (continuous_const_smul R).add continuous_const
    exact (hQ0.comp hContAff.continuousOn fun y hy => (hAff_closure y hy).2).const_smul R
  have hFt_memLp : MemLp F_t 2 (volume.restrict (unitSlab b 1)) := by
    refine continuousOn_unitSlab_memLp hbContAt (fun s hs => (hbBand s hs).2) ?_
    have hContAff : Continuous (affineMap R c) := (continuous_const_smul R).add continuous_const
    exact ((continuous_comparisonBodyForce hh hp' T).neg.continuousOn.comp hContAff.continuousOn
      fun _ _ => mem_univ _).const_smul (R ^ 2)
  have hg_memLp : MemLp (fun q_w : ℝ × Real.Angle => g_t (wallPoint b q_w.2 q_w.1)) 2
      (lateralMeasure b 1) := by
    have hWallBCont : Continuous (fun q_w : ℝ × Real.Angle => wallPoint b q_w.2 q_w.1) :=
      AppB.Lemma01LateralMeasure.continuous_wallPoint hb2.continuous
    have hContAff : Continuous (affineMap R c) := (continuous_const_smul R).add continuous_const
    have hgCont : Continuous (fun q_w : ℝ × Real.Angle => g_t (wallPoint b q_w.2 q_w.1)) :=
      ((continuous_comparisonWallTraction hh hp' T).neg.comp (hContAff.comp hWallBCont)).const_smul R
    obtain ⟨Mg, hMg⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
      (CompactSpace.isCompact_univ : IsCompact (univ : Set Real.Angle))).exists_bound_of_continuousOn
      hgCont.continuousOn
    have hOut0 : (lateralMeasure b 1) {q_w | q_w.1 ∉ Ioo (-1 : ℝ) 1} = 0 := by
      have h1 : (lateralAxialMeasure b 1) {s | s ∉ Ioo (-1 : ℝ) 1} = 0 := by
        rw [← ae_iff]
        unfold lateralAxialMeasure
        exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
      have hSetEq : {q_w : ℝ × Real.Angle | q_w.1 ∉ Ioo (-1 : ℝ) 1} =
          Prod.fst ⁻¹' (Ioo (-1 : ℝ) 1)ᶜ := rfl
      unfold lateralMeasure
      rw [hSetEq, Measure.prod_apply_symm (measurableSet_Ioo.compl.preimage measurable_fst)]
      simp_rw [show ∀ y : Real.Angle, ((fun x => (x, y)) ⁻¹' Prod.fst ⁻¹' (Ioo (-1 : ℝ) 1)ᶜ) =
        {s | s ∉ Ioo (-1 : ℝ) 1} from fun _ => rfl, h1, lintegral_zero]
    have hMemTop : MemLp (fun q_w : ℝ × Real.Angle => g_t (wallPoint b q_w.2 q_w.1)) ⊤
        (lateralMeasure b 1) := by
      refine memLp_top_of_bound hgCont.aestronglyMeasurable (max Mg 0) ?_
      filter_upwards [ae_iff.mp hOut0] with q_w hq_w
      exact (hMg q_w ⟨Ioo_subset_Icc_self hq_w, trivial⟩).trans (le_max_left _ _)
    have : IsFiniteMeasure (lateralMeasure b 1) := by unfold lateralMeasure; infer_instance
    exact hMemTop.mono_exponent (by norm_num)
  have : IsFiniteMeasure (volume.restrict (unitSlab b 1)) :=
    isFiniteMeasure_restrict.mpr hVolB.2.ne
  have hPress := unitSlabPressureConstant_spec hb2 hbPos hbBand hbSlope hbCurv
    hQ_memLp hDW_memLp
    (memLp_const (0 : Cartesian →L[ℝ] Cartesian) :
      MemLp (0 : Cartesian → Cartesian →L[ℝ] Cartesian) 2 (volume.restrict (unitSlab b 1)))
    hFt_memLp hg_memLp
    (fun v hv1 hvEnd => unitSlab_weakIdentity_of_comparisonDiff hh hp hs c v hv1 hvEnd)
  -- Relate `X^2` to `unitSlab b 1`
  have hX_scale : ∫ y in unitSlab b 1, strainDensity (fderiv ℝ w y) = R⁻¹ * X ^ 2 := by
    have hXnn : 0 ≤ ∫ x in D_j, strainDensity (DW x) := integral_nonneg fun _ => strainDensity_nonneg _
    rw [Real.sq_sqrt hXnn, hD_eq, (setIntegral_affineMap hR c (rampSlab hl (Ioo (c - R) (c + R)))
      (fun x => strainDensity (DW x))).2, preimage_doubledSlab_eq_unitSlab hp c, smul_eq_mul]
    have hUnitEq : unitSlab (radiusFrame (liftCircle L h) c (liftCircle L h c)) 1 = unitSlab b 1 := rfl
    rw [hUnitEq]
    have hFun : ∀ y ∈ unitSlab b 1, strainDensity (fderiv ℝ w y) =
        R ^ 2 * strainDensity (DW (affineMap R c y)) := fun y hy => by
      rw [hDW_eq y hy]
      have hStr (v : Cartesian) :
          ‖strain (R • DW (affineMap R c y)) v‖ ^ 2 =
            R ^ 2 * ‖strain (DW (affineMap R c y)) v‖ ^ 2 := by
        have hV : strain (R • DW (affineMap R c y)) v = R • strain (DW (affineMap R c y)) v := by
          ext i
          have hadj : (R • DW (affineMap R c y)).adjoint v i =
              R * (DW (affineMap R c y)).adjoint v i :=
            congrArg (fun M : Cartesian →L[ℝ] Cartesian => M v i) (realAdjointCLM.map_smul R _)
          simp only [strain, smul_apply, add_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hadj]
          ring
        rw [hV, norm_smul, mul_pow, Real.norm_of_nonneg hR.le]
      simp_rw [strainDensity, gradientDensity, hStr, ← Finset.mul_sum]
    rw [setIntegral_congr_fun hOpenB.measurableSet hFun, integral_const_mul]
    field_simp [hR.ne']
  have hXnn : 0 ≤ X := Real.sqrt_nonneg _
  have hYnn : 0 ≤ Y := Real.sqrt_nonneg _
  have hResCont : Continuous res := by
    have hJCont : Continuous (fun z => jetScale ν 6 (fun k => jet hl k z)) :=
      continuous_jetScale hν4 hh
    exact continuous_const.mul
      ((continuous_const.add ((continuous_const.div hh.continuous fun z => (hp' z).ne').abs)).mul
        (hJCont.rpow_const fun _ => Or.inr (by linarith)))
  have hRes2_int : IntegrableOn (fun z => res z ^ 2) E_j :=
    ((hResCont.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  -- Pointwise bounds for `F_t`, `F`, `g_t`, `g` using `res`
  have hForce_res_bound : ∀ y ∈ unitSlab b 1,
      ‖F_t y‖ ≤ (C_pt * (10 / 9 : ℝ) ^ 2 / C_res) * res (c + R * y 2) := fun y hy => by
    have hAff : affineMap R c y ∈ rampSlab hl (Ioo (c - R) (c + R)) := by
      rw [← preimage_doubledSlab_eq_unitSlab hp c] at hy; exact hy
    rw [rampSlab_liftCircle] at hAff
    have hrSq : rSq (affineMap R c y) ≤ hl ((affineMap R c y) 2) ^ 2 := by
      have h1 := (mem_liftedTube_iff hp).mp hAff.1
      have h2 : rSq (affineMap R c y) = ‖(periodicProjection L (affineMap R c y)).1‖ ^ 2 := by
        unfold rSq; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
      rw [h2]
      exact (sq_le_sq₀ (norm_nonneg _) (hp' _).le).mpr h1.le
    have hAx : (affineMap R c y) 2 = c + R * y 2 := by
      simp [affineMap, eAxial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hMemIoo : c + R * y 2 ∈ Ioo (c - R) (c + R) := by
      rw [← hAx]; exact hAff.2
    have hBnd := hR_band_E (c + R * y 2) (Ioo_subset_Icc_self hMemIoo)
    have hInv : (hl (c + R * y 2))⁻¹ ≤ (10 / 9 : ℝ) * R⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ (hp' _)]
      nlinarith [hBnd.1, inv_mul_cancel₀ hR.ne']
    have hPt := hForcePt (affineMap R c y) hrSq
    rw [hAx] at hPt
    dsimp only [F_t]
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hR.le 2), norm_neg]
    have hRes_eq : (1 + |T / hl (c + R * y 2)|) *
        jetScale ν 6 (fun k => jet hl k (c + R * y 2)) ^ ν = res (c + R * y 2) / C_res := by
      dsimp [res]; field_simp [hCres.ne']
    calc
      R ^ 2 * ‖comparisonBodyForce hl T (affineMap R c y)‖
          ≤ R ^ 2 * (C_pt * (hl (c + R * y 2))⁻¹ ^ 2 * (res (c + R * y 2) / C_res)) := by
            rw [← hRes_eq]
            exact mul_le_mul_of_nonneg_left hPt (pow_nonneg hR.le 2)
      _ ≤ R ^ 2 * (C_pt * ((10 / 9 : ℝ) * R⁻¹) ^ 2 * (res (c + R * y 2) / C_res)) := by
            have hSq : (hl (c + R * y 2))⁻¹ ^ 2 ≤ ((10 / 9 : ℝ) * R⁻¹) ^ 2 :=
              sq_le_sq₀ (inv_nonneg.mpr (hp' _).le) (by positivity) |>.mpr hInv
            gcongr
            exact div_nonneg (mul_nonneg hCres.le (mul_nonneg (by positivity)
              (Real.rpow_nonneg (jetScale_nonneg _ _ _) _))) hCres.le
      _ = (C_pt * (10 / 9 : ℝ) ^ 2 / C_res) * res (c + R * y 2) := by
            field_simp [hR.ne', hCres.ne']
  have hWall_res_bound : ∀ θ : Real.Angle, ∀ s ∈ Ioo (-1 : ℝ) 1,
      ‖g_t (wallPoint b θ s)‖ ≤ (C_pt * (10 / 9 : ℝ) / C_res) * res (c + R * s) := fun θ s hsI => by
    have hMemIoo : c + R * s ∈ Ioo (c - R) (c + R) := by
      rw [mem_Ioo] at hsI ⊢; exact ⟨by nlinarith, by nlinarith⟩
    have hBnd := hR_band_E (c + R * s) (Ioo_subset_Icc_self hMemIoo)
    have hInv : (hl (c + R * s))⁻¹ ≤ (10 / 9 : ℝ) * R⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ (hp' _)]
      nlinarith [hBnd.1, inv_mul_cancel₀ hR.ne']
    have hPt := hWallPt (c + R * s, θ)
    rw [wallPoint_affineMap hR c θ s] at hPt
    dsimp only [g_t]
    rw [norm_smul, Real.norm_of_nonneg hR.le, norm_neg]
    have hRes_eq : (1 + |T / hl (c + R * s)|) *
        jetScale ν 6 (fun k => jet hl k (c + R * s)) ^ ν = res (c + R * s) / C_res := by
      dsimp [res]; field_simp [hCres.ne']
    calc
      R * ‖comparisonWallTraction hl T (affineMap R c (wallPoint b θ s))‖
          ≤ R * (C_pt * (hl (c + R * s))⁻¹ * (res (c + R * s) / C_res)) := by
            rw [← hRes_eq]
            exact mul_le_mul_of_nonneg_left hPt hR.le
      _ ≤ R * (C_pt * ((10 / 9 : ℝ) * R⁻¹) * (res (c + R * s) / C_res)) := by
            gcongr
            exact div_nonneg (mul_nonneg hCres.le (mul_nonneg (by positivity)
              (Real.rpow_nonneg (jetScale_nonneg _ _ _) _))) hCres.le
      _ = (C_pt * (10 / 9 : ℝ) / C_res) * res (c + R * s) := by
            field_simp [hR.ne', hCres.ne']
  -- Bound `∫ unitSlab b 1, ‖F_t y‖ ^ 2 ≤ R⁻¹ * Y ^ 2`
  have hFt_normSq_le : ∫ y in unitSlab b 1, ‖F_t y‖ ^ 2 ≤ R⁻¹ * Y ^ 2 := by
    let C1 := C_pt * (10 / 9 : ℝ) ^ 2 * (11 / 10 : ℝ) * √(volume.real (Metric.ball (0 : Transverse) 1))
    have hC1_sq : (C_pt * (10 / 9 : ℝ) ^ 2 / C_res) ^ 2 *
        ((11 / 10 : ℝ) ^ 2 * volume.real (Metric.ball (0 : Transverse) 1)) ≤ 1 := by
      have hEq1 : (C_pt * (10 / 9 : ℝ) ^ 2 / C_res) ^ 2 *
          ((11 / 10 : ℝ) ^ 2 * volume.real (Metric.ball (0 : Transverse) 1)) = (C1 / C_res) ^ 2 := by
        dsimp [C1]
        simp only [div_pow, mul_pow]
        rw [Real.sq_sqrt (measureReal_nonneg : 0 ≤ volume.real (Metric.ball (0 : Transverse) 1))]
        ring
      rw [hEq1, sq_le_one_iff_abs_le_one, abs_of_nonneg (div_nonneg (by dsimp [C1]; positivity) hCres.le),
        div_le_one hCres]
      exact hC1_le
    have hUnit_eq : unitSlab b 1 = rampSlab b (Ioo (-1 : ℝ) 1) := by
      ext y; simp [unitSlab, rampSlab, transversePart, mem_Ioo, abs_lt]
    have hIntFn : IntegrableOn (fun y => ‖F_t y‖ ^ 2) (unitSlab b 1) :=
      (memLp_two_iff_integrable_sq_norm hFt_memLp.aestronglyMeasurable).mp hFt_memLp
    have hDomFn : IntegrableOn (fun y => (C_pt * (10 / 9 : ℝ) ^ 2 / C_res) ^ 2 * res (c + R * y 2) ^ 2)
        (unitSlab b 1) :=
      (((continuous_const.mul ((hResCont.comp (continuous_const.add
        (continuous_const.mul (EuclideanSpace.proj 2).continuous))).pow 2)).continuousOn).integrableOn_compact
        hBoundB.isCompact_closure).mono_set subset_closure
    have hRes_nn : ∀ z, 0 ≤ res z := fun z =>
      mul_nonneg hCres.le (mul_nonneg (by positivity) (Real.rpow_nonneg (jetScale_nonneg _ _ _) _))
    have hMono := setIntegral_mono_on hIntFn hDomFn hOpenB.measurableSet fun y hy => by
      have hBnd := hForce_res_bound y hy
      calc
        ‖F_t y‖ ^ 2 ≤ ((C_pt * (10 / 9 : ℝ) ^ 2 / C_res) * res (c + R * y 2)) ^ 2 :=
          sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (hRes_nn _)) |>.mpr hBnd
        _ = (C_pt * (10 / 9 : ℝ) ^ 2 / C_res) ^ 2 * res (c + R * y 2) ^ 2 := by ring
    have hDomR : (∫ y in unitSlab b 1, (C_pt * (10 / 9 : ℝ) ^ 2 / C_res) ^ 2 * res (c + R * y 2) ^ 2) =
        ∫ s in Ioo (-1 : ℝ) 1, ∫ _y in Metric.ball (0 : Transverse) (b s),
          (C_pt * (10 / 9 : ℝ) ^ 2 / C_res) ^ 2 * res (c + R * s) ^ 2 := by
      rw [hUnit_eq]
      exact setIntegral_rampSlab_eq_iterated hb2.continuous.measurable measurableSet_Ioo
        (hUnit_eq ▸ hDomFn)
    rw [hDomR] at hMono
    have hIterLe :
        (∫ s in Ioo (-1 : ℝ) 1, ∫ _y in Metric.ball (0 : Transverse) (b s),
          (C_pt * (10 / 9 : ℝ) ^ 2 / C_res) ^ 2 * res (c + R * s) ^ 2) ≤
        ∫ s in Ioo (-1 : ℝ) 1, res (c + R * s) ^ 2 := by
      have hDom1 : IntegrableOn (fun s => res (c + R * s) ^ 2) (Ioo (-1 : ℝ) 1) :=
        (((hResCont.comp (continuous_const.add (continuous_const.mul continuous_id))).pow 2).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hDomL : IntegrableOn (fun s => volume.real (Metric.ball (0 : Transverse) (b s)) *
          ((C_pt * (10 / 9 : ℝ) ^ 2 / C_res) ^ 2 * res (c + R * s) ^ 2)) (Ioo (-1 : ℝ) 1) := by
        have hVolC : Continuous (fun s => volume.real (Metric.ball (0 : Transverse) (b s))) := by
          have hEqV : (fun s => volume.real (Metric.ball (0 : Transverse) (b s))) =
              fun s => b s ^ 2 * volume.real (Metric.ball (0 : Transverse) 1) := funext fun s =>
            transverse_ball_volume_real (b s) (hbPos s).le
          rw [hEqV]
          exact (hb2.continuous.pow 2).mul continuous_const
        exact ((hVolC.mul (continuous_const.mul ((hResCont.comp (continuous_const.add
          (continuous_const.mul continuous_id))).pow 2))).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hEq1 : (fun s => ∫ _y in Metric.ball (0 : Transverse) (b s),
          (C_pt * (10 / 9 : ℝ) ^ 2 / C_res) ^ 2 * res (c + R * s) ^ 2) =
          fun s => volume.real (Metric.ball (0 : Transverse) (b s)) *
            ((C_pt * (10 / 9 : ℝ) ^ 2 / C_res) ^ 2 * res (c + R * s) ^ 2) := funext fun s => by
        rw [setIntegral_const, smul_eq_mul]
      rw [hEq1]
      refine setIntegral_mono_on hDomL hDom1 measurableSet_Ioo fun s hs => ?_
      rw [transverse_ball_volume_real (b s) (hbPos s).le]
      have hB2 : b s ^ 2 ≤ (11 / 10 : ℝ) ^ 2 :=
        sq_le_sq₀ (hbPos s).le (by positivity) |>.mpr (hbBand s hs).2
      calc
        (b s ^ 2 * volume.real (Metric.ball (0 : Transverse) 1)) *
            ((C_pt * (10 / 9 : ℝ) ^ 2 / C_res) ^ 2 * res (c + R * s) ^ 2)
            ≤ ((11 / 10 : ℝ) ^ 2 * volume.real (Metric.ball (0 : Transverse) 1)) *
                ((C_pt * (10 / 9 : ℝ) ^ 2 / C_res) ^ 2 * res (c + R * s) ^ 2) := by
              gcongr
        _ = ((C_pt * (10 / 9 : ℝ) ^ 2 / C_res) ^ 2 *
              ((11 / 10 : ℝ) ^ 2 * volume.real (Metric.ball (0 : Transverse) 1))) *
              res (c + R * s) ^ 2 := by ring
        _ ≤ 1 * res (c + R * s) ^ 2 := by
              exact mul_le_mul_of_nonneg_right hC1_sq (sq_nonneg _)
        _ = res (c + R * s) ^ 2 := one_mul _
    have hAffineRes : ∫ s in Ioo (-1 : ℝ) 1, res (c + R * s) ^ 2 = R⁻¹ * Y ^ 2 := by
      have hYnn2 : 0 ≤ ∫ z in E_j, res z ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have hPreIoo : (fun t => c + R * t) ⁻¹' Ioo (c - R) (c + R) = Ioo (-1 : ℝ) 1 := by
        ext t; simp only [mem_preimage, mem_Ioo]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by nlinarith⟩
        · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by nlinarith⟩
      have hAff := setIntegral_realAffine hR c (Ioo (c - R) (c + R)) (fun z => res z ^ 2)
      rw [hPreIoo, smul_eq_mul] at hAff
      dsimp only [Y]
      rw [Real.sq_sqrt hYnn2, hE_eq, hAff]
      field_simp [hR.ne']
    exact hMono.trans (hIterLe.trans_eq hAffineRes)
  -- Bound `∫ lateralMeasure b 1, ‖g_t‖ ^ 2 ≤ R⁻¹ * Y ^ 2`
  have hg_normSq_le : ∫ q_w : ℝ × Real.Angle,
      ‖g_t (wallPoint b q_w.2 q_w.1)‖ ^ 2 ∂lateralMeasure b 1 ≤ R⁻¹ * Y ^ 2 := by
    let C2 := C_pt * (10 / 9 : ℝ) * √(2 * Real.pi * (11 / 10 : ℝ) * √(1 + (1 / 100 : ℝ) ^ 2))
    have hC2_sq : (C_pt * (10 / 9 : ℝ) / C_res) ^ 2 *
        (2 * Real.pi * (11 / 10 : ℝ) * √(1 + (1 / 100 : ℝ) ^ 2)) ≤ 1 := by
      have hEq2 : (C_pt * (10 / 9 : ℝ) / C_res) ^ 2 *
          (2 * Real.pi * (11 / 10 : ℝ) * √(1 + (1 / 100 : ℝ) ^ 2)) = (C2 / C_res) ^ 2 := by
        dsimp [C2]
        simp only [div_pow, mul_pow]
        rw [Real.sq_sqrt (by positivity)]
        ring
      rw [hEq2, sq_le_one_iff_abs_le_one, abs_of_nonneg (div_nonneg (by dsimp [C2]; positivity) hCres.le),
        div_le_one hCres]
      exact hC2_le
    have hgSqInt : Integrable (fun q_w : ℝ × Real.Angle => ‖g_t (wallPoint b q_w.2 q_w.1)‖ ^ 2)
        (lateralMeasure b 1) :=
      (memLp_two_iff_integrable_sq_norm hg_memLp.aestronglyMeasurable).mp hg_memLp
    unfold lateralMeasure
    rw [integral_prod _ hgSqInt]
    unfold lateralAxialMeasure
    rw [integral_withDensity_eq_integral_toReal_smul₀
      hDensB.measurable.ennreal_ofReal.aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hDom1 : IntegrableOn (fun s => res (c + R * s) ^ 2) (Ioo (-1 : ℝ) 1) :=
      (((hResCont.comp (continuous_const.add (continuous_const.mul continuous_id))).pow 2).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hLhsInt : IntegrableOn (fun s => ENNReal.toReal (ENNReal.ofReal (lateralAreaDensity b s)) •
        ∫ θ : Real.Angle, ‖g_t (wallPoint b θ s)‖ ^ 2 ∂angleHaar) (Ioo (-1 : ℝ) 1) := by
      have h1 := hgSqInt.integral_prod_left
      dsimp only [lateralMeasure, lateralAxialMeasure] at h1
      rw [integrable_withDensity_iff hDensB.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
      exact h1.congr (ae_of_all _ fun s => by simp only [smul_eq_mul, mul_comm])
    have hLeIoo : (∫ s in Ioo (-1 : ℝ) 1,
        ENNReal.toReal (ENNReal.ofReal (lateralAreaDensity b s)) •
          ∫ θ : Real.Angle, ‖g_t (wallPoint b θ s)‖ ^ 2 ∂angleHaar) ≤
        ∫ s in Ioo (-1 : ℝ) 1, res (c + R * s) ^ 2 := by
      refine setIntegral_mono_on hLhsInt hDom1 measurableSet_Ioo fun s hs => ?_
      have hNnD : 0 ≤ lateralAreaDensity b s := by
        unfold lateralAreaDensity
        exact mul_nonneg (mul_nonneg (by positivity) (hbPos _).le) (Real.sqrt_nonneg _)
      rw [ENNReal.toReal_ofReal hNnD, smul_eq_mul]
      have hDensLe : lateralAreaDensity b s ≤ 2 * Real.pi * (11 / 10 : ℝ) * √(1 + (1 / 100 : ℝ) ^ 2) := by
        unfold lateralAreaDensity
        have hbS := (hbBand s hs).2
        have hdS : deriv b s ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
          have hd : |deriv b s| ≤ δ₀ := by
            have h1 : HasDerivAt b (deriv hl (c + R * s)) s := by
              have hLin : HasDerivAt (fun t => c + R * t) R s := by
                simpa using ((hasDerivAt_id s).const_mul R).const_add c
              exact (((hh.of_le (by norm_num) : ContDiff ℝ 1 hl).differentiable one_ne_zero _).hasDerivAt.comp s
                hLin).div_const R |>.congr_deriv (by field_simp [hR.ne']; ring)
            rw [h1.deriv]; exact hSlope _
          calc
            deriv b s ^ 2 = |deriv b s| ^ 2 := (sq_abs _).symm
            _ ≤ δ₀ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
            _ ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hδ₀.le hδ_bd 2
        gcongr
      have hAngLe : (∫ θ : Real.Angle, ‖g_t (wallPoint b θ s)‖ ^ 2 ∂angleHaar) ≤
          (C_pt * (10 / 9 : ℝ) / C_res) ^ 2 * res (c + R * s) ^ 2 := by
        have hPt : ∀ θ : Real.Angle, ‖g_t (wallPoint b θ s)‖ ^ 2 ≤
            (C_pt * (10 / 9 : ℝ) / C_res) ^ 2 * res (c + R * s) ^ 2 := fun θ => by
          have hRes_nn : 0 ≤ res (c + R * s) :=
            mul_nonneg hCres.le (mul_nonneg (by positivity) (Real.rpow_nonneg (jetScale_nonneg _ _ _) _))
          calc
            ‖g_t (wallPoint b θ s)‖ ^ 2
                ≤ ((C_pt * (10 / 9 : ℝ) / C_res) * res (c + R * s)) ^ 2 :=
                  sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) hRes_nn) |>.mpr
                    (hWall_res_bound θ s hs)
            _ = (C_pt * (10 / 9 : ℝ) / C_res) ^ 2 * res (c + R * s) ^ 2 := by ring
        have hIntθ : Integrable (fun θ : Real.Angle => ‖g_t (wallPoint b θ s)‖ ^ 2) angleHaar := by
          have hWallBCont : Continuous (fun θ : Real.Angle => wallPoint b θ s) :=
            (AppB.Lemma01LateralMeasure.continuous_wallPoint hb2.continuous).comp
              (continuous_const.prodMk continuous_id)
          have hContAff : Continuous (affineMap R c) := (continuous_const_smul R).add continuous_const
          let fnθ : Real.Angle → ℝ := fun θ => ‖g_t (wallPoint b θ s)‖ ^ 2
          have hContθ : Continuous fnθ :=
            (((continuous_comparisonWallTraction hh hp' T).neg.comp
              (hContAff.comp hWallBCont)).const_smul R).norm.pow 2
          exact hContθ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace fnθ)
        calc
          (∫ θ : Real.Angle, ‖g_t (wallPoint b θ s)‖ ^ 2 ∂angleHaar)
              ≤ ∫ _θ : Real.Angle, ((C_pt * (10 / 9 : ℝ) / C_res) ^ 2 * res (c + R * s) ^ 2) ∂angleHaar :=
                integral_mono hIntθ (integrable_const _) hPt
          _ = (C_pt * (10 / 9 : ℝ) / C_res) ^ 2 * res (c + R * s) ^ 2 := by
                rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      calc
        lateralAreaDensity b s * ∫ θ : Real.Angle, ‖g_t (wallPoint b θ s)‖ ^ 2 ∂angleHaar
            ≤ (2 * Real.pi * (11 / 10 : ℝ) * √(1 + (1 / 100 : ℝ) ^ 2)) *
                ((C_pt * (10 / 9 : ℝ) / C_res) ^ 2 * res (c + R * s) ^ 2) :=
              mul_le_mul hDensLe hAngLe (integral_nonneg fun _ => sq_nonneg _) (by positivity)
        _ = ((C_pt * (10 / 9 : ℝ) / C_res) ^ 2 *
              (2 * Real.pi * (11 / 10 : ℝ) * √(1 + (1 / 100 : ℝ) ^ 2))) * res (c + R * s) ^ 2 := by ring
        _ ≤ 1 * res (c + R * s) ^ 2 := mul_le_mul_of_nonneg_right hC2_sq (sq_nonneg _)
        _ = res (c + R * s) ^ 2 := one_mul _
    have hAffineRes : ∫ s in Ioo (-1 : ℝ) 1, res (c + R * s) ^ 2 = R⁻¹ * Y ^ 2 := by
      have hYnn2 : 0 ≤ ∫ z in E_j, res z ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have hPreIoo : (fun t => c + R * t) ⁻¹' Ioo (c - R) (c + R) = Ioo (-1 : ℝ) 1 := by
        ext t; simp only [mem_preimage, mem_Ioo]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by nlinarith, by nlinarith⟩
      have hAff := setIntegral_realAffine hR c (Ioo (c - R) (c + R)) (fun z => res z ^ 2)
      rw [hPreIoo, smul_eq_mul] at hAff
      dsimp only [Y]
      rw [Real.sq_sqrt hYnn2, hE_eq, hAff]
      field_simp [hR.ne']
    exact hLeIoo.trans_eq hAffineRes
  -- Scale back `‖F‖²`, `‖W_shift‖²`, `‖g‖²`, `‖Q‖²` to `D_j` and `V_j`
  have hF_D_normSq_le : ∫ x in D_j, ‖F x‖ ^ 2 ≤ R⁻¹ ^ 2 * Y ^ 2 := by
    rw [hD_eq, (setIntegral_affineMap hR c (rampSlab hl (Ioo (c - R) (c + R)))
      (fun x => ‖F x‖ ^ 2)).2, preimage_doubledSlab_eq_unitSlab hp c, smul_eq_mul]
    have hFun (y : Cartesian) : ‖F (affineMap R c y)‖ ^ 2 = (R⁻¹ ^ 4) * ‖F_t y‖ ^ 2 := by
      have hEq : F_t y = R ^ 2 • F (affineMap R c y) := rfl
      rw [hEq, norm_smul, Real.norm_of_nonneg (pow_nonneg hR.le 2), mul_pow]
      field_simp [hR.ne']
    simp_rw [hFun, integral_const_mul]
    calc
      R ^ 3 * (R⁻¹ ^ 4 * ∫ y in unitSlab b 1, ‖F_t y‖ ^ 2)
          = R⁻¹ * ∫ y in unitSlab b 1, ‖F_t y‖ ^ 2 := by field_simp [hR.ne']
      _ ≤ R⁻¹ * (R⁻¹ * Y ^ 2) := mul_le_mul_of_nonneg_left hFt_normSq_le (inv_nonneg.mpr hR.le)
      _ = R⁻¹ ^ 2 * Y ^ 2 := by ring
  have hW_D_normSq_le : √(∫ x in D_j, ‖W_shift x‖ ^ 2) ≤ unitSlabKornConstant * R * X := by
    rw [hD_eq, (setIntegral_affineMap hR c (rampSlab hl (Ioo (c - R) (c + R)))
      (fun x => ‖W_shift x‖ ^ 2)).2, preimage_doubledSlab_eq_unitSlab hp c, smul_eq_mul]
    simp_rw [hW_shift_eq]
    have hKorn1 : √(∫ y in unitSlab b 1, ‖w y‖ ^ 2) ≤
        unitSlabKornConstant * √(∫ y in unitSlab b 1, strainDensity (fderiv ℝ w y)) :=
      le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hKorn
    have hMulR : √(R ^ 3 * ∫ y in unitSlab b 1, ‖w y‖ ^ 2) =
        R * √R * √(∫ y in unitSlab b 1, ‖w y‖ ^ 2) := by
      rw [Real.sqrt_mul (pow_nonneg hR.le 3), show R ^ 3 = R ^ 2 * R by ring,
        Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
    rw [hMulR]
    rw [hX_scale, Real.sqrt_mul (inv_nonneg.mpr hR.le), Real.sqrt_sq hXnn] at hKorn1
    calc
      R * √R * √(∫ y in unitSlab b 1, ‖w y‖ ^ 2)
          ≤ R * √R * (unitSlabKornConstant * (√R⁻¹ * X)) :=
            mul_le_mul_of_nonneg_left hKorn1 (mul_nonneg hR.le (Real.sqrt_nonneg _))
      _ = unitSlabKornConstant * R * (√R * √R⁻¹) * X := by ring
      _ = unitSlabKornConstant * R * 1 * X := by
            rw [← Real.sqrt_mul hR.le, mul_inv_cancel₀ hR.ne', Real.sqrt_one]
      _ = unitSlabKornConstant * R * X := by ring
  have hQ_D_normSq_le : √(∫ x in D_j, Q x ^ 2) ≤ unitSlabPressureConstant * (X + 2 * Y) := by
    rw [hD_eq, (setIntegral_affineMap hR c (rampSlab hl (Ioo (c - R) (c + R)))
      (fun x => Q x ^ 2)).2, preimage_doubledSlab_eq_unitSlab hp c, smul_eq_mul]
    have hFun (y : Cartesian) : Q (affineMap R c y) ^ 2 = R⁻¹ ^ 2 * q y ^ 2 := by
      dsimp only [q]; field_simp [hR.ne']
    simp_rw [hFun, integral_const_mul]
    have hEqR : √(R ^ 3 * (R⁻¹ ^ 2 * ∫ y in unitSlab b 1, q y ^ 2)) =
        √R * √(∫ y in unitSlab b 1, q y ^ 2) := by
      rw [← mul_assoc, show R ^ 3 * R⁻¹ ^ 2 = R by field_simp [hR.ne'],
        Real.sqrt_mul hR.le]
    rw [hEqR]
    have hZeroG : ∫ y in unitSlab (radiusFrame (liftCircle L h) c (liftCircle L h c)) 1,
        gradientDensity (0 : Cartesian →L[ℝ] Cartesian) = 0 := by
      simp [gradientDensity]
    dsimp only [b] at hX_scale
    rw [hZeroG, Real.sqrt_zero, add_zero, hX_scale] at hPress
    have hP_le : √(∫ y in unitSlab b 1, q y ^ 2) ≤
        unitSlabPressureConstant * (√(R⁻¹ * X ^ 2) + √(R⁻¹ * Y ^ 2) + √(R⁻¹ * Y ^ 2)) := by
      refine hPress.trans (mul_le_mul_of_nonneg_left ?_ unitSlabPressureConstant_pos.le)
      gcongr
    have hR1X : √R * √(R⁻¹ * X ^ 2) = X := by
      rw [← Real.sqrt_mul hR.le, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul, Real.sqrt_sq hXnn]
    have hR1Y : √R * √(R⁻¹ * Y ^ 2) = Y := by
      rw [← Real.sqrt_mul hR.le, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul, Real.sqrt_sq hYnn]
    calc
      √R * √(∫ y in unitSlab b 1, q y ^ 2)
          ≤ √R * (unitSlabPressureConstant * (√(R⁻¹ * X ^ 2) + √(R⁻¹ * Y ^ 2) + √(R⁻¹ * Y ^ 2))) :=
            mul_le_mul_of_nonneg_left hP_le (Real.sqrt_nonneg _)
      _ = unitSlabPressureConstant * (√R * √(R⁻¹ * X ^ 2) + √R * √(R⁻¹ * Y ^ 2) + √R * √(R⁻¹ * Y ^ 2)) := by
            ring
      _ = unitSlabPressureConstant * (X + 2 * Y) := by rw [hR1X, hR1Y]; ring
  -- Cancellation of the constant shift `m • eAxial` in `U_j` and `V_j`
  have hh1 : ContDiff ℝ 1 hl := hh.of_le (by norm_num)
  have hDensCont : Continuous (lateralAreaDensity hl) := by
    unfold lateralAreaDensity
    exact (continuous_const.mul hh.continuous).mul
      (Real.continuous_sqrt.comp (continuous_const.add (hh1.continuous_deriv_one.pow 2)))
  let νU : Measure ℝ := (volume.restrict (innerTile hl c)).withDensity
    (fun z => ENNReal.ofReal (lateralAreaDensity hl z))
  have hMeasInner : MeasurableSet (innerTile hl c) := by
    dsimp only [innerTile]; exact measurableSet_Ico
  have hRestrU : (globalWallMeasure hl).restrict V_j = νU.prod angleHaar := by
    have hVJ_eq : V_j = innerTile hl c ×ˢ univ := by
      ext q_w
      exact ⟨fun h => ⟨h.2, trivial⟩, fun h => ⟨trivial, h.1⟩⟩
    unfold globalWallMeasure
    dsimp only [νU]
    rw [hVJ_eq, ← Measure.prod_restrict, Measure.restrict_univ]
    congr 1
    exact restrict_withDensity hMeasInner _
  have hFinU : IsFiniteMeasure νU := by
    obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := c - R / 2) (b := c + R / 2)).exists_bound_of_continuousOn
      hDensCont.continuousOn
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    calc
      ∫⁻ z in innerTile hl c, ENNReal.ofReal (lateralAreaDensity hl z)
          ≤ ∫⁻ _z in innerTile hl c, ENNReal.ofReal (max Mp 0) := by
            refine setLIntegral_mono' measurableSet_Ico fun z hz => ENNReal.ofReal_le_ofReal ?_
            have hNn : 0 ≤ lateralAreaDensity hl z := by
              unfold lateralAreaDensity
              exact mul_nonneg (mul_nonneg (by positivity) (hp' z).le) (Real.sqrt_nonneg _)
            exact ((Real.norm_of_nonneg hNn).symm.trans_le
              (hMp z ⟨hz.1, hz.2.le⟩)).trans (le_max_left _ _)
      _ = ENNReal.ofReal (max Mp 0) * volume (innerTile hl c) := setLIntegral_const _ _
      _ < ⊤ := by
          change ENNReal.ofReal (max Mp 0) * volume (Ico (c - R / 2) (c + R / 2)) < ⊤
          rw [Real.volume_Ico]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hMomShift0 :
      (∫ x in U_j, φ (x 2) * ⟪F x, m • eAxial⟫_ℝ) -
        (∫ q_w in V_j, φ q_w.1 * ⟪g q_w, m • eAxial⟫_ℝ ∂globalWallMeasure hl) = 0 := by
    have hBulkM :
        (∫ x in U_j, φ (x 2) * ⟪F x, m • eAxial⟫_ℝ) =
        m * ∫ z in innerTile hl c, φ z *
          ∫ y in Metric.ball (0 : Transverse) (hl z), (F (S02.Prop01Balance.sectionPoint y z)).ofLp 2 := by
      have hFun : (fun x : Cartesian => φ (x 2) * ⟪F x, m • eAxial⟫_ℝ) =
          fun x => m * (φ (x 2) * (F x).ofLp 2) := funext fun x => by
        simp [eAxial, real_inner_smul_right, EuclideanSpace.inner_single_right]; ring
      have hIntBM : IntegrableOn (fun x => φ (x 2) * (F x).ofLp 2) (rampSlab hl (innerTile hl c)) := by
        refine (hD_int_cont ?_).mono_set (hU_eq ▸ hU_sub_D)
        have hScrC : Continuous φ := by
          unfold φ screeningWeight
          exact Real.continuous_exp.comp (continuous_const.mul
            (AppB.ScreenedWeight.hasDerivAt_naturalCoordinate hh.continuous hp' z₀ |>
              fun hD => (continuous_iff_continuousAt.mpr fun z => (hD z).continuousAt).abs))
        exact (hScrC.comp (EuclideanSpace.proj 2).continuous).continuousOn.mul
          ((EuclideanSpace.proj 2).continuous.comp (continuous_comparisonBodyForce hh hp' T).neg).continuousOn
      rw [hFun, integral_const_mul, hU_eq, setIntegral_rampSlab_eq_iterated hh.continuous.measurable
        hMeasInner hIntBM]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ico fun z _ => ?_
      simp_rw [show ∀ y : Transverse, (S02.Prop01Balance.sectionPoint y z) 2 = z from fun _ => rfl]
      rw [integral_const_mul]
    have hWallM :
        (∫ q_w in V_j, φ q_w.1 * ⟪g q_w, m • eAxial⟫_ℝ ∂globalWallMeasure hl) =
        m * ∫ z in innerTile hl c, φ z * (lateralAreaDensity hl z *
          (g (z, 0)).ofLp 2) := by
      have hScrC : Continuous φ := by
        unfold φ screeningWeight
        exact Real.continuous_exp.comp (continuous_const.mul
          (AppB.ScreenedWeight.hasDerivAt_naturalCoordinate hh.continuous hp' z₀ |>
            fun hD => (continuous_iff_continuousAt.mpr fun z => (hD z).continuousAt).abs))
      have hPhiC : Continuous (fun q_w : ℝ × Real.Angle => φ q_w.1 * ⟪g q_w, m • eAxial⟫_ℝ) :=
        (hScrC.comp continuous_fst).mul
          (((continuous_comparisonWallTraction hh hp' T).comp
            (AppB.Lemma01LateralMeasure.continuous_wallPoint hh.continuous)).inner continuous_const)
      have hIntWallM : Integrable (fun q_w : ℝ × Real.Angle => φ q_w.1 * ⟪g q_w, m • eAxial⟫_ℝ)
          (νU.prod angleHaar) := by
        obtain ⟨Mb, hMb⟩ := ((isCompact_Icc (a := c - R / 2) (b := c + R / 2)).prod
          (CompactSpace.isCompact_univ : IsCompact (univ : Set Real.Angle))).exists_bound_of_continuousOn
          hPhiC.continuousOn
        refine Integrable.of_bound hPhiC.aestronglyMeasurable (max Mb 0) ?_
        have h1 : νU {z | z ∉ innerTile hl c} = 0 := by
          rw [← ae_iff]
          dsimp only [νU]
          exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ico)
        have h2 : (νU.prod angleHaar) {q_w | q_w.1 ∉ innerTile hl c} = 0 := by
          have hSetEq : {q_w : ℝ × Real.Angle | q_w.1 ∉ innerTile hl c} =
              Prod.fst ⁻¹' (innerTile hl c)ᶜ := rfl
          have hMeasI : MeasurableSet (innerTile hl c) := measurableSet_Ico
          rw [hSetEq, Measure.prod_apply_symm (hMeasI.compl.preimage measurable_fst)]
          simp_rw [show ∀ y : Real.Angle, ((fun x => (x, y)) ⁻¹' Prod.fst ⁻¹' (innerTile hl c)ᶜ) =
            {z | z ∉ innerTile hl c} from fun _ => rfl, h1, lintegral_zero]
        filter_upwards [ae_iff.mp h2] with q_w hq_w
        exact (hMb q_w ⟨Ico_subset_Icc_self hq_w, trivial⟩).trans (le_max_left _ _)
      rw [hRestrU, integral_prod _ hIntWallM]
      dsimp only [νU]
      rw [integral_withDensity_eq_integral_toReal_smul₀ hDensCont.measurable.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ico fun z _ => ?_
      have hNn : 0 ≤ lateralAreaDensity hl z := by
        unfold lateralAreaDensity
        exact mul_nonneg (mul_nonneg (by positivity) (hp' z).le) (Real.sqrt_nonneg _)
      have hIn (θ : Real.Angle) : φ z * ⟪g (z, θ), m • eAxial⟫_ℝ = m * (φ z * (g (z, 0)).ofLp 2) := by
        dsimp only [g]
        simp only [eAxial, real_inner_smul_right, EuclideanSpace.inner_single_right,
          comparisonWallTraction_wall_axial_eq, one_mul, RCLike.conj_to_real]
        ring
      simp_rw [hIn]
      rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
        ENNReal.toReal_ofReal hNn, smul_eq_mul]
      ring
    rw [hBulkM, hWallM, ← mul_sub]
    have hDiff :
        (∫ z in innerTile hl c, φ z *
          ∫ y in Metric.ball (0 : Transverse) (hl z), (F (S02.Prop01Balance.sectionPoint y z)).ofLp 2) -
        (∫ z in innerTile hl c, φ z * (lateralAreaDensity hl z * (g (z, 0)).ofLp 2)) = 0 := by
      have hZeroZ (z : ℝ) :
          (∫ y in Metric.ball (0 : Transverse) (hl z), (F (S02.Prop01Balance.sectionPoint y z)).ofLp 2) -
            lateralAreaDensity hl z * (g (z, 0)).ofLp 2 = 0 := by
        have hSlice := comparisonSliceMomentumSubTractionEqZero hh hp hs z
        dsimp only at hSlice
        simpa [F, g, T, stokesTension, hl, PiLp.neg_apply, mul_neg, sub_eq_add_neg] using hSlice
      have hScrC : Continuous φ := by
        unfold φ screeningWeight
        exact Real.continuous_exp.comp (continuous_const.mul
          (AppB.ScreenedWeight.hasDerivAt_naturalCoordinate hh.continuous hp' z₀ |>
            fun hD => (continuous_iff_continuousAt.mpr fun z => (hD z).continuousAt).abs))
      have hMbulkC : Continuous (fun z => ∫ y in Metric.ball (0 : Transverse) (hl z),
          (F (S02.Prop01Balance.sectionPoint y z)).ofLp 2) := by
        have hEq : (fun z => ∫ y in Metric.ball (0 : Transverse) (hl z),
            (F (S02.Prop01Balance.sectionPoint y z)).ofLp 2) =
            fun z => lateralAreaDensity hl z * (g (z, 0)).ofLp 2 := funext fun z => by
          linarith [hZeroZ z]
        rw [hEq]
        exact hDensCont.mul ((EuclideanSpace.proj 2).continuous.comp
          ((continuous_comparisonWallTraction hh hp' T).comp
            ((AppB.Lemma01LateralMeasure.continuous_wallPoint hh.continuous).comp
              (continuous_id.prodMk continuous_const))))
      have hMwallC : Continuous (fun z => lateralAreaDensity hl z * (g (z, 0)).ofLp 2) :=
        hDensCont.mul ((EuclideanSpace.proj 2).continuous.comp
          ((continuous_comparisonWallTraction hh hp' T).comp
            ((AppB.Lemma01LateralMeasure.continuous_wallPoint hh.continuous).comp
              (continuous_id.prodMk continuous_const))))
      have hI1 : IntegrableOn (fun z => φ z * ∫ y in Metric.ball (0 : Transverse) (hl z),
          (F (S02.Prop01Balance.sectionPoint y z)).ofLp 2) (innerTile hl c) :=
        ((hScrC.mul hMbulkC).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
      have hI2 : IntegrableOn (fun z => φ z * (lateralAreaDensity hl z * (g (z, 0)).ofLp 2))
          (innerTile hl c) :=
        ((hScrC.mul hMwallC).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
      rw [← integral_sub hI1 hI2]
      have hFun0 : ∀ z ∈ innerTile hl c,
          (φ z * ∫ y in Metric.ball (0 : Transverse) (hl z), (F (S02.Prop01Balance.sectionPoint y z)).ofLp 2) -
            φ z * (lateralAreaDensity hl z * (g (z, 0)).ofLp 2) = 0 := fun z _ => by
        rw [← mul_sub, hZeroZ z, mul_zero]
      rw [setIntegral_congr_fun hMeasInner hFun0, integral_zero]
    rw [hDiff, mul_zero]
  have hGlob := comparisonDiffScreenedEnergyIdentity hh hp hs z₀ hμ₀
  dsimp only at hGlob
  have hMeasU : MeasurableSet U_j := measurableSet_innerSlab T_tile (EuclideanSpace.proj 2).continuous.measurable
    hOpenU.measurableSet j
  have hMeasV : MeasurableSet V_j := measurableSet_innerSlab T_tile continuous_fst.measurable
    MeasurableSet.univ j
  have hIntP_U : IntegrableOn P U_j := hGlob.2.2.2.1.mono_set (fun _ hx => hx.1)
  have hAxShift0 : (∫ x in U_j, deriv φ (x 2) *
      ⟪AppB.ScreenedWeakBalance.axialStressColumn Q DW x, m • eAxial⟫_ℝ) = 0 := by
    have hFun : (fun x : Cartesian => deriv φ (x 2) *
        ⟪AppB.ScreenedWeakBalance.axialStressColumn Q DW x, m • eAxial⟫_ℝ) =
        fun x => m * (deriv φ (x 2) * (AppB.ScreenedWeakBalance.axialStressColumn Q DW x).ofLp 2) :=
      funext fun x => by simp [eAxial, real_inner_smul_right, EuclideanSpace.inner_single_right]; ring
    have hIntAx : IntegrableOn (fun x => deriv φ (x 2) *
        (AppB.ScreenedWeakBalance.axialStressColumn Q DW x).ofLp 2) U_j := by
      let S_cl : Set Cartesian := {x : Cartesian | x 2 ∈ Icc (c - R) (c + R)} ∩ liftedClosedTube h
      have hBdCl : IntegrableOn (fun x => (μ / ((9 / 10 : ℝ) * R)) *
          ‖stress 1 (Q x) (fderivWithin ℝ W (liftedClosedTube h) x) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))‖) U_j := by
        refine (hD_int_cont ?_).mono_set hU_sub_D
        exact (continuousOn_const : ContinuousOn (fun _ => μ / ((9 / 10 : ℝ) * R)) S_cl).mul
          (continuous_norm.comp_continuousOn
            ((continuousOn_stress_one (hQ0.mono (Set.inter_subset_right : S_cl ⊆ liftedClosedTube h))
              (hDWCl.mono (Set.inter_subset_right : S_cl ⊆ liftedClosedTube h))).clm_apply
              (continuousOn_const : ContinuousOn (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) S_cl)))
      have hBd : IntegrableOn (fun x => (μ / ((9 / 10 : ℝ) * R)) *
          ‖AppB.ScreenedWeakBalance.axialStressColumn Q DW x‖) U_j := by
        refine hBdCl.congr_fun (fun x hx => ?_) hMeasU
        have hxTube : x ∈ liftedTube h := hx.1
        have hfd : fderivWithin ℝ W (liftedClosedTube h) x = DW x :=
          (fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hxTube)
            (hW1.differentiableOn one_ne_zero _ (hSubU hxTube))).symm.trans
            (fderivWithin_of_isOpen hOpenU hxTube)
        change _ = (μ / ((9 / 10 : ℝ) * R)) * ‖stress 1 (Q x) (DW x) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))‖
        dsimp only
        rw [hfd]
      refine Integrable.mono' hBd ?_ ?_
      · have hC_st : ContinuousOn (fun x => (AppB.ScreenedWeakBalance.axialStressColumn Q DW x).ofLp 2) U_j := by
          have hEq : EqOn (fun x => (AppB.ScreenedWeakBalance.axialStressColumn Q DW x).ofLp 2)
              (fun x => (stress 1 (Q x) (fderivWithin ℝ W (liftedClosedTube h) x)
                (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).ofLp 2) U_j := fun x hx => by
            have hxTube : x ∈ liftedTube h := hx.1
            have hfd : fderivWithin ℝ W (liftedClosedTube h) x = DW x :=
              (fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hxTube)
                (hW1.differentiableOn one_ne_zero _ (hSubU hxTube))).symm.trans
                (fderivWithin_of_isOpen hOpenU hxTube)
            change (stress 1 (Q x) (DW x) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).ofLp 2 = _
            rw [← hfd]
          have hSubUj : U_j ⊆ liftedClosedTube h := fun _ hx => hSubU hx.1
          exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp_continuousOn
            ((continuousOn_stress_one (hQ0.mono hSubUj) (hDWCl.mono hSubUj)).clm_apply
              (continuousOn_const : ContinuousOn (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) U_j))).congr
            hEq
        exact ((measurable_deriv (f := φ)).comp (EuclideanSpace.proj 2).continuous.measurable).aestronglyMeasurable.mul
          (hC_st.aestronglyMeasurable hMeasU)
      · filter_upwards [ae_restrict_of_ae (ae_axial_ne z₀),
          ae_restrict_mem hMeasU] with x hne hx
        have hDφ := abs_deriv_screeningWeight hh.continuous hp' hμ₀.le hne
        have hφ1 : φ (x 2) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ₀.le) (abs_nonneg _))
        have hhlLo : (9 / 10 : ℝ) * R ≤ hl (x 2) :=
          (hR_band_E (x 2) (Ioo_subset_Icc_self (hInner_sub hx.2))).1
        have hDerBd : |deriv φ (x 2)| ≤ μ / ((9 / 10 : ℝ) * R) := by
          rw [le_div_iff₀ (mul_pos (by norm_num) hR)]
          calc
            |deriv φ (x 2)| * ((9 / 10 : ℝ) * R)
                ≤ |deriv φ (x 2)| * hl (x 2) :=
                  mul_le_mul_of_nonneg_left hhlLo (abs_nonneg _)
            _ = hl (x 2) * |deriv φ (x 2)| := mul_comm _ _
            _ = μ * φ (x 2) := hDφ
            _ ≤ μ * 1 := mul_le_mul_of_nonneg_left hφ1 hμ₀.le
            _ = μ := mul_one _
        have hCoord : |(AppB.ScreenedWeakBalance.axialStressColumn Q DW x).ofLp 2| ≤
            ‖AppB.ScreenedWeakBalance.axialStressColumn Q DW x‖ :=
          (Real.norm_eq_abs _).symm.trans_le
            (PiLp.norm_apply_le (AppB.ScreenedWeakBalance.axialStressColumn Q DW x) (2 : Fin 3))
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hDerBd hCoord (abs_nonneg _) (by positivity)
    rw [hFun, integral_const_mul, hU_eq, setIntegral_rampSlab_eq_iterated hh.continuous.measurable
      hMeasInner (hU_eq ▸ hIntAx)]
    have hZeroZ (z : ℝ) : (∫ y in Metric.ball (0 : Transverse) (hl z),
        deriv φ ((S02.Prop01Balance.sectionPoint y z) 2) *
          (AppB.ScreenedWeakBalance.axialStressColumn Q DW (S02.Prop01Balance.sectionPoint y z)).ofLp 2) = 0 := by
      have hAxZ := comparisonDiffSliceAxialResidualEqZero hh hp hs z
      dsimp only at hAxZ
      simp_rw [show ∀ y : Transverse, (S02.Prop01Balance.sectionPoint y z) 2 = z from fun _ => rfl]
      rw [integral_const_mul]
      have hAxZ' : (∫ y in Metric.ball (0 : Transverse) (hl z),
          (AppB.ScreenedWeakBalance.axialStressColumn Q DW (S02.Prop01Balance.sectionPoint y z)).ofLp 2) = 0 := by
        simpa only [Q, DW, W, T, stokesTension, hl] using hAxZ
      rw [hAxZ', mul_zero]
    rw [setIntegral_congr_fun hMeasInner (fun z _ => hZeroZ z),
      integral_zero, mul_zero]
  -- Rewrite `contribution j` in terms of `W_shift`
  have hInt1_U : IntegrableOn (fun x => φ (x 2) * ⟪F x, W x⟫_ℝ) U_j := hGlob.2.1.mono_set (fun _ hx => hx.1)
  have hInt1_Um : IntegrableOn (fun x => φ (x 2) * ⟪F x, m • eAxial⟫_ℝ) U_j := by
    refine (hD_int_cont ?_).mono_set hU_sub_D
    have hScrC : Continuous φ := by
      unfold φ screeningWeight
      exact Real.continuous_exp.comp (continuous_const.mul
        (AppB.ScreenedWeight.hasDerivAt_naturalCoordinate hh.continuous hp' z₀ |>
          fun hD => (continuous_iff_continuousAt.mpr fun z => (hD z).continuousAt).abs))
    exact ((hScrC.comp (EuclideanSpace.proj 2).continuous).mul
      (((continuous_comparisonBodyForce hh hp' T).neg).inner continuous_const)).continuousOn
  have hInt1_Us : IntegrableOn (fun x => φ (x 2) * ⟪F x, W_shift x⟫_ℝ) U_j := by
    have hSub : (fun x => φ (x 2) * ⟪F x, W_shift x⟫_ℝ) =
        fun x => φ (x 2) * ⟪F x, W x⟫_ℝ - φ (x 2) * ⟪F x, m • eAxial⟫_ℝ := funext fun x => by
      dsimp only [W_shift]; rw [inner_sub_right, mul_sub]
    rw [hSub]; exact hInt1_U.sub hInt1_Um
  have hInt2_V : IntegrableOn (fun q_w => φ q_w.1 * ⟪g q_w, W (wallPoint hl q_w.2 q_w.1)⟫_ℝ) V_j
      (globalWallMeasure hl) := hGlob.2.2.1.integrableOn
  have hInt2_Vm : IntegrableOn (fun q_w => φ q_w.1 * ⟪g q_w, m • eAxial⟫_ℝ) V_j
      (globalWallMeasure hl) := by
    have hScrC : Continuous φ := by
      unfold φ screeningWeight
      exact Real.continuous_exp.comp (continuous_const.mul
        (AppB.ScreenedWeight.hasDerivAt_naturalCoordinate hh.continuous hp' z₀ |>
          fun hD => (continuous_iff_continuousAt.mpr fun z => (hD z).continuousAt).abs))
    have hPhiC : Continuous (fun q_w : ℝ × Real.Angle => φ q_w.1 * ⟪g q_w, m • eAxial⟫_ℝ) :=
      (hScrC.comp continuous_fst).mul
        (((continuous_comparisonWallTraction hh hp' T).comp
          (AppB.Lemma01LateralMeasure.continuous_wallPoint hh.continuous)).inner continuous_const)
    obtain ⟨Mb, hMb⟩ := ((isCompact_Icc (a := c - R / 2) (b := c + R / 2)).prod
      (CompactSpace.isCompact_univ : IsCompact (univ : Set Real.Angle))).exists_bound_of_continuousOn
      hPhiC.continuousOn
    rw [IntegrableOn, hRestrU]
    refine Integrable.of_bound hPhiC.aestronglyMeasurable (max Mb 0) ?_
    have h1 : νU {z | z ∉ innerTile hl c} = 0 := by
      rw [← ae_iff]
      dsimp only [νU]
      exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ico)
    have h2 : (νU.prod angleHaar) {q_w | q_w.1 ∉ innerTile hl c} = 0 := by
      have hSetEq : {q_w : ℝ × Real.Angle | q_w.1 ∉ innerTile hl c} =
          Prod.fst ⁻¹' (innerTile hl c)ᶜ := rfl
      have hMeasI : MeasurableSet (innerTile hl c) := measurableSet_Ico
      rw [hSetEq, Measure.prod_apply_symm (hMeasI.compl.preimage measurable_fst)]
      simp_rw [show ∀ y : Real.Angle, ((fun x => (x, y)) ⁻¹' Prod.fst ⁻¹' (innerTile hl c)ᶜ) =
        {z | z ∉ innerTile hl c} from fun _ => rfl, h1, lintegral_zero]
    filter_upwards [ae_iff.mp h2] with q_w hq_w
    exact (hMb q_w ⟨Ico_subset_Icc_self hq_w, trivial⟩).trans (le_max_left _ _)
  have hIntP_m : IntegrableOn (fun x => deriv φ (x 2) *
      ⟪AppB.ScreenedWeakBalance.axialStressColumn Q DW x, m • eAxial⟫_ℝ) U_j := by
    have hEq : (fun x => deriv φ (x 2) *
        ⟪AppB.ScreenedWeakBalance.axialStressColumn Q DW x, m • eAxial⟫_ℝ) =
        fun x => m * (deriv φ (x 2) * (AppB.ScreenedWeakBalance.axialStressColumn Q DW x).ofLp 2) :=
      funext fun x => by simp [eAxial, real_inner_smul_right, EuclideanSpace.inner_single_right]; ring
    let S_cl : Set Cartesian := {x : Cartesian | x 2 ∈ Icc (c - R) (c + R)} ∩ liftedClosedTube h
    have hBdCl : IntegrableOn (fun x => |m| * (μ / ((9 / 10 : ℝ) * R)) *
        ‖stress 1 (Q x) (fderivWithin ℝ W (liftedClosedTube h) x) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))‖) U_j := by
      refine (hD_int_cont ?_).mono_set hU_sub_D
      exact (continuousOn_const : ContinuousOn (fun _ => |m| * (μ / ((9 / 10 : ℝ) * R))) S_cl).mul
        (continuous_norm.comp_continuousOn
          ((continuousOn_stress_one (hQ0.mono (Set.inter_subset_right : S_cl ⊆ liftedClosedTube h))
            (hDWCl.mono (Set.inter_subset_right : S_cl ⊆ liftedClosedTube h))).clm_apply
            (continuousOn_const : ContinuousOn (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) S_cl)))
    have hBd : IntegrableOn (fun x => |m| * (μ / ((9 / 10 : ℝ) * R)) *
        ‖AppB.ScreenedWeakBalance.axialStressColumn Q DW x‖) U_j := by
      refine hBdCl.congr_fun (fun x hx => ?_) hMeasU
      have hxTube : x ∈ liftedTube h := hx.1
      have hfd : fderivWithin ℝ W (liftedClosedTube h) x = DW x :=
        (fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hxTube)
          (hW1.differentiableOn one_ne_zero _ (hSubU hxTube))).symm.trans
          (fderivWithin_of_isOpen hOpenU hxTube)
      change _ = |m| * (μ / ((9 / 10 : ℝ) * R)) *
        ‖stress 1 (Q x) (DW x) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))‖
      dsimp only
      rw [hfd]
    refine Integrable.mono' hBd ?_ ?_
    · have hC_st : ContinuousOn (fun x => (AppB.ScreenedWeakBalance.axialStressColumn Q DW x).ofLp 2) U_j := by
        have hEq1 : EqOn (fun x => (AppB.ScreenedWeakBalance.axialStressColumn Q DW x).ofLp 2)
            (fun x => (stress 1 (Q x) (fderivWithin ℝ W (liftedClosedTube h) x)
              (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).ofLp 2) U_j := fun x hx => by
          have hxTube : x ∈ liftedTube h := hx.1
          have hfd : fderivWithin ℝ W (liftedClosedTube h) x = DW x :=
            (fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hxTube)
              (hW1.differentiableOn one_ne_zero _ (hSubU hxTube))).symm.trans
              (fderivWithin_of_isOpen hOpenU hxTube)
          change (stress 1 (Q x) (DW x) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).ofLp 2 = _
          rw [← hfd]
        have hSubUj : U_j ⊆ liftedClosedTube h := fun _ hx => hSubU hx.1
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp_continuousOn
          ((continuousOn_stress_one (hQ0.mono hSubUj) (hDWCl.mono hSubUj)).clm_apply
            (continuousOn_const : ContinuousOn (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) U_j))).congr
          hEq1
      rw [hEq]
      exact aestronglyMeasurable_const.mul
        (((measurable_deriv (f := φ)).comp (EuclideanSpace.proj 2).continuous.measurable).aestronglyMeasurable.mul
          (hC_st.aestronglyMeasurable hMeasU))
    · filter_upwards [ae_restrict_of_ae (ae_axial_ne z₀), ae_restrict_mem hMeasU] with x hne hx
      have hDφ := abs_deriv_screeningWeight hh.continuous hp' hμ₀.le hne
      have hφ1 : φ (x 2) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ₀.le) (abs_nonneg _))
      have hhlLo : (9 / 10 : ℝ) * R ≤ hl (x 2) :=
        (hR_band_E (x 2) (Ioo_subset_Icc_self (hInner_sub hx.2))).1
      have hDerBd : |deriv φ (x 2)| ≤ μ / ((9 / 10 : ℝ) * R) := by
        rw [le_div_iff₀ (mul_pos (by norm_num) hR)]
        calc
          |deriv φ (x 2)| * ((9 / 10 : ℝ) * R)
              ≤ |deriv φ (x 2)| * hl (x 2) := mul_le_mul_of_nonneg_left hhlLo (abs_nonneg _)
          _ = hl (x 2) * |deriv φ (x 2)| := mul_comm _ _
          _ = μ * φ (x 2) := hDφ
          _ ≤ μ * 1 := mul_le_mul_of_nonneg_left hφ1 hμ₀.le
          _ = μ := mul_one _
      have hEqPt := congrFun hEq x
      simp only [] at hEqPt
      rw [hEqPt, Real.norm_eq_abs, abs_mul, abs_mul]
      have hCoord : |(AppB.ScreenedWeakBalance.axialStressColumn Q DW x).ofLp 2| ≤
          ‖AppB.ScreenedWeakBalance.axialStressColumn Q DW x‖ :=
        (Real.norm_eq_abs _).symm.trans_le
          (PiLp.norm_apply_le (AppB.ScreenedWeakBalance.axialStressColumn Q DW x) (2 : Fin 3))
      calc
        |m| * (|deriv φ (x 2)| * |(AppB.ScreenedWeakBalance.axialStressColumn Q DW x).ofLp 2|)
            ≤ |m| * ((μ / ((9 / 10 : ℝ) * R)) * ‖AppB.ScreenedWeakBalance.axialStressColumn Q DW x‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hDerBd hCoord (abs_nonneg _) (by positivity)) (abs_nonneg _)
        _ = |m| * (μ / ((9 / 10 : ℝ) * R)) * ‖AppB.ScreenedWeakBalance.axialStressColumn Q DW x‖ := by ring
  have hShiftEq :
      ((∫ x in U_j, φ (x 2) * ⟪F x, W x⟫_ℝ) -
        (∫ q_w in V_j, φ q_w.1 * ⟪g q_w, W (wallPoint hl q_w.2 q_w.1)⟫_ℝ ∂globalWallMeasure hl) -
        (∫ x in U_j, P x)) =
      (∫ x in U_j, φ (x 2) * ⟪F x, W_shift x⟫_ℝ) -
        (∫ q_w in V_j, φ q_w.1 * ⟪g q_w, W_shift (wallPoint hl q_w.2 q_w.1)⟫_ℝ ∂globalWallMeasure hl) -
        (∫ x in U_j, deriv φ (x 2) * ⟪AppB.ScreenedWeakBalance.axialStressColumn Q DW x, W_shift x⟫_ℝ) := by
    have h1 : (∫ x in U_j, φ (x 2) * ⟪F x, W_shift x⟫_ℝ) =
        (∫ x in U_j, φ (x 2) * ⟪F x, W x⟫_ℝ) - (∫ x in U_j, φ (x 2) * ⟪F x, m • eAxial⟫_ℝ) := by
      have hEq : (fun x => φ (x 2) * ⟪F x, W_shift x⟫_ℝ) =
          fun x => φ (x 2) * ⟪F x, W x⟫_ℝ - φ (x 2) * ⟪F x, m • eAxial⟫_ℝ := funext fun x => by
        dsimp only [W_shift]; rw [inner_sub_right, mul_sub]
      rw [hEq, integral_sub hInt1_U hInt1_Um]
    have h2 : (∫ q_w in V_j, φ q_w.1 * ⟪g q_w, W_shift (wallPoint hl q_w.2 q_w.1)⟫_ℝ ∂globalWallMeasure hl) =
        (∫ q_w in V_j, φ q_w.1 * ⟪g q_w, W (wallPoint hl q_w.2 q_w.1)⟫_ℝ ∂globalWallMeasure hl) -
          (∫ q_w in V_j, φ q_w.1 * ⟪g q_w, m • eAxial⟫_ℝ ∂globalWallMeasure hl) := by
      have hEq : (fun q_w : ℝ × Real.Angle => φ q_w.1 * ⟪g q_w, W_shift (wallPoint hl q_w.2 q_w.1)⟫_ℝ) =
          fun q_w => φ q_w.1 * ⟪g q_w, W (wallPoint hl q_w.2 q_w.1)⟫_ℝ -
            φ q_w.1 * ⟪g q_w, m • eAxial⟫_ℝ := funext fun q_w => by
        dsimp only [W_shift]; rw [inner_sub_right, mul_sub]
      rw [hEq, integral_sub hInt2_V hInt2_Vm]
    have h3 : (∫ x in U_j, deriv φ (x 2) *
          ⟪AppB.ScreenedWeakBalance.axialStressColumn Q DW x, W_shift x⟫_ℝ) =
        (∫ x in U_j, P x) -
          (∫ x in U_j, deriv φ (x 2) *
            ⟪AppB.ScreenedWeakBalance.axialStressColumn Q DW x, m • eAxial⟫_ℝ) := by
      have hEq : (fun x => deriv φ (x 2) *
          ⟪AppB.ScreenedWeakBalance.axialStressColumn Q DW x, W_shift x⟫_ℝ) =
          fun x => P x - deriv φ (x 2) *
            ⟪AppB.ScreenedWeakBalance.axialStressColumn Q DW x, m • eAxial⟫_ℝ := funext fun x => by
        dsimp only [W_shift, P]; rw [inner_sub_right, mul_sub]
      rw [hEq, integral_sub hIntP_U hIntP_m]
    rw [h1, h2, h3]
    linarith [hMomShift0, hAxShift0]
  rw [hShiftEq]
  -- Bound each of the three shifted terms
  have hTerm1 : ∫ x in U_j, φ (x 2) * ⟪F x, W_shift x⟫_ℝ ≤
      unitSlabKornConstant * tileWeight hl μ z₀ c * (X * Y) := by
    have hF_U : IntegrableOn (fun x => ‖F x‖ ^ 2) U_j :=
      (hD_int_cont (((continuous_comparisonBodyForce hh hp' T).neg.norm.pow 2).continuousOn)).mono_set hU_sub_D
    have hW_U : IntegrableOn (fun x => ‖W_shift x‖ ^ 2) U_j :=
      (hD_int_cont (((hW1.continuousOn.sub (continuousOn_const (c := m • eAxial))).mono
        Set.inter_subset_right).norm.pow 2)).mono_set hU_sub_D
    have hCS := integral_mul_le_sqrt_mul_sqrt (ν := volume.restrict U_j)
      (fun x => norm_nonneg (F x)) (fun x => norm_nonneg (W_shift x))
      (((continuous_comparisonBodyForce hh hp' T).neg.norm).aestronglyMeasurable)
      ((((hW1.continuousOn.sub (continuousOn_const (c := m • eAxial))).mono
        (fun _ hx => hSubU hx.1)).norm).aestronglyMeasurable hMeasU)
      hF_U hW_U
    have hMonoU : ∫ x in U_j, φ (x 2) * ⟪F x, W_shift x⟫_ℝ ≤
        tileWeight hl μ z₀ c * ∫ x in U_j, ‖F x‖ * ‖W_shift x‖ := by
      rw [← integral_const_mul]
      refine integral_mono_ae hInt1_Us (hCS.1.const_mul _) ?_
      filter_upwards [ae_restrict_mem hMeasU] with x hxU
      calc
        φ (x 2) * ⟪F x, W_shift x⟫_ℝ
            ≤ φ (x 2) * (‖F x‖ * ‖W_shift x‖) :=
              mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (Real.exp_pos _).le
        _ ≤ tileWeight hl μ z₀ c * (‖F x‖ * ‖W_shift x‖) :=
              mul_le_mul_of_nonneg_right (hTileW_ge (x 2) hxU.2) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hF_D : IntegrableOn (fun x => ‖F x‖ ^ 2) D_j :=
      hD_int_cont (((continuous_comparisonBodyForce hh hp' T).neg.norm.pow 2).continuousOn)
    have hW_D : IntegrableOn (fun x => ‖W_shift x‖ ^ 2) D_j :=
      hD_int_cont (((hW1.continuousOn.sub (continuousOn_const (c := m • eAxial))).mono
        Set.inter_subset_right).norm.pow 2)
    have hF_le : √(∫ x in U_j, ‖F x‖ ^ 2) ≤ R⁻¹ * Y := by
      have h1 : ∫ x in U_j, ‖F x‖ ^ 2 ≤ ∫ x in D_j, ‖F x‖ ^ 2 :=
        setIntegral_mono_set hF_D (Eventually.of_forall fun _ => sq_nonneg _) hU_sub_D.eventuallyLE
      exact (Real.sqrt_le_sqrt h1).trans ((Real.sqrt_le_sqrt hF_D_normSq_le).trans_eq (by
        rw [← mul_pow, Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr hR.le) hYnn)]))
    have hW_le : √(∫ x in U_j, ‖W_shift x‖ ^ 2) ≤ unitSlabKornConstant * R * X := by
      have h1 : ∫ x in U_j, ‖W_shift x‖ ^ 2 ≤ ∫ x in D_j, ‖W_shift x‖ ^ 2 :=
        setIntegral_mono_set hW_D (Eventually.of_forall fun _ => sq_nonneg _) hU_sub_D.eventuallyLE
      exact (Real.sqrt_le_sqrt h1).trans hW_D_normSq_le
    calc
      ∫ x in U_j, φ (x 2) * ⟪F x, W_shift x⟫_ℝ
          ≤ tileWeight hl μ z₀ c * ∫ x in U_j, ‖F x‖ * ‖W_shift x‖ := hMonoU
      _ ≤ tileWeight hl μ z₀ c * (√(∫ x in U_j, ‖F x‖ ^ 2) * √(∫ x in U_j, ‖W_shift x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hCS.2 hTileW_nn
      _ ≤ tileWeight hl μ z₀ c * ((R⁻¹ * Y) * (unitSlabKornConstant * R * X)) := by gcongr
      _ = unitSlabKornConstant * tileWeight hl μ z₀ c * (X * Y) := by
            field_simp [hR.ne']
  -- Bound Term 2 (wall traction)
  have hTerm2 : -(∫ q_w in V_j, φ q_w.1 * ⟪g q_w, W_shift (wallPoint hl q_w.2 q_w.1)⟫_ℝ
      ∂globalWallMeasure hl) ≤ 2 * unitSlabKornConstant * tileWeight hl μ z₀ c * (X * Y) := by
    have hV_sub_E : V_j ⊆ E_j ×ˢ univ := fun q_w hq_w => ⟨hInner_sub hq_w.2, trivial⟩
    have hIntWallNorm : ∀ {fn : ℝ × Real.Angle → ℝ},
        Continuous (fun q_w => fn q_w) → (∀ q_w, 0 ≤ fn q_w) →
        IntegrableOn fn (E_j ×ˢ univ) (globalWallMeasure hl) := fun {fn} hfnC _ => by
      let νE : Measure ℝ := (volume.restrict E_j).withDensity
        (fun z => ENNReal.ofReal (lateralAreaDensity hl z))
      have hRestrE : (globalWallMeasure hl).restrict (E_j ×ˢ univ) = νE.prod angleHaar := by
        unfold globalWallMeasure
        dsimp only [νE]
        rw [hE_eq, ← Measure.prod_restrict, restrict_withDensity measurableSet_Ioo, Measure.restrict_univ]
      have hFinE : IsFiniteMeasure νE := by
        obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := c - R) (b := c + R)).exists_bound_of_continuousOn
          hDensCont.continuousOn
        refine ⟨?_⟩
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
        calc
          ∫⁻ z in E_j, ENNReal.ofReal (lateralAreaDensity hl z)
              ≤ ∫⁻ _z in E_j, ENNReal.ofReal (max Mp 0) := by
                refine setLIntegral_mono' measurableSet_Ioo fun z hz => ENNReal.ofReal_le_ofReal ?_
                have hNn : 0 ≤ lateralAreaDensity hl z := by
                  unfold lateralAreaDensity
                  exact mul_nonneg (mul_nonneg (by positivity) (hp' z).le) (Real.sqrt_nonneg _)
                exact ((Real.norm_of_nonneg hNn).symm.trans_le
                  (hMp z (Ioo_subset_Icc_self hz))).trans (le_max_left _ _)
          _ = ENNReal.ofReal (max Mp 0) * volume E_j := setLIntegral_const _ _
          _ < ⊤ := by rw [hE_eq, Real.volume_Ioo]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      obtain ⟨Mb, hMb⟩ := ((isCompact_Icc (a := c - R) (b := c + R)).prod
        (CompactSpace.isCompact_univ : IsCompact (univ : Set Real.Angle))).exists_bound_of_continuousOn
        hfnC.continuousOn
      rw [IntegrableOn, hRestrE]
      refine Integrable.of_bound hfnC.aestronglyMeasurable (max Mb 0) ?_
      have h1 : νE {z | z ∉ E_j} = 0 := by
        rw [← ae_iff]; dsimp only [νE]
        exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
      have h2 : (νE.prod angleHaar) {q_w | q_w.1 ∉ E_j} = 0 := by
        have hSetEq : {q_w : ℝ × Real.Angle | q_w.1 ∉ E_j} = Prod.fst ⁻¹' E_jᶜ := rfl
        have hMeasE : MeasurableSet E_j := by rw [hE_eq]; exact measurableSet_Ioo
        rw [hSetEq, Measure.prod_apply_symm (hMeasE.compl.preimage measurable_fst)]
        simp_rw [show ∀ y : Real.Angle, ((fun x => (x, y)) ⁻¹' Prod.fst ⁻¹' E_jᶜ) =
          {z | z ∉ E_j} from fun _ => rfl, h1, lintegral_zero]
      filter_upwards [ae_iff.mp h2] with q_w hq_w
      exact (hMb q_w ⟨Ioo_subset_Icc_self hq_w, trivial⟩).trans (le_max_left _ _)
    have hWallC : Continuous (fun q_w : ℝ × Real.Angle => wallPoint hl q_w.2 q_w.1) :=
      AppB.Lemma01LateralMeasure.continuous_wallPoint hh.continuous
    have hgC : Continuous (fun q_w : ℝ × Real.Angle => g q_w) :=
      (continuous_comparisonWallTraction hh hp' T).comp hWallC
    have hWwallC : Continuous (fun q_w : ℝ × Real.Angle => W_shift (wallPoint hl q_w.2 q_w.1)) := by
      have hSub : ∀ q_w : ℝ × Real.Angle, wallPoint hl q_w.2 q_w.1 ∈ liftedClosedTube h := fun q_w => by
        rw [mem_liftedClosedTube_iff_transverse hcb hp, wallPoint_eq]
        have hEqT : transversePart !₂[hl q_w.1 * q_w.2.cos, hl q_w.1 * q_w.2.sin, q_w.1] =
            !₂[hl q_w.1 * q_w.2.cos, hl q_w.1 * q_w.2.sin] := by ext i; fin_cases i <;> rfl
        rw [hEqT, ← sq_le_sq₀ (norm_nonneg _) (hp' _).le, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        change (hl q_w.1 * q_w.2.cos) ^ 2 + (hl q_w.1 * q_w.2.sin) ^ 2 ≤ hl q_w.1 ^ 2
        calc
          (hl q_w.1 * q_w.2.cos) ^ 2 + (hl q_w.1 * q_w.2.sin) ^ 2
              = hl q_w.1 ^ 2 * (q_w.2.cos ^ 2 + q_w.2.sin ^ 2) := by ring
          _ = hl q_w.1 ^ 2 * 1 := by rw [Real.Angle.cos_sq_add_sin_sq]
          _ ≤ hl q_w.1 ^ 2 := (mul_one _).le
      exact continuous_iff_continuousAt.mpr fun q_w =>
        (((hW1.continuousOn.sub (continuousOn_const (c := m • eAxial))).comp hWallC.continuousOn
          (fun p _ => hSub p)) q_w (mem_univ q_w)).continuousAt univ_mem
    have hg2_V : IntegrableOn (fun q_w => ‖g q_w‖ ^ 2) V_j (globalWallMeasure hl) :=
      (hIntWallNorm (hgC.norm.pow 2) (fun _ => sq_nonneg _)).mono_set hV_sub_E
    have hW2_V : IntegrableOn (fun q_w => ‖W_shift (wallPoint hl q_w.2 q_w.1)‖ ^ 2) V_j
        (globalWallMeasure hl) :=
      (hIntWallNorm (hWwallC.norm.pow 2) (fun _ => sq_nonneg _)).mono_set hV_sub_E
    have hCS_wall := integral_mul_le_sqrt_mul_sqrt (ν := (globalWallMeasure hl).restrict V_j)
      (fun q_w => norm_nonneg (g q_w))
      (fun q_w => norm_nonneg (W_shift (wallPoint hl q_w.2 q_w.1)))
      hgC.norm.aestronglyMeasurable hWwallC.norm.aestronglyMeasurable hg2_V hW2_V
    have hInt2_Vs : IntegrableOn (fun q_w => φ q_w.1 * ⟪g q_w, W_shift (wallPoint hl q_w.2 q_w.1)⟫_ℝ) V_j
        (globalWallMeasure hl) := by
      have hSub : (fun q_w => φ q_w.1 * ⟪g q_w, W_shift (wallPoint hl q_w.2 q_w.1)⟫_ℝ) =
          fun q_w => φ q_w.1 * ⟪g q_w, W (wallPoint hl q_w.2 q_w.1)⟫_ℝ -
            φ q_w.1 * ⟪g q_w, m • eAxial⟫_ℝ := funext fun q_w => by
        dsimp only [W_shift]; rw [inner_sub_right, mul_sub]
      rw [hSub]; exact hInt2_V.sub hInt2_Vm
    have hNegMono : -(∫ q_w in V_j, φ q_w.1 * ⟪g q_w, W_shift (wallPoint hl q_w.2 q_w.1)⟫_ℝ
        ∂globalWallMeasure hl) ≤ tileWeight hl μ z₀ c *
          ∫ q_w in V_j, ‖g q_w‖ * ‖W_shift (wallPoint hl q_w.2 q_w.1)‖ ∂globalWallMeasure hl := by
      rw [← integral_neg, ← integral_const_mul]
      refine integral_mono_ae hInt2_Vs.neg (hCS_wall.1.const_mul _) ?_
      filter_upwards [ae_restrict_mem hMeasV] with q_w hq_w
      calc
        -(φ q_w.1 * ⟪g q_w, W_shift (wallPoint hl q_w.2 q_w.1)⟫_ℝ)
            ≤ φ q_w.1 * |⟪g q_w, W_shift (wallPoint hl q_w.2 q_w.1)⟫_ℝ| := by
              rw [← mul_neg]
              exact mul_le_mul_of_nonneg_left (neg_le_abs _) (Real.exp_pos _).le
        _ ≤ φ q_w.1 * (‖g q_w‖ * ‖W_shift (wallPoint hl q_w.2 q_w.1)‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (Real.exp_pos _).le
        _ ≤ tileWeight hl μ z₀ c * (‖g q_w‖ * ‖W_shift (wallPoint hl q_w.2 q_w.1)‖) :=
              mul_le_mul_of_nonneg_right (hTileW_ge q_w.1 hq_w.2) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hE_wall_disint (fn : ℝ × Real.Angle → ℝ) (hfnC : Continuous fn) (hfn0 : ∀ q_w, 0 ≤ fn q_w) :
        ∫ q_w in E_j ×ˢ univ, fn q_w ∂globalWallMeasure hl =
          R ^ 2 * ∫ q_w : ℝ × Real.Angle,
            fn (c + R * q_w.1, q_w.2) ∂lateralMeasure b 1 := by
      let νE : Measure ℝ := (volume.restrict E_j).withDensity
        (fun z => ENNReal.ofReal (lateralAreaDensity hl z))
      have hRestrE : (globalWallMeasure hl).restrict (E_j ×ˢ univ) = νE.prod angleHaar := by
        unfold globalWallMeasure
        dsimp only [νE]
        rw [hE_eq, ← Measure.prod_restrict, restrict_withDensity measurableSet_Ioo, Measure.restrict_univ]
      have hIntE := hIntWallNorm hfnC hfn0
      rw [IntegrableOn, hRestrE] at hIntE
      rw [hRestrE, integral_prod _ hIntE]
      dsimp only [νE]
      rw [integral_withDensity_eq_integral_toReal_smul₀ hDensCont.measurable.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hPreIoo : (fun t => c + R * t) ⁻¹' E_j = Ioo (-1 : ℝ) 1 := by
        ext t; simp only [mem_preimage, hE_eq, mem_Ioo]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by nlinarith only [h1, hR], by nlinarith only [h2, hR]⟩
      rw [setIntegral_realAffine hR c E_j, hPreIoo, smul_eq_mul]
      have hDensB : Continuous (lateralAreaDensity b) := by
        unfold lateralAreaDensity
        exact (continuous_const.mul hb2.continuous).mul
          (Real.continuous_sqrt.comp (continuous_const.add ((hb2.of_le (by norm_num)).continuous_deriv_one.pow 2)))
      have hRightInt : Integrable (fun q_w : ℝ × Real.Angle => fn (c + R * q_w.1, q_w.2)) (lateralMeasure b 1) := by
        have hFinAx : IsFiniteMeasure (lateralAxialMeasure b 1) := by
          obtain ⟨Md, hMd⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
            hDensB.continuousOn
          refine ⟨?_⟩
          unfold lateralAxialMeasure
          rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
          calc
            ∫⁻ s in Ioo (-1 : ℝ) 1, ENNReal.ofReal (lateralAreaDensity b s)
                ≤ ∫⁻ _s in Ioo (-1 : ℝ) 1, ENNReal.ofReal (max Md 0) := by
                  refine setLIntegral_mono' measurableSet_Ioo fun s hs => ENNReal.ofReal_le_ofReal ?_
                  have hNn : 0 ≤ lateralAreaDensity b s := by
                    unfold lateralAreaDensity
                    exact mul_nonneg (mul_nonneg (by positivity) (hbPos _).le) (Real.sqrt_nonneg _)
                  exact ((Real.norm_of_nonneg hNn).symm.trans_le
                    (hMd s (Ioo_subset_Icc_self hs))).trans (le_max_left _ _)
            _ = ENNReal.ofReal (max Md 0) * volume (Ioo (-1 : ℝ) 1) := setLIntegral_const _ _
            _ < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
        obtain ⟨Mb, hMb⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
          (CompactSpace.isCompact_univ : IsCompact (univ : Set Real.Angle))).exists_bound_of_continuousOn
          (hfnC.comp ((continuous_const.add (continuous_const.mul continuous_fst)).prodMk continuous_snd)).continuousOn
        have : IsFiniteMeasure (lateralMeasure b 1) := by unfold lateralMeasure; infer_instance
        refine Integrable.of_bound
          (hfnC.comp ((continuous_const.add (continuous_const.mul continuous_fst)).prodMk continuous_snd)).aestronglyMeasurable
          (max Mb 0) ?_
        have h1 : (lateralAxialMeasure b 1) {s | s ∉ Ioo (-1 : ℝ) 1} = 0 := by
          rw [← ae_iff]; unfold lateralAxialMeasure
          exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
        have h2 : (lateralMeasure b 1) {q_w | q_w.1 ∉ Ioo (-1 : ℝ) 1} = 0 := by
          have hSetEq : {q_w : ℝ × Real.Angle | q_w.1 ∉ Ioo (-1 : ℝ) 1} =
              Prod.fst ⁻¹' (Ioo (-1 : ℝ) 1)ᶜ := rfl
          unfold lateralMeasure
          rw [hSetEq, Measure.prod_apply_symm (measurableSet_Ioo.compl.preimage measurable_fst)]
          simp_rw [show ∀ y : Real.Angle, ((fun x => (x, y)) ⁻¹' Prod.fst ⁻¹' (Ioo (-1 : ℝ) 1)ᶜ) =
            {s | s ∉ Ioo (-1 : ℝ) 1} from fun _ => rfl, h1, lintegral_zero]
        filter_upwards [ae_iff.mp h2] with q_w hq_w
        exact (hMb q_w ⟨Ioo_subset_Icc_self hq_w, trivial⟩).trans (le_max_left _ _)
      unfold lateralMeasure
      rw [integral_prod _ hRightInt]
      unfold lateralAxialMeasure
      rw [integral_withDensity_eq_integral_toReal_smul₀
        hDensB.measurable.ennreal_ofReal.aemeasurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
        ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
      have hNn1 : 0 ≤ lateralAreaDensity hl (c + R * s) := by
        unfold lateralAreaDensity
        exact mul_nonneg (mul_nonneg (by positivity) (hp' _).le) (Real.sqrt_nonneg _)
      have hNn2 : 0 ≤ lateralAreaDensity b s := by
        unfold lateralAreaDensity
        exact mul_nonneg (mul_nonneg (by positivity) (hbPos _).le) (Real.sqrt_nonneg _)
      rw [ENNReal.toReal_ofReal hNn1, ENNReal.toReal_ofReal hNn2, smul_eq_mul, smul_eq_mul,
        lateralAreaDensity_radiusFrame (hh1.differentiable one_ne_zero) hR c s]
      ring
    have hg_V_le : ∫ q_w in V_j, ‖g q_w‖ ^ 2 ∂globalWallMeasure hl ≤ R⁻¹ * Y ^ 2 := by
      have hSub : ∫ q_w in V_j, ‖g q_w‖ ^ 2 ∂globalWallMeasure hl ≤
          ∫ q_w in E_j ×ˢ univ, ‖g q_w‖ ^ 2 ∂globalWallMeasure hl :=
        setIntegral_mono_set (hIntWallNorm (hgC.norm.pow 2) (fun _ => sq_nonneg _))
          (Eventually.of_forall fun _ => sq_nonneg _) hV_sub_E.eventuallyLE
      rw [hE_wall_disint (fun q_w => ‖g q_w‖ ^ 2) (hgC.norm.pow 2) (fun _ => sq_nonneg _)] at hSub
      have hEqg : (fun q_w : ℝ × Real.Angle => ‖g (c + R * q_w.1, q_w.2)‖ ^ 2) =
          fun q_w => R⁻¹ ^ 2 * ‖g_t (wallPoint b q_w.2 q_w.1)‖ ^ 2 := funext fun q_w => by
        have hWg : g (c + R * q_w.1, q_w.2) = -(R⁻¹ • g_t (wallPoint b q_w.2 q_w.1)) := by
          dsimp only [g, g_t]
          rw [wallPoint_affineMap hR c q_w.2 q_w.1]
          change comparisonWallTraction hl T (affineMap R c (wallPoint b q_w.2 q_w.1)) =
            -(R⁻¹ • (R • -comparisonWallTraction hl T (affineMap R c (wallPoint b q_w.2 q_w.1))))
          rw [inv_smul_smul₀ hR.ne', neg_neg]
        rw [hWg, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), mul_pow]
      rw [hEqg, integral_const_mul] at hSub
      calc
        ∫ q_w in V_j, ‖g q_w‖ ^ 2 ∂globalWallMeasure hl
            ≤ R ^ 2 * (R⁻¹ ^ 2 * ∫ q_w : ℝ × Real.Angle,
                ‖g_t (wallPoint b q_w.2 q_w.1)‖ ^ 2 ∂lateralMeasure b 1) := hSub
        _ = ∫ q_w : ℝ × Real.Angle, ‖g_t (wallPoint b q_w.2 q_w.1)‖ ^ 2 ∂lateralMeasure b 1 := by
              field_simp [hR.ne']
        _ ≤ R⁻¹ * Y ^ 2 := hg_normSq_le
    have hW_V_le : ∫ q_w in V_j, ‖W_shift (wallPoint hl q_w.2 q_w.1)‖ ^ 2 ∂globalWallMeasure hl ≤
        4 * unitSlabKornConstant ^ 2 * R * X ^ 2 := by
      have hSub : ∫ q_w in V_j, ‖W_shift (wallPoint hl q_w.2 q_w.1)‖ ^ 2 ∂globalWallMeasure hl ≤
          ∫ q_w in E_j ×ˢ univ, ‖W_shift (wallPoint hl q_w.2 q_w.1)‖ ^ 2 ∂globalWallMeasure hl :=
        setIntegral_mono_set (hIntWallNorm (hWwallC.norm.pow 2) (fun _ => sq_nonneg _))
          (Eventually.of_forall fun _ => sq_nonneg _) hV_sub_E.eventuallyLE
      rw [hE_wall_disint (fun q_w => ‖W_shift (wallPoint hl q_w.2 q_w.1)‖ ^ 2)
        (hWwallC.norm.pow 2) (fun _ => sq_nonneg _)] at hSub
      have hEqW : (fun q_w : ℝ × Real.Angle => ‖W_shift (wallPoint hl q_w.2 (c + R * q_w.1))‖ ^ 2) =
          fun q_w => ‖w (wallPoint b q_w.2 q_w.1)‖ ^ 2 := funext fun q_w => by
        rw [wallPoint_affineMap hR c q_w.2 q_w.1, hW_shift_eq]
      change ∫ q_w in V_j, ‖W_shift (wallPoint hl q_w.2 q_w.1)‖ ^ 2 ∂globalWallMeasure hl ≤ _ at hSub
      rw [show (fun q_w : ℝ × Real.Angle => ‖W_shift (wallPoint hl q_w.2 (c + R * q_w.1))‖ ^ 2) =
          fun q_w => ‖w (wallPoint b q_w.2 q_w.1)‖ ^ 2 from hEqW] at hSub
      have hKornBoth : ∫ y in unitSlab b 1, ‖w y‖ ^ 2 + gradientDensity (fderiv ℝ w y) ≤
          unitSlabKornConstant ^ 2 * (R⁻¹ * X ^ 2) := by
        have hIW : IntegrableOn (fun y => ‖w y‖ ^ 2) (unitSlab b 1) :=
          (memLp_two_iff_integrable_sq_norm hW_shift_memLp.aestronglyMeasurable).mp hW_shift_memLp
        have hIG : IntegrableOn (fun y => gradientDensity (fderiv ℝ w y)) (unitSlab b 1) := by
          have hEqG : (fun y => gradientDensity (fderiv ℝ w y)) =
              fun y => ∑ k : Fin 3, ‖(fderiv ℝ w y) (EuclideanSpace.single k (1 : ℝ))‖ ^ 2 := by
            funext y; rfl
          have hS : IntegrableOn (fun y => ∑ k : Fin 3,
              ‖(fderiv ℝ w y) (EuclideanSpace.single k (1 : ℝ))‖ ^ 2) (unitSlab b 1) := by
            refine integrable_finsetSum Finset.univ fun k _ => ?_
            have hAk := (ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single k (1 : ℝ))).comp_memLp' hDW_memLp
            exact (memLp_two_iff_integrable_sq_norm hAk.aestronglyMeasurable).mp hAk
          rwa [← hEqG] at hS
        rw [integral_add hIW hIG]
        have hK2 := sq_le_sq₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (mul_nonneg unitSlabKornConstant_pos.le (Real.sqrt_nonneg _)) |>.mpr hKorn
        have hN1 : 0 ≤ ∫ y in unitSlab b 1, ‖w y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
        have hN2 : 0 ≤ ∫ y in unitSlab b 1, gradientDensity (fderiv ℝ w y) :=
          integral_nonneg fun _ => by unfold gradientDensity; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hN3 : 0 ≤ ∫ y in unitSlab b 1, strainDensity (fderiv ℝ w y) :=
          integral_nonneg fun _ => strainDensity_nonneg _
        rw [add_sq, Real.sq_sqrt hN1, Real.sq_sqrt hN2, mul_pow, Real.sq_sqrt hN3, hX_scale] at hK2
        nlinarith only [hK2, mul_nonneg (Real.sqrt_nonneg (∫ y in unitSlab b 1, ‖w y‖ ^ 2))
          (Real.sqrt_nonneg (∫ y in unitSlab b 1, gradientDensity (fderiv ℝ w y)))]
      calc
        ∫ q_w in V_j, ‖W_shift (wallPoint hl q_w.2 q_w.1)‖ ^ 2 ∂globalWallMeasure hl
            ≤ R ^ 2 * ∫ q_w : ℝ × Real.Angle, ‖w (wallPoint b q_w.2 q_w.1)‖ ^ 2 ∂lateralMeasure b 1 := hSub
        _ ≤ R ^ 2 * (4 * ∫ y in unitSlab b 1, ‖w y‖ ^ 2 + gradientDensity (fderiv ℝ w y)) :=
              mul_le_mul_of_nonneg_left hTrace (sq_nonneg R)
        _ ≤ R ^ 2 * (4 * (unitSlabKornConstant ^ 2 * (R⁻¹ * X ^ 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKornBoth (by norm_num)) (sq_nonneg R)
        _ = 4 * unitSlabKornConstant ^ 2 * R * X ^ 2 := by field_simp [hR.ne']
    have hProdSq : (∫ q_w in V_j, ‖g q_w‖ ^ 2 ∂globalWallMeasure hl) *
        (∫ q_w in V_j, ‖W_shift (wallPoint hl q_w.2 q_w.1)‖ ^ 2 ∂globalWallMeasure hl) ≤
        (2 * unitSlabKornConstant * X * Y) ^ 2 := by
      calc
        (∫ q_w in V_j, ‖g q_w‖ ^ 2 ∂globalWallMeasure hl) *
            (∫ q_w in V_j, ‖W_shift (wallPoint hl q_w.2 q_w.1)‖ ^ 2 ∂globalWallMeasure hl)
            ≤ (R⁻¹ * Y ^ 2) * (4 * unitSlabKornConstant ^ 2 * R * X ^ 2) :=
              mul_le_mul hg_V_le hW_V_le (integral_nonneg fun _ => sq_nonneg _) (by positivity)
        _ = (2 * unitSlabKornConstant * X * Y) ^ 2 := by field_simp [hR.ne']; ring
    have hSqrtProd : √(∫ q_w in V_j, ‖g q_w‖ ^ 2 ∂globalWallMeasure hl) *
        √(∫ q_w in V_j, ‖W_shift (wallPoint hl q_w.2 q_w.1)‖ ^ 2 ∂globalWallMeasure hl) ≤
        2 * unitSlabKornConstant * (X * Y) := by
      rw [← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
      have hNnProd : 0 ≤ 2 * unitSlabKornConstant * X * Y :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) unitSlabKornConstant_pos.le) hXnn) hYnn
      exact (Real.sqrt_le_sqrt hProdSq).trans_eq (by rw [Real.sqrt_sq hNnProd]; ring)
    calc
      -(∫ q_w in V_j, φ q_w.1 * ⟪g q_w, W_shift (wallPoint hl q_w.2 q_w.1)⟫_ℝ ∂globalWallMeasure hl)
          ≤ tileWeight hl μ z₀ c *
              ∫ q_w in V_j, ‖g q_w‖ * ‖W_shift (wallPoint hl q_w.2 q_w.1)‖ ∂globalWallMeasure hl := hNegMono
      _ ≤ tileWeight hl μ z₀ c * (√(∫ q_w in V_j, ‖g q_w‖ ^ 2 ∂globalWallMeasure hl) *
            √(∫ q_w in V_j, ‖W_shift (wallPoint hl q_w.2 q_w.1)‖ ^ 2 ∂globalWallMeasure hl)) :=
            mul_le_mul_of_nonneg_left hCS_wall.2 hTileW_nn
      _ ≤ tileWeight hl μ z₀ c * (2 * unitSlabKornConstant * (X * Y)) :=
            mul_le_mul_of_nonneg_left hSqrtProd hTileW_nn
      _ = 2 * unitSlabKornConstant * tileWeight hl μ z₀ c * (X * Y) := by ring
  -- Bound Term 3 (axial stress weight-derivative) by splitting `2 • strain - Q • eAxial`
  have hTerm3 : -(∫ x in U_j, deriv φ (x 2) *
      ⟪AppB.ScreenedWeakBalance.axialStressColumn Q DW x, W_shift x⟫_ℝ) ≤
      (10 / 9 : ℝ) * unitSlabKornConstant * ((2 + unitSlabPressureConstant) * X +
        2 * unitSlabPressureConstant * Y) * μ * tileWeight hl μ z₀ c * X := by
    let M_der := (10 / 9 : ℝ) * μ * R⁻¹ * tileWeight hl μ z₀ c
    have hMder_nn : 0 ≤ M_der := by positivity
    have hS_D : IntegrableOn (fun x => ‖strain (DW x)‖ ^ 2) D_j := by
      have hSD_cl : IntegrableOn (fun x => strainDensity (fderivWithin ℝ W (liftedClosedTube h) x)) D_j := by
        refine hD_int_cont ?_
        unfold strainDensity gradientDensity
        refine continuousOn_finsetSum _ fun k _ => ?_
        let S_cl : Set Cartesian := {x : Cartesian | x 2 ∈ Icc (c - R) (c + R)} ∩ liftedClosedTube h
        have hStrC : ContinuousOn (fun x => strain (fderivWithin ℝ W (liftedClosedTube h) x)
            (EuclideanSpace.single k (1 : ℝ))) S_cl := by
          have h1 : ContinuousOn (fun x => (fderivWithin ℝ W (liftedClosedTube h) x)
              (EuclideanSpace.single k (1 : ℝ))) S_cl :=
            (hDWCl.mono Set.inter_subset_right).clm_apply continuousOn_const
          have hAdj : ContinuousOn (fun x => (fderivWithin ℝ W (liftedClosedTube h) x).adjoint
              (EuclideanSpace.single k (1 : ℝ))) S_cl :=
            (realAdjointCLM.continuous.comp_continuousOn (hDWCl.mono Set.inter_subset_right)).clm_apply
              continuousOn_const
          exact ((h1.add hAdj)).const_smul (1 / 2 : ℝ)
        exact hStrC.norm.pow 2
      have hEqSD : EqOn (fun x => strainDensity (DW x))
          (fun x => strainDensity (fderivWithin ℝ W (liftedClosedTube h) x)) D_j := fun x hx => by
        have hxTube : x ∈ liftedTube h := hx.1
        have hfd : fderivWithin ℝ W (liftedClosedTube h) x = DW x :=
          (fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hxTube)
            (hW1.differentiableOn one_ne_zero _ (hSubU hxTube))).symm.trans
            (fderivWithin_of_isOpen hOpenU hxTube)
        dsimp only
        rw [hfd]
      have hSD : IntegrableOn (fun x => strainDensity (DW x)) D_j :=
        hSD_cl.congr_fun hEqSD.symm (measurableSet_doubledSlab T_tile (EuclideanSpace.proj 2).continuous.measurable
          hOpenU.measurableSet j)
      refine Integrable.mono' hSD ?_ ?_
      · have hStrCont : ContinuousOn (fun x => ‖strain (DW x)‖ ^ 2) D_j := by
          have hEqD : EqOn (fun x => strain (DW x))
              (fun x => strain (fderivWithin ℝ W (liftedClosedTube h) x)) D_j := fun x hx => by
            have hxTube : x ∈ liftedTube h := hx.1
            have hfd : fderivWithin ℝ W (liftedClosedTube h) x = DW x :=
              (fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hxTube)
                (hW1.differentiableOn one_ne_zero _ (hSubU hxTube))).symm.trans
                (fderivWithin_of_isOpen hOpenU hxTube)
            dsimp only
            rw [hfd]
          have hSubDj : D_j ⊆ liftedClosedTube h := fun _ hx => hSubU hx.1
          have hC : ContinuousOn (fun x => strain (fderivWithin ℝ W (liftedClosedTube h) x)) D_j := by
            have h1 := hDWCl.mono hSubDj
            exact (h1.add (realAdjointCLM.continuous.comp_continuousOn h1)).const_smul (1 / 2 : ℝ)
          exact (hC.congr hEqD).norm.pow 2
        exact hStrCont.aestronglyMeasurable
          (measurableSet_doubledSlab T_tile (EuclideanSpace.proj 2).continuous.measurable hOpenU.measurableSet j)
      · filter_upwards with x
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact norm_strain_sq_le_strainDensity (DW x)
    have hS_U : IntegrableOn (fun x => ‖strain (DW x)‖ ^ 2) U_j := hS_D.mono_set hU_sub_D
    have hQ_D : IntegrableOn (fun x => |Q x| ^ 2) D_j :=
      hD_int_cont ((continuous_abs.comp_continuousOn (hQ0.mono Set.inter_subset_right)).pow 2)
    have hQ_U : IntegrableOn (fun x => |Q x| ^ 2) U_j := hQ_D.mono_set hU_sub_D
    have hW_U : IntegrableOn (fun x => ‖W_shift x‖ ^ 2) U_j :=
      (hD_int_cont (((hW1.continuousOn.sub (continuousOn_const (c := m • eAxial))).mono
        Set.inter_subset_right).norm.pow 2)).mono_set hU_sub_D
    have hW_D : IntegrableOn (fun x => ‖W_shift x‖ ^ 2) D_j :=
      hD_int_cont (((hW1.continuousOn.sub (continuousOn_const (c := m • eAxial))).mono
        Set.inter_subset_right).norm.pow 2)
    have hS_m : AEStronglyMeasurable (fun x => ‖strain (DW x)‖) (volume.restrict U_j) := by
      have hEqD : EqOn (fun x => strain (DW x))
          (fun x => strain (fderivWithin ℝ W (liftedClosedTube h) x)) U_j := fun x hx => by
        have hxTube : x ∈ liftedTube h := hx.1
        have hfd : fderivWithin ℝ W (liftedClosedTube h) x = DW x :=
          (fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hxTube)
            (hW1.differentiableOn one_ne_zero _ (hSubU hxTube))).symm.trans
            (fderivWithin_of_isOpen hOpenU hxTube)
        dsimp only
        rw [hfd]
      have hSubUj : U_j ⊆ liftedClosedTube h := fun _ hx => hSubU hx.1
      have hC : ContinuousOn (fun x => strain (fderivWithin ℝ W (liftedClosedTube h) x)) U_j := by
        have h1 := hDWCl.mono hSubUj
        exact (h1.add (realAdjointCLM.continuous.comp_continuousOn h1)).const_smul (1 / 2 : ℝ)
      exact (hC.congr hEqD).norm.aestronglyMeasurable hMeasU
    have hQ_m : AEStronglyMeasurable (fun x => |Q x|) (volume.restrict U_j) :=
      ((continuous_abs.comp_continuousOn (hQ0.mono fun _ hx => hSubU hx.1)).aestronglyMeasurable hMeasU)
    have hW_m : AEStronglyMeasurable (fun x => ‖W_shift x‖) (volume.restrict U_j) :=
      (((hW1.continuousOn.sub (continuousOn_const (c := m • eAxial))).mono
        (fun _ hx => hSubU hx.1)).norm).aestronglyMeasurable hMeasU
    have hCS_S := integral_mul_le_sqrt_mul_sqrt (ν := volume.restrict U_j)
      (fun x => norm_nonneg (strain (DW x))) (fun x => norm_nonneg (W_shift x))
      hS_m hW_m hS_U hW_U
    have hCS_Q := integral_mul_le_sqrt_mul_sqrt (ν := volume.restrict U_j)
      (fun x => abs_nonneg (Q x)) (fun x => norm_nonneg (W_shift x))
      hQ_m hW_m hQ_U hW_U
    have hInt3_Us : IntegrableOn (fun x => deriv φ (x 2) *
        ⟪AppB.ScreenedWeakBalance.axialStressColumn Q DW x, W_shift x⟫_ℝ) U_j := by
      have hEq : (fun x => deriv φ (x 2) *
          ⟪AppB.ScreenedWeakBalance.axialStressColumn Q DW x, W_shift x⟫_ℝ) =
          fun x => P x - deriv φ (x 2) *
            ⟪AppB.ScreenedWeakBalance.axialStressColumn Q DW x, m • eAxial⟫_ℝ := funext fun x => by
        dsimp only [W_shift, P]; rw [inner_sub_right, mul_sub]
      rw [hEq]; exact hIntP_U.sub hIntP_m
    have hMonoAx : -(∫ x in U_j, deriv φ (x 2) *
        ⟪AppB.ScreenedWeakBalance.axialStressColumn Q DW x, W_shift x⟫_ℝ) ≤
        2 * M_der * (∫ x in U_j, ‖strain (DW x)‖ * ‖W_shift x‖) +
          M_der * (∫ x in U_j, |Q x| * ‖W_shift x‖) := by
      rw [← integral_neg, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hCS_S.1.const_mul _) (hCS_Q.1.const_mul _)]
      refine integral_mono_ae hInt3_Us.neg ((hCS_S.1.const_mul _).add (hCS_Q.1.const_mul _)) ?_
      filter_upwards [ae_restrict_of_ae (ae_axial_ne z₀), ae_restrict_mem hMeasU] with x hne hxU
      have hDφ := abs_deriv_screeningWeight hh.continuous hp' hμ₀.le hne
      have hhlLo : (9 / 10 : ℝ) * R ≤ hl (x 2) :=
        (hR_band_E (x 2) (Ioo_subset_Icc_self (hInner_sub hxU.2))).1
      have hDerBd : |deriv φ (x 2)| ≤ M_der := by
        have hProd : ((9 / 10 : ℝ) * R) * |deriv φ (x 2)| ≤ μ * tileWeight hl μ z₀ c := by
          calc
            ((9 / 10 : ℝ) * R) * |deriv φ (x 2)|
                ≤ hl (x 2) * |deriv φ (x 2)| := mul_le_mul_of_nonneg_right hhlLo (abs_nonneg _)
            _ = μ * φ (x 2) := hDφ
            _ ≤ μ * tileWeight hl μ z₀ c := mul_le_mul_of_nonneg_left (hTileW_ge (x 2) hxU.2) hμ₀.le
        have hInv : (0 : ℝ) < (9 / 10 : ℝ) * R := mul_pos (by norm_num) hR
        rw [show M_der = μ * tileWeight hl μ z₀ c / ((9 / 10 : ℝ) * R) by dsimp [M_der]; ring,
          le_div_iff₀ hInv]
        linarith
      have hEqS : AppB.ScreenedWeakBalance.axialStressColumn Q DW x =
          (2 : ℝ) • strain (DW x) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) -
            Q x • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
        change ((-Q x) • ContinuousLinearMap.id ℝ Cartesian +
            (2 * (1 : ℝ)) • strain (DW x)) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = _
        simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply]
        rw [mul_one, neg_smul, add_comm, ← sub_eq_add_neg]
      have hNorm1 : ‖(EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian)‖ = 1 := by
        rw [PiLp.norm_single]; norm_num
      have hAxBound : ‖AppB.ScreenedWeakBalance.axialStressColumn Q DW x‖ ≤
          2 * ‖strain (DW x)‖ + |Q x| := by
        rw [hEqS]
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
          exact mul_le_mul_of_nonneg_left ((strain (DW x)).le_opNorm _ |>.trans_eq (by rw [hNorm1, mul_one]))
            (by positivity)
        · rw [norm_smul, Real.norm_eq_abs, hNorm1, mul_one]
      calc
        -(deriv φ (x 2) * ⟪AppB.ScreenedWeakBalance.axialStressColumn Q DW x, W_shift x⟫_ℝ)
            ≤ |deriv φ (x 2)| * |⟪AppB.ScreenedWeakBalance.axialStressColumn Q DW x, W_shift x⟫_ℝ| := by
              rw [← abs_mul]; exact neg_le_abs _
        _ ≤ M_der * (‖AppB.ScreenedWeakBalance.axialStressColumn Q DW x‖ * ‖W_shift x‖) :=
              mul_le_mul hDerBd (abs_real_inner_le_norm _ _) (abs_nonneg _) hMder_nn
        _ ≤ M_der * ((2 * ‖strain (DW x)‖ + |Q x|) * ‖W_shift x‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAxBound (norm_nonneg _)) hMder_nn
        _ = 2 * M_der * (‖strain (DW x)‖ * ‖W_shift x‖) + M_der * (|Q x| * ‖W_shift x‖) := by ring
    have hS_le : √(∫ x in U_j, ‖strain (DW x)‖ ^ 2) ≤ X := by
      have h1 : ∫ x in U_j, ‖strain (DW x)‖ ^ 2 ≤ ∫ x in D_j, strainDensity (DW x) := by
        calc
          ∫ x in U_j, ‖strain (DW x)‖ ^ 2
              ≤ ∫ x in D_j, ‖strain (DW x)‖ ^ 2 :=
                setIntegral_mono_set hS_D (Eventually.of_forall fun _ => sq_nonneg _) hU_sub_D.eventuallyLE
          _ ≤ ∫ x in D_j, strainDensity (DW x) := by
                have hSD : IntegrableOn (fun x => strainDensity (DW x)) D_j := by
                  have hSD_cl : IntegrableOn (fun x => strainDensity (fderivWithin ℝ W (liftedClosedTube h) x)) D_j := by
                    refine hD_int_cont ?_
                    unfold strainDensity gradientDensity
                    refine continuousOn_finsetSum _ fun k _ => ?_
                    have hStrC : ContinuousOn (fun x => strain (fderivWithin ℝ W (liftedClosedTube h) x)
                        (EuclideanSpace.single k (1 : ℝ))) ({x : Cartesian | x 2 ∈ Icc (c - R) (c + R)} ∩ liftedClosedTube h) :=
                      (((hDWCl.mono Set.inter_subset_right).clm_apply continuousOn_const).add
                        ((realAdjointCLM.continuous.comp_continuousOn (hDWCl.mono Set.inter_subset_right)).clm_apply
                          continuousOn_const)).const_smul (1 / 2 : ℝ)
                    exact hStrC.norm.pow 2
                  have hEqSD : EqOn (fun x => strainDensity (DW x))
                      (fun x => strainDensity (fderivWithin ℝ W (liftedClosedTube h) x)) D_j := fun x hx => by
                    have hxTube : x ∈ liftedTube h := hx.1
                    have hfd : fderivWithin ℝ W (liftedClosedTube h) x = DW x :=
                      (fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hxTube)
                        (hW1.differentiableOn one_ne_zero _ (hSubU hxTube))).symm.trans
                        (fderivWithin_of_isOpen hOpenU hxTube)
                    dsimp only
                    rw [hfd]
                  exact hSD_cl.congr_fun hEqSD.symm (measurableSet_doubledSlab T_tile
                    (EuclideanSpace.proj 2).continuous.measurable hOpenU.measurableSet j)
                exact setIntegral_mono_on hS_D hSD (measurableSet_doubledSlab T_tile
                  (EuclideanSpace.proj 2).continuous.measurable hOpenU.measurableSet j)
                  fun x _ => norm_strain_sq_le_strainDensity (DW x)
      exact Real.sqrt_le_sqrt h1
    have hQ_le : √(∫ x in U_j, |Q x| ^ 2) ≤ unitSlabPressureConstant * (X + 2 * Y) := by
      have h1 : ∫ x in U_j, |Q x| ^ 2 ≤ ∫ x in D_j, Q x ^ 2 := by
        simpa only [sq_abs] using setIntegral_mono_set hQ_D (Eventually.of_forall fun _ => sq_nonneg _)
          hU_sub_D.eventuallyLE
      exact (Real.sqrt_le_sqrt h1).trans hQ_D_normSq_le
    have hW_le : √(∫ x in U_j, ‖W_shift x‖ ^ 2) ≤ unitSlabKornConstant * R * X := by
      have h1 : ∫ x in U_j, ‖W_shift x‖ ^ 2 ≤ ∫ x in D_j, ‖W_shift x‖ ^ 2 :=
        setIntegral_mono_set hW_D (Eventually.of_forall fun _ => sq_nonneg _) hU_sub_D.eventuallyLE
      exact (Real.sqrt_le_sqrt h1).trans hW_D_normSq_le
    calc
      -(∫ x in U_j, deriv φ (x 2) * ⟪AppB.ScreenedWeakBalance.axialStressColumn Q DW x, W_shift x⟫_ℝ)
          ≤ 2 * M_der * (√(∫ x in U_j, ‖strain (DW x)‖ ^ 2) * √(∫ x in U_j, ‖W_shift x‖ ^ 2)) +
              M_der * (√(∫ x in U_j, |Q x| ^ 2) * √(∫ x in U_j, ‖W_shift x‖ ^ 2)) := by
            refine hMonoAx.trans (add_le_add ?_ ?_)
            · exact mul_le_mul_of_nonneg_left hCS_S.2 (by positivity)
            · exact mul_le_mul_of_nonneg_left hCS_Q.2 hMder_nn
      _ ≤ 2 * M_der * (X * (unitSlabKornConstant * R * X)) +
            M_der * ((unitSlabPressureConstant * (X + 2 * Y)) * (unitSlabKornConstant * R * X)) :=
          add_le_add
            (mul_le_mul_of_nonneg_left
              (mul_le_mul hS_le hW_le (Real.sqrt_nonneg _) hXnn) (by positivity))
            (mul_le_mul_of_nonneg_left
              (mul_le_mul hQ_le hW_le (Real.sqrt_nonneg _)
                (mul_nonneg unitSlabPressureConstant_pos.le (add_nonneg hXnn (mul_nonneg (by norm_num) hYnn))))
              hMder_nn)
      _ = (10 / 9 : ℝ) * unitSlabKornConstant * ((2 + unitSlabPressureConstant) * X +
            2 * unitSlabPressureConstant * Y) * μ * tileWeight hl μ z₀ c * X := by
            dsimp [M_der]; field_simp [hR.ne']; ring
  -- Combine all three terms against `localWeakConstant`
  have hKnn : 0 ≤ unitSlabKornConstant := unitSlabKornConstant_pos.le
  have hPnn : 0 ≤ unitSlabPressureConstant := unitSlabPressureConstant_pos.le
  have hK1 : 1 ≤ unitSlabKornConstant + 1 := by linarith only [hKnn]
  have hP1 : 1 ≤ unitSlabPressureConstant + 1 := by linarith only [hPnn]
  have hK_sq : unitSlabKornConstant ≤ (unitSlabKornConstant + 1) ^ 2 := by nlinarith only [hKnn, hK1]
  have hP_sq1 : 1 ≤ (unitSlabPressureConstant + 1) ^ 2 := by nlinarith only [hP1]
  have hP_sq2 : 2 + unitSlabPressureConstant ≤ 2 * (unitSlabPressureConstant + 1) ^ 2 := by
    nlinarith only [hPnn, hP1]
  have hP_sq3 : 2 * unitSlabPressureConstant ≤ 2 * (unitSlabPressureConstant + 1) ^ 2 := by
    nlinarith only [hPnn, hP1]
  have hSqPos : 0 ≤ (unitSlabKornConstant + 1) ^ 2 * (unitSlabPressureConstant + 1) ^ 2 := by positivity
  have hC_XY : 3 * unitSlabKornConstant ≤ localWeakConstant := by
    unfold localWeakConstant
    calc
      3 * unitSlabKornConstant
          ≤ 3 * (unitSlabKornConstant + 1) ^ 2 := mul_le_mul_of_nonneg_left hK_sq (by norm_num)
      _ = 3 * ((unitSlabKornConstant + 1) ^ 2 * 1) := by ring
      _ ≤ 3 * ((unitSlabKornConstant + 1) ^ 2 * (unitSlabPressureConstant + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP_sq1 (sq_nonneg _)) (by norm_num)
      _ ≤ 256 * ((unitSlabKornConstant + 1) ^ 2 * (unitSlabPressureConstant + 1) ^ 2) := by
            linarith only [hSqPos]
      _ = 256 * (unitSlabKornConstant + 1) ^ 2 * (unitSlabPressureConstant + 1) ^ 2 := by ring
  have hC_X : (10 / 9 : ℝ) * unitSlabKornConstant * (2 + unitSlabPressureConstant) ≤ localWeakConstant := by
    unfold localWeakConstant
    calc
      (10 / 9 : ℝ) * unitSlabKornConstant * (2 + unitSlabPressureConstant)
          ≤ (10 / 9 : ℝ) * (unitSlabKornConstant + 1) ^ 2 * (2 * (unitSlabPressureConstant + 1) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hK_sq (by norm_num)) hP_sq2 (by linarith only [hPnn]) (by positivity)
      _ = (20 / 9 : ℝ) * ((unitSlabKornConstant + 1) ^ 2 * (unitSlabPressureConstant + 1) ^ 2) := by ring
      _ ≤ 256 * ((unitSlabKornConstant + 1) ^ 2 * (unitSlabPressureConstant + 1) ^ 2) := by
            linarith only [hSqPos]
      _ = 256 * (unitSlabKornConstant + 1) ^ 2 * (unitSlabPressureConstant + 1) ^ 2 := by ring
  have hC_Y : (10 / 9 : ℝ) * unitSlabKornConstant * (2 * unitSlabPressureConstant) ≤ localWeakConstant := by
    unfold localWeakConstant
    calc
      (10 / 9 : ℝ) * unitSlabKornConstant * (2 * unitSlabPressureConstant)
          ≤ (10 / 9 : ℝ) * (unitSlabKornConstant + 1) ^ 2 * (2 * (unitSlabPressureConstant + 1) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hK_sq (by norm_num)) hP_sq3 (by linarith only [hPnn]) (by positivity)
      _ = (20 / 9 : ℝ) * ((unitSlabKornConstant + 1) ^ 2 * (unitSlabPressureConstant + 1) ^ 2) := by ring
      _ ≤ 256 * ((unitSlabKornConstant + 1) ^ 2 * (unitSlabPressureConstant + 1) ^ 2) := by
            linarith only [hSqPos]
      _ = 256 * (unitSlabKornConstant + 1) ^ 2 * (unitSlabPressureConstant + 1) ^ 2 := by ring
  calc
    (∫ x in U_j, φ (x 2) * ⟪F x, W_shift x⟫_ℝ) -
        (∫ q_w in V_j, φ q_w.1 * ⟪g q_w, W_shift (wallPoint hl q_w.2 q_w.1)⟫_ℝ ∂globalWallMeasure hl) -
        (∫ x in U_j, deriv φ (x 2) * ⟪AppB.ScreenedWeakBalance.axialStressColumn Q DW x, W_shift x⟫_ℝ)
        ≤ (unitSlabKornConstant * tileWeight hl μ z₀ c * (X * Y) +
            2 * unitSlabKornConstant * tileWeight hl μ z₀ c * (X * Y)) +
            ((10 / 9 : ℝ) * unitSlabKornConstant * ((2 + unitSlabPressureConstant) * X +
              2 * unitSlabPressureConstant * Y) * μ * tileWeight hl μ z₀ c * X) := by
          have h123 := add_le_add (add_le_add hTerm1 hTerm2) hTerm3
          linarith only [h123]
    _ = (3 * unitSlabKornConstant) * tileWeight hl μ z₀ c * (X * Y) +
          ((10 / 9 : ℝ) * unitSlabKornConstant * (2 + unitSlabPressureConstant)) *
            (tileWeight hl μ z₀ c * (μ * X * X)) +
          ((10 / 9 : ℝ) * unitSlabKornConstant * (2 * unitSlabPressureConstant)) *
            (tileWeight hl μ z₀ c * (μ * X * Y)) := by ring
    _ ≤ localWeakConstant * tileWeight hl μ z₀ c * (X * Y) +
          localWeakConstant * (tileWeight hl μ z₀ c * (μ * X * X)) +
          localWeakConstant * (tileWeight hl μ z₀ c * (μ * X * Y)) :=
        add_le_add
          (add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_XY hTileW_nn) (mul_nonneg hXnn hYnn))
            (mul_le_mul_of_nonneg_right hC_X (mul_nonneg hTileW_nn (mul_nonneg (mul_nonneg hμ₀.le hXnn) hXnn))))
          (mul_le_mul_of_nonneg_right hC_Y (mul_nonneg hTileW_nn (mul_nonneg (mul_nonneg hμ₀.le hXnn) hYnn)))
    _ = localWeakConstant * tileWeight hl μ z₀ c * (X * Y + μ * X * (X + Y)) := by ring

/-! ### Main screened strain energy estimates for Proposition 5.1 -/

/-- Screened local strain energy bound on the central radius slab for the quintic
comparison difference `(W, Q)` of any periodic positive Stokes solution `(h, u, p)`. -/
theorem exists_screened_strain_bound {ν μ : ℝ} (hν4 : 4 < ν) (hν5 : ν < 5)
    (hμ₀ : 0 < μ) (hμC : μ ≤ μC) :
    ∃ C > 0, ∃ δ₀ > 0, δ₀ ≤ 1 / 100 ∧ 4 * δ₀ ≤ μ ∧
      ∀ {L : ℝ} (hL : 0 < L) {h : AddCircle L → ℝ} {u : Velocity L} {p : Pressure L} (z₀ : ℝ),
        letI : Fact (0 < L) := ⟨hL⟩
        let hl := liftCircle L h
        let T := stokesTension h u p
        let W := fun x => liftField L u x - comparisonVelocity hl T x
        (∀ z : AddCircle L, 0 < h z) →
        ContDiff ℝ 6 hl →
        ClassicalStokes 1 1 h u p →
        (∀ z : ℝ, jetScale ν 6 (fun k => jet hl k z) ≤ δ₀) →
        (hl z₀)⁻¹ * ∫ x in rampSlab hl (Ioo (z₀ - hl z₀) (z₀ + hl z₀)),
            strainDensity (fderiv ℝ W x) ≤
          C * μ ^ (-1 : ℝ) * screenedJetSup hl T μ ν z₀ ^ 2 := by
  obtain ⟨C_pt, hCpt, hPt⟩ := exists_comparison_global_pointwise_bounds hν4 hν5
  let C_ball : ℝ := √(volume.real (Metric.ball (0 : Transverse) 1))
  let C1 : ℝ := C_pt * (10 / 9 : ℝ) ^ 2 * (11 / 10 : ℝ) * C_ball
  let C2 : ℝ := C_pt * (10 / 9 : ℝ) * √(2 * Real.pi * (11 / 10 : ℝ) * √(1 + (1 / 100 : ℝ) ^ 2))
  let C_res : ℝ := max (C1 + C2) 1
  have hCres : 0 < C_res := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC1_nn : 0 ≤ C1 := by dsimp [C1, C_ball]; positivity
  have hC2_nn : 0 ≤ C2 := by dsimp [C2]; positivity
  have hC1_le : C1 ≤ C_res := le_trans (le_add_of_nonneg_right hC2_nn) (le_max_left _ _)
  have hC2_le : C2 ≤ C_res := le_trans (le_add_of_nonneg_left hC1_nn) (le_max_left _ _)
  let C_screen : ℝ := (2 * localWeakConstant * (12 * Real.exp (1 / 100))) ^ 2
  let C_out : ℝ := 8 * Real.exp 1 * C_screen * C_res ^ 2
  have hCscreen_nn : 0 ≤ C_screen := sq_nonneg _
  have hCout_pos : 0 < C_out := by
    have hLW : 0 < localWeakConstant := by
      unfold localWeakConstant
      have := unitSlabKornConstant_pos
      have := unitSlabPressureConstant_pos
      positivity
    dsimp [C_out, C_screen]
    positivity
  let δ₀ : ℝ := μ / 4
  have hμ_inv400 : μ ≤ 1 / 400 := hμC.trans μC_le_inv400
  have hδ₀_pos : 0 < δ₀ := div_pos hμ₀ (by norm_num)
  have hδ₀_bd : δ₀ ≤ 1 / 100 := by dsimp [δ₀]; linarith
  have hδμ : 4 * δ₀ ≤ μ := by dsimp [δ₀]; linarith
  refine ⟨C_out, hCout_pos, δ₀, hδ₀_pos, hδ₀_bd, hδμ, ?_⟩
  intro L hL h u p z₀
  let : Fact (0 < L) := ⟨hL⟩
  intro hl T W hp hh hs hJet
  have hp' : ∀ z : ℝ, 0 < hl z := fun z => hp (z : AddCircle L)
  have hcb : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  have hOpenU : IsOpen (liftedTube h) := isOpen_liftedTube hcb
  have hSubU : liftedTube h ⊆ liftedClosedTube h := fun _ hx => subset_closure hx
  have hv2_comp : ContDiff ℝ 2 (comparisonVelocity hl T) := contDiff_comparisonVelocity hh hp' T
  have hp2_comp : ContDiff ℝ 2 (comparisonPressure hl T) := contDiff_comparisonPressure hh hp' T
  have hW1 : ContDiffOn ℝ 1 W (liftedClosedTube h) :=
    hs.velocityClosure.sub (hv2_comp.of_le (by norm_num)).contDiffOn
  have hUniqueCl := uniqueDiffOn_liftedClosedTube hcb hp
    (hh.of_le (by norm_num)).differentiable_one
  have hDWCl : ContinuousOn (fderivWithin ℝ W (liftedClosedTube h)) (liftedClosedTube h) :=
    hW1.continuousOn_fderivWithin hUniqueCl le_rfl
  have hQ0 : ContinuousOn (fun x => liftField L p x - comparisonPressure hl T x) (liftedClosedTube h) :=
    hs.pressureClosure.sub hp2_comp.continuous.continuousOn
  have hPerB : Function.Periodic hl L := liftCircle_periodic h
  have hSlope : ∀ z, |deriv hl z| ≤ δ₀ := fun z => deriv_abs_le_of_jetScale_le hν4 hh hJet z
  have hLip : ∀ x y, |hl x - hl y| ≤ δ₀ * |x - y| :=
    radius_lipschitz_of_deriv (hh.differentiable (by decide)) hSlope
  obtain ⟨T_tile, _⟩ := exists_periodic_tiling_of_deriv hL (by linarith : δ₀ < 2)
    hPerB (hh.differentiable (by decide)) hp' hSlope z₀
  obtain ⟨m_b, hmb_pos, hm_min⟩ : ∃ m_b > 0, ∀ z : ℝ, m_b ≤ hl z := by
    obtain ⟨z_min, _, hz_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨(0 : ℝ), left_mem_Icc.mpr hL.le⟩ hh.continuous.continuousOn
    refine ⟨hl z_min, hp' z_min, fun z => ?_⟩
    let y₀ := AddCircle.equivIco L 0 (z : AddCircle L)
    have hCoe : ((y₀ : ℝ) : AddCircle L) = (z : AddCircle L) := AddCircle.coe_equivIco
    rw [show hl z = hl (y₀ : ℝ) from (congrArg h hCoe).symm]
    exact hz_min ⟨y₀.2.1, by linarith [y₀.2.2]⟩
  obtain ⟨H_raw, hH_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hh.continuous.continuousOn : ContinuousOn hl (Icc 0 L))
  let H_b := max H_raw m_b
  have hHb_pos : 0 < H_b := lt_of_lt_of_le hmb_pos (le_max_right _ _)
  have hH_upper : ∀ z : ℝ, hl z ≤ H_b := fun z => by
    let y₀ := AddCircle.equivIco L 0 (z : AddCircle L)
    have hCoe : ((y₀ : ℝ) : AddCircle L) = (z : AddCircle L) := AddCircle.coe_equivIco
    rw [show hl z = hl (y₀ : ℝ) from (congrArg h hCoe).symm]
    exact (Real.norm_of_nonneg (hp' (y₀ : ℝ)).le |>.symm.trans_le
      (hH_raw (y₀ : ℝ) ⟨y₀.2.1, by linarith [y₀.2.2]⟩)).trans (le_max_left _ _)
  have hJetHalf : ∀ z, jetScale ν 6 (fun k => jet hl k z) ≤ 1 / 2 :=
    fun z => (hJet z).trans (hδ₀_bd.trans (by norm_num))
  obtain ⟨hForcePt, hWallPt⟩ := hPt T hp' hh hJetHalf
  let Q := fun x => liftField L p x - comparisonPressure hl T x
  let DW := fun x => fderiv ℝ W x
  let F_phys := fun x => -comparisonBodyForce hl T x
  let g_phys := fun q : ℝ × Real.Angle => comparisonWallTraction hl T (wallPoint hl q.2 q.1)
  let P_phys := fun x => deriv (screeningWeight hl μ z₀) (x 2) *
    ⟪AppB.ScreenedWeakBalance.axialStressColumn Q DW x, W x⟫_ℝ
  have hGlob := comparisonDiffScreenedEnergyIdentity hh hp hs z₀ hμ₀
  dsimp only at hGlob
  let res : ℝ → ℝ := fun z => C_res * ((1 + |T / hl z|) * jetScale ν 6 (fun k => jet hl k z) ^ ν)
  have hResCont : Continuous res := by
    have hJCont : Continuous (fun z => jetScale ν 6 (fun k => jet hl k z)) :=
      continuous_jetScale hν4 hh
    exact continuous_const.mul
      ((continuous_const.add ((continuous_const.div hh.continuous fun z => (hp' z).ne').abs)).mul
        (hJCont.rpow_const fun _ => Or.inr (by linarith)))
  have hRes_nn : ∀ z, 0 ≤ res z := fun z =>
    mul_nonneg hCres.le (mul_nonneg (by positivity) (Real.rpow_nonneg (jetScale_nonneg _ _ _) _))
  let A_sup : ℝ := C_res * screenedJetSup hl T μ ν z₀
  have hBddSup : BddAbove (Set.range fun z =>
      Real.exp (-μ * naturalDistance hl z₀ z / 4) *
        ((1 + |forceRatio hl T z|) * jetScale ν 6 (fun k => jet hl k z) ^ ν)) := by
    refine ⟨1 + |T| / m_b, ?_⟩
    rintro _ ⟨z, rfl⟩
    have hExp1 : Real.exp (-μ * naturalDistance hl z₀ z / 4) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ₀.le) (abs_nonneg _)) (by positivity))
    have hJet1 : jetScale ν 6 (fun k => jet hl k z) ^ ν ≤ 1 :=
      Real.rpow_le_one (jetScale_nonneg _ _ _) ((hJet z).trans (hδ₀_bd.trans (by norm_num)))
        (by linarith)
    have hForce1 : 1 + |forceRatio hl T z| ≤ 1 + |T| / m_b := by
      unfold forceRatio
      rw [abs_div, abs_of_pos (hp' z)]
      gcongr; exact hm_min z
    calc
      Real.exp (-μ * naturalDistance hl z₀ z / 4) *
          ((1 + |forceRatio hl T z|) * jetScale ν 6 (fun k => jet hl k z) ^ ν)
          ≤ 1 * ((1 + |T| / m_b) * 1) :=
            mul_le_mul hExp1
              (mul_le_mul hForce1 hJet1 (Real.rpow_nonneg (jetScale_nonneg _ _ _) _) (by positivity))
              (mul_nonneg (by positivity) (Real.rpow_nonneg (jetScale_nonneg _ _ _) _)) zero_le_one
      _ = 1 + |T| / m_b := by ring
  have hA_bound : ∀ z, screeningWeight hl (μ / 4) z₀ z * res z ≤ A_sup := fun z => by
    have hScrEq : screeningWeight hl (μ / 4) z₀ z = Real.exp (-μ * naturalDistance hl z₀ z / 4) := by
      unfold screeningWeight; ring_nf
    have hLeSup : Real.exp (-μ * naturalDistance hl z₀ z / 4) *
        ((1 + |forceRatio hl T z|) * jetScale ν 6 (fun k => jet hl k z) ^ ν) ≤
        screenedJetSup hl T μ ν z₀ :=
      le_csSup hBddSup ⟨z, rfl⟩
    calc
      screeningWeight hl (μ / 4) z₀ z * res z
          = C_res * (Real.exp (-μ * naturalDistance hl z₀ z / 4) *
              ((1 + |forceRatio hl T z|) * jetScale ν 6 (fun k => jet hl k z) ^ ν)) := by
            rw [hScrEq]; dsimp [res, forceRatio]; ring
      _ ≤ C_res * screenedJetSup hl T μ ν z₀ := mul_le_mul_of_nonneg_left hLeSup hCres.le
  -- Apply `hasSum_innerSlab_weak_contributions` on `ν := volume.restrict (liftedTube h)`, `D := univ`
  let νTube := volume.restrict (liftedTube h)
  have hHasSum := hasSum_innerSlab_weak_contributions T_tile (ν := νTube) (σ := globalWallMeasure hl)
    (D := (univ : Set Cartesian)) (W := (univ : Set (ℝ × Real.Angle)))
    (EuclideanSpace.proj 2).continuous.measurable continuous_fst.measurable
    MeasurableSet.univ MeasurableSet.univ
    (f := fun x => screeningWeight hl μ z₀ (x 2) * ⟪F_phys x, W x⟫_ℝ)
    (P := fun x => P_phys x)
    (g := fun q => screeningWeight hl μ z₀ q.1 * ⟪g_phys q, W (wallPoint hl q.2 q.1)⟫_ℝ)
    (I := ∫ x, screeningWeight hl μ z₀ (x 2) * strainDensity (DW x) ∂νTube)
    (integrableOn_univ.mpr <| by
      refine hGlob.2.1.congr (Eventually.of_forall fun x => ?_)
      simp only [F_phys, inner_neg_left, mul_neg]
      dsimp only [W, T, stokesTension, hl])
    (integrableOn_univ.mpr <| hGlob.2.2.1.congr (Eventually.of_forall fun _ => rfl))
    (integrableOn_univ.mpr <| hGlob.2.2.2.1.congr (Eventually.of_forall fun _ => rfl))
    (by
      dsimp only [νTube]
      rw [setIntegral_univ, setIntegral_univ, setIntegral_univ]
      exact hGlob.2.2.2.2)
  have hIntRes : Integrable (fun z => screeningWeight hl μ z₀ z * res z ^ 2) volume :=
    (AppB.ScreenedWeight.screening_residual_integral_le (hh.of_le (by norm_num)) hp' hHb_pos
      hH_upper hSlope hμ₀ hδμ hResCont.measurable hRes_nn hA_bound).1
  have hMeasDoubled : ∀ j : ℤ, MeasurableSet (doubledTile hl (T_tile.centre j)) := fun _ => by
    dsimp only [doubledTile]; exact measurableSet_Ioo
  have hMeasInner : ∀ j : ℤ, MeasurableSet (innerTile hl (T_tile.centre j)) := fun _ => by
    dsimp only [innerTile]; exact measurableSet_Ico
  have hLocalD_strain : ∀ j : ℤ, IntegrableOn (fun x => strainDensity (DW x))
      (doubledSlab T_tile (fun x => x 2) (univ : Set Cartesian) j) νTube := fun j => by
    have hD_sub : doubledSlab T_tile (fun x => x 2) (liftedTube h) j ⊆
        {x : Cartesian | x 2 ∈ Icc (T_tile.centre j - hl (T_tile.centre j))
          (T_tile.centre j + hl (T_tile.centre j))} ∩ liftedClosedTube h := fun x hx => by
      exact ⟨Ioo_subset_Icc_self hx.2, hSubU hx.1⟩
    have hSD_cl : IntegrableOn (fun x => strainDensity (fderivWithin ℝ W (liftedClosedTube h) x))
        (doubledSlab T_tile (fun x => x 2) (liftedTube h) j) := by
      -- Compactness on `Icc` closure
      let c := T_tile.centre j
      let R := hl c
      have hCp : IsCompact ({x : Cartesian | x 2 ∈ Icc (c - R) (c + R)} ∩ liftedClosedTube h) :=
        isCompact_closedBox hcb hp c R
      have hContSD : ContinuousOn (fun x => strainDensity (fderivWithin ℝ W (liftedClosedTube h) x))
          ({x : Cartesian | x 2 ∈ Icc (c - R) (c + R)} ∩ liftedClosedTube h) := by
        unfold strainDensity gradientDensity
        refine continuousOn_finsetSum _ fun k _ => ?_
        exact ((((hDWCl.mono Set.inter_subset_right).clm_apply continuousOn_const).add
          ((realAdjointCLM.continuous.comp_continuousOn (hDWCl.mono Set.inter_subset_right)).clm_apply
            continuousOn_const)).const_smul (1 / 2 : ℝ)).norm.pow 2
      exact (hContSD.integrableOn_compact hCp).mono_set hD_sub
    have hEqSD : EqOn (fun x => strainDensity (DW x))
        (fun x => strainDensity (fderivWithin ℝ W (liftedClosedTube h) x))
        (doubledSlab T_tile (fun x => x 2) (liftedTube h) j) := fun x hx => by
      have hxTube : x ∈ liftedTube h := hx.1
      have hfd : fderivWithin ℝ W (liftedClosedTube h) x = DW x :=
        (fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hxTube)
          (hW1.differentiableOn one_ne_zero _ (hSubU hxTube))).symm.trans
          (fderivWithin_of_isOpen hOpenU hxTube)
      dsimp only
      rw [hfd]
    have hMeasD : MeasurableSet (doubledSlab T_tile (fun x => x 2) (liftedTube h) j) :=
      measurableSet_doubledSlab T_tile (EuclideanSpace.proj 2).continuous.measurable hOpenU.measurableSet j
    have hFinal := hSD_cl.congr_fun hEqSD.symm hMeasD
    have hRestrEq : νTube.restrict (doubledSlab T_tile (fun x => x 2) (univ : Set Cartesian) j) =
        volume.restrict (doubledSlab T_tile (fun x => x 2) (liftedTube h) j) := by
      dsimp only [νTube, doubledSlab]
      rw [univ_inter, Measure.restrict_restrict
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).measurable (hMeasDoubled j)),
        inter_comm]
    rwa [IntegrableOn, hRestrEq]
  have hLocalG : ∀ j : ℤ, IntegrableOn (fun z => res z ^ 2) (doubledTile hl (T_tile.centre j)) := fun j =>
    ((hResCont.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hScreen := strainEnergy_le_of_radius_tiling T_tile (ν := νTube)
    (EuclideanSpace.proj 2).continuous.measurable MeasurableSet.univ hh.continuous hp'
    hδ₀_pos.le (hδ₀_bd.trans (by norm_num)) hLip
    (by unfold localWeakConstant; positivity) hμ₀
    (le_absorption_of_le_μC (by unfold localWeakConstant; positivity) le_rfl hμC)
    (fun _ => strainDensity_nonneg _) (fun _ => sq_nonneg _)
    (hGlob.1.congr (Eventually.of_forall fun x => by
      dsimp only [DW, W, T, stokesTension, hl]; rfl))
    hIntRes hLocalD_strain hLocalG hHasSum
    (fun j => by
      have hRestrU : νTube.restrict (innerSlab T_tile (fun x => x 2) (univ : Set Cartesian) j) =
          volume.restrict (innerSlab T_tile (fun x => x 2) (liftedTube h) j) := by
        dsimp only [νTube, innerSlab]
        rw [univ_inter, Measure.restrict_restrict
            ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).measurable (hMeasInner j)),
          inter_comm]
      have hRestrD : νTube.restrict (doubledSlab T_tile (fun x => x 2) (univ : Set Cartesian) j) =
          volume.restrict (doubledSlab T_tile (fun x => x 2) (liftedTube h) j) := by
        dsimp only [νTube, doubledSlab]
        rw [univ_inter, Measure.restrict_restrict
            ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).measurable (hMeasDoubled j)),
          inter_comm]
      change (∫ x in innerSlab T_tile (fun x => x 2) univ j,
          screeningWeight hl μ z₀ (x 2) * ⟪F_phys x, W x⟫_ℝ ∂νTube) -
          (∫ q in innerSlab T_tile (fun q : ℝ × Real.Angle => q.1) univ j,
            screeningWeight hl μ z₀ q.1 * ⟪g_phys q, W (wallPoint hl q.2 q.1)⟫_ℝ ∂globalWallMeasure hl) -
          (∫ x in innerSlab T_tile (fun x => x 2) univ j, P_phys x ∂νTube) ≤
        localWeakConstant * tileWeight hl μ z₀ (T_tile.centre j) *
          (√(∫ x in doubledSlab T_tile (fun x => x 2) univ j, strainDensity (DW x) ∂νTube) *
              √(∫ z in doubledTile hl (T_tile.centre j), res z ^ 2) +
            μ * √(∫ x in doubledSlab T_tile (fun x => x 2) univ j, strainDensity (DW x) ∂νTube) *
              (√(∫ x in doubledSlab T_tile (fun x => x 2) univ j, strainDensity (DW x) ∂νTube) +
                √(∫ z in doubledTile hl (T_tile.centre j), res z ^ 2)))
      simp_rw [hRestrU, hRestrD]
      exact tile_local_weak_estimate hh hp hs hν4 hδ₀_pos hδ₀_bd hJet hμ₀ hCpt
        (fun x hx => (hForcePt x hx).trans_eq (by dsimp only [hl, T, stokesTension]; ring))
        (fun q => (hWallPt q).trans_eq (by dsimp only [hl, T, stokesTension]; ring))
        hC1_le hC2_le hCres T_tile z₀ j)
  have hLocal_strain : IntegrableOn (fun x => strainDensity (DW x))
      ((fun x : Cartesian => x 2) ⁻¹' Ioo (z₀ - hl z₀) (z₀ + hl z₀)) νTube := by
    have hPreEq : (fun x : Cartesian => x 2) ⁻¹' Ioo (z₀ - hl z₀) (z₀ + hl z₀) ∩ liftedTube h =
        rampSlab hl (Ioo (z₀ - hl z₀) (z₀ + hl z₀)) := by
      rw [rampSlab_liftCircle, inter_comm]; rfl
    have hRestrEq : νTube.restrict ((fun x : Cartesian => x 2) ⁻¹' Ioo (z₀ - hl z₀) (z₀ + hl z₀)) =
        volume.restrict (rampSlab hl (Ioo (z₀ - hl z₀) (z₀ + hl z₀))) := by
      dsimp only [νTube]
      rw [Measure.restrict_restrict
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).measurable measurableSet_Ioo),
        hPreEq]
    have hCp : IsCompact ({x : Cartesian | x 2 ∈ Icc (z₀ - hl z₀) (z₀ + hl z₀)} ∩ liftedClosedTube h) :=
      isCompact_closedBox hcb hp z₀ (hl z₀)
    have hContSD : ContinuousOn (fun x => strainDensity (fderivWithin ℝ W (liftedClosedTube h) x))
        ({x : Cartesian | x 2 ∈ Icc (z₀ - hl z₀) (z₀ + hl z₀)} ∩ liftedClosedTube h) := by
      unfold strainDensity gradientDensity
      refine continuousOn_finsetSum _ fun k _ => ?_
      exact ((((hDWCl.mono Set.inter_subset_right).clm_apply continuousOn_const).add
        ((realAdjointCLM.continuous.comp_continuousOn (hDWCl.mono Set.inter_subset_right)).clm_apply
          continuousOn_const)).const_smul (1 / 2 : ℝ)).norm.pow 2
    have hSD_cl : IntegrableOn (fun x => strainDensity (fderivWithin ℝ W (liftedClosedTube h) x))
        (rampSlab hl (Ioo (z₀ - hl z₀) (z₀ + hl z₀))) :=
      (hContSD.integrableOn_compact hCp).mono_set fun x hx => by
        rw [rampSlab_liftCircle] at hx
        exact ⟨Ioo_subset_Icc_self hx.2, hSubU hx.1⟩
    have hEqSD : EqOn (fun x => strainDensity (DW x))
        (fun x => strainDensity (fderivWithin ℝ W (liftedClosedTube h) x))
        (rampSlab hl (Ioo (z₀ - hl z₀) (z₀ + hl z₀))) := fun x hx => by
      rw [rampSlab_liftCircle] at hx
      have hfd : fderivWithin ℝ W (liftedClosedTube h) x = DW x :=
        (fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hx.1)
          (hW1.differentiableOn one_ne_zero _ (hSubU hx.1))).symm.trans
          (fderivWithin_of_isOpen hOpenU hx.1)
      dsimp only
      rw [hfd]
    rw [IntegrableOn, hRestrEq]
    exact hSD_cl.congr_fun hEqSD.symm (measurableSet_rampSlab hh.continuous.measurable measurableSet_Ioo)
  have hMain := local_strainEnergy_le (ν := νTube) (EuclideanSpace.proj 2).continuous.measurable
    (hh.of_le (by norm_num)) hp' hHb_pos hH_upper hSlope hμ₀ hμ_inv400 hδμ
    hResCont.measurable hRes_nn hA_bound hCscreen_nn (fun _ => strainDensity_nonneg _)
    hLocal_strain
    (hGlob.1.congr (Eventually.of_forall fun x => by
      dsimp only [DW, W, T, stokesTension, hl]; rfl))
    hScreen
  have hPreEq : (fun x : Cartesian => x 2) ⁻¹' Ioo (z₀ - hl z₀) (z₀ + hl z₀) ∩ liftedTube h =
      rampSlab hl (Ioo (z₀ - hl z₀) (z₀ + hl z₀)) := by
    rw [rampSlab_liftCircle, inter_comm]; rfl
  have hRestrEq : νTube.restrict ((fun x : Cartesian => x 2) ⁻¹' Ioo (z₀ - hl z₀) (z₀ + hl z₀)) =
      volume.restrict (rampSlab hl (Ioo (z₀ - hl z₀) (z₀ + hl z₀))) := by
    dsimp only [νTube]
    rw [Measure.restrict_restrict
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).measurable measurableSet_Ioo),
      hPreEq]
  change (hl z₀)⁻¹ * ∫ x in (fun x : Cartesian => x 2) ⁻¹' Ioo (z₀ - hl z₀) (z₀ + hl z₀),
      strainDensity (DW x) ∂νTube ≤ _ at hMain
  rw [hRestrEq] at hMain
  refine hMain.trans_eq ?_
  dsimp [A_sup, C_out]
  rw [mul_pow, Real.rpow_neg_one]
  ring

private theorem l2Norm_eq_sqrt_integral_sq {G : Type*} [NormedAddCommGroup G]
    (Q : Set Cartesian) {f : Cartesian → G} (hf : MemLp f 2 (volume.restrict Q)) :
    l2Norm Q f = √(∫ x in Q, ‖f x‖ ^ 2) := by
  unfold l2Norm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  have hFin : ∫⁻ x in Q, (‖f x‖ₑ : ℝ≥0∞) ^ (2 : ℝ) =
      ENNReal.ofReal (∫ x in Q, ‖f x‖ ^ 2) := by
    have hInt : IntegrableOn (fun x => ‖f x‖ ^ 2) Q :=
      (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
    rw [ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.rpow_two, ← ofReal_norm, sq, ← ENNReal.ofReal_mul (norm_nonneg _), ← sq]
  rw [ENNReal.toReal_ofNat, hFin, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _), Real.sqrt_eq_rpow, one_div]

/-- Unit-slab `L²` strain bound in the centered frame `(frameRadius, frameVelocity, framePressure)`. -/
theorem exists_unitSlab_comparison_strain_l2_le {ν μ : ℝ} (hν4 : 4 < ν) (hν5 : ν < 5)
    (hμ₀ : 0 < μ) (hμC : μ ≤ μC) :
    ∃ C > 0, ∃ δ₀ > 0, δ₀ ≤ 1 / 100 ∧ 4 * δ₀ ≤ μ ∧
      ∀ {L : ℝ} (hL : 0 < L) {h : AddCircle L → ℝ} {u : Velocity L} {p : Pressure L} (z₀ : ℝ),
        letI : Fact (0 < L) := ⟨hL⟩
        let hl := liftCircle L h
        let T := stokesTension h u p
        let h₀ := hl z₀
        (∀ z : AddCircle L, 0 < h z) →
        ContDiff ℝ 6 hl →
        ClassicalStokes 1 1 h u p →
        (∀ z : ℝ, jetScale ν 6 (fun k => jet hl k z) ≤ δ₀) →
        ∀ (hh₀ : 0 < h₀),
        let h_f := frameRadius h z₀ h₀ hL hh₀
        let u_f := frameVelocity u z₀ h₀ hL hh₀
        let p_f := framePressure p z₀ h₀ hL hh₀
        let ht := liftCircle (h₀⁻¹ * L) h_f
        let Tt := stokesTension h_f u_f p_f
        let Wt := fun y => liftField (h₀⁻¹ * L) u_f y - comparisonVelocity ht Tt y
        l2Norm (unitSlab ht 1) (fun y => strain (fderiv ℝ Wt y)) ≤
          C * μ ^ (-1 / 2 : ℝ) * screenedJetSup hl T μ ν z₀ := by
  obtain ⟨C_en, hCen, δ₀, hδ₀_pos, hδ₀_bd, hδμ, hBound⟩ :=
    exists_screened_strain_bound hν4 hν5 hμ₀ hμC
  refine ⟨√C_en, Real.sqrt_pos.mpr hCen, δ₀, hδ₀_pos, hδ₀_bd, hδμ, ?_⟩
  intro L hL h u p z₀
  let : Fact (0 < L) := ⟨hL⟩
  intro hl T h₀ hp hh hs hJet hh₀ h_f u_f p_f ht Tt Wt
  have hLf : 0 < h₀⁻¹ * L := mul_pos (inv_pos.mpr hh₀) hL
  let : Fact (0 < h₀⁻¹ * L) := ⟨hLf⟩
  have hp' : ∀ z : ℝ, 0 < hl z := fun z => hp (z : AddCircle L)
  have hht_eq : ht = radiusFrame hl z₀ h₀ := funext (liftCircle_frameRadius h z₀ h₀ hL hh₀)
  have hPos_f : ∀ z : AddCircle (h₀⁻¹ * L), 0 < h_f z := fun z =>
    Quotient.inductionOn z fun y => by
      change 0 < ht y
      rw [hht_eq]
      exact div_pos (hp' _) hh₀
  have hht_cd : ContDiff ℝ 6 ht := by
    rw [hht_eq]
    exact (hh.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const h₀
  have hs_f : ClassicalStokes 1 1 h_f u_f p_f :=
    frame_classicalStokes (hh.of_le (by norm_num)) hp hs z₀ h₀ hh₀
  have hJet_f : ∀ s : ℝ, jetScale ν 6 (fun k => jet ht k s) ≤ δ₀ := fun s => by
    have hEqJ : jetScale ν 6 (fun k => jet ht k s) =
        jetScale ν 6 (fun k => jet hl k (z₀ + h₀ * s)) := by
      unfold jetScale
      congr 1
      refine Finset.sup_congr rfl fun k hk => ?_
      dsimp only
      rw [hht_eq, frame_jet_of_contDiff hh hh₀ (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 s]
    rw [hEqJ]
    exact hJet _
  have hMain := hBound hLf (h := h_f) (u := u_f) (p := p_f) 0 hPos_f hht_cd hs_f hJet_f
  have hT_f : Tt = T / h₀ := by
    have hForce := frame_axialForce_eq (hh.of_le (by norm_num)) hp hs z₀ h₀ hh₀ 0
    change S02.Prop01Balance.axialForce 1 1 h_f u_f p_f 0 =
      Real.pi * (T / h₀) at hForce
    change S02.Prop01Balance.axialForce 1 1 h_f u_f p_f 0 / Real.pi = T / h₀
    rw [hForce]
    field_simp [Real.pi_ne_zero]
  have hht0 : ht 0 = 1 := by
    rw [hht_eq]
    dsimp only [radiusFrame, h₀]
    rw [mul_zero, add_zero, div_self hh₀.ne']
  have hSup_eq : screenedJetSup ht Tt μ ν 0 = screenedJetSup hl T μ ν z₀ := by
    have hSetEq : Set.range (fun s : ℝ => Real.exp (-μ * naturalDistance ht 0 s / 4) *
        ((1 + |forceRatio ht Tt s|) * jetScale ν 6 (fun k => jet ht k s) ^ ν)) =
        Set.range (fun z : ℝ => Real.exp (-μ * naturalDistance hl z₀ z / 4) *
          ((1 + |forceRatio hl T z|) * jetScale ν 6 (fun k => jet hl k z) ^ ν)) := by
      ext r
      simp only [mem_range]
      constructor
      · rintro ⟨s, rfl⟩
        refine ⟨z₀ + h₀ * s, ?_⟩
        have hDist : naturalDistance ht 0 s = naturalDistance hl z₀ (z₀ + h₀ * s) := by
          rw [hht_eq, frame_distance]; simp
        have hFR : forceRatio ht Tt s = forceRatio hl T (z₀ + h₀ * s) := by
          unfold forceRatio; rw [hT_f, hht_eq]; dsimp [radiusFrame]; field_simp [hh₀.ne']
        have hJS : jetScale ν 6 (fun k => jet ht k s) =
            jetScale ν 6 (fun k => jet hl k (z₀ + h₀ * s)) := by
          unfold jetScale
          congr 1
          refine Finset.sup_congr rfl fun k hk => ?_
          dsimp only
          rw [hht_eq, frame_jet_of_contDiff hh hh₀ (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 s]
        rw [hDist, hFR, hJS]
      · rintro ⟨z, rfl⟩
        refine ⟨(z - z₀) / h₀, ?_⟩
        have hz : z₀ + h₀ * ((z - z₀) / h₀) = z := by field_simp [hh₀.ne']; ring
        have hDist : naturalDistance ht 0 ((z - z₀) / h₀) = naturalDistance hl z₀ z := by
          rw [hht_eq, frame_distance, mul_zero, add_zero, hz]
        have hFR : forceRatio ht Tt ((z - z₀) / h₀) = forceRatio hl T z := by
          unfold forceRatio; rw [hT_f, hht_eq]; dsimp [radiusFrame]; rw [hz]; field_simp [hh₀.ne']
        have hJS : jetScale ν 6 (fun k => jet ht k ((z - z₀) / h₀)) =
            jetScale ν 6 (fun k => jet hl k z) := by
          unfold jetScale
          congr 1
          refine Finset.sup_congr rfl fun k hk => ?_
          dsimp only
          rw [hht_eq, frame_jet_of_contDiff hh hh₀ (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2, hz]
        rw [hDist, hFR, hJS]
    unfold screenedJetSup
    rw [hSetEq]
  have hSlab_eq : rampSlab ht (Ioo (0 - ht 0) (0 + ht 0)) = unitSlab ht 1 := by
    rw [hht0]
    ext y
    rw [rampSlab_liftCircle, mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_liftedTube_iff hPos_f]
    have hProj : (periodicProjection (h₀⁻¹ * L) y).1 = transversePart y := by
      ext i; fin_cases i <;> rfl
    rw [hProj, and_comm]
    change (0 - 1 < y 2 ∧ y 2 < 0 + 1) ∧ ‖transversePart y‖ < ht (y 2) ↔
      |y 2| < 1 ∧ ‖transversePart y‖ < ht (y 2)
    rw [abs_lt]
    refine and_congr ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩ Iff.rfl
  have hSup_nn : 0 ≤ screenedJetSup hl T μ ν z₀ := by
    have hBdd : BddAbove (Set.range fun z =>
        Real.exp (-μ * naturalDistance hl z₀ z / 4) *
          ((1 + |forceRatio hl T z|) * jetScale ν 6 (fun k => jet hl k z) ^ ν)) := by
      obtain ⟨m_b, hmb_pos, hm_min⟩ : ∃ m_b > 0, ∀ z : ℝ, m_b ≤ hl z := by
        obtain ⟨z_min, _, hz_min⟩ := isCompact_Icc.exists_isMinOn
          ⟨(0 : ℝ), left_mem_Icc.mpr hL.le⟩ hh.continuous.continuousOn
        refine ⟨hl z_min, hp' z_min, fun z => ?_⟩
        let y₀ := AddCircle.equivIco L 0 (z : AddCircle L)
        have hCoe : ((y₀ : ℝ) : AddCircle L) = (z : AddCircle L) := AddCircle.coe_equivIco
        rw [show hl z = hl (y₀ : ℝ) from (congrArg h hCoe).symm]
        exact hz_min ⟨y₀.2.1, by linarith [y₀.2.2]⟩
      refine ⟨1 + |T| / m_b, ?_⟩
      rintro _ ⟨z, rfl⟩
      have hExp1 : Real.exp (-μ * naturalDistance hl z₀ z / 4) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ₀.le) (abs_nonneg _)) (by positivity))
      have hJet1 : jetScale ν 6 (fun k => jet hl k z) ^ ν ≤ 1 :=
        Real.rpow_le_one (jetScale_nonneg _ _ _) ((hJet z).trans (hδ₀_bd.trans (by norm_num)))
          (by linarith)
      have hForce1 : 1 + |forceRatio hl T z| ≤ 1 + |T| / m_b := by
        unfold forceRatio; rw [abs_div, abs_of_pos (hp' z)]; gcongr; exact hm_min z
      calc
        Real.exp (-μ * naturalDistance hl z₀ z / 4) *
            ((1 + |forceRatio hl T z|) * jetScale ν 6 (fun k => jet hl k z) ^ ν)
            ≤ 1 * ((1 + |T| / m_b) * 1) :=
              mul_le_mul hExp1
                (mul_le_mul hForce1 hJet1 (Real.rpow_nonneg (jetScale_nonneg _ _ _) _) (by positivity))
                (mul_nonneg (by positivity) (Real.rpow_nonneg (jetScale_nonneg _ _ _) _)) zero_le_one
        _ = 1 + |T| / m_b := by ring
    have h0_nn : 0 ≤ Real.exp (-μ * naturalDistance hl z₀ 0 / 4) *
        ((1 + |forceRatio hl T 0|) * jetScale ν 6 (fun k => jet hl k 0) ^ ν) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity)
        (Real.rpow_nonneg (jetScale_nonneg _ _ _) _))
    exact h0_nn.trans (le_csSup hBdd ⟨0, rfl⟩)
  -- `MemLp (fun y => strain (fderiv ℝ Wt y)) 2 (volume.restrict (unitSlab ht 1))`
  have hcb_f : Continuous h_f := continuous_coinduced_dom.mpr hht_cd.continuous
  have hOpenF : IsOpen (liftedTube h_f) := isOpen_liftedTube hcb_f
  have hSubF : liftedTube h_f ⊆ liftedClosedTube h_f := fun _ hx => subset_closure hx
  have hPt_f : ∀ z : ℝ, 0 < ht z := fun z => hPos_f (z : AddCircle (h₀⁻¹ * L))
  have hv2_f : ContDiff ℝ 2 (comparisonVelocity ht Tt) := contDiff_comparisonVelocity hht_cd hPt_f Tt
  have hW1_f : ContDiffOn ℝ 1 Wt (liftedClosedTube h_f) :=
    hs_f.velocityClosure.sub (hv2_f.of_le (by norm_num)).contDiffOn
  have hUniqueF := uniqueDiffOn_liftedClosedTube hcb_f hPos_f
    (hht_cd.of_le (by norm_num)).differentiable_one
  have hDWCl_f : ContinuousOn (fderivWithin ℝ Wt (liftedClosedTube h_f)) (liftedClosedTube h_f) :=
    hW1_f.continuousOn_fderivWithin hUniqueF le_rfl
  have hUnitSub : unitSlab ht 1 ⊆ liftedTube h_f := by
    intro y hy
    rw [mem_liftedTube_iff hPos_f]
    have hProj : (periodicProjection (h₀⁻¹ * L) y).1 = transversePart y := by ext i; fin_cases i <;> rfl
    rw [hProj]; exact hy.2
  have hBand_f : ∀ s ∈ Ioo (-1 : ℝ) 1, 9 / 10 ≤ ht s ∧ ht s ≤ 11 / 10 := by
    have hLip_f := radius_lipschitz_of_deriv (hht_cd.differentiable (by decide))
      (fun s => deriv_abs_le_of_jetScale_le hν4 hht_cd hJet_f s)
    intro s hs
    have hD := hLip_f s 0
    rw [sub_zero, hht0] at hD
    have hBoundS := hD.trans (mul_le_of_le_one_right hδ₀_pos.le (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩))
    exact ⟨by linarith [(abs_le.mp hBoundS).1, hδ₀_bd], by linarith [(abs_le.mp hBoundS).2, hδ₀_bd]⟩
  have hMemLp_strain : MemLp (fun y => strain (fderiv ℝ Wt y)) 2 (volume.restrict (unitSlab ht 1)) := by
    have hStrCl : ContinuousOn (fun y => strain (fderivWithin ℝ Wt (liftedClosedTube h_f) y))
        (closure (unitSlab ht 1)) := by
      have hClSub : closure (unitSlab ht 1) ⊆ liftedClosedTube h_f :=
        closure_minimal (hUnitSub.trans hSubF) (isClosed_closure.preimage (continuous_periodicProjection (h₀⁻¹ * L)))
      have h1 := hDWCl_f.mono hClSub
      exact (h1.add (realAdjointCLM.continuous.comp_continuousOn h1)).const_smul (1 / 2 : ℝ)
    refine (continuousOn_unitSlab_memLp (fun _ _ => hht_cd.continuous.continuousAt)
      (fun s hs => (hBand_f s hs).2) hStrCl).ae_eq ?_
    filter_upwards [ae_restrict_mem (isOpen_unitSlab fun _ _ => hht_cd.continuous.continuousAt).measurableSet]
      with y hy
    have hyTube : y ∈ liftedTube h_f := hUnitSub hy
    have hfd : fderivWithin ℝ Wt (liftedClosedTube h_f) y = fderiv ℝ Wt y :=
      (fderivWithin_subset hSubF (hOpenF.uniqueDiffWithinAt hyTube)
        (hW1_f.differentiableOn one_ne_zero _ (hSubF hyTube))).symm.trans
        (fderivWithin_of_isOpen hOpenF hyTube)
    rw [hfd]
  have hInt_normSq : IntegrableOn (fun y => ‖strain (fderiv ℝ Wt y)‖ ^ 2) (unitSlab ht 1) :=
    (memLp_two_iff_integrable_sq_norm hMemLp_strain.aestronglyMeasurable).mp hMemLp_strain
  have hInt_sd : IntegrableOn (fun y => strainDensity (fderiv ℝ Wt y)) (unitSlab ht 1) := by
    have hClSub : closure (unitSlab ht 1) ⊆ liftedClosedTube h_f :=
      closure_minimal (hUnitSub.trans hSubF) (isClosed_closure.preimage (continuous_periodicProjection (h₀⁻¹ * L)))
    have hSD_cl : ContinuousOn (fun y => strainDensity (fderivWithin ℝ Wt (liftedClosedTube h_f) y))
        (closure (unitSlab ht 1)) := by
      unfold strainDensity gradientDensity
      refine continuousOn_finsetSum _ fun k _ => ?_
      have h1 := hDWCl_f.mono hClSub
      exact ((((h1.clm_apply continuousOn_const).add
        ((realAdjointCLM.continuous.comp_continuousOn h1).clm_apply continuousOn_const))).const_smul
          (1 / 2 : ℝ)).norm.pow 2
    have hCp : IsCompact (closure (unitSlab ht 1)) :=
      (isBounded_unitSlab (by norm_num) fun s hs => (hBand_f s hs).2).isCompact_closure
    have hInt1 := (hSD_cl.integrableOn_compact (μ := volume) hCp).mono_set subset_closure
    refine hInt1.congr_fun (fun y hy => ?_) (isOpen_unitSlab fun _ _ => hht_cd.continuous.continuousAt).measurableSet
    have hyTube : y ∈ liftedTube h_f := hUnitSub hy
    have hfd : fderivWithin ℝ Wt (liftedClosedTube h_f) y = fderiv ℝ Wt y :=
      (fderivWithin_subset hSubF (hOpenF.uniqueDiffWithinAt hyTube)
        (hW1_f.differentiableOn one_ne_zero _ (hSubF hyTube))).symm.trans
        (fderivWithin_of_isOpen hOpenF hyTube)
    dsimp only
    rw [hfd]
  rw [l2Norm_eq_sqrt_integral_sq (unitSlab ht 1) hMemLp_strain]
  have hLe_sd : ∫ y in unitSlab ht 1, ‖strain (fderiv ℝ Wt y)‖ ^ 2 ≤
      ∫ y in unitSlab ht 1, strainDensity (fderiv ℝ Wt y) :=
    setIntegral_mono_on hInt_normSq hInt_sd
      (isOpen_unitSlab fun _ _ => hht_cd.continuous.continuousAt).measurableSet
      fun y _ => norm_strain_sq_le_strainDensity (fderiv ℝ Wt y)
  change (ht 0)⁻¹ * ∫ y in rampSlab ht (Ioo (0 - ht 0) (0 + ht 0)),
      strainDensity (fderiv ℝ Wt y) ≤ C_en * μ ^ (-1 : ℝ) * screenedJetSup ht Tt μ ν 0 ^ 2 at hMain
  rw [hSlab_eq, hht0, inv_one, one_mul, hSup_eq] at hMain
  have hSqrt : √(∫ y in unitSlab ht 1, ‖strain (fderiv ℝ Wt y)‖ ^ 2) ≤
      √(C_en * μ ^ (-1 : ℝ) * screenedJetSup hl T μ ν z₀ ^ 2) :=
    Real.sqrt_le_sqrt (hLe_sd.trans hMain)
  refine hSqrt.trans_eq ?_
  rw [Real.sqrt_mul (mul_nonneg hCen.le (Real.rpow_nonneg hμ₀.le _)),
    Real.sqrt_mul hCen.le, Real.sqrt_sq hSup_nn]
  simp_rw [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul hμ₀.le]
  norm_num

end

end DropFormation.Manuscript.S05.Prop01ScreenedEnergy