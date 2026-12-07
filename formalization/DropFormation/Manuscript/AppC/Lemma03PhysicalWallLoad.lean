import DropFormation.Manuscript.AppA.Lemma02ChartCoefficients
import DropFormation.Manuscript.AppA.Lemma03FiberIntegral
import DropFormation.Manuscript.AppC.Lemma03GlobalKorn
import DropFormation.Manuscript.AppC.Lemma03SlabFullLift
import DropFormation.Manuscript.AppC.Lemma03WallPolar
import DropFormation.Manuscript.AppC.Prop01GraphSurfaceMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module

/-!
# The physical wall trace on a compact axial cut

The fundamental theorem on a normalized radial fiber expresses the wall
trace as the integral of `2u + s h D[eᵣ]` against `s ds`. This formula is
bounded on physical L² jets and agrees with evaluation on smooth fields.
-/

namespace DropFormation.Manuscript.AppC.Lemma03PhysicalWallLoad

open Filter Function MeasureTheory Set
open AppA.Lemma02ChartCoefficients AppA.Lemma03FiberIntegral
open AppA.Lemma02ZeroTrace (GradientLp)
open AppA.Lemma03PhysicalGradient (cartesianFrobenius)
open AppB.ScreenedPressureSlab (unitSlab)
open Lemma02RampCancellation (rampSlab)
open Lemma03GlobalKorn Lemma03StrainRange
open Lemma03SlabFullLift (SlabJet)
open Lemma03StrainHilbert (columns)
open Lemma03WallPolar Prop01GraphBoundary Prop01GraphSurfaceMeasure
open Prop01GraphChange (graphTube)
open scoped ContDiff ENNReal Topology

noncomputable section

/-- The transverse unit vector in a radial fiber. -/
def radialDirection (θ : ℝ) : Cartesian := wallParam (fun _ => 1) θ 0

private theorem radialDirection_continuous : Continuous radialDirection := by
  unfold radialDirection wallParam
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · simpa using Real.continuous_cos
  · simpa using Real.continuous_sin
  · simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))

variable {h : ℝ → ℝ}

private def radialCoefficient (h : ℝ → ℝ) (q : RadialParameter) :
    (Cartesian →L[ℝ] Cartesian) →L[ℝ] Cartesian :=
  (q.2 * h q.1.2) •
    ContinuousLinearMap.apply ℝ Cartesian (radialDirection q.1.1)

private theorem radialCoefficient_continuous (hc : Continuous h) : Continuous (radialCoefficient h) := by
  have hEval : Continuous (fun q : RadialParameter =>
      ContinuousLinearMap.apply ℝ Cartesian (radialDirection q.1.1)) :=
    (ContinuousLinearMap.apply ℝ Cartesian).continuous.comp
      (radialDirection_continuous.comp (continuous_fst.comp continuous_fst))
  exact (continuous_snd.mul (hc.comp (continuous_snd.comp continuous_fst))).smul hEval

private theorem radialPoint_on_fiber (h : ℝ → ℝ) (p : ℝ × ℝ) (s : ℝ) :
    radialLift h (p, s) =
      s • (h p.2 • radialDirection p.1) + wallParam (fun _ => 0) p.1 p.2 := by
  ext i
  fin_cases i <;>
    simp [radialLift, wallParam, radialDirection, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] <;> ring

private theorem hasDerivAt_radialLift (h : ℝ → ℝ) (p : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => radialLift h (p, t))
      (h p.2 • radialDirection p.1) s := by
  simpa only [radialPoint_on_fiber, id_eq, one_smul] using
    (((hasDerivAt_id s).smul_const (h p.2 • radialDirection p.1)).add_const
      (wallParam (fun _ => 0) p.1 p.2))

/-- The radial endpoint formula for classical functions. -/
theorem radial_fundamental_theorem {u : Cartesian → Cartesian}
    (hu : ContDiff ℝ 1 u) (p : ℝ × ℝ) :
    (∫ s, (2 : ℝ) • u (radialLift h (p, s)) +
        (s * h p.2) • fderiv ℝ u (radialLift h (p, s)) (radialDirection p.1)
        ∂unitRadialMeasure) =
      u (wallParam h p.1 p.2) := by
  let g : ℝ → Cartesian := fun s =>
    (2 : ℝ) • u (radialLift h (p, s)) +
      (s * h p.2) • fderiv ℝ u (radialLift h (p, s)) (radialDirection p.1)
  let v : ℝ → Cartesian := fun s => s ^ (2 : ℕ) • u (radialLift h (p, s))
  have hCurve : Continuous (fun s : ℝ => radialLift h (p, s)) :=
    continuous_iff_continuousAt.mpr (fun s => (hasDerivAt_radialLift h p s).continuousAt)
  have hD : Continuous (fun s : ℝ =>
      fderiv ℝ u (radialLift h (p, s)) (radialDirection p.1)) :=
    ((hu.continuous_fderiv (by simp)).comp hCurve).clm_apply continuous_const
  have hG : Continuous g := by
    dsimp only [g]
    exact ((continuous_const : Continuous fun _ : ℝ => (2 : ℝ)).smul (hu.continuous.comp hCurve)).add
      ((continuous_id.mul (continuous_const : Continuous fun _ : ℝ => h p.2)).smul hD)
  have hV (s : ℝ) : HasDerivAt v (s • g s) s := by
    have hInner := ((hu.differentiable_one _).hasFDerivAt).comp_hasDerivAt s
      (hasDerivAt_radialLift h p s)
    have hProduct := ((hasDerivAt_id s).pow (2 : ℕ)).smul hInner
    apply hProduct.congr_deriv
    simp [g, map_smul, smul_add, smul_smul]
    module
  have hAtOne : v 1 = u (wallParam h p.1 p.2) := by
    simp [v, radialLift]
  have hAtZero : v 0 = 0 := by simp [v]
  change (∫ s, g s ∂unitRadialMeasure) = _
  unfold unitRadialMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (ENNReal.measurable_ofReal.aemeasurable :
      AEMeasurable ENNReal.ofReal (volume.restrict (Ioc (0 : ℝ) 1)))
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ s in Ioc (0 : ℝ) 1, s • g s := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
      rw [ENNReal.toReal_ofReal hs.1.le]
    _ = ∫ s in (0 : ℝ)..1, s • g s := (intervalIntegral.integral_of_le zero_le_one).symm
    _ = _ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hV s)
        ((continuous_id.smul hG).intervalIntegrable 0 1), hAtOne, hAtZero, sub_zero]

private theorem unitRadialMeasure_le : unitRadialMeasure ≤ volume.restrict (Ioc (0 : ℝ) 1) := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  calc
    unitRadialMeasure ≤ μ.withDensity 1 := by
      unfold unitRadialMeasure
      refine withDensity_mono ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
      exact (ENNReal.ofReal_le_ofReal hs.2).trans_eq ENNReal.ofReal_one
    _ = μ := withDensity_one

private instance unitRadialMeasure_finite : IsFiniteMeasure unitRadialMeasure := by
  have hVol : (volume : Measure ℝ).restrict (Ioc 0 1) univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]
  refine ⟨(unitRadialMeasure_le univ).trans_lt ?_⟩
  rw [hVol]
  exact ENNReal.one_lt_top

private theorem unitRadialMeasure_real_le : unitRadialMeasure.real univ ≤ 1 := by
  have hVol : (volume : Measure ℝ).restrict (Ioc 0 1) univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]
  have h := unitRadialMeasure_le (univ : Set ℝ)
  rw [hVol] at h
  simpa only [measureReal_def, ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top h

private theorem norm_fiberIntegral_le_one {μ : Measure WallParameter} [SFinite μ] :
    ‖fiberIntegral (μ := μ) (ν := unitRadialMeasure) (F := Cartesian)‖ ≤ 1 := by
  exact (norm_fiberIntegralCLM_le (μ := μ) (ν := unitRadialMeasure) (F := Cartesian)).trans
    ((Real.sqrt_le_sqrt unitRadialMeasure_real_le).trans_eq Real.sqrt_one)

private abbrev productMeasure (h : ℝ → ℝ) (J : Set ℝ) :=
  (radialBaseMeasure h J).prod unitRadialMeasure

/-- The physical wall surface measure restricted to the specified axial cut. -/
def wallCutMeasure (h : ℝ → ℝ) (J : Set ℝ) : Measure WallParameter :=
  (graphWallMeasure h).restrict (Prod.snd ⁻¹' J)

theorem wallCutMeasure_mono (h : ℝ → ℝ) {I J : Set ℝ} (hIJ : I ⊆ J) :
    wallCutMeasure h I ≤ wallCutMeasure h J :=
  Measure.restrict_mono_set _ (preimage_mono hIJ)

private theorem wallCutMeasure_eq_density {J : Set ℝ} (hJ : MeasurableSet J)
    (hPos : ∀ z, 0 ≤ h z) : wallCutMeasure h J =
      (wallParameterMeasure J).withDensity (fun p => ENNReal.ofReal (h p.2 * normalFactor h p.2)) := by
  have hRect : Prod.snd ⁻¹' J = (univ : Set ℝ) ×ˢ J := by ext p; simp
  have hMeasure : wallParameters.restrict (Prod.snd ⁻¹' J) = wallParameterMeasure J := by
    rw [hRect, wallParameters, wallParameterMeasure, ← Measure.prod_restrict, Measure.restrict_univ]
  unfold wallCutMeasure graphWallMeasure
  rw [restrict_withDensity (hJ.preimage measurable_snd), hMeasure]
  apply congrArg (fun d => (wallParameterMeasure J).withDensity d)
  funext p
  rw [wallDensity_eq (hPos p.2) p.1]

theorem wallCutMeasure_le_radialBase {J : Set ℝ} (hJ : MeasurableSet J)
    (hLo : ∀ z, (9 / 10 : ℝ) ≤ h z) (hSlope : ∀ z, |deriv h z| ≤ 1 / 40) :
    wallCutMeasure h J ≤ ENNReal.ofReal 4 • radialBaseMeasure h J := by
  have hPos (z : ℝ) : 0 ≤ h z := by linarith only [hLo z]
  rw [wallCutMeasure_eq_density hJ hPos, radialBaseMeasure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  refine ae_of_all _ fun p => ?_
  change ENNReal.ofReal (h p.2 * normalFactor h p.2) ≤ ENNReal.ofReal 4 * ENNReal.ofReal (h p.2 ^ 2)
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  apply ENNReal.ofReal_le_ofReal
  have hSq := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 40)).mpr (hSlope p.2)
  rw [sq_abs] at hSq
  have hN : normalFactor h p.2 ≤ 2 :=
    (Real.sqrt_le_sqrt (show 1 + deriv h p.2 ^ 2 ≤ 4 by linarith only [hSq])).trans_eq (by norm_num)
  have hUpper : normalFactor h p.2 ≤ 4 * h p.2 := hN.trans (by linarith only [hLo p.2])
  calc
    _ ≤ h p.2 * (4 * h p.2) := mul_le_mul_of_nonneg_left hUpper (hPos p.2)
    _ = _ := by ring

theorem isFiniteMeasure_radialBase
    (hLo : ∀ z, (9 / 10 : ℝ) ≤ h z) (hUp : ∀ z, h z ≤ 11 / 10) (M : ℝ) :
    IsFiniteMeasure (radialBaseMeasure h (Icc (-M) M)) := by
  let μ := wallParameterMeasure (Icc (-M) M)
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc (-M) M)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure μ := by unfold μ wallParameterMeasure; infer_instance
  have hDensity : (radialBaseMeasure h (Icc (-M) M)) ≤ ENNReal.ofReal 2 • μ := by
    rw [← withDensity_const]
    apply withDensity_mono
    refine ae_of_all _ fun p => ENNReal.ofReal_le_ofReal ?_
    have hp : 0 ≤ h p.2 := by linarith only [hLo p.2]
    have hsq := (sq_le_sq₀ hp (by norm_num : (0 : ℝ) ≤ 11 / 10)).mpr (hUp p.2)
    linarith only [hsq]
  have hMeas : (radialBaseMeasure h (Icc (-M) M)) univ ≤ ENNReal.ofReal 2 * μ univ := by
    simpa only [Measure.smul_apply, smul_eq_mul] using hDensity (univ : Set WallParameter)
  exact ⟨hMeas.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩

theorem isFiniteMeasure_wallCutMeasure
    (hLo : ∀ z, (9 / 10 : ℝ) ≤ h z) (hUp : ∀ z, h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40) (M : ℝ) :
    IsFiniteMeasure (wallCutMeasure h (Icc (-M) M)) := by
  let μ := radialBaseMeasure h (Icc (-M) M)
  have : IsFiniteMeasure μ := isFiniteMeasure_radialBase hLo hUp M
  have hBound : wallCutMeasure h (Icc (-M) M) univ ≤ ENNReal.ofReal 4 * μ univ := by
    simpa only [Measure.smul_apply, smul_eq_mul] using
      (wallCutMeasure_le_radialBase (J := Icc (-M) M) measurableSet_Icc hLo hSlope) (univ : Set WallParameter)
  exact ⟨hBound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩

private theorem radialDirection_norm (θ : ℝ) : ‖radialDirection θ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  change (1 * Real.cos θ) ^ 2 + (1 * Real.sin θ) ^ 2 + (0 : ℝ) ^ 2 = 1 ^ 2
  simpa only [one_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, one_pow] using
    Real.cos_sq_add_sin_sq θ

private theorem radialCoefficient_norm_le {J : Set ℝ} [SFinite (radialBaseMeasure h J)]
    (hLo : ∀ z, (9 / 10 : ℝ) ≤ h z) (hUp : ∀ z, h z ≤ 11 / 10) :
    ∀ᵐ q ∂productMeasure h J, ‖radialCoefficient h q‖ ≤ 2 := by
  have hr : ∀ᵐ s ∂unitRadialMeasure, s ∈ Ioc (0 : ℝ) 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (μ := volume) measurableSet_Ioc)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hr] with q hq
  have hq' : q.2 ∈ Ioc (0 : ℝ) 1 := hq
  have hp : 0 ≤ h q.1.2 := by linarith only [hLo q.1.2]
  have hCoeff : ‖ContinuousLinearMap.apply ℝ Cartesian (radialDirection q.1.1)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro D
    change ‖D (radialDirection q.1.1)‖ ≤ 1 * ‖D‖
    simpa only [one_mul, radialDirection_norm, mul_one] using D.le_opNorm (radialDirection q.1.1)
  rw [radialCoefficient]
  calc
    _ ≤ ‖q.2 * h q.1.2‖ * ‖ContinuousLinearMap.apply ℝ Cartesian (radialDirection q.1.1)‖ :=
      norm_smul_le _ _
    _ = (q.2 * h q.1.2) * ‖ContinuousLinearMap.apply ℝ Cartesian (radialDirection q.1.1)‖ := by
      rw [Real.norm_of_nonneg (mul_nonneg hq'.1.le hp)]
    _ ≤ (q.2 * h q.1.2) * 1 := mul_le_mul_of_nonneg_left hCoeff (mul_nonneg hq'.1.le hp)
    _ ≤ _ := by
      rw [mul_one]
      exact (mul_le_of_le_one_left hp hq'.2).trans ((hUp q.1.2).trans (by norm_num))

/-- The radial integration formula as an almost-everywhere representative. -/
def radialTraceValue {J : Set ℝ} (j : SlabJet (volumeCut h J)) (p : WallParameter) : Cartesian :=
  ∫ s, (2 : ℝ) • j.1 (radialLift h (p, s)) +
    (s * h p.2) • j.2 (radialLift h (p, s)) (radialDirection p.1) ∂unitRadialMeasure

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

private def pullRadialLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : Set ℝ} (hm : MeasurePreserving (radialLift h) (productMeasure h J)
      (volume.restrict (volumeCut h J))) :
    Lp E 2 (volume.restrict (volumeCut h J)) →L[ℝ] Lp E 2 (productMeasure h J) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (radialLift h) hm).toContinuousLinearMap

private def radialIntegrand {J : Set ℝ} (hc : Continuous h)
    (hm : MeasurePreserving (radialLift h) (productMeasure h J) (volume.restrict (volumeCut h J)))
    (hb : ∀ᵐ q ∂productMeasure h J, ‖radialCoefficient h q‖ ≤ 2) :
    SlabJet (volumeCut h J) →L[ℝ] Lp Cartesian 2 (productMeasure h J) :=
  (2 : ℝ) • ((pullRadialLp hm).comp (ContinuousLinearMap.fst ℝ _ _)) +
    (coefficientLp (radialCoefficient h) (radialCoefficient_continuous hc).aestronglyMeasurable
      (by norm_num) hb).comp ((pullRadialLp hm).comp (ContinuousLinearMap.snd ℝ _ _))

private theorem radialIntegrand_ae {J : Set ℝ} (hc : Continuous h)
    (hm : MeasurePreserving (radialLift h) (productMeasure h J) (volume.restrict (volumeCut h J)))
    (hb : ∀ᵐ q ∂productMeasure h J, ‖radialCoefficient h q‖ ≤ 2)
    (j : SlabJet (volumeCut h J)) :
    radialIntegrand hc hm hb j =ᵐ[productMeasure h J] fun q =>
      (2 : ℝ) • j.1 (radialLift h q) + (q.2 * h q.1.2) • j.2 (radialLift h q) (radialDirection q.1.1) := by
  let U := pullRadialLp hm j.1
  let D := pullRadialLp hm j.2
  let E := coefficientLp (radialCoefficient h) (radialCoefficient_continuous hc).aestronglyMeasurable
    (by norm_num) hb
  have hU : U =ᵐ[productMeasure h J] j.1 ∘ radialLift h := Lp.coeFn_compMeasurePreserving j.1 hm
  have hD : D =ᵐ[productMeasure h J] j.2 ∘ radialLift h := Lp.coeFn_compMeasurePreserving j.2 hm
  have hE : E D =ᵐ[productMeasure h J] fun q => radialCoefficient h q (D q) :=
    coeFn_coefficientLp (radialCoefficient h) (radialCoefficient_continuous hc).aestronglyMeasurable
      (by norm_num) hb D
  change ((2 : ℝ) • U + E D : Lp Cartesian 2 (productMeasure h J)) =ᵐ[_] _
  filter_upwards [hU, hD, hE, Lp.coeFn_add ((2 : ℝ) • U) (E D), Lp.coeFn_smul (2 : ℝ) U]
    with q hUq hDq hEq hAdd hSmul
  rw [hAdd, Pi.add_apply, hSmul, Pi.smul_apply, hUq, hEq, hDq]
  rfl

private theorem norm_radialIntegrand_le {J : Set ℝ} (hc : Continuous h)
    (hm : MeasurePreserving (radialLift h) (productMeasure h J) (volume.restrict (volumeCut h J)))
    (hb : ∀ᵐ q ∂productMeasure h J, ‖radialCoefficient h q‖ ≤ 2) :
    ‖radialIntegrand hc hm hb‖ ≤ 4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro j
  let U := pullRadialLp hm j.1
  let D := pullRadialLp hm j.2
  let E := coefficientLp (radialCoefficient h) (radialCoefficient_continuous hc).aestronglyMeasurable
    (by norm_num) hb
  have hU : ‖U‖ = ‖j.1‖ := Lp.norm_compMeasurePreserving j.1 hm
  have hD : ‖D‖ = ‖j.2‖ := Lp.norm_compMeasurePreserving j.2 hm
  have hE : ‖E D‖ ≤ 2 * ‖D‖ :=
    norm_coefficientLp_apply_le (radialCoefficient h) (radialCoefficient_continuous hc).aestronglyMeasurable
      (by norm_num) hb D
  change ‖(2 : ℝ) • U + E D‖ ≤ 4 * ‖j‖
  calc
    _ ≤ ‖(2 : ℝ) • U‖ + ‖E D‖ := norm_add_le _ _
    _ ≤ 2 * ‖j.1‖ + 2 * ‖j.2‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hU, ← hD]
      exact add_le_add le_rfl hE
    _ ≤ 2 * ‖j‖ + 2 * ‖j‖ := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    _ = _ := by ring

/-- The radial formula defines a uniformly bounded trace on a compact wall cut. -/
theorem exists_physicalWallTrace (hc : ContDiff ℝ 1 h)
    (hLo : ∀ z, (9 / 10 : ℝ) ≤ h z) (hUp : ∀ z, h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40) (M : ℝ) :
    let J := Icc (-M) M
    ∃ T : SlabJet (volumeCut h J) →L[ℝ] Lp Cartesian 2 (wallCutMeasure h J),
      ‖T‖ ≤ 8 ∧ ∀ j, T j =ᵐ[wallCutMeasure h J] radialTraceValue j := by
  let J := Icc (-M) M
  have : IsFiniteMeasure (radialBaseMeasure h J) := isFiniteMeasure_radialBase hLo hUp M
  have hPos (z : ℝ) : 0 < h z := by linarith only [hLo z]
  let hm := measurePreserving_radialLift hc hPos (measurableSet_Icc : MeasurableSet J)
  let hb := radialCoefficient_norm_le (J := J) hLo hUp
  let hWall := wallCutMeasure_le_radialBase (measurableSet_Icc : MeasurableSet J) hLo hSlope
  let R := radialIntegrand hc.continuous hm hb
  let F := fiberIntegral (μ := radialBaseMeasure h J) (ν := unitRadialMeasure) (F := Cartesian)
  let A := Lp.LpToLpOfMeasureLeSMul (E := Cartesian) (p := 2) ENNReal.ofReal_ne_top hWall
  let T := A.comp (F.comp R)
  have hA : ‖A‖ ≤ 2 := by
    have hNorm := Lp.norm_LpToLpOfMeasureLeSMul_le (E := Cartesian) (p := 2) ENNReal.ofReal_ne_top hWall
    have hTwo : (ENNReal.ofReal (4 : ℝ)).toReal ^ (1 / (2 : ℝ≥0∞)).toReal = 2 := by
      rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_div, ENNReal.toReal_one,
        ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
      convert Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num) using 1; norm_num
    exact hNorm.trans_eq hTwo
  refine ⟨T, ?_, ?_⟩
  · calc
      _ ≤ ‖A‖ * ‖F.comp R‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 2 * (1 * 4) := mul_le_mul hA
        ((ContinuousLinearMap.opNorm_comp_le F R).trans (mul_le_mul norm_fiberIntegral_le_one
          (norm_radialIntegrand_le hc.continuous hm hb) (norm_nonneg R) zero_le_one))
        (norm_nonneg (F.comp R)) (by norm_num)
      _ = 8 := by norm_num
  · intro j
    have hincl : T j =ᵐ[wallCutMeasure h J] F (R j) :=
      Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hWall (F (R j))
    refine hincl.trans ((Measure.absolutelyContinuous_of_le_smul hWall).ae_eq ?_)
    filter_upwards [fiberIntegral_ae (R j), Measure.ae_ae_of_ae_prod (radialIntegrand_ae hc.continuous hm hb j)]
      with p hEval hJet
    exact hEval.trans (integral_congr_ae hJet)

theorem physicalWallTrace_classical {J : Set ℝ} (hc : ContDiff ℝ 1 h) (hJ : MeasurableSet J)
    [SFinite (radialBaseMeasure h J)] (hLo : ∀ z, (9 / 10 : ℝ) ≤ h z)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40) {u : Cartesian → Cartesian} (hu : ContDiff ℝ 1 u)
    (j : SlabJet (volumeCut h J))
    (hU : j.1 =ᵐ[volume.restrict (volumeCut h J)] u)
    (hD : j.2 =ᵐ[volume.restrict (volumeCut h J)] fderiv ℝ u) :
    radialTraceValue j =ᵐ[wallCutMeasure h J] fun p => u (wallParam h p.1 p.2) := by
  have hPos (z : ℝ) : 0 < h z := by linarith only [hLo z]
  have hm := measurePreserving_radialLift hc hPos hJ
  have hWall := wallCutMeasure_le_radialBase hJ hLo hSlope
  have hj : ∀ᵐ q ∂productMeasure h J,
      (2 : ℝ) • j.1 (radialLift h q) + (q.2 * h q.1.2) • j.2 (radialLift h q) (radialDirection q.1.1) =
      (2 : ℝ) • u (radialLift h q) + (q.2 * h q.1.2) • fderiv ℝ u (radialLift h q) (radialDirection q.1.1) := by
    filter_upwards [hm.quasiMeasurePreserving.ae_eq_comp hU, hm.quasiMeasurePreserving.ae_eq_comp hD] with
      q hUq hDq
    rw [show j.1 (radialLift h q) = u (radialLift h q) from hUq,
      show j.2 (radialLift h q) = fderiv ℝ u (radialLift h q) from hDq]
  apply (Measure.absolutelyContinuous_of_le_smul hWall).ae_eq
  filter_upwards [Measure.ae_ae_of_ae_prod hj] with p hp
  rw [radialTraceValue, integral_congr_ae hp, radial_fundamental_theorem hu]

/-- A trace computed on a smaller cut agrees with the restriction of the larger trace. -/
theorem radialTraceValue_restrict {I J : Set ℝ} (hc : ContDiff ℝ 1 h) (hI : MeasurableSet I)
    [SFinite (radialBaseMeasure h I)] (hLo : ∀ z, (9 / 10 : ℝ) ≤ h z)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40) (j : SlabJet (volumeCut h J)) (i : SlabJet (volumeCut h I))
    (hU : i.1 =ᵐ[volume.restrict (volumeCut h I)] j.1)
    (hD : i.2 =ᵐ[volume.restrict (volumeCut h I)] j.2) :
    radialTraceValue i =ᵐ[wallCutMeasure h I] radialTraceValue j := by
  have hPos (z : ℝ) : 0 < h z := by linarith only [hLo z]
  have hm := measurePreserving_radialLift hc hPos hI
  have hWall := wallCutMeasure_le_radialBase hI hLo hSlope
  have hj : ∀ᵐ q ∂productMeasure h I,
      (2 : ℝ) • i.1 (radialLift h q) + (q.2 * h q.1.2) • i.2 (radialLift h q) (radialDirection q.1.1) =
      (2 : ℝ) • j.1 (radialLift h q) + (q.2 * h q.1.2) • j.2 (radialLift h q) (radialDirection q.1.1) := by
    filter_upwards [hm.quasiMeasurePreserving.ae_eq_comp hU, hm.quasiMeasurePreserving.ae_eq_comp hD] with
      q hUq hDq
    rw [show i.1 (radialLift h q) = j.1 (radialLift h q) from hUq,
      show i.2 (radialLift h q) = j.2 (radialLift h q) from hDq]
  apply (Measure.absolutelyContinuous_of_le_smul hWall).ae_eq
  exact (Measure.ae_ae_of_ae_prod hj).mono fun p hp => integral_congr_ae hp

/-- Adding a constant to the value and keeping the same weak derivative adds that constant to the trace. -/
theorem radialTraceValue_add_const {J : Set ℝ} (hc : ContDiff ℝ 1 h) (hJ : MeasurableSet J)
    [IsFiniteMeasure (radialBaseMeasure h J)]
    (hLo : ∀ z, (9 / 10 : ℝ) ≤ h z) (hUp : ∀ z, h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40) (j i : SlabJet (volumeCut h J)) (c : Cartesian)
    (hU : i.1 =ᵐ[volume.restrict (volumeCut h J)] fun x => j.1 x + c)
    (hD : i.2 =ᵐ[volume.restrict (volumeCut h J)] j.2) :
    radialTraceValue i =ᵐ[wallCutMeasure h J] fun p => radialTraceValue j p + c := by
  have hPos (z : ℝ) : 0 < h z := by linarith only [hLo z]
  have hm := measurePreserving_radialLift hc hPos hJ
  have hWall := wallCutMeasure_le_radialBase hJ hLo hSlope
  let hb := radialCoefficient_norm_le (J := J) hLo hUp
  let g (q : RadialParameter) := (2 : ℝ) • j.1 (radialLift h q) +
    (q.2 * h q.1.2) • j.2 (radialLift h q) (radialDirection q.1.1)
  have hj : MemLp g 2 (productMeasure h J) :=
    MemLp.ae_eq (radialIntegrand_ae hc.continuous hm hb j) (Lp.memLp (radialIntegrand hc.continuous hm hb j))
  have hi : ∀ᵐ p ∂radialBaseMeasure h J, Integrable (fun s => g (p, s)) unitRadialMeasure :=
    (hj.integrable (by norm_num)).prod_right_ae
  have hShift : ∀ᵐ q ∂productMeasure h J,
      (2 : ℝ) • i.1 (radialLift h q) + (q.2 * h q.1.2) • i.2 (radialLift h q) (radialDirection q.1.1) =
      g q + (2 : ℝ) • c := by
    filter_upwards [hm.quasiMeasurePreserving.ae_eq_comp hU, hm.quasiMeasurePreserving.ae_eq_comp hD] with
      q hUq hDq
    rw [show i.1 (radialLift h q) = j.1 (radialLift h q) + c from hUq,
      show i.2 (radialLift h q) = j.2 (radialLift h q) from hDq]
    dsimp only [g]
    rw [smul_add]
    abel
  apply (Measure.absolutelyContinuous_of_le_smul hWall).ae_eq
  filter_upwards [Measure.ae_ae_of_ae_prod hShift, hi] with p hp hpI
  have hConst : (∫ _ : ℝ, (2 : ℝ) • c ∂unitRadialMeasure) = c := by
    simpa only [fderiv_const_apply, zero_apply, smul_zero, add_zero] using
      (radial_fundamental_theorem (h := h) (u := fun _ : Cartesian => c) contDiff_const p)
  change (∫ s, (2 : ℝ) • i.1 (radialLift h (p, s)) +
      (s * h p.2) • i.2 (radialLift h (p, s)) (radialDirection p.1) ∂unitRadialMeasure) =
    (∫ s, g (p, s) ∂unitRadialMeasure) + c
  rw [integral_congr_ae hp, integral_add hpI (integrable_const _), hConst]

private theorem measure_window_le (h : ℝ → ℝ) (M : ℝ) :
    volume.restrict (window h M) ≤ (1 : ℝ≥0∞) • volume.restrict (graphTube h) := by
  rw [one_smul]
  exact Measure.restrict_mono_set volume fun _ hx => hx.2

/-- The physical jet of an energy representative on the axial support of the load. -/
def wallJetOfRep {hc : Continuous h} {hFinite : volume (unitSlab h 1) < ⊤}
    (u : TubeRep h hc hFinite) (M : ℝ) : SlabJet (window h M) :=
  ((memLp_window u M).toLp u.velocity,
    ((Lp.memLp u.gradient).mono_measure (by simpa only [one_smul] using measure_window_le h M)).toLp
      u.gradient)

theorem radialTraceValue_wallJetOfRep_restrict (hc : ContDiff ℝ 1 h)
    {hFinite : volume (unitSlab h 1) < ⊤} (hLo : ∀ z, (9 / 10 : ℝ) ≤ h z)
    (hUp : ∀ z, h z ≤ 11 / 10) (hSlope : ∀ z, |deriv h z| ≤ 1 / 40)
    (u : TubeRep h hc.continuous hFinite) {M N : ℝ} (hMN : M ≤ N) :
    radialTraceValue (wallJetOfRep u M) =ᵐ[wallCutMeasure h (Icc (-M) M)]
      radialTraceValue (wallJetOfRep u N) := by
  have : IsFiniteMeasure (radialBaseMeasure h (Icc (-M) M)) := isFiniteMeasure_radialBase hLo hUp M
  have hW : window h M ⊆ window h N := by
    intro x hx
    exact ⟨⟨(neg_le_neg hMN).trans hx.1.1, hx.1.2.trans hMN⟩, hx.2⟩
  have hμ := Measure.restrict_mono_set (volume : Measure Cartesian) hW
  have hValue (a : ℝ) : (wallJetOfRep u a).1 =ᵐ[volume.restrict (window h a)] u.velocity :=
    (memLp_window u a).coeFn_toLp
  have hGradient (a : ℝ) : (wallJetOfRep u a).2 =ᵐ[volume.restrict (window h a)] u.gradient :=
    ((Lp.memLp u.gradient).mono_measure (by simpa only [one_smul] using measure_window_le h a)).coeFn_toLp
  exact radialTraceValue_restrict hc measurableSet_Icc hLo hSlope (wallJetOfRep u N) (wallJetOfRep u M)
    ((hValue M).trans ((hValue N).filter_mono (ae_mono hμ)).symm)
    ((hGradient M).trans ((hGradient N).filter_mono (ae_mono hμ)).symm)

/-- The uniform wall observation constant from the radial bound and slab Korn. -/
def wallObservationConstant (B : ℝ) : ℝ :=
  8 * (windowVelocityConstant B + ‖cartesianFrobenius.symm.toContinuousLinearMap‖ * Real.sqrt (5 * B))

theorem wallObservationConstant_nonneg (B : ℝ) : 0 ≤ wallObservationConstant B :=
  mul_nonneg (by norm_num) (add_nonneg (windowVelocityConstant_nonneg B)
    (mul_nonneg (norm_nonneg cartesianFrobenius.symm.toContinuousLinearMap) (Real.sqrt_nonneg _)))

/-- The actual compact wall observation on the centrally normalized energy space. -/
theorem exists_wallMap_of_strain (hc : ContDiff ℝ 1 h) {hFinite : volume (unitSlab h 1) < ⊤}
    (hLo : ∀ z, (9 / 10 : ℝ) ≤ h z) (hUp : ∀ z, h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40) {B : ℝ} (hB : 0 ≤ B)
    (hK : SlabKornEstimates hc.continuous hFinite B) :
    ∀ M ≥ 0, ∃ A : TubeStrain h hc.continuous hFinite →L[ℝ] Lp Cartesian 2 (wallCutMeasure h (Icc (-M) M)),
      ‖A‖ ≤ wallObservationConstant B * (1 + M) ∧
      ∀ (u : TubeRep h hc.continuous hFinite) (s : TubeStrain h hc.continuous hFinite),
        strainCoordinates (graphTube h) u.gradient = s.1 →
        A s =ᵐ[wallCutMeasure h (Icc (-M) M)] radialTraceValue (wallJetOfRep u M) := by
  obtain ⟨G, hG, hGRep, hBody⟩ := exists_gradient_and_body_maps hLo hUp hB hK
  let C := windowVelocityConstant B
  have hC : 0 ≤ C := windowVelocityConstant_nonneg B
  let μ := volume.restrict (graphTube h)
  let L := cartesianFrobenius.symm.toContinuousLinearMap
  let A := L.compLpL 2 μ
  let D := ‖L‖ * Real.sqrt (5 * B)
  have hD₀ : 0 ≤ D := mul_nonneg (norm_nonneg L) (Real.sqrt_nonneg _)
  have hA : ‖A‖ ≤ ‖L‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) L.norm_compLp_le
  have hInv (g : GradientLp (graphTube h)) : A (columns.compLpL 2 μ g) = g := by
    apply Lp.ext
    filter_upwards [L.coeFn_compLpL (p := 2) (columns.compLpL 2 μ g), columns.coeFn_compLpL (p := 2) g]
      with x hx hCol
    change A (columns.compLpL 2 μ g) x = g x
    rw [show A (columns.compLpL 2 μ g) x = L ((columns.compLpL 2 μ g) x) from hx, hCol]
    exact cartesianFrobenius.symm_apply_apply (g x)
  intro M hM
  obtain ⟨P, hP, hPRep⟩ := hBody M hM
  obtain ⟨T, hT, hTRep⟩ := exists_physicalWallTrace hc hLo hUp hSlope M
  let W := window h M
  let R : GradientLp (graphTube h) →L[ℝ] GradientLp W :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (measure_window_le h M)
  have hR : ‖R‖ ≤ 1 := by
    simpa only [ENNReal.toReal_one, Real.one_rpow] using
      (Lp.norm_LpToLpOfMeasureLeSMul_le (p := 2) (E := Cartesian →L[ℝ] Cartesian)
        ENNReal.one_ne_top (measure_window_le h M))
  let Q := R.comp (A.comp G)
  have hQ : ‖Q‖ ≤ D := by
    have hAG : ‖A.comp G‖ ≤ D :=
      (ContinuousLinearMap.opNorm_comp_le A G).trans (mul_le_mul hA hG (norm_nonneg G) (norm_nonneg L))
    exact (ContinuousLinearMap.opNorm_comp_le R (A.comp G)).trans
      ((mul_le_mul hR hAG (norm_nonneg (A.comp G)) zero_le_one).trans_eq (one_mul D))
  let E := P.prod Q
  have hE : ‖E‖ ≤ (C + D) * (1 + M) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro s
    have hP' : ‖P s‖ ≤ C * (1 + M) * ‖s‖ :=
      (P.le_opNorm s).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
    have hQ' : ‖Q s‖ ≤ D * ‖s‖ := (Q.le_opNorm s).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))
    have hP'' : C * (1 + M) ≤ (C + D) * (1 + M) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD₀) (by positivity)
    have hQ'' : D ≤ (C + D) * (1 + M) := by
      calc
        _ ≤ C + D := le_add_of_nonneg_left hC
        _ = (C + D) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hM]) (add_nonneg hC hD₀)
    change max ‖P s‖ ‖Q s‖ ≤ _
    exact max_le (hP'.trans (mul_le_mul_of_nonneg_right hP'' (norm_nonneg _)))
      (hQ'.trans (mul_le_mul_of_nonneg_right hQ'' (norm_nonneg _)))
  refine ⟨T.comp E, ?_, ?_⟩
  · change ‖T.comp E‖ ≤ (8 * (C + D)) * (1 + M)
    exact (ContinuousLinearMap.opNorm_comp_le T E).trans
      ((mul_le_mul hT hE (norm_nonneg E) (by norm_num)).trans_eq (mul_assoc _ _ _).symm)
  · intro u s hs
    have hRRep : R u.gradient = (wallJetOfRep u M).2 := by
      apply Lp.ext
      have ha : R u.gradient =ᵐ[volume.restrict W] u.gradient :=
        Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top (measure_window_le h M) u.gradient
      exact ha.trans (((Lp.memLp u.gradient).mono_measure (by
        simpa only [one_smul] using measure_window_le h M)).coeFn_toLp).symm
    have hSecond : Q s = (wallJetOfRep u M).2 :=
      ((congrArg (fun g => R (A g)) (hGRep u s hs)).trans (congrArg R (hInv u.gradient))).trans hRRep
    have hApply : (T.comp E) s = T (wallJetOfRep u M) :=
      congrArg T (Prod.ext (hPRep u s hs) hSecond)
    filter_upwards [hTRep (wallJetOfRep u M)] with q hq
    simpa only [hApply] using hq

end

end DropFormation.Manuscript.AppC.Lemma03PhysicalWallLoad
