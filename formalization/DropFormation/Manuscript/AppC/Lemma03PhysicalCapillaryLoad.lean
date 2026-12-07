import DropFormation.Manuscript.AppC.Lemma03CapillaryL2
import DropFormation.Manuscript.AppC.Lemma03PhysicalWallLoad
import DropFormation.Manuscript.AppC.Prop01GraphWallTransport
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Physical wall load for the capillary disturbance

The residual traction is measured with the graph wall's surface element
on the compact axial cut. Its axial component integrates to zero.
-/

namespace DropFormation.Manuscript.AppC.Lemma03PhysicalCapillaryLoad

open Filter MeasureTheory Set
open Lemma03CapillaryBound Lemma03CapillaryL2 Lemma03PhysicalWallLoad
open Prop01GraphBoundary Prop01GraphSurfaceMeasure Prop01GraphWallTransport
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The residual traction itself in the angular and axial coordinates of the graph wall. -/
def physicalCapillaryLoad (T : ℝ) (h : ℝ → ℝ) (p : ℝ × ℝ) : Cartesian :=
  capillaryResidual T h p.1 p.2

private theorem continuous_normalFactor {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) :
    Continuous (normalFactor h) := by
  have hDeriv : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv (n := 1)).mp hh |>.2.2
  exact (continuous_const.add (hDeriv.continuous.pow 2)).sqrt

private theorem continuous_physicalCapillaryLoad (T : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hPos : ∀ z, 0 < h z) : Continuous (physicalCapillaryLoad T h) := by
  have hDeriv : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv (n := 1)).mp hh |>.2.2
  have hN := continuous_normalFactor hh
  have hκ : Continuous (graphCurvature h) :=
    (continuous_const.div (hh.continuous.mul hN) (fun z =>
      (mul_pos (hPos z) (normalFactor_pos h z)).ne')).sub
      (hDeriv.continuous_deriv_one.div (hN.pow 3) (fun z =>
        pow_ne_zero 3 (normalFactor_pos h z).ne'))
  have hNpair : Continuous (fun p : ℝ × ℝ => normalFactor h p.2) := hN.comp continuous_snd
  have hNne (p : ℝ × ℝ) : normalFactor h p.2 ≠ 0 := (normalFactor_pos h p.2).ne'
  have hn : Continuous (fun p : ℝ × ℝ => wallNormal h p.1 p.2) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact (Real.continuous_cos.comp continuous_fst).div hNpair hNne
    · exact (Real.continuous_sin.comp continuous_fst).div hNpair hNne
    · exact (hDeriv.continuous.comp continuous_snd).neg.div hNpair hNne
  have hnz : Continuous (fun p : ℝ × ℝ => wallNormal h p.1 p.2 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hn
  exact ((continuous_const.sub (hκ.comp continuous_snd)).smul hn).sub
    ((continuous_const.mul hnz).smul continuous_const)

theorem physicalCapillaryLoad_eq_zero_off_band {M : ℝ} (T : ℝ) {h : ℝ → ℝ}
    (hFlat : ∀ z ∉ Icc (-M) M, h z = 1) {p : ℝ × ℝ} (hp : p.2 ∉ Icc (-M) M) :
    physicalCapillaryLoad T h p = 0 := by
  have hZero := wallLoad_eq_zero_off_Icc ((T - 1) / 3) hFlat hp p.1
  rw [wallLoad_eq_density_smul_capillaryResidual] at hZero
  have hNZ : h p.2 ≠ 0 := by rw [hFlat p.2 hp]; exact one_ne_zero
  exact (smul_eq_zero.mp hZero).resolve_left (mul_ne_zero hNZ (normalFactor_pos h p.2).ne')

private theorem graphWallMeasure_le_three {h : ℝ → ℝ}
    (hRadius : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40) :
    graphWallMeasure h ≤ ENNReal.ofReal 3 • referenceWallMeasure 1 := by
  have hPos (z : ℝ) : 0 ≤ h z := by linarith only [(hRadius z).1]
  refine graphWallMeasure_le (R := 1) (C := 3) zero_lt_one (by norm_num) hPos ?_
  intro z
  have hSq := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 40)).mpr (hSlope z)
  rw [sq_abs] at hSq
  have hN : normalFactor h z ≤ 2 :=
    (Real.sqrt_le_sqrt (show 1 + deriv h z ^ 2 ≤ 4 by linarith only [hSq])).trans_eq (by norm_num)
  rw [div_one]
  exact (mul_le_mul (hRadius z).2 hN (normalFactor_pos h z).le (by norm_num)).trans (by norm_num)

theorem wallCutMeasure_univ_le {M : ℝ} {h : ℝ → ℝ}
    (hRadius : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40) :
    wallCutMeasure h (Icc (-M) M) univ ≤ ENNReal.ofReal (12 * Real.pi * M) := by
  have hBand : Prod.snd ⁻¹' Icc (-M) M = wallBand M := by ext p; simp [wallBand]
  rw [wallCutMeasure, Measure.restrict_apply_univ, hBand]
  calc
    _ ≤ (ENNReal.ofReal 3 • referenceWallMeasure 1) (wallBand M) := graphWallMeasure_le_three hRadius hSlope _
    _ = _ := by
      rw [Measure.smul_apply, smul_eq_mul, referenceWallMeasure_wallBand,
        ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 3 by norm_num)]
      congr 1
      ring

theorem eLpNorm_physicalCapillaryLoad_le {M δ : ℝ} (T : ℝ) (hM : 0 ≤ M) {h : ℝ → ℝ}
    (hRadius : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) (hSlope : ∀ z, |deriv h z| ≤ 1 / 40)
    (hδ : ∀ z, |h z - 1| ≤ δ ∧ |deriv h z| ≤ δ ∧ |deriv (deriv h) z| ≤ δ) :
    eLpNorm (physicalCapillaryLoad T h) 2 (wallCutMeasure h (Icc (-M) M)) ≤
      ENNReal.ofReal ((6 * Real.sqrt (12 * Real.pi)) * Real.sqrt M * (1 + |T|) * δ) := by
  let μ := wallCutMeasure h (Icc (-M) M)
  let B := 6 * (1 + |T|) * δ
  have hBound (p : ℝ × ℝ) : ‖physicalCapillaryLoad T h p‖ ≤ B := by
    obtain ⟨hr, hd, hdd⟩ := hδ p.2
    exact norm_capillaryResidual_le (h := h) (z := p.2) T p.1
      (by linarith only [(hRadius p.2).1]) hr hd hdd
  have hMass : μ univ ≤ ENNReal.ofReal (12 * Real.pi * M) := wallCutMeasure_univ_le hRadius hSlope
  have hExponent : ((2 : ℝ≥0∞).toReal)⁻¹ = (1 / 2 : ℝ) := by norm_num [ENNReal.toReal_ofNat]
  calc
    _ ≤ μ univ ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal B :=
      eLpNorm_le_of_ae_bound (Eventually.of_forall hBound)
    _ ≤ ENNReal.ofReal (12 * Real.pi * M) ^ (1 / 2 : ℝ) * ENNReal.ofReal B := by
      rw [hExponent]
      exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hMass (by norm_num)) zero_le
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_mul (by positivity : 0 ≤ 12 * Real.pi)]
      congr 1
      dsimp only [B]
      ring

theorem memLp_physicalCapillaryLoad {M δ : ℝ} (T : ℝ) (hM : 0 ≤ M) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hRadius : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) (hSlope : ∀ z, |deriv h z| ≤ 1 / 40)
    (hδ : ∀ z, |h z - 1| ≤ δ ∧ |deriv h z| ≤ δ ∧ |deriv (deriv h) z| ≤ δ) :
    MemLp (physicalCapillaryLoad T h) 2 (wallCutMeasure h (Icc (-M) M)) := by
  have hPos (z : ℝ) : 0 < h z := by linarith only [(hRadius z).1]
  exact ⟨(continuous_physicalCapillaryLoad T hh hPos).aestronglyMeasurable,
    (eLpNorm_physicalCapillaryLoad_le T hM hRadius hSlope hδ).trans_lt ENNReal.ofReal_lt_top⟩

theorem norm_physicalCapillaryLoad_toLp_le {M δ : ℝ} (T : ℝ) (hM : 0 ≤ M) {h : ℝ → ℝ}
    (hRadius : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) (hSlope : ∀ z, |deriv h z| ≤ 1 / 40)
    (hδ : ∀ z, |h z - 1| ≤ δ ∧ |deriv h z| ≤ δ ∧ |deriv (deriv h) z| ≤ δ)
    (hL : MemLp (physicalCapillaryLoad T h) 2 (wallCutMeasure h (Icc (-M) M))) :
    ‖hL.toLp (physicalCapillaryLoad T h)‖ ≤ (6 * Real.sqrt (12 * Real.pi)) * Real.sqrt M * (1 + |T|) * δ := by
  have hδ₀ : 0 ≤ δ := (abs_nonneg _).trans (hδ 0).1
  rw [Lp.norm_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNorm_physicalCapillaryLoad_le T hM hRadius hSlope hδ)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private theorem referenceWallCut_eq_prod {J : Set ℝ} :
    (referenceWallMeasure 1).restrict (Prod.snd ⁻¹' J) =
      ((volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))).prod ((volume : Measure ℝ).restrict J) := by
  have hRect : Prod.snd ⁻¹' J = (univ : Set ℝ) ×ˢ J := by ext p; simp
  rw [referenceWallMeasure, ENNReal.ofReal_one, one_smul, hRect, wallParameters,
    ← Measure.prod_restrict, Measure.restrict_univ]

private theorem wallCut_eq_withDensity {h : ℝ → ℝ} {J : Set ℝ} (hJ : MeasurableSet J)
    (hPos : ∀ z, 0 ≤ h z) : wallCutMeasure h J =
      ((referenceWallMeasure 1).restrict (Prod.snd ⁻¹' J)).withDensity
        (fun p => ENNReal.ofReal (h p.2 * normalFactor h p.2)) := by
  rw [wallCutMeasure, graphWallMeasure_eq_withDensity_reference (R := 1) zero_lt_one hPos,
    restrict_withDensity (hJ.preimage measurable_snd)]
  simp only [div_one]

private theorem residual_eq_stress_load (T : ℝ) (h : ℝ → ℝ) (θ z : ℝ) :
    (-graphCurvature h z) • wallNormal h θ z - stretchStress 1 ((T - 1) / 3) (wallNormal h θ z) =
      capillaryResidual T h θ z := by
  have hCap : -graphCurvature h z - (-1) = 1 - graphCurvature h z := by ring
  have hStretch : 3 * ((T - 1) / 3) = T - 1 := by ring
  simp only [stretchStress, capillaryResidual, div_one, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, axialProjection_apply, smul_smul, sub_add_eq_sub_sub, ← sub_smul,
    hCap, hStretch]

private theorem density_mul_axialResidual {h : ℝ → ℝ} (hc : Continuous h) (hPos : ∀ z, 0 < h z)
    (T : ℝ) (p : ℝ × ℝ) :
    (h p.2 * normalFactor h p.2) * physicalCapillaryLoad T h p 2 = capillaryLoad T h p 2 := by
  have hPair := wallPairing_pullback (R := 1) zero_lt_one hc hPos ((T - 1) / 3) p.1 p.2 (fun _ => axialVector)
  rw [residual_eq_stress_load, wallDensity_eq (hPos p.2).le p.1, real_inner_smul_left] at hPair
  simpa only [Function.comp_apply, axialVector, EuclideanSpace.inner_single_right, RCLike.conj_to_real,
    one_mul, physicalCapillaryLoad, capillaryLoad] using hPair

/-- The physical residual traction has zero total axial component on the compact wall cut. -/
theorem integral_physicalCapillaryLoad_axial_zero {M : ℝ} (T : ℝ) (hM : 0 ≤ M) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hPos : ∀ z, 0 < h z) (hFlat : ∀ z ∉ Icc (-M) M, h z = 1) :
    (∫ p, physicalCapillaryLoad T h p 2 ∂wallCutMeasure h (Icc (-M) M)) = 0 := by
  let J := Icc (-M) M
  let ν := ((volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))).prod ((volume : Measure ℝ).restrict J)
  let c (p : ℝ × ℝ) := h p.2 * normalFactor h p.2
  let G (z : ℝ) := ∫ θ in (0 : ℝ)..(2 * Real.pi), capillaryLoad T h (θ, z) 2
  have hJ : MeasurableSet J := measurableSet_Icc
  have hc : Continuous c := (hh.continuous.mul (continuous_normalFactor hh)).comp continuous_snd
  have hd : Measurable (fun p => ENNReal.ofReal (c p)) := hc.measurable.ennreal_ofReal
  have hC (p : ℝ × ℝ) : 0 ≤ c p := mul_nonneg (hPos p.2).le (normalFactor_pos h p.2).le
  have hLoad : Continuous (fun p : ℝ × ℝ => capillaryLoad T h p 2) := by
    have hVector : Continuous (capillaryLoad T h) := by
      unfold capillaryLoad
      simp only [wallLoad_eq_density_smul_capillaryResidual]
      exact hc.smul (continuous_physicalCapillaryLoad T hh hPos)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hVector
  have hI : Integrable (fun p : ℝ × ℝ => capillaryLoad T h p 2) ν := by
    have hCompact : IsCompact (Icc (0 : ℝ) (2 * Real.pi) ×ˢ J) := isCompact_Icc.prod isCompact_Icc
    have hOn : IntegrableOn (fun p : ℝ × ℝ => capillaryLoad T h p 2)
        (Icc (0 : ℝ) (2 * Real.pi) ×ˢ J) volume := hLoad.continuousOn.integrableOn_compact hCompact
    change Integrable (fun p : ℝ × ℝ => capillaryLoad T h p 2)
      (((volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))).prod ((volume : Measure ℝ).restrict J))
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hOn.mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hOutside (z : ℝ) (hz : z ∉ J) : G z = 0 := by
    simp only [G, capillaryLoad, wallLoad_eq_zero_off_Icc ((T - 1) / 3) hFlat hz, PiLp.zero_apply,
      intervalIntegral.integral_zero]
  have hZero : (∫ z, G z) = 0 := by
    simpa only [G, capillaryLoad, one_mul] using
      integral_wallLoad_axial_zero (R := 1) zero_lt_one (neg_le_self hM) ((T - 1) / 3) hh hPos hFlat
  calc
    _ = ∫ p, c p * physicalCapillaryLoad T h p 2 ∂ν := by
      have hMeasure : wallCutMeasure h J = ν.withDensity (fun p => ENNReal.ofReal (c p)) := by
        rw [wallCut_eq_withDensity hJ (fun z => (hPos z).le), referenceWallCut_eq_prod]
      rw [hMeasure, integral_withDensity_eq_integral_toReal_smul hd
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hC p), smul_eq_mul]
    _ = ∫ p, capillaryLoad T h p 2 ∂ν :=
      integral_congr_ae (Eventually.of_forall (density_mul_axialResidual hh.continuous hPos T))
    _ = ∫ z in J, ∫ θ in Ioc 0 (2 * Real.pi), capillaryLoad T h (θ, z) 2 := integral_prod_symm _ hI
    _ = ∫ z in J, G z := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      exact (intervalIntegral.integral_of_le (by positivity)).symm
    _ = ∫ z, G z := setIntegral_eq_integral_of_forall_compl_eq_zero hOutside
    _ = 0 := hZero

theorem integral_physicalCapillaryLoad_toLp_axial_zero {M : ℝ} (T : ℝ) (hM : 0 ≤ M) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hPos : ∀ z, 0 < h z) (hFlat : ∀ z ∉ Icc (-M) M, h z = 1)
    (hL : MemLp (physicalCapillaryLoad T h) 2 (wallCutMeasure h (Icc (-M) M))) :
    (∫ p, (hL.toLp (physicalCapillaryLoad T h)) p 2 ∂wallCutMeasure h (Icc (-M) M)) = 0 := by
  have hEq := hL.coeFn_toLp.mono fun _ hp => congrArg (fun u : Cartesian => u 2) hp
  exact (integral_congr_ae hEq).trans (integral_physicalCapillaryLoad_axial_zero T hM hh hPos hFlat)

end

end DropFormation.Manuscript.AppC.Lemma03PhysicalCapillaryLoad
