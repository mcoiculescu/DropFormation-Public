import DropFormation.Definitions.Stokes
import DropFormation.Definitions.TubeGeometryLemmas
import DropFormation.Manuscript.AppA.Lemma01Dilation
import DropFormation.Manuscript.AppA.Lemma02SlabSymmetry
import DropFormation.Manuscript.AppA.Lemma03LocalMollify
import DropFormation.Manuscript.AppA.Lemma03WeakClosure
import DropFormation.Manuscript.AppB.Lemma01LateralMeasure
import DropFormation.Manuscript.AppB.Lemma01OrthogonalAction
import DropFormation.Manuscript.AppB.Lemma01PolarAverage
import DropFormation.Manuscript.AppB.Lemma01Statement
import DropFormation.Manuscript.AppB.Lemma01WeakSymmetry
import DropFormation.Manuscript.AppB.ScreenedOverlap
import DropFormation.Manuscript.AppB.ScreenedPressureSlab
import DropFormation.Manuscript.AppB.ScreenedStrain
import DropFormation.Manuscript.AppB.ScreenedTiling
import DropFormation.Manuscript.AppB.ScreenedWeakBalance
import DropFormation.Manuscript.AppB.ScreenedWeight
import DropFormation.Manuscript.AppB.ScreenedWeightIntegral
import DropFormation.Manuscript.AppB.WindowEnergy
import DropFormation.Manuscript.AppC.Lemma02RampCancellation
import DropFormation.Manuscript.AppC.Lemma02Stress
import DropFormation.Manuscript.AppF.Lemma03ComparisonField
import DropFormation.Manuscript.AppF.Lemma03ComparisonIdentities
import DropFormation.Manuscript.AppF.Lemma03Statement
import DropFormation.Manuscript.AppF.Lemma03WeakBalance
import DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm
import DropFormation.Manuscript.S05.Prop01Rate
import DropFormation.Manuscript.S05.Prop01SlabBounds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Appendix B window energy estimate for classical periodic Stokes slices (Lemma F.3)

Bridges `ClassicalStokes 1 1` directly to `Lemma03WindowEnergyForm.WindowEnergyEstimate`
for any screening rate `0 < μ ≤ S05.Prop01Rate.μC` (in particular `μ = μC`), using:
* `Lemma03WeakBalance.diff_screenedEnergy_identity` and `diff_weak_compact`;
* `Lemma03ComparisonIdentities` (`compWindowMatrix`, `compGradient_window_le`,
  `norm_compMomentumResidual_le`, `norm_compTractionResidual_le`);
* `AppB.ScreenedTiling`, `AppB.ScreenedStrain`, `AppB.ScreenedWeightIntegral`,
  and `AppB.WindowEnergy`;
* `S05.Prop01SlabBounds` (`exists_uniform_unitSlab_korn`,
  `exists_uniform_unitSlab_pressure`, `unitSlab_lateral_trace_le`) and `S05.Prop01Rate.μC`.
-/

namespace DropFormation.Manuscript.AppF.Lemma03LocalEstimates

open Bornology ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace Interval Pointwise Topology

open DropFormation.Manuscript.AppA.Lemma01Dilation
  (contDiff_dilation_symm dilation dilation_apply dilation_symm_apply hasFDerivAt_dilation
    hasFDerivAt_dilation_symm integral_comp_dilation)
open DropFormation.Manuscript.AppA.Lemma02SlabSymmetry (SlabSymmetric)
open DropFormation.Manuscript.AppA.Lemma03LocalMollify (WeakDerivative)
open DropFormation.Manuscript.AppA.Lemma03WeakClosure (weakDerivative_fderiv)
open DropFormation.Manuscript.AppB.Lemma01LateralMeasure
  (aemeasurable_lateralAreaDensity continuous_wallPoint integral_lateralMeasure_pairing
    lateralAxialMeasure lateralMeasure lateralMeasure_ae_mem_axial)
open DropFormation.Manuscript.AppB.Lemma01OrthogonalAction (angleHaar)
open DropFormation.Manuscript.AppB.Lemma01PolarAverage (wallPoint wallPoint_eq)
open DropFormation.Manuscript.AppB.Lemma01Statement (EndSupportedTest)
open DropFormation.Manuscript.AppB.Lemma01WeakSymmetry
  (lateralAreaDensity lateralPairing SlabWeakIdentity)
open DropFormation.Manuscript.AppB.ScreenedPressureSlab
  (closedBall_subset_unitSlab isBounded_unitSlab isOpen_unitSlab transversePart unitSlab)
open DropFormation.Manuscript.AppB.ScreenedStrain
  (hasSum_innerSlab_weak_contributions strainEnergy_le_of_radius_tiling tileWeight tileWeight_nonneg)
open DropFormation.Manuscript.AppB.ScreenedTiling
  (abs_sub_le_of_mem_innerTile doubledSlab doubledTile exists_periodic_tiling_of_deriv
    finite_window_tiles_and_sum_lengths innerSlab innerTile
    innerTile_subset_expanded_window leftEndpoint measurableSet_doubledSlab measurableSet_innerSlab
    radius_comparable_of_mem_doubledTile radius_lipschitz_of_deriv RadiusTiling rightEndpoint)
open DropFormation.Manuscript.AppB.ScreenedWeakBalance (axialStressColumn)
open DropFormation.Manuscript.AppB.ScreenedWeight
  (abs_deriv_screeningWeight local_strainEnergy_le screening_residual_integral_le screeningWeight
    screeningWeight_le_on_doubledTile)
open DropFormation.Manuscript.AppB.WindowEnergy
  (defectEnergy matrixEnergy windowEnergy_le_of_screenedComparison windowGradient)
open DropFormation.Manuscript.AppC.Lemma02RampCancellation
  (ae_axial_ne measurableSet_rampSlab rampSlab setIntegral_rampSlab_eq_iterated
    setIntegral_sub_axialTranslation)
open DropFormation.Manuscript.AppC.Lemma02Stress
  (frobeniusPairing gradientDensity strainDensity strainDensity_nonneg)
open DropFormation.Manuscript.AppF.Lemma03ComparisonField
  (axisymmetric_compVelocity compPressure compVelocity contDiff_compPressure
    contDiff_compVelocity fderiv_compVelocity swirlFree_compVelocity)
open DropFormation.Manuscript.AppF.Lemma03ComparisonIdentities
  (compGradient_window_le compGradientConst compMomentumConst compMomentumResidual
    compTractionConst compTractionResidual compWindowMatrix
    norm_compMomentumResidual_le norm_compTractionResidual_le windowGradient_compVelocity_eq)
open DropFormation.Manuscript.AppF.Lemma03Statement (Slice Slice.tension windowVelocity)
open DropFormation.Manuscript.AppF.Lemma03WeakBalance
  (angleHaar_integral_eq_interval compTractionResidual_wall_axial_eq
    continuous_compMomentumResidual continuous_compTractionResidual_wall
    diff_screenedEnergy_identity diff_sliceAxialResidual_eq_zero diff_weak_compact
    frame_classicalStokes framePressure frameRadius frameVelocity globalWallMeasure
    liftCircle_frameRadius liftField_frameVelocity
    slice_compMomentum_sub_compTraction_eq_zero)
open DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm
  (gradedSize gradedSize_nonneg jet localSize naturalDistance radiusFrame screenedSize
    windowDomain windowEnergy WindowEnergyEstimate)
open DropFormation.Manuscript.S02.Prop01Balance (sectionPoint)
open DropFormation.Manuscript.S05.Prop01Rate
  (le_absorption_of_le_μC localWeakConstant μC μC_le_inv400
    unitSlabKornConstant unitSlabKornConstant_pos unitSlabKornConstant_spec
    unitSlabPressureConstant unitSlabPressureConstant_pos unitSlabPressureConstant_spec)
open DropFormation.Manuscript.S05.Prop01SlabBounds (unitSlab_lateral_trace_le)

noncomputable section

private def eAxial : Cartesian := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

private theorem gradientDensity_nonneg (A : Cartesian →L[ℝ] Cartesian) :
    0 ≤ gradientDensity A := by
  unfold gradientDensity
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem continuous_gradedSize {br : ℝ → ℝ} (hbr : ContDiff ℝ 4 br) :
    Continuous (gradedSize br) := by
  have hj (k : ℕ) (hk : k ≤ 4) : Continuous (fun x => jet br k x) := by
    unfold jet
    exact (hbr.continuous.pow (k - 1)).mul
      (hbr.continuous_iteratedDeriv k (by exact_mod_cast hk))
  unfold gradedSize
  exact (hj 1 (by norm_num)).abs.max ((hj 2 (by norm_num)).abs.sqrt.max
    ((hj 3 (by norm_num)).abs.sqrt.max (hj 4 (by norm_num)).abs.sqrt))

private theorem weakDerivative_of_contDiffOn {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    {u : Cartesian → Cartesian} (hu : ContDiffOn ℝ 1 u Ω) :
    WeakDerivative volume Ω u (fderiv ℝ u) := by
  intro e ψ hψ hψc hψΩ
  let K : Set Cartesian := tsupport ψ
  have hDisj : Disjoint Ωᶜ K := (Set.disjoint_compl_right_iff_subset.mpr hψΩ).symm
  obtain ⟨χ, hχ0, hχ1, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (modelWithCornersSelf ℝ Cartesian) (n := (1 : ℕ∞)) hΩ.isClosed_compl (isClosed_tsupport ψ) hDisj
  let uExt : Cartesian → Cartesian := fun x => χ x • u x
  have huExt : ContDiff ℝ 1 uExt := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxΩ : x ∈ Ω
    · have hχAt : ContDiffAt ℝ 1 (fun y => (χ y : ℝ)) x :=
        (χ.contMDiff.contDiff.of_le (by simp)).contDiffAt
      exact hχAt.smul (hu.contDiffAt (hΩ.mem_nhds hxΩ))
    · have hNear : ∀ᶠ y in 𝓝 x, uExt y = 0 := by
        filter_upwards [hχ0.filter_mono (nhds_le_nhdsSet (show x ∈ Ωᶜ from hxΩ))] with y hy
        simp [uExt, hy]
      exact (contDiffAt_const (c := (0 : Cartesian))).congr_of_eventuallyEq hNear
  have hWeakExt := weakDerivative_fderiv (μ := volume) (Ω := Ω) huExt e ψ hψ hψc hψΩ
  have hVal : ∀ x ∈ Ω, fderiv ℝ ψ x e • uExt x = fderiv ℝ ψ x e • u x := by
    intro x _
    by_cases hxK : x ∈ K
    · have h1 : χ x = 1 := (hχ1.filter_mono (nhds_le_nhdsSet hxK)).self_of_nhds
      simp [uExt, h1]
    · simp [fderiv_of_notMem_tsupport ℝ hxK]
  have hDer : ∀ x ∈ Ω, ψ x • fderiv ℝ uExt x e = ψ x • fderiv ℝ u x e := by
    intro x _
    by_cases hxK : x ∈ K
    · have hEq : uExt =ᶠ[𝓝 x] u := by
        filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hxK)] with y hy
        simp [uExt, hy]
      rw [hEq.fderiv_eq]
    · simp [image_eq_zero_of_notMem_tsupport hxK]
  rw [← setIntegral_congr_fun hΩ.measurableSet hVal,
    ← setIntegral_congr_fun hΩ.measurableSet hDer]
  exact hWeakExt

/-! ### Tile rescaling and unit-slab hypotheses -/

private theorem mem_liftedTube_iff_transverse {L : ℝ} {h : AddCircle L → ℝ}
    {x : Cartesian} :
    x ∈ liftedTube h ↔ ‖transversePart x‖ < liftCircle L h (x 2) :=
  Iff.rfl

private theorem mem_liftedClosedTube_iff_transverse {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) {x : Cartesian} :
    x ∈ liftedClosedTube h ↔ ‖transversePart x‖ ≤ liftCircle L h (x 2) :=
  (mem_liftedClosedTube_iff_definingFunction_le hc hp).trans (by
    change x 0 ^ 2 + x 1 ^ 2 - liftCircle L h (x 2) ^ 2 ≤ 0 ↔ _
    have hr : ‖transversePart x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      rfl
    have hpos : 0 < liftCircle L h (x 2) := hp (x 2 : AddCircle L)
    rw [sub_nonpos, ← hr, sq_le_sq₀ (norm_nonneg _) hpos.le])

private theorem slope_le_of_jet_bound {br : ℝ → ℝ} {μ : ℝ}
    (hδ : ∀ z, 4 * |jet br 1 z| ≤ μ ∧ 4 * |jet br 2 z| ≤ μ)
    (hμ : μ ≤ 1 / 400) (z : ℝ) : |deriv br z| ≤ 1 / 1600 := by
  have h1 : 4 * |deriv br z| ≤ μ := by
    have h := (hδ z).1
    rw [jet, show (1 : ℕ) - 1 = 0 from rfl, pow_zero, one_mul, iteratedDeriv_one] at h
    exact h
  linarith

private theorem second_jet_le_of_jet_bound {br : ℝ → ℝ} {μ : ℝ}
    (hδ : ∀ z, 4 * |jet br 1 z| ≤ μ ∧ 4 * |jet br 2 z| ≤ μ)
    (hμ : μ ≤ 1 / 400) (z : ℝ) : |jet br 2 z| ≤ 1 / 1600 := by
  linarith [(hδ z).2]

private theorem unitSlab_tile_bounds {br : ℝ → ℝ} {μ : ℝ}
    (hbr : ContDiff ℝ 4 br) (hpos : ∀ z, 0 < br z)
    (hδ : ∀ z, 4 * |jet br 1 z| ≤ μ ∧ 4 * |jet br 2 z| ≤ μ)
    (hμ : μ ≤ 1 / 400) (c : ℝ) :
    let R₀ := br c
    let b_tile : ℝ → ℝ := fun y => br (c + R₀ * y) / R₀
    ContDiff ℝ 2 b_tile ∧
    (∀ y, 0 < b_tile y) ∧
    (∀ y ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ b_tile y ∧ b_tile y ≤ 11 / 10) ∧
    (∀ y ∈ Ioo (-1 : ℝ) 1, |deriv b_tile y| ≤ 1 / 20) ∧
    (∀ y ∈ Ioo (-1 : ℝ) 1, |deriv (deriv b_tile) y| ≤ 1 / 20) := by
  intro R₀ b_tile
  have hR₀ : 0 < R₀ := hpos c
  have hbr2 : ContDiff ℝ 2 br := hbr.of_le (by norm_num)
  have hCD : ContDiff ℝ 2 b_tile :=
    (hbr2.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const R₀
  have hTilePos : ∀ y, 0 < b_tile y := fun y => div_pos (hpos _) hR₀
  have hSlope : ∀ z, |deriv br z| ≤ 1 / 1600 := slope_le_of_jet_bound hδ hμ
  have hLip := radius_lipschitz_of_deriv (hbr2.differentiable (by decide)) hSlope
  have hBand : ∀ y ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ b_tile y ∧ b_tile y ≤ 11 / 10 := by
    intro y hy
    have hDiff := hLip (c + R₀ * y) c
    rw [show c + R₀ * y - c = R₀ * y by ring, abs_mul, abs_of_pos hR₀] at hDiff
    have hy1 : |y| ≤ 1 := (abs_lt.mpr hy).le
    have hBound : |br (c + R₀ * y) - R₀| ≤ (1 / 1600) * R₀ :=
      hDiff.trans (mul_le_mul_of_nonneg_left (by nlinarith [hR₀]) (by norm_num))
    rw [abs_le] at hBound
    refine ⟨(le_div_iff₀ hR₀).mpr (by linarith [hBound.1, hR₀]),
      (div_le_iff₀ hR₀).mpr (by linarith [hBound.2, hR₀])⟩
  have hDerivEq (t : ℝ) : deriv b_tile t = deriv br (c + R₀ * t) := by
    have hAff : HasDerivAt (fun s : ℝ => c + R₀ * s) R₀ t :=
      ((hasDerivAt_id t).const_mul R₀ |>.const_add c).congr_deriv (by ring)
    have hBr : HasDerivAt br (deriv br (c + R₀ * t)) (c + R₀ * t) :=
      (hbr2.differentiable (by decide) _).hasDerivAt
    have hBt : HasDerivAt b_tile ((deriv br (c + R₀ * t) * R₀) / R₀) t :=
      (hBr.comp t hAff).div_const R₀
    rw [hBt.deriv, mul_div_cancel_right₀ _ hR₀.ne']
  have hD1 : ∀ y ∈ Ioo (-1 : ℝ) 1, |deriv b_tile y| ≤ 1 / 20 := by
    intro y _
    rw [hDerivEq y]
    exact (hSlope _).trans (by norm_num)
  have hD2 : ∀ y ∈ Ioo (-1 : ℝ) 1, |deriv (deriv b_tile) y| ≤ 1 / 20 := by
    intro y hy
    have hFun : deriv b_tile = fun t => deriv br (c + R₀ * t) := funext hDerivEq
    rw [hFun]
    have hAff : HasDerivAt (fun s : ℝ => c + R₀ * s) R₀ y :=
      ((hasDerivAt_id y).const_mul R₀ |>.const_add c).congr_deriv (by ring)
    have hDbr : Differentiable ℝ (deriv br) := by
      simpa only [iteratedDeriv_succ', iteratedDeriv_one] using
        ((contDiff_succ_iff_deriv (n := 1)).mp hbr2).2.2.differentiable one_ne_zero
    have hD2Eq : HasDerivAt (fun t => deriv br (c + R₀ * t))
        (deriv (deriv br) (c + R₀ * y) * R₀) y :=
      (hDbr _).hasDerivAt.comp y hAff
    rw [hD2Eq.deriv, abs_mul, abs_of_pos hR₀]
    have hJet2 : br (c + R₀ * y) * |deriv (deriv br) (c + R₀ * y)| ≤ 1 / 1600 := by
      have hJ := second_jet_le_of_jet_bound hδ hμ (c + R₀ * y)
      rw [jet, show (2 : ℕ) - 1 = 1 from rfl, pow_one, iteratedDeriv_succ, iteratedDeriv_one,
        abs_mul, abs_of_pos (hpos (c + R₀ * y))] at hJ
      exact hJ
    have hLo : (9 / 10 : ℝ) * R₀ ≤ br (c + R₀ * y) := (le_div_iff₀ hR₀).mp (hBand y hy).1
    have hRatio : R₀ / br (c + R₀ * y) ≤ 10 / 9 := by
      rw [div_le_iff₀ (hpos _)]
      nlinarith [hLo]
    calc
      |deriv (deriv br) (c + R₀ * y)| * R₀
          = (R₀ / br (c + R₀ * y)) * (br (c + R₀ * y) * |deriv (deriv br) (c + R₀ * y)|) := by
            field_simp [(hpos (c + R₀ * y)).ne']
      _ ≤ (10 / 9) * (1 / 1600) :=
            mul_le_mul hRatio hJet2 (mul_nonneg (hpos _).le (abs_nonneg _)) (by norm_num)
      _ ≤ 1 / 20 := by norm_num
  exact ⟨hCD, hTilePos, hBand, hD1, hD2⟩

private theorem rampSlab_preimage_dilation {L : ℝ} {b : AddCircle L → ℝ}
    (hp : ∀ z, 0 < b z) (c : ℝ) :
    let br := liftCircle L b
    let R₀ := br c
    have hR₀ : 0 < R₀ := hp (c : AddCircle L)
    let b_tile : ℝ → ℝ := fun y => br (c + R₀ * y) / R₀
    dilation (c • eAxial) R₀ hR₀.ne' ⁻¹' rampSlab br (Ioo (c - R₀) (c + R₀)) =
      unitSlab b_tile 1 := by
  intro br R₀ hR₀ b_tile
  ext y
  have hTwo : dilation (c • eAxial) R₀ hR₀.ne' y 2 = c + R₀ * y 2 := by
    change (R₀ • y + c • eAxial) 2 = _
    simp [eAxial, PiLp.add_apply, PiLp.smul_apply, add_comm]
  have hTrans : ‖transversePart (dilation (c • eAxial) R₀ hR₀.ne' y)‖ =
      R₀ * ‖transversePart y‖ := by
    have hEq : transversePart (dilation (c • eAxial) R₀ hR₀.ne' y) = R₀ • transversePart y := by
      ext i
      fin_cases i <;> simp [transversePart, dilation_apply, eAxial, PiLp.add_apply, PiLp.smul_apply]
    rw [hEq, norm_smul, Real.norm_of_nonneg hR₀.le]
  change (dilation (c • eAxial) R₀ hR₀.ne' y 2 ∈ Ioo (c - R₀) (c + R₀) ∧
      ‖transversePart (dilation (c • eAxial) R₀ hR₀.ne' y)‖ <
        br (dilation (c • eAxial) R₀ hR₀.ne' y 2)) ↔
    (|y 2| < 1 ∧ ‖transversePart y‖ < b_tile (y 2))
  rw [hTwo, hTrans]
  constructor
  · rintro ⟨⟨h1, h2⟩, hr⟩
    refine ⟨abs_lt.mpr ⟨by nlinarith [hR₀], by nlinarith [hR₀]⟩, ?_⟩
    exact (lt_div_iff₀ hR₀).mpr (by simpa only [mul_comm] using hr)
  · rintro ⟨hy, hr⟩
    rw [abs_lt] at hy
    refine ⟨⟨by nlinarith [hR₀, hy.1], by nlinarith [hR₀, hy.2]⟩, ?_⟩
    have hMul := (lt_div_iff₀ hR₀).mp hr
    simpa only [mul_comm] using hMul

private theorem setIntegral_rampSlab_dilation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} {b : AddCircle L → ℝ} (hb : Continuous (liftCircle L b)) (hp : ∀ z, 0 < b z)
    (c : ℝ) (f : Cartesian → E) :
    let br := liftCircle L b
    let R₀ := br c
    have hR₀ : 0 < R₀ := hp (c : AddCircle L)
    let b_tile : ℝ → ℝ := fun y => br (c + R₀ * y) / R₀
    (∫ x in rampSlab br (Ioo (c - R₀) (c + R₀)), f x) =
      (R₀ ^ 3) • ∫ y in unitSlab b_tile 1, f (dilation (c • eAxial) R₀ hR₀.ne' y) := by
  intro br R₀ hR₀ b_tile
  let D := dilation (c • eAxial) R₀ hR₀.ne'
  let S_phys := rampSlab br (Ioo (c - R₀) (c + R₀))
  let S_unit := unitSlab b_tile 1
  have hS_phys : MeasurableSet S_phys := measurableSet_rampSlab hb.measurable measurableSet_Ioo
  have hContTile : Continuous b_tile :=
    (hb.comp (continuous_const.add (continuous_const.mul continuous_id))).div_const R₀
  have hS_unit : MeasurableSet S_unit :=
    (isOpen_unitSlab fun _ _ => hContTile.continuousAt).measurableSet
  have hPre : D ⁻¹' S_phys = S_unit := rampSlab_preimage_dilation hp c
  have hInd : (fun y : Cartesian => S_unit.indicator (fun z => f (D z)) y) =
      fun y => (S_phys.indicator f) (D y) := by
    funext y
    by_cases hy : y ∈ S_unit
    · have hy' : D y ∈ S_phys := by rw [← hPre] at hy; exact hy
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
    · have hy' : D y ∉ S_phys := by rw [← hPre] at hy; exact hy
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
  rw [← integral_indicator hS_phys, ← integral_indicator hS_unit, hInd,
    integral_comp_dilation (c • eAxial) hR₀ (S_phys.indicator f), smul_smul,
    mul_inv_cancel₀ (pow_ne_zero 3 hR₀.ne'), one_smul]

private theorem interval_Ioo_affine {r c : ℝ} (hr : 0 < r) (g : ℝ → ℝ) :
    (∫ z in Ioo (c - r) (c + r), g z) = r * ∫ s in Ioo (-1 : ℝ) 1, g (c + r * s) := by
  let S₁ : Set ℝ := Ioo (-1 : ℝ) 1
  let S₂ : Set ℝ := Ioo (c - r) (c + r)
  have hPre : (fun s : ℝ => c + r * s) ⁻¹' S₂ = S₁ := by
    ext s
    exact ⟨fun hs => ⟨by nlinarith [hs.1, hr], by nlinarith [hs.2, hr]⟩,
      fun hs => ⟨by nlinarith [hs.1, hr], by nlinarith [hs.2, hr]⟩⟩
  have hInd : (fun s : ℝ => S₁.indicator (fun t => g (c + r * t)) s) =
      fun s => S₂.indicator g (r • s + c) := by
    funext s
    have hMem : s ∈ S₁ ↔ r * s + c ∈ S₂ := by
      have := congrArg (s ∈ ·) hPre
      exact iff_of_eq (by simpa only [S₁, S₂, mem_preimage, add_comm c (r * s)] using this.symm)
    simp only [smul_eq_mul]
    by_cases hs : s ∈ S₁
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hMem.mp hs), add_comm c (r * s)]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (mt hMem.mpr hs)]
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo, hInd,
    Measure.integral_comp_smul_of_nonneg (volume : Measure ℝ)
      (fun x : ℝ => S₂.indicator g (x + c)) r,
    Module.finrank_self, pow_one, smul_eq_mul, integral_add_right_eq_self (S₂.indicator g) c,
    ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  exact hr.le

private theorem globalWallMeasure_affine_integral {br : ℝ → ℝ} (hb : ContDiff ℝ 1 br)
    (hp : ∀ z, 0 < br z) (c : ℝ) {φ : ℝ × Real.Angle → ℝ} (hφ : Continuous φ) :
    let R₀ := br c
    let b_tile : ℝ → ℝ := fun y => br (c + R₀ * y) / R₀
    (∫ q in Ioo (c - R₀) (c + R₀) ×ˢ univ, φ q ∂globalWallMeasure br) =
      R₀ ^ 2 * ∫ p : ℝ × Real.Angle, φ (c + R₀ * p.1, p.2) ∂lateralMeasure b_tile 1 := by
  intro R₀ b_tile
  have hR₀ : 0 < R₀ := hp c
  have hb1 : ContDiff ℝ 1 b_tile :=
    (hb.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const R₀
  have hbp : ∀ s, 0 < b_tile s := fun s => div_pos (hp _) hR₀
  have hDensP : Continuous (lateralAreaDensity br) := by
    unfold lateralAreaDensity
    exact (continuous_const.mul hb.continuous).mul
      (Real.continuous_sqrt.comp (continuous_const.add (hb.continuous_deriv_one.pow 2)))
  have hDensU : Continuous (lateralAreaDensity b_tile) := by
    unfold lateralAreaDensity
    exact (continuous_const.mul hb1.continuous).mul
      (Real.continuous_sqrt.comp (continuous_const.add (hb1.continuous_deriv_one.pow 2)))
  let νP : Measure ℝ := (volume.restrict (Ioo (c - R₀) (c + R₀))).withDensity
    (fun z => ENNReal.ofReal (lateralAreaDensity br z))
  let νU : Measure ℝ := lateralAxialMeasure b_tile 1
  have hRestr : (globalWallMeasure br).restrict (Ioo (c - R₀) (c + R₀) ×ˢ univ) = νP.prod angleHaar := by
    unfold globalWallMeasure
    dsimp only [νP]
    rw [← Measure.prod_restrict, ← restrict_withDensity measurableSet_Ioo, Measure.restrict_univ]
  have hFinP : IsFiniteMeasure νP := by
    obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn hDensP.continuousOn
    have hLe : νP (univ : Set ℝ) < ⊤ := by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      calc
        ∫⁻ z in Ioo (c - R₀) (c + R₀), ENNReal.ofReal (lateralAreaDensity br z)
            ≤ ∫⁻ _z in Ioo (c - R₀) (c + R₀), ENNReal.ofReal (max Mp 0) := by
              refine setLIntegral_mono' measurableSet_Ioo fun z hz => ?_
              exact ENNReal.ofReal_le_ofReal
                (((Real.norm_of_nonneg (by
                  unfold lateralAreaDensity
                  exact mul_nonneg (mul_nonneg (by positivity) (hp z).le)
                    (Real.sqrt_nonneg _))).symm.trans_le
                  (hMp z (Ioo_subset_Icc_self hz))).trans (le_max_left _ _))
        _ = ENNReal.ofReal (max Mp 0) * volume (Ioo (c - R₀) (c + R₀)) := setLIntegral_const _ _
        _ < ⊤ := by
            rw [Real.volume_Ioo]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    exact ⟨hLe⟩
  have hFinU : IsFiniteMeasure νU := by
    obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hDensU.continuousOn
    have hLe : νU (univ : Set ℝ) < ⊤ := by
      unfold νU lateralAxialMeasure
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      calc
        ∫⁻ s in Ioo (-1 : ℝ) 1, ENNReal.ofReal (lateralAreaDensity b_tile s)
            ≤ ∫⁻ _s in Ioo (-1 : ℝ) 1, ENNReal.ofReal (max Mu 0) := by
              refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
              exact ENNReal.ofReal_le_ofReal
                (((Real.norm_of_nonneg (by
                  unfold lateralAreaDensity
                  exact mul_nonneg (mul_nonneg (by positivity) (hbp s).le)
                    (Real.sqrt_nonneg _))).symm.trans_le
                  (hMu s (Ioo_subset_Icc_self hs))).trans (le_max_left _ _))
        _ = ENNReal.ofReal (max Mu 0) * volume (Ioo (-1 : ℝ) 1) := setLIntegral_const _ _
        _ < ⊤ := by
            rw [Real.volume_Ioo]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    exact ⟨hLe⟩
  have hIntP : Integrable φ (νP.prod angleHaar) := by
    obtain ⟨B, hB⟩ := ((isCompact_Icc (a := c - R₀) (b := c + R₀)).prod
      (CompactSpace.isCompact_univ : IsCompact (univ : Set Real.Angle))).exists_bound_of_continuousOn
      hφ.continuousOn
    refine Integrable.of_bound hφ.aestronglyMeasurable (max B 0) ?_
    have hMem : ∀ᵐ q ∂(νP.prod angleHaar), q ∈ Ioo (c - R₀) (c + R₀) ×ˢ (univ : Set Real.Angle) := by
      have h1 : νP {z | z ∉ Ioo (c - R₀) (c + R₀)} = 0 := by
        rw [← ae_iff]
        dsimp only [νP]
        exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
      have h2 : (νP.prod angleHaar) {q | q.1 ∉ Ioo (c - R₀) (c + R₀)} = 0 := by
        have hSetEq : {q : ℝ × Real.Angle | q.1 ∉ Ioo (c - R₀) (c + R₀)} =
            Prod.fst ⁻¹' (Ioo (c - R₀) (c + R₀))ᶜ := rfl
        have hPre1 (y : Real.Angle) :
            ((fun x => (x, y)) ⁻¹' Prod.fst ⁻¹' (Ioo (c - R₀) (c + R₀))ᶜ) =
              {z | z ∉ Ioo (c - R₀) (c + R₀)} := rfl
        rw [hSetEq, Measure.prod_apply_symm (measurableSet_Ioo.compl.preimage measurable_fst)]
        simp_rw [hPre1, h1, lintegral_zero]
      filter_upwards [ae_iff.mp h2] with q hq
      exact ⟨hq, trivial⟩
    filter_upwards [hMem] with q hq
    exact (hB q ⟨Ioo_subset_Icc_self hq.1, trivial⟩).trans (le_max_left _ _)
  have hIntU : Integrable (fun p : ℝ × Real.Angle => φ (c + R₀ * p.1, p.2))
      (νU.prod angleHaar) := by
    have hCont : Continuous (fun p : ℝ × Real.Angle => φ (c + R₀ * p.1, p.2)) :=
      hφ.comp ((continuous_const.add (continuous_const.mul continuous_fst)).prodMk continuous_snd)
    obtain ⟨B, hB⟩ := ((isCompact_Icc (a := -1) (b := 1)).prod (CompactSpace.isCompact_univ :
      IsCompact (univ : Set Real.Angle))).exists_bound_of_continuousOn hCont.continuousOn
    refine Integrable.of_bound hCont.aestronglyMeasurable (max B 0) ?_
    filter_upwards [lateralMeasure_ae_mem_axial (h := b_tile) (a := 1)] with p hp1
    exact (hB p ⟨Ioo_subset_Icc_self hp1, trivial⟩).trans (le_max_left _ _)
  rw [hRestr, integral_prod _ hIntP]
  change (∫ z, (∫ θ, φ (z, θ) ∂angleHaar) ∂νP) =
    R₀ ^ 2 * ∫ p, φ (c + R₀ * p.1, p.2) ∂lateralMeasure b_tile 1
  unfold lateralMeasure
  change (∫ z, (∫ θ, φ (z, θ) ∂angleHaar) ∂νP) =
    R₀ ^ 2 * ∫ p, φ (c + R₀ * p.1, p.2) ∂(νU.prod angleHaar)
  rw [integral_prod _ hIntU]
  dsimp only [νP, νU, lateralAxialMeasure]
  rw [integral_withDensity_eq_integral_toReal_smul₀ hDensP.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ hDensU.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hP_nonneg (z : ℝ) : 0 ≤ lateralAreaDensity br z := by
    unfold lateralAreaDensity
    exact mul_nonneg (mul_nonneg (by positivity) (hp z).le) (Real.sqrt_nonneg _)
  have hU_nonneg (s : ℝ) : 0 ≤ lateralAreaDensity b_tile s := by
    unfold lateralAreaDensity
    exact mul_nonneg (mul_nonneg (by positivity) (hbp s).le) (Real.sqrt_nonneg _)
  have hLHS : (∫ z in Ioo (c - R₀) (c + R₀),
      (ENNReal.ofReal (lateralAreaDensity br z)).toReal • ∫ θ : Real.Angle, φ (z, θ) ∂angleHaar) =
      ∫ z in Ioo (c - R₀) (c + R₀),
        lateralAreaDensity br z * ∫ θ : Real.Angle, φ (z, θ) ∂angleHaar := by
    refine setIntegral_congr_fun measurableSet_Ioo fun z _ => ?_
    rw [ENNReal.toReal_ofReal (hP_nonneg z), smul_eq_mul]
  have hRHS : (∫ s in Ioo (-1 : ℝ) 1,
      (ENNReal.ofReal (lateralAreaDensity b_tile s)).toReal •
        ∫ θ : Real.Angle, φ (c + R₀ * s, θ) ∂angleHaar) =
      ∫ s in Ioo (-1 : ℝ) 1,
        lateralAreaDensity b_tile s * ∫ θ : Real.Angle, φ (c + R₀ * s, θ) ∂angleHaar := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
    rw [ENNReal.toReal_ofReal (hU_nonneg s), smul_eq_mul]
  rw [hLHS, hRHS, interval_Ioo_affine hR₀]
  have hDensRel (s : ℝ) : lateralAreaDensity br (c + R₀ * s) = R₀ * lateralAreaDensity b_tile s := by
    have hDerivEq : deriv b_tile s = deriv br (c + R₀ * s) := by
      have hAff : HasDerivAt (fun t : ℝ => c + R₀ * t) R₀ s :=
        ((hasDerivAt_id s).const_mul R₀ |>.const_add c).congr_deriv (by ring)
      have hBr : HasDerivAt br (deriv br (c + R₀ * s)) (c + R₀ * s) :=
        (hb.differentiable one_ne_zero _).hasDerivAt
      have hBt : HasDerivAt b_tile ((deriv br (c + R₀ * s) * R₀) / R₀) s :=
        (hBr.comp s hAff).div_const R₀
      rw [hBt.deriv, mul_div_cancel_right₀ _ hR₀.ne']
    unfold lateralAreaDensity
    dsimp only [b_tile]
    rw [hDerivEq]
    field_simp [hR₀.ne']
  calc
    R₀ * ∫ s in Ioo (-1 : ℝ) 1,
        lateralAreaDensity br (c + R₀ * s) * ∫ θ : Real.Angle, φ (c + R₀ * s, θ) ∂angleHaar
        = R₀ * ∫ s in Ioo (-1 : ℝ) 1,
            R₀ * (lateralAreaDensity b_tile s * ∫ θ : Real.Angle, φ (c + R₀ * s, θ) ∂angleHaar) := by
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
          rw [hDensRel s, mul_assoc]
    _ = R₀ ^ 2 * ∫ s in Ioo (-1 : ℝ) 1,
          lateralAreaDensity b_tile s * ∫ θ : Real.Angle, φ (c + R₀ * s, θ) ∂angleHaar := by
        rw [integral_const_mul]
        ring

private theorem volume_ball_transverse_le {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure Transverse).real (Metric.ball (0 : Transverse) r) ≤ 4 * r ^ 2 := by
  let B : Set Transverse := {y : Transverse | ∀ i : Fin 2, y i ∈ Icc (-r) r}
  have hSub : Metric.ball (0 : Transverse) r ⊆ B := by
    intro y hy i
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hi : |y i| ≤ ‖y‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    exact abs_le.mp (hi.trans hy.le)
  have hVolB : (volume : Measure Transverse) B = ENNReal.ofReal (4 * r ^ 2) := by
    have hPre : WithLp.ofLp ⁻¹' (Set.univ.pi (fun _ : Fin 2 => Icc (-r) r)) = B := by
      ext y
      exact ⟨fun hy i => hy i (mem_univ i), fun hy i _ => hy i⟩
    rw [← hPre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet]
    rw [MeasureTheory.volume_pi_pi, Fin.prod_univ_two, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  have hMono := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_mono hSub).trans_eq hVolB)
  rw [ENNReal.toReal_ofReal (by positivity)] at hMono
  exact hMono

private theorem integral_mul_norm_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f g : Ω → ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (hf : Integrable (fun x => f x ^ 2) ν) (hg : Integrable (fun x => g x ^ 2) ν)
    (hfg : AEStronglyMeasurable (fun x => f x * g x) ν) :
    Integrable (fun x => f x * g x) ν ∧
      (∫ x, f x * g x ∂ν) ≤ Real.sqrt (∫ x, f x ^ 2 ∂ν) * Real.sqrt (∫ x, g x ^ 2 ∂ν) := by
  have hIntProd : Integrable (fun x => f x * g x) ν := by
    refine (hf.add hg).mono' hfg (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf₀ x) (hg₀ x))]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (f x - g x)]
  refine ⟨hIntProd, ?_⟩
  let A := Real.sqrt (∫ x, f x ^ 2 ∂ν)
  let B := Real.sqrt (∫ x, g x ^ 2 ∂ν)
  have hIf : 0 ≤ ∫ x, f x ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
  have hIg : 0 ≤ ∫ x, g x ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  by_cases hA0 : A = 0
  · have hZ : (∫ x, f x ^ 2 ∂ν) = 0 := by
      have hSq : A ^ 2 = ∫ x, f x ^ 2 ∂ν := Real.sq_sqrt hIf
      rw [hA0, zero_pow two_ne_zero] at hSq
      exact hSq.symm
    have hAE : ∀ᵐ x ∂ν, f x ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _) hf).mp hZ
    have hProdZ : (∫ x, f x * g x ∂ν) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hAE] with x hx
      simp [sq_eq_zero_iff.mp hx]
    rw [hProdZ]
    positivity
  · by_cases hB0 : B = 0
    · have hZ : (∫ x, g x ^ 2 ∂ν) = 0 := by
        have hSq : B ^ 2 = ∫ x, g x ^ 2 ∂ν := Real.sq_sqrt hIg
        rw [hB0, zero_pow two_ne_zero] at hSq
        exact hSq.symm
      have hAE : ∀ᵐ x ∂ν, g x ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _) hg).mp hZ
      have hProdZ : (∫ x, f x * g x ∂ν) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hAE] with x hx
        simp [sq_eq_zero_iff.mp hx]
      rw [hProdZ]
      positivity
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hPt (x : Ω) : (2 * A * B) * (f x * g x) ≤ B ^ 2 * f x ^ 2 + A ^ 2 * g x ^ 2 := by
        nlinarith [sq_nonneg (B * f x - A * g x)]
      have hIntLe := integral_mono (hIntProd.const_mul (2 * A * B))
        ((hf.const_mul (B ^ 2)).add (hg.const_mul (A ^ 2))) hPt
      dsimp only [Pi.add_apply] at hIntLe
      rw [integral_const_mul, integral_add (hf.const_mul _) (hg.const_mul _),
        integral_const_mul, integral_const_mul,
        show (∫ x, f x ^ 2 ∂ν) = A ^ 2 from (Real.sq_sqrt hIf).symm,
        show (∫ x, g x ^ 2 ∂ν) = B ^ 2 from (Real.sq_sqrt hIg).symm] at hIntLe
      have hR : B ^ 2 * A ^ 2 + A ^ 2 * B ^ 2 = (2 * A * B) * (A * B) := by ring
      rw [hR] at hIntLe
      exact le_of_mul_le_mul_left hIntLe (by positivity)

/-! ### Tile Korn, pressure, trace, and local weak bounds -/

private noncomputable def localWeakThreshold : ℝ :=
  4 * (unitSlabKornConstant + 1) * (unitSlabPressureConstant + 1)

private theorem localWeakThreshold_ge_one : 1 ≤ localWeakThreshold := by
  have hK := unitSlabKornConstant_pos
  have hP := unitSlabPressureConstant_pos
  unfold localWeakThreshold
  nlinarith

private theorem localWeakThreshold_le_localWeakConstant :
    localWeakThreshold ≤ localWeakConstant := by
  have hK := unitSlabKornConstant_pos
  have hP := unitSlabPressureConstant_pos
  have hK1 : (1 : ℝ) ≤ unitSlabKornConstant + 1 := by linarith
  have hP1 : (1 : ℝ) ≤ unitSlabPressureConstant + 1 := by linarith
  have hKP : (1 : ℝ) ≤ (unitSlabKornConstant + 1) * (unitSlabPressureConstant + 1) :=
    one_le_mul_of_one_le_of_one_le hK1 hP1
  unfold localWeakThreshold localWeakConstant
  calc
    4 * (unitSlabKornConstant + 1) * (unitSlabPressureConstant + 1)
        = 4 * ((unitSlabKornConstant + 1) * (unitSlabPressureConstant + 1)) := by ring
    _ ≤ 256 * ((unitSlabKornConstant + 1) * (unitSlabPressureConstant + 1)) ^ 2 := by
          nlinarith [sq_nonneg ((unitSlabKornConstant + 1) * (unitSlabPressureConstant + 1))]
    _ = 256 * (unitSlabKornConstant + 1) ^ 2 * (unitSlabPressureConstant + 1) ^ 2 := by ring

private noncomputable def tileResidualScale : ℝ :=
  4 * max compMomentumConst 0 + 6 * max compTractionConst 0

private theorem tileResidualScale_nonneg : 0 ≤ tileResidualScale := by
  unfold tileResidualScale
  positivity

noncomputable def energyConstant : ℝ :=
  max
    (3 * (2 * (unitSlabKornConstant ^ 2 * 8 * Real.exp 1 *
      (2 * localWeakConstant * (12 * Real.exp (1 / 100))) ^ 2 * tileResidualScale ^ 2)))
    (96 * (max (4 * compGradientConst) 0 + 14))

theorem energyConstant_nonneg : 0 ≤ energyConstant := by
  unfold energyConstant
  positivity

private theorem isFiniteMeasure_lateralMeasure {b : ℝ → ℝ} (hb : ContDiff ℝ 1 b) (a : ℝ) :
    IsFiniteMeasure (lateralMeasure b a) := by
  have hDensCont : Continuous (lateralAreaDensity b) := by
    unfold lateralAreaDensity
    exact (continuous_const.mul hb.continuous).mul
      (Real.continuous_sqrt.comp (continuous_const.add (hb.continuous_deriv_one.pow 2)))
  have hFinAxial : IsFiniteMeasure (lateralAxialMeasure b a) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -|a|) (b := |a|)).exists_bound_of_continuousOn
      hDensCont.continuousOn
    refine ⟨?_⟩
    unfold lateralAxialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    calc
      ∫⁻ z in Ioo (-a) a, ENNReal.ofReal (lateralAreaDensity b z)
          ≤ ∫⁻ _z in Ioo (-a) a, ENNReal.ofReal (max M 0) := by
            refine setLIntegral_mono' measurableSet_Ioo fun z hz => ?_
            refine ENNReal.ofReal_le_ofReal ?_
            have hzAbs : z ∈ Icc (-|a|) |a| := by
              rcases le_or_gt 0 a with ha0 | ha0
              · rw [abs_of_nonneg ha0]
                exact Ioo_subset_Icc_self hz
              · exact absurd (hz.1.trans hz.2) (by linarith)
            exact (le_trans (le_abs_self _) (by simpa only [Real.norm_eq_abs] using hM z hzAbs)).trans
              (le_max_left _ _)
      _ = ENNReal.ofReal (max M 0) * volume (Ioo (-a) a) := setLIntegral_const _ _
      _ < ⊤ := by
          rw [Real.volume_Ioo]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (lateralAxialMeasure b a) := hFinAxial
  unfold lateralMeasure
  infer_instance

set_option maxHeartbeats 1200000 in
private theorem tile_unitSlab_estimates {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 4 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {u : Velocity L} {p : Pressure L} (hs : ClassicalStokes 1 1 h u p)
    {Z ρ μ : ℝ} (hρ : 0 < ρ) (hμ : μ ≤ 1 / 400)
    (hδ : ∀ z, 4 * |jet (radiusFrame (liftCircle L h) Z ρ) 1 z| ≤ μ ∧
      4 * |jet (radiusFrame (liftCircle L h) Z ρ) 2 z| ≤ μ) (c : ℝ) :
    let hL : 0 < L := Fact.out
    let L' : ℝ := ρ⁻¹ * L
    let b := frameRadius h Z ρ hL hρ
    let br := liftCircle L' b
    let u_b := frameVelocity u Z ρ hL hρ
    let p_b := framePressure p Z ρ hL hρ
    let T_b := S02.Prop01.tension 1 1 (fun _ => h) (fun _ => u) (fun _ => p) 0 / ρ
    let W := fun x => liftField L' u_b x - compVelocity br T_b x
    let Q := fun x => liftField L' p_b x - compPressure br T_b x
    let R₀ := br c
    let Dj := rampSlab br (Ioo (c - R₀) (c + R₀))
    let Ej := Ioo (c - R₀) (c + R₀)
    let m := (∫ x in Dj, W x 2) / (volume : Measure Cartesian).real Dj
    let W_tilde := fun x => W x - m • eAxial
    let X := Real.sqrt (∫ x in Dj, strainDensity (fderiv ℝ W x))
    IntegrableOn (fun x => strainDensity (fderiv ℝ W x)) Dj ∧
    IntegrableOn (fun x => gradientDensity (fderiv ℝ W x)) Dj ∧
    IntegrableOn (fun x => ‖W_tilde x‖ ^ 2) Dj ∧
    IntegrableOn (fun x => Q x ^ 2) Dj ∧
    IntegrableOn (fun x => ‖compMomentumResidual br T_b x‖ ^ 2) Dj ∧
    Real.sqrt (∫ x in Dj, gradientDensity (fderiv ℝ W x)) ≤ unitSlabKornConstant * X ∧
    Real.sqrt (∫ x in Dj, ‖W_tilde x‖ ^ 2) ≤ R₀ * unitSlabKornConstant * X ∧
    Real.sqrt (∫ q in Ej ×ˢ univ, ‖W_tilde (wallPoint br q.2 q.1)‖ ^ 2 ∂globalWallMeasure br) ≤
      2 * Real.sqrt R₀ * unitSlabKornConstant * X ∧
    Real.sqrt (∫ x in Dj, Q x ^ 2) ≤
      unitSlabPressureConstant *
        (X + R₀ * Real.sqrt (∫ x in Dj, ‖compMomentumResidual br T_b x‖ ^ 2) +
          Real.sqrt R₀ * Real.sqrt (∫ q in Ej ×ˢ univ,
            ‖compTractionResidual br T_b (wallPoint br q.2 q.1)‖ ^ 2 ∂globalWallMeasure br)) := by
  intro hL L' b br u_b p_b T_b W Q R₀ Dj Ej m W_tilde X
  have : Fact (0 < L') := ⟨mul_pos (inv_pos.mpr hρ) hL⟩
  have hFrame := frame_classicalStokes (hh.of_le (by norm_num)) hp hs Z ρ hρ
  have hbr4 : ContDiff ℝ 4 br := by
    change ContDiff ℝ 4 (liftCircle L' b)
    rw [show liftCircle L' b = fun t => radiusFrame (liftCircle L h) Z ρ t from
      funext (liftCircle_frameRadius h Z ρ hL hρ)]
    exact (hh.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const ρ
  have hbp : ∀ z, 0 < b z := fun z => mul_pos (inv_pos.mpr hρ) (hp _)
  have hbrp : ∀ z, 0 < br z := fun z => hbp (z : AddCircle L')
  have hcb : Continuous b := continuous_coinduced_dom.mpr hbr4.continuous
  have hOpenU : IsOpen (liftedTube b) := isOpen_liftedTube hcb
  have hSubU : liftedTube b ⊆ liftedClosedTube b := fun _ hx => subset_closure hx
  have hUniqueCl := uniqueDiffOn_liftedClosedTube hcb hbp (hbr4.of_le (by norm_num)).differentiable_one
  have hv2_comp : ContDiff ℝ 2 (compVelocity br T_b) := contDiff_compVelocity T_b hbr4 hbrp
  have hp2_comp : ContDiff ℝ 2 (compPressure br T_b) := contDiff_compPressure T_b hbr4 hbrp
  have hW1 : ContDiffOn ℝ 1 W (liftedClosedTube b) :=
    hFrame.velocityClosure.sub (hv2_comp.of_le (by norm_num)).contDiffOn
  have hDWCl : ContinuousOn (fderivWithin ℝ W (liftedClosedTube b)) (liftedClosedTube b) :=
    hW1.continuousOn_fderivWithin hUniqueCl le_rfl
  have hQ0 : ContinuousOn Q (liftedClosedTube b) :=
    hFrame.pressureClosure.sub hp2_comp.continuous.continuousOn
  have hR₀ : 0 < R₀ := hbrp c
  have hδ' : ∀ z, 4 * |jet br 1 z| ≤ μ ∧ 4 * |jet br 2 z| ≤ μ := by
    intro z
    have hEqBr : br = radiusFrame (liftCircle L h) Z ρ :=
      funext (liftCircle_frameRadius h Z ρ hL hρ)
    rw [hEqBr]
    exact hδ z
  obtain ⟨hTileCD, hTilePos, hTileBand, hTileD1, hTileD2⟩ :=
    unitSlab_tile_bounds hbr4 hbrp hδ' hμ c
  let b_tile : ℝ → ℝ := fun y => br (c + R₀ * y) / R₀
  have hTileCD' : ContDiff ℝ 2 b_tile := hTileCD
  have hTilePos' : ∀ y, 0 < b_tile y := hTilePos
  have hTileBand' : ∀ y ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ b_tile y ∧ b_tile y ≤ 11 / 10 := hTileBand
  have hTileD1' : ∀ y ∈ Ioo (-1 : ℝ) 1, |deriv b_tile y| ≤ 1 / 20 := hTileD1
  have hTileD2' : ∀ y ∈ Ioo (-1 : ℝ) 1, |deriv (deriv b_tile) y| ≤ 1 / 20 := hTileD2
  let Dmap := dilation (c • eAxial) R₀ hR₀.ne'
  let Ω := unitSlab b_tile 1
  have hOpenΩ : IsOpen Ω := isOpen_unitSlab fun _ _ => hTileCD.continuous.continuousAt
  have hBoundΩ : Bornology.IsBounded Ω := isBounded_unitSlab (by norm_num) fun z hz => (hTileBand z hz).2
  have _ : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hBoundΩ.measure_lt_top.ne
  have hClosΩCompact : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hBoundΩ.closure
  have hSlope : ∀ z, |deriv br z| ≤ 1 / 1600 := slope_le_of_jet_bound hδ' hμ
  have hLip : ∀ u v, |br u - br v| ≤ (1 / 1600) * |u - v| :=
    radius_lipschitz_of_deriv (hbr4.differentiable (by decide)) hSlope
  have hPre : Dmap ⁻¹' Dj = Ω := rampSlab_preimage_dilation hbp c
  have hDjSubLifted : Dj ⊆ liftedTube b := fun x hx => hx.2
  have hClosDjSub : closure Dj ⊆ {x : Cartesian | x 2 ∈ Icc (c - R₀) (c + R₀)} ∩ liftedClosedTube b := by
    refine closure_minimal (fun x hx => ⟨Ioo_subset_Icc_self hx.1, hSubU (hDjSubLifted hx)⟩) ?_
    exact (isClosed_Icc.preimage (EuclideanSpace.proj 2 : Cartesian →L[ℝ] ℝ).continuous).inter
      (isClosed_closure.preimage (continuous_periodicProjection L'))
  have hKTileCompact : IsCompact ({x : Cartesian | x 2 ∈ Icc (c - R₀) (c + R₀)} ∩ liftedClosedTube b) := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_Icc.preimage (EuclideanSpace.proj 2 : Cartesian →L[ℝ] ℝ).continuous).inter
        (isClosed_closure.preimage (continuous_periodicProjection L'))) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Cartesian))
      (r := |c| + R₀ + 2 * R₀ + 1)).subset ?_
    intro x (hx : x 2 ∈ Icc (c - R₀) (c + R₀) ∧ x ∈ liftedClosedTube b)
    have hDist : |x 2 - c| ≤ R₀ := abs_le.mpr ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
    have hDiff := abs_le.mp ((hLip (x 2) c).trans (mul_le_mul_of_nonneg_left hDist (by norm_num)))
    have hRad' : br (x 2) ≤ 2 * R₀ := by linarith [hR₀]
    have hTrans : ‖transversePart x‖ ≤ 2 * R₀ :=
      ((mem_liftedClosedTube_iff_transverse hcb hbp).mp hx.2).trans hRad'
    have hAx : |x 2| ≤ |c| + R₀ := by
      have hT := abs_add_le (x 2 - c) c
      rw [sub_add_cancel] at hT
      linarith
    have hNormSq : ‖x‖ ^ 2 = ‖transversePart x‖ ^ 2 + (x 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three, Fin.sum_univ_two]; rfl
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by positivity)]
    have hSq1 : ‖transversePart x‖ ^ 2 ≤ (2 * R₀) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hTrans
    have hSq2 : (x 2) ^ 2 ≤ (|c| + R₀) ^ 2 := by
      rw [← sq_abs (x 2)]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hAx
    nlinarith [mul_nonneg (by positivity : 0 ≤ |c| + R₀) (by positivity : 0 ≤ 2 * R₀)]
  have hClosΩSub : MapsTo Dmap (closure Ω) ({x : Cartesian | x 2 ∈ Icc (c - R₀) (c + R₀)} ∩ liftedClosedTube b) := by
    have hClosedBox : IsClosed ({x : Cartesian | x 2 ∈ Icc (c - R₀) (c + R₀)} ∩ liftedClosedTube b) :=
      (isClosed_Icc.preimage (EuclideanSpace.proj 2 : Cartesian →L[ℝ] ℝ).continuous).inter
        (isClosed_closure.preimage (continuous_periodicProjection L'))
    refine (hClosedBox.preimage Dmap.continuous).closure_subset_iff.mpr fun y hy => ?_
    have hyDj : Dmap y ∈ Dj := by rwa [← hPre] at hy
    exact ⟨Ioo_subset_Icc_self hyDj.1, hSubU (hDjSubLifted hyDj)⟩
  have hMemLp_of_cont {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : Cartesian → F} (hf : ContinuousOn f (closure Ω)) : MemLp f 2 (volume.restrict Ω) := by
    obtain ⟨M_f, hM_f⟩ := hClosΩCompact.exists_bound_of_continuousOn hf
    exact MemLp.of_bound ((hf.mono subset_closure).aestronglyMeasurable hOpenΩ.measurableSet) M_f
      (ae_restrict_of_forall_mem hOpenΩ.measurableSet fun y hy => hM_f y (subset_closure hy))
  let A_phys : Cartesian → Cartesian →L[ℝ] Cartesian := fderivWithin ℝ W (liftedClosedTube b)
  let A_res : Cartesian → Cartesian →L[ℝ] Cartesian := fun y => A_phys (Dmap y)
  let W_res : Cartesian → Cartesian := fun y => R₀⁻¹ • W_tilde (Dmap y)
  let Q_res : Cartesian → ℝ := fun y => Q (Dmap y)
  let F_res : Cartesian → Cartesian := fun y => R₀ • compMomentumResidual br T_b (Dmap y)
  let G_res : Real.Angle → ℝ → Cartesian :=
    fun θ s => -compTractionResidual br T_b (wallPoint br θ (c + R₀ * s))
  have hA_eq (x : Cartesian) (hx : x ∈ liftedTube b) : A_phys x = fderiv ℝ W x := by
    dsimp only [A_phys]
    rw [← fderivWithin_of_isOpen hOpenU hx,
      ← fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hx)
        (hW1.differentiableOn one_ne_zero _ (hSubU hx))]
  have hW_res_deriv (y : Cartesian) (hy : y ∈ Ω) : HasFDerivAt W_res (A_res y) y := by
    have hxDj : Dmap y ∈ Dj := by rwa [← hPre] at hy
    have hxTube : Dmap y ∈ liftedTube b := hDjSubLifted hxDj
    have hd1 : DifferentiableAt ℝ (liftField L' u_b) (Dmap y) :=
      ((hFrame.velocityInterior.of_le (by norm_num)).contDiffAt (hOpenU.mem_nhds hxTube)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (compVelocity br T_b) (Dmap y) := hv2_comp.differentiable (by decide) _
    have hWAt : HasFDerivAt W (fderiv ℝ W (Dmap y)) (Dmap y) := (hd1.sub hd2).hasFDerivAt
    have hWtAt : HasFDerivAt W_tilde (fderiv ℝ W (Dmap y)) (Dmap y) := hWAt.sub_const _
    have hComp := (hWtAt.comp y (hasFDerivAt_dilation (c • eAxial) R₀ hR₀.ne' y)).const_smul R₀⁻¹
    dsimp only [A_res]
    rw [hA_eq _ hxTube]
    refine hComp.congr_fderiv ?_
    ext v
    simp only [smul_apply, comp_apply, id_apply, map_smul, smul_smul,
      inv_mul_cancel₀ hR₀.ne', one_smul]
  have hW_res_cd : ContDiffOn ℝ 1 W_res (closure Ω) := by
    have hDcd : ContDiff ℝ 1 Dmap := AppA.Lemma01Dilation.contDiff_dilation (c • eAxial) R₀ hR₀.ne'
    have hWt_cd : ContDiffOn ℝ 1 W_tilde (liftedClosedTube b) := hW1.sub contDiffOn_const
    exact (hWt_cd.comp hDcd.contDiffOn (hClosΩSub.mono_right Set.inter_subset_right)).const_smul R₀⁻¹
  have hWeak_res : WeakDerivative volume Ω W_res A_res := by
    have hWeak1 := weakDerivative_of_contDiffOn hOpenΩ (hW_res_cd.mono subset_closure)
    intro e ψ hψ hψc hψΩ
    rw [hWeak1 e ψ hψ hψc hψΩ]
    congr 1
    refine setIntegral_congr_fun hOpenΩ.measurableSet fun y hy => ?_
    dsimp only
    rw [(hW_res_deriv y hy).fderiv]
  -- Mean zero of `W_res` on `Ω`
  have hBallSubΩ : Metric.ball (0 : Cartesian) (1 / 4) ⊆ Ω :=
    Metric.ball_subset_closedBall.trans
      (closedBall_subset_unitSlab (by norm_num) fun z hz => (hTileBand z hz).1)
  have hVolΩPos : 0 < (volume : Measure Cartesian).real Ω := by
    rw [measureReal_def]
    have hPosM : 0 < (volume : Measure Cartesian) (Metric.ball (0 : Cartesian) (1 / 4)) :=
      Metric.measure_ball_pos volume 0 (by norm_num)
    exact ENNReal.toReal_pos (ne_of_gt (hPosM.trans_le (measure_mono hBallSubΩ)))
      hBoundΩ.measure_lt_top.ne
  have hVolDjPos : 0 < (volume : Measure Cartesian).real Dj := by
    have hOne : ∀ s : Set Cartesian, (∫ _ in s, (1 : ℝ)) = (volume : Measure Cartesian).real s := fun s => by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [← hOne Dj, setIntegral_rampSlab_dilation hbr4.continuous hbp c (fun _ => (1 : ℝ)),
      smul_eq_mul, hOne Ω]
    exact mul_pos (pow_pos hR₀ 3) hVolΩPos
  have hW_int : IntegrableOn (fun x => W x 2) Dj := by
    have hCont : ContinuousOn (fun x : Cartesian => W x 2)
        ({x | x 2 ∈ Icc (c - R₀) (c + R₀)} ∩ liftedClosedTube b) :=
      ((EuclideanSpace.proj 2 : Cartesian →L[ℝ] ℝ).continuous.comp_continuousOn
        (hW1.continuousOn.mono Set.inter_subset_right))
    exact (hCont.integrableOn_compact hKTileCompact).mono_set
      (fun x hx => ⟨Ioo_subset_Icc_self hx.1, hSubU (hDjSubLifted hx)⟩)
  have hRes_Mean : (∫ y in Ω, W_res y 2) = 0 := by
    have hFinDj : IsFiniteMeasure (volume.restrict Dj) :=
      isFiniteMeasure_restrict.mpr
        (lt_of_le_of_lt (measure_mono (subset_closure.trans hClosDjSub)) hKTileCompact.measure_lt_top).ne
    have hDiffInt : (∫ x in Dj, W_tilde x 2) = 0 := by
      have hEq : (fun x : Cartesian => W_tilde x 2) = fun x => W x 2 - m := by
        funext x; simp [W_tilde, eAxial, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have : IsFiniteMeasure (volume.restrict Dj) := hFinDj
      rw [hEq, integral_sub hW_int (integrable_const m), setIntegral_const, smul_eq_mul,
        mul_div_cancel₀ _ hVolDjPos.ne', sub_self]
    have hDil : (∫ x in Dj, W_tilde x 2) = R₀ ^ 3 * ∫ y in Ω, W_tilde (Dmap y) 2 := by
      rw [setIntegral_rampSlab_dilation hbr4.continuous hbp c (fun x => W_tilde x 2), smul_eq_mul]
    have hΩZero : (∫ y in Ω, W_tilde (Dmap y) 2) = 0 := by
      rw [hDiffInt] at hDil
      exact (mul_eq_zero.mp hDil.symm).resolve_left (pow_ne_zero 3 hR₀.ne')
    have hFun : (fun y : Cartesian => W_res y 2) = fun y => R₀⁻¹ * W_tilde (Dmap y) 2 := by
      funext y; simp [W_res, PiLp.smul_apply, smul_eq_mul]
    rw [hFun, integral_const_mul, hΩZero, mul_zero]
  -- `SlabSymmetric b_tile 1 W_res`
  have hSym_res : SlabSymmetric b_tile 1 W_res := by
    have hRotDmap (θ : ℝ) (y : Cartesian) :
        Dmap (rotateCartesian θ y) = rotateCartesian θ (Dmap y) := by
      ext i
      fin_cases i <;> simp [Dmap, dilation_apply, rotateCartesian, eAxial, PiLp.add_apply, PiLp.smul_apply] <;> ring
    have hRotAxis (θ : ℝ) (z : ℝ) : rotateCartesian θ (z • eAxial) = z • eAxial := by
      ext i; fin_cases i <;> simp [rotateCartesian, eAxial, PiLp.smul_apply]
    constructor
    · intro θ
      filter_upwards [ae_restrict_mem hOpenΩ.measurableSet] with y hy
      change y ∈ Ω at hy
      have hxDj : Dmap y ∈ Dj := by rwa [← hPre] at hy
      have hxTube : Dmap y ∈ liftedTube b := hDjSubLifted hxDj
      have hProjRot : periodicProjection L' (rotateCartesian θ (Dmap y)) =
          (rotateTransverse θ (periodicProjection L' (Dmap y)).1, (periodicProjection L' (Dmap y)).2) := by
        ext1
        · ext i; fin_cases i <;> simp [periodicProjection, rotateCartesian, rotateTransverse]
        · simp [periodicProjection, rotateCartesian]
      have hUbRot : liftField L' u_b (rotateCartesian θ (Dmap y)) =
          rotateCartesian θ (liftField L' u_b (Dmap y)) := by
        change u_b (periodicProjection L' (rotateCartesian θ (Dmap y))) = _
        rw [hProjRot]
        exact hFrame.axisymmetric _ (subset_closure hxTube) θ
      have hCompRot : compVelocity br T_b (rotateCartesian θ (Dmap y)) =
          rotateCartesian θ (compVelocity br T_b (Dmap y)) :=
        axisymmetric_compVelocity br T_b (Dmap y) (mem_univ _) θ
      have hWRot : W (rotateCartesian θ (Dmap y)) = rotateCartesian θ (W (Dmap y)) := by
        dsimp only [W]
        rw [hUbRot, hCompRot]
        ext i; fin_cases i <;> simp [rotateCartesian, PiLp.sub_apply] <;> ring
      have hWtRot : W_tilde (rotateCartesian θ (Dmap y)) = rotateCartesian θ (W_tilde (Dmap y)) := by
        dsimp only [W_tilde]
        rw [hWRot]
        nth_rw 1 [← hRotAxis θ m]
        ext i; fin_cases i <;> simp [rotateCartesian, PiLp.sub_apply] <;> ring
      rw [show W_res (rotateCartesian θ y) = R₀⁻¹ • W_tilde (Dmap (rotateCartesian θ y)) from rfl,
        hRotDmap, hWtRot]
      ext i; fin_cases i <;> simp [W_res, rotateCartesian, PiLp.smul_apply] <;> ring
    · filter_upwards [ae_restrict_mem hOpenΩ.measurableSet] with y hy
      change y ∈ Ω at hy
      have hxDj : Dmap y ∈ Dj := by rwa [← hPre] at hy
      have hxTube : Dmap y ∈ liftedTube b := hDjSubLifted hxDj
      have hSwUb : -(Dmap y 1) * liftField L' u_b (Dmap y) 0 + (Dmap y 0) * liftField L' u_b (Dmap y) 1 = 0 := by
        have hS := hFrame.swirlFree (periodicProjection L' (Dmap y)) (subset_closure hxTube)
        exact hS
      have hSwComp : -(Dmap y 1) * compVelocity br T_b (Dmap y) 0 +
          (Dmap y 0) * compVelocity br T_b (Dmap y) 1 = 0 := swirlFree_compVelocity br T_b (Dmap y)
      have hDx0 : Dmap y 0 = R₀ * y 0 := by simp [Dmap, dilation_apply, eAxial]
      have hDx1 : Dmap y 1 = R₀ * y 1 := by simp [Dmap, dilation_apply, eAxial]
      have hWt0 : W_res y 0 = R₀⁻¹ * (liftField L' u_b (Dmap y) 0 - compVelocity br T_b (Dmap y) 0) := by
        simp [W_res, W_tilde, W, eAxial, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have hWt1 : W_res y 1 = R₀⁻¹ * (liftField L' u_b (Dmap y) 1 - compVelocity br T_b (Dmap y) 1) := by
        simp [W_res, W_tilde, W, eAxial, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hWt0, hWt1]
      calc
        -y 1 * (R₀⁻¹ * (liftField L' u_b (Dmap y) 0 - compVelocity br T_b (Dmap y) 0)) +
            y 0 * (R₀⁻¹ * (liftField L' u_b (Dmap y) 1 - compVelocity br T_b (Dmap y) 1))
            = (R₀⁻¹) ^ 2 * ((-(Dmap y 1) * liftField L' u_b (Dmap y) 0 + (Dmap y 0) * liftField L' u_b (Dmap y) 1) -
                (-(Dmap y 1) * compVelocity br T_b (Dmap y) 0 + (Dmap y 0) * compVelocity br T_b (Dmap y) 1)) := by
              rw [hDx0, hDx1]
              field_simp [hR₀.ne']
              ring
        _ = 0 := by rw [hSwUb, hSwComp, sub_zero, mul_zero]
  -- Continuity and `MemLp 2` of all fields on `Ω`, `Dj`, and `lateralMeasure b_tile 1`
  have hMomCont : Continuous (compMomentumResidual br T_b) := continuous_compMomentumResidual T_b hbr4 hbrp
  have hTrCont : Continuous (fun q : ℝ × Real.Angle => compTractionResidual br T_b (wallPoint br q.2 q.1)) :=
    continuous_compTractionResidual_wall T_b hbr4 hbp
  have hW_res_mem : MemLp W_res 2 (volume.restrict Ω) := hMemLp_of_cont hW_res_cd.continuousOn
  have hA_res_cont : ContinuousOn A_res (closure Ω) :=
    hDWCl.comp Dmap.continuous.continuousOn (hClosΩSub.mono_right Set.inter_subset_right)
  have hA_res_mem : MemLp A_res 2 (volume.restrict Ω) := hMemLp_of_cont hA_res_cont
  have hQ_res_cont : ContinuousOn Q_res (closure Ω) :=
    hQ0.comp Dmap.continuous.continuousOn (hClosΩSub.mono_right Set.inter_subset_right)
  have hQ_res_mem : MemLp Q_res 2 (volume.restrict Ω) := hMemLp_of_cont hQ_res_cont
  have hF_res_cont : Continuous F_res :=
    (hMomCont.comp Dmap.continuous).const_smul R₀
  have hF_res_mem : MemLp F_res 2 (volume.restrict Ω) := hMemLp_of_cont hF_res_cont.continuousOn
  have hG_res_cont : Continuous (fun q : ℝ × Real.Angle => G_res q.2 q.1) :=
    (hTrCont.comp ((continuous_const.add (continuous_const.mul continuous_fst)).prodMk continuous_snd)).neg
  have : IsFiniteMeasure (lateralMeasure b_tile 1) :=
    isFiniteMeasure_lateralMeasure (hTileCD.of_le one_le_two) 1
  have hG_res_mem : MemLp (fun q : ℝ × Real.Angle => G_res q.2 q.1) 2 (lateralMeasure b_tile 1) := by
    obtain ⟨Mg, hMg⟩ := ((isCompact_Icc (a := -1) (b := 1)).prod (CompactSpace.isCompact_univ :
      IsCompact (univ : Set Real.Angle))).exists_bound_of_continuousOn hG_res_cont.continuousOn
    refine MemLp.of_bound hG_res_cont.aestronglyMeasurable (max Mg 0) ?_
    filter_upwards [lateralMeasure_ae_mem_axial (h := b_tile) (a := 1)] with q hq
    exact (hMg q ⟨Ioo_subset_Icc_self hq, trivial⟩).trans (le_max_left _ _)
  -- Physical-domain `IntegrableOn` bounds on `Dj`
  have hBoxInt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Cartesian → F}
      (hf : ContinuousOn f ({x | x 2 ∈ Icc (c - R₀) (c + R₀)} ∩ liftedClosedTube b)) :
      IntegrableOn f Dj :=
    (hf.integrableOn_compact hKTileCompact).mono_set
      (fun x hx => ⟨Ioo_subset_Icc_self hx.1, hSubU (hDjSubLifted hx)⟩)
  have hStrain_int : IntegrableOn (fun x => strainDensity (fderiv ℝ W x)) Dj := by
    have hCont : ContinuousOn (fun x => strainDensity (A_phys x))
        ({x | x 2 ∈ Icc (c - R₀) (c + R₀)} ∩ liftedClosedTube b) := by
      have hA_on : ContinuousOn A_phys ({x | x 2 ∈ Icc (c - R₀) (c + R₀)} ∩ liftedClosedTube b) :=
        hDWCl.mono Set.inter_subset_right
      unfold strainDensity gradientDensity
      refine continuousOn_finsetSum Finset.univ fun k _ => ?_
      have hSt : ContinuousOn (fun x => strain (A_phys x))
          ({x | x 2 ∈ Icc (c - R₀) (c + R₀)} ∩ liftedClosedTube b) := by
        have hAdj : Continuous (fun M : Cartesian →L[ℝ] Cartesian => ContinuousLinearMap.adjoint M) :=
          ContinuousLinearMap.adjoint.continuous
        exact ((hA_on.add (hAdj.comp_continuousOn hA_on)).const_smul (1 / 2 : ℝ))
      exact (hSt.clm_apply continuousOn_const).norm.pow 2
    refine (hBoxInt hCont).congr_fun (fun x hx => ?_)
      (measurableSet_rampSlab hbr4.continuous.measurable measurableSet_Ioo)
    dsimp only
    rw [hA_eq x (hDjSubLifted hx)]
  have hGrad_int : IntegrableOn (fun x => gradientDensity (fderiv ℝ W x)) Dj := by
    have hCont : ContinuousOn (fun x => gradientDensity (A_phys x))
        ({x | x 2 ∈ Icc (c - R₀) (c + R₀)} ∩ liftedClosedTube b) := by
      have hA_on : ContinuousOn A_phys ({x | x 2 ∈ Icc (c - R₀) (c + R₀)} ∩ liftedClosedTube b) :=
        hDWCl.mono Set.inter_subset_right
      unfold gradientDensity
      exact continuousOn_finsetSum Finset.univ fun k _ => (hA_on.clm_apply continuousOn_const).norm.pow 2
    refine (hBoxInt hCont).congr_fun (fun x hx => ?_)
      (measurableSet_rampSlab hbr4.continuous.measurable measurableSet_Ioo)
    dsimp only
    rw [hA_eq x (hDjSubLifted hx)]
  have hWt_sq_int : IntegrableOn (fun x => ‖W_tilde x‖ ^ 2) Dj := by
    have hCont : ContinuousOn (fun x => ‖W_tilde x‖ ^ 2)
        ({x | x 2 ∈ Icc (c - R₀) (c + R₀)} ∩ liftedClosedTube b) :=
      ((hW1.continuousOn.sub continuousOn_const).mono Set.inter_subset_right).norm.pow 2
    exact hBoxInt hCont
  have hQ_sq_int : IntegrableOn (fun x => Q x ^ 2) Dj :=
    hBoxInt ((hQ0.mono Set.inter_subset_right).pow 2)
  have hF_sq_int : IntegrableOn (fun x => ‖compMomentumResidual br T_b x‖ ^ 2) Dj :=
    hBoxInt (hMomCont.continuousOn.norm.pow 2)
  -- Apply uniform Korn inequality on `Ω`
  have hKorn := unitSlabKornConstant_spec hTileCD' hTilePos'
    (fun z hz => hTileBand' z hz) hTileD1' hTileD2' hWeak_res hW_res_mem hA_res_mem hSym_res hRes_Mean
  -- Relate `X_unit`, `Grad_unit`, `Wt_unit` back to `Dj`
  have hDil (f : Cartesian → ℝ) :
      (∫ x in Dj, f x) = R₀ ^ 3 * ∫ y in Ω, f (Dmap y) := by
    rw [setIntegral_rampSlab_dilation hbr4.continuous hbp c f, smul_eq_mul]
  have hStrainEq : (∫ x in Dj, strainDensity (fderiv ℝ W x)) = R₀ ^ 3 * ∫ y in Ω, strainDensity (A_res y) := by
    rw [hDil (fun x => strainDensity (fderiv ℝ W x))]
    congr 1
    refine setIntegral_congr_fun hOpenΩ.measurableSet fun y hy => ?_
    have hxTube : Dmap y ∈ liftedTube b := hDjSubLifted (by change y ∈ Ω at hy; rwa [← hPre] at hy)
    exact congrArg strainDensity (hA_eq (Dmap y) hxTube).symm
  have hGradEq : (∫ x in Dj, gradientDensity (fderiv ℝ W x)) = R₀ ^ 3 * ∫ y in Ω, gradientDensity (A_res y) := by
    rw [hDil (fun x => gradientDensity (fderiv ℝ W x))]
    congr 1
    refine setIntegral_congr_fun hOpenΩ.measurableSet fun y hy => ?_
    have hxTube : Dmap y ∈ liftedTube b := hDjSubLifted (by change y ∈ Ω at hy; rwa [← hPre] at hy)
    exact congrArg gradientDensity (hA_eq (Dmap y) hxTube).symm
  have hWtEq : (∫ x in Dj, ‖W_tilde x‖ ^ 2) = R₀ ^ 5 * ∫ y in Ω, ‖W_res y‖ ^ 2 := by
    rw [setIntegral_rampSlab_dilation hbr4.continuous hbp c (fun x => ‖W_tilde x‖ ^ 2), smul_eq_mul]
    have hFun : (fun y : Cartesian => ‖W_tilde (Dmap y)‖ ^ 2) = fun y => R₀ ^ 2 * ‖W_res y‖ ^ 2 := by
      funext y
      have hInv : W_tilde (Dmap y) = R₀ • W_res y := by
        simp [W_res, smul_smul, mul_inv_cancel₀ hR₀.ne', one_smul]
      rw [hInv, norm_smul, Real.norm_of_nonneg hR₀.le, mul_pow]
    rw [hFun, integral_const_mul]
    ring
  have hXUnit : Real.sqrt (∫ y in Ω, strainDensity (A_res y)) =
      (R₀ * Real.sqrt R₀)⁻¹ * X := by
    have hS : ∫ x in Dj, strainDensity (fderiv ℝ W x) =
        (R₀ * Real.sqrt R₀) ^ 2 * ∫ y in Ω, strainDensity (A_res y) := by
      rw [hStrainEq, mul_pow, Real.sq_sqrt hR₀.le]; ring
    dsimp only [X]
    rw [hS, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
  have hGradSqrt : Real.sqrt (∫ x in Dj, gradientDensity (fderiv ℝ W x)) ≤ unitSlabKornConstant * X := by
    have hG : ∫ x in Dj, gradientDensity (fderiv ℝ W x) =
        (R₀ * Real.sqrt R₀) ^ 2 * ∫ y in Ω, gradientDensity (A_res y) := by
      rw [hGradEq, mul_pow, Real.sq_sqrt hR₀.le]; ring
    rw [hG, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hGUnit : Real.sqrt (∫ y in Ω, gradientDensity (A_res y)) ≤
        unitSlabKornConstant * Real.sqrt (∫ y in Ω, strainDensity (A_res y)) :=
      (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hKorn
    calc
      (R₀ * Real.sqrt R₀) * Real.sqrt (∫ y in Ω, gradientDensity (A_res y))
          ≤ (R₀ * Real.sqrt R₀) * (unitSlabKornConstant * Real.sqrt (∫ y in Ω, strainDensity (A_res y))) :=
            mul_le_mul_of_nonneg_left hGUnit (by positivity)
      _ = unitSlabKornConstant * X := by
            rw [hXUnit]
            field_simp [(by positivity : 0 < R₀ * Real.sqrt R₀).ne']
  have hWtSqrt : Real.sqrt (∫ x in Dj, ‖W_tilde x‖ ^ 2) ≤ R₀ * unitSlabKornConstant * X := by
    have hW : ∫ x in Dj, ‖W_tilde x‖ ^ 2 =
        (R₀ ^ 2 * Real.sqrt R₀) ^ 2 * ∫ y in Ω, ‖W_res y‖ ^ 2 := by
      rw [hWtEq, mul_pow, ← pow_mul, Real.sq_sqrt hR₀.le]; ring
    rw [hW, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hWUnit : Real.sqrt (∫ y in Ω, ‖W_res y‖ ^ 2) ≤
        unitSlabKornConstant * Real.sqrt (∫ y in Ω, strainDensity (A_res y)) :=
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hKorn
    calc
      (R₀ ^ 2 * Real.sqrt R₀) * Real.sqrt (∫ y in Ω, ‖W_res y‖ ^ 2)
          ≤ (R₀ ^ 2 * Real.sqrt R₀) * (unitSlabKornConstant * Real.sqrt (∫ y in Ω, strainDensity (A_res y))) :=
            mul_le_mul_of_nonneg_left hWUnit (by positivity)
      _ = R₀ * unitSlabKornConstant * X := by
            rw [hXUnit]
            field_simp [(by positivity : 0 < R₀ * Real.sqrt R₀).ne']
  have hWallCont : Continuous (fun q : ℝ × Real.Angle => wallPoint br q.2 q.1) :=
    continuous_wallPoint hbr4.continuous
  have hWallMem (q : ℝ × Real.Angle) : wallPoint br q.2 q.1 ∈ liftedClosedTube b := by
    rw [mem_liftedClosedTube_iff_transverse hcb hbp]
    have hEq0 : (wallPoint br q.2 q.1).ofLp 0 = br q.1 * q.2.cos := by rw [wallPoint_eq]; rfl
    have hEq1 : (wallPoint br q.2 q.1).ofLp 1 = br q.1 * q.2.sin := by rw [wallPoint_eq]; rfl
    have hEq2 : (wallPoint br q.2 q.1).ofLp 2 = q.1 := by rw [wallPoint_eq]; rfl
    have hNorm : ‖transversePart (wallPoint br q.2 q.1)‖ ^ 2 =
        (wallPoint br q.2 q.1).ofLp 0 ^ 2 + (wallPoint br q.2 q.1).ofLp 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
    rw [hEq2, ← sq_le_sq₀ (norm_nonneg _) (hbrp _).le, hNorm, hEq0, hEq1]
    refine le_of_eq ?_
    change (br q.1 * q.2.cos) ^ 2 + (br q.1 * q.2.sin) ^ 2 = liftCircle L' b q.1 ^ 2
    calc
      (br q.1 * q.2.cos) ^ 2 + (br q.1 * q.2.sin) ^ 2
          = br q.1 ^ 2 * (q.2.cos ^ 2 + q.2.sin ^ 2) := by ring
      _ = liftCircle L' b q.1 ^ 2 := by rw [Real.Angle.cos_sq_add_sin_sq, mul_one]
  have hWallMap (p : ℝ × Real.Angle) :
      wallPoint br p.2 (c + R₀ * p.1) = Dmap (wallPoint b_tile p.2 p.1) := by
    ext i
    fin_cases i
    · simp [wallPoint_eq, Dmap, dilation_apply, b_tile, eAxial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hR₀.ne']
    · simp [wallPoint_eq, Dmap, dilation_apply, b_tile, eAxial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hR₀.ne']
    · simp [wallPoint_eq, Dmap, dilation_apply, b_tile, eAxial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  -- Apply lateral trace bound to `W_res`
  have hWallWtSqrt :
      Real.sqrt (∫ q in Ej ×ˢ univ, ‖W_tilde (wallPoint br q.2 q.1)‖ ^ 2 ∂globalWallMeasure br) ≤
        2 * Real.sqrt R₀ * unitSlabKornConstant * X := by
    have hGradBd : ∃ M : ℝ, ∀ y ∈ Ω, ‖fderiv ℝ W_res y‖ ≤ M := by
      obtain ⟨M, hM⟩ := hClosΩCompact.exists_bound_of_continuousOn hA_res_cont
      exact ⟨M, fun y hy => by
        rw [(hW_res_deriv y hy).fderiv]
        exact hM y (subset_closure hy)⟩
    have hTrace := unitSlab_lateral_trace_le hTileCD' hTilePos' (fun z hz => hTileBand' z hz) hTileD1'
      hW_res_cd.continuousOn (hW_res_cd.mono subset_closure) hGradBd
    have hW_sq_int : IntegrableOn (fun y => ‖W_res y‖ ^ 2) Ω :=
      ((hW_res_cd.continuousOn.norm.pow 2).integrableOn_compact hClosΩCompact).mono_set subset_closure
    have hGrad_A_int : IntegrableOn (fun y => gradientDensity (A_res y)) Ω := by
      have hContGrad : ContinuousOn (fun y => gradientDensity (A_res y)) (closure Ω) := by
        unfold gradientDensity
        exact continuousOn_finsetSum Finset.univ fun k _ =>
          (hA_res_cont.clm_apply continuousOn_const).norm.pow 2
      exact (hContGrad.integrableOn_compact hClosΩCompact).mono_set subset_closure
    have hGrad_res_int : IntegrableOn (fun y => gradientDensity (fderiv ℝ W_res y)) Ω :=
      hGrad_A_int.congr_fun (fun y hy => by rw [(hW_res_deriv y hy).fderiv]) hOpenΩ.measurableSet
    have hEq1 : ∫ y in Ω, ‖W_res y‖ ^ 2 + gradientDensity (fderiv ℝ W_res y) =
        (∫ y in Ω, ‖W_res y‖ ^ 2) + ∫ y in Ω, gradientDensity (A_res y) := by
      rw [integral_add hW_sq_int hGrad_res_int]
      congr 1
      exact setIntegral_congr_fun hOpenΩ.measurableSet fun y hy => by rw [(hW_res_deriv y hy).fderiv]
    have hIW : 0 ≤ ∫ y in Ω, ‖W_res y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hIG : 0 ≤ ∫ y in Ω, gradientDensity (A_res y) :=
      integral_nonneg fun _ => gradientDensity_nonneg _
    have hIS : 0 ≤ ∫ y in Ω, strainDensity (A_res y) :=
      integral_nonneg fun _ => strainDensity_nonneg _
    have hSqSum : (∫ y in Ω, ‖W_res y‖ ^ 2) + ∫ y in Ω, gradientDensity (A_res y) ≤
        unitSlabKornConstant ^ 2 * ∫ y in Ω, strainDensity (A_res y) := by
      have hKsq : (Real.sqrt (∫ y in Ω, ‖W_res y‖ ^ 2) +
          Real.sqrt (∫ y in Ω, gradientDensity (A_res y))) ^ 2 ≤
          (unitSlabKornConstant * Real.sqrt (∫ y in Ω, strainDensity (A_res y))) ^ 2 :=
        (sq_le_sq₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (mul_nonneg unitSlabKornConstant_pos.le (Real.sqrt_nonneg _))).mpr hKorn
      rw [mul_pow, Real.sq_sqrt hIS] at hKsq
      have hCross : 0 ≤ 2 * Real.sqrt (∫ y in Ω, ‖W_res y‖ ^ 2) *
          Real.sqrt (∫ y in Ω, gradientDensity (A_res y)) := by positivity
      calc
        (∫ y in Ω, ‖W_res y‖ ^ 2) + ∫ y in Ω, gradientDensity (A_res y)
            = Real.sqrt (∫ y in Ω, ‖W_res y‖ ^ 2) ^ 2 +
                Real.sqrt (∫ y in Ω, gradientDensity (A_res y)) ^ 2 := by
              rw [Real.sq_sqrt hIW, Real.sq_sqrt hIG]
        _ ≤ (Real.sqrt (∫ y in Ω, ‖W_res y‖ ^ 2) +
              Real.sqrt (∫ y in Ω, gradientDensity (A_res y))) ^ 2 := by linarith [add_sq (Real.sqrt (∫ y in Ω, ‖W_res y‖ ^ 2)) (Real.sqrt (∫ y in Ω, gradientDensity (A_res y)))]
        _ ≤ unitSlabKornConstant ^ 2 * ∫ y in Ω, strainDensity (A_res y) := hKsq
    have hφCont : Continuous (fun q : ℝ × Real.Angle => ‖W_tilde (wallPoint br q.2 q.1)‖ ^ 2) :=
      ((hW1.continuousOn.sub continuousOn_const).comp_continuous hWallCont hWallMem).norm.pow 2
    have hWallAff :
        (∫ q in Ej ×ˢ univ, ‖W_tilde (wallPoint br q.2 q.1)‖ ^ 2 ∂globalWallMeasure br) =
          R₀ ^ 4 * ∫ p : ℝ × Real.Angle,
            ‖W_res (wallPoint b_tile p.2 p.1)‖ ^ 2 ∂lateralMeasure b_tile 1 := by
      rw [globalWallMeasure_affine_integral (hbr4.of_le (by norm_num)) hbrp c hφCont]
      have hFun : (fun p : ℝ × Real.Angle => ‖W_tilde (wallPoint br p.2 (c + R₀ * p.1))‖ ^ 2) =
          fun p => R₀ ^ 2 * ‖W_res (wallPoint b_tile p.2 p.1)‖ ^ 2 := by
        funext p
        rw [hWallMap p]
        have hInv : W_tilde (Dmap (wallPoint b_tile p.2 p.1)) = R₀ • W_res (wallPoint b_tile p.2 p.1) := by
          simp [W_res, smul_smul, mul_inv_cancel₀ hR₀.ne', one_smul]
        rw [hInv, norm_smul, Real.norm_of_nonneg hR₀.le, mul_pow]
      rw [hFun, integral_const_mul]
      ring
    have hSqBound :
        (∫ q in Ej ×ˢ univ, ‖W_tilde (wallPoint br q.2 q.1)‖ ^ 2 ∂globalWallMeasure br) ≤
          (2 * Real.sqrt R₀ * unitSlabKornConstant * X) ^ 2 := by
      calc
        (∫ q in Ej ×ˢ univ, ‖W_tilde (wallPoint br q.2 q.1)‖ ^ 2 ∂globalWallMeasure br)
            = R₀ ^ 4 * ∫ p : ℝ × Real.Angle,
                ‖W_res (wallPoint b_tile p.2 p.1)‖ ^ 2 ∂lateralMeasure b_tile 1 := hWallAff
        _ ≤ R₀ ^ 4 * (4 * ∫ y in Ω, ‖W_res y‖ ^ 2 + gradientDensity (fderiv ℝ W_res y)) :=
              mul_le_mul_of_nonneg_left hTrace (by positivity)
        _ ≤ R₀ ^ 4 * (4 * (unitSlabKornConstant ^ 2 * ∫ y in Ω, strainDensity (A_res y))) := by
              rw [hEq1]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hSqSum (by norm_num)) (by positivity)
        _ = 4 * R₀ * unitSlabKornConstant ^ 2 * (R₀ ^ 3 * ∫ y in Ω, strainDensity (A_res y)) := by ring
        _ = (2 * Real.sqrt R₀ * unitSlabKornConstant) ^ 2 *
              (∫ x in Dj, strainDensity (fderiv ℝ W x)) := by
              rw [← hStrainEq, mul_pow, mul_pow, Real.sq_sqrt hR₀.le]; ring
        _ = (2 * Real.sqrt R₀ * unitSlabKornConstant * X) ^ 2 := by
              have hIntS : 0 ≤ ∫ x in Dj, strainDensity (fderiv ℝ W x) :=
                integral_nonneg fun _ => strainDensity_nonneg _
              dsimp only [X]
              rw [mul_pow (2 * Real.sqrt R₀ * unitSlabKornConstant), Real.sq_sqrt hIntS]
    exact (Real.sqrt_le_sqrt hSqBound).trans_eq
      (Real.sqrt_sq (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
        unitSlabKornConstant_pos.le) (Real.sqrt_nonneg _)))
  -- Apply uniform pressure estimate on `Ω`
  have hQ_sq_le :
      Real.sqrt (∫ x in Dj, Q x ^ 2) ≤
        unitSlabPressureConstant *
          (X + R₀ * Real.sqrt (∫ x in Dj, ‖compMomentumResidual br T_b x‖ ^ 2) +
            Real.sqrt R₀ * Real.sqrt (∫ q in Ej ×ˢ univ,
              ‖compTractionResidual br T_b (wallPoint br q.2 q.1)‖ ^ 2 ∂globalWallMeasure br)) := by
    have hUnitWeak : ∀ (v : Cartesian → Cartesian), ContDiff ℝ 1 v → EndSupportedTest v →
        SlabWeakIdentity b_tile 1 (fun y => stress 1 (Q_res y) (A_res y)) 0 F_res G_res v := by
      intro v hv hvEnd
      let v_phys : Cartesian → Cartesian := fun x => v (Dmap.symm x)
      have hv_phys_cd_global : ContDiff ℝ 1 v_phys :=
        hv.comp (contDiff_dilation_symm (c • eAxial) R₀ hR₀.ne')
      have hv_phys_cd : ContDiffOn ℝ 1 v_phys (liftedClosedTube b) := hv_phys_cd_global.contDiffOn
      have hv_phys_supp : ∀ x ∈ liftedClosedTube b, x 2 ∉ Ej → v_phys x = 0 := by
        intro x _ hxEj
        obtain ⟨J, _, hJSub, hJv⟩ := hvEnd
        have hxNotJ : (Dmap.symm x) 2 ∉ J := by
          intro hxJ
          have hxIoo := hJSub hxJ
          have hCoord : (Dmap.symm x) 2 = R₀⁻¹ * (x 2 - c) := by
            change (dilation (c • eAxial) R₀ hR₀.ne').symm x 2 = _
            rw [dilation_symm_apply]
            simp [eAxial, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          rw [hCoord] at hxIoo
          have h1 : c - R₀ < x 2 := by
            have := mul_lt_mul_of_pos_left hxIoo.1 hR₀
            rw [mul_neg_one, ← mul_assoc, mul_inv_cancel₀ hR₀.ne', one_mul] at this
            linarith
          have h2 : x 2 < c + R₀ := by
            have := mul_lt_mul_of_pos_left hxIoo.2 hR₀
            rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hR₀.ne', one_mul] at this
            linarith
          exact hxEj ⟨h1, h2⟩
        exact (hJv (Dmap.symm x) hxNotJ).1
      have hDiffWeak := diff_weak_compact hh hp hs Z ρ hρ (by linarith : c - R₀ ≤ c + R₀)
        hv_phys_cd hv_phys_supp
      have hv_phys_deriv (y : Cartesian) : fderiv ℝ v_phys (Dmap y) = R₀⁻¹ • fderiv ℝ v y := by
        have hSymm : Dmap.symm (Dmap y) = y := Dmap.symm_apply_apply y
        have hAtV : HasFDerivAt v (fderiv ℝ v y) (Dmap.symm (Dmap y)) := by
          rw [hSymm]
          exact (hv.differentiable one_ne_zero y).hasFDerivAt
        have hComp := hAtV.comp (Dmap y) (hasFDerivAt_dilation_symm (c • eAxial) R₀ hR₀.ne' (Dmap y))
        refine hComp.congr_fderiv ?_ |>.fderiv
        ext w
        simp
      have hFrobSmul (M N : Cartesian →L[ℝ] Cartesian) (r : ℝ) :
          frobeniusPairing M (r • N) = r * frobeniusPairing M N := by
        unfold frobeniusPairing
        simp only [smul_apply, real_inner_smul_right, Finset.mul_sum]
      have hFrobZero (N : Cartesian →L[ℝ] Cartesian) : frobeniusPairing 0 N = 0 := by
        unfold frobeniusPairing
        simp
      have hLHS : (∫ x in Dj, frobeniusPairing (stress 1 (Q x) (fderiv ℝ W x)) (fderiv ℝ v_phys x)) =
          R₀ ^ 2 * ∫ y in Ω, frobeniusPairing (stress 1 (Q_res y) (A_res y)) (fderiv ℝ v y) := by
        rw [hDil (fun x => frobeniusPairing (stress 1 (Q x) (fderiv ℝ W x)) (fderiv ℝ v_phys x))]
        have hCongr :
            (∫ y in Ω, frobeniusPairing (stress 1 (Q (Dmap y)) (fderiv ℝ W (Dmap y)))
              (fderiv ℝ v_phys (Dmap y))) =
            ∫ y in Ω, R₀⁻¹ * frobeniusPairing (stress 1 (Q_res y) (A_res y)) (fderiv ℝ v y) := by
          refine setIntegral_congr_fun hOpenΩ.measurableSet fun y hy => ?_
          have hxTube : Dmap y ∈ liftedTube b := hDjSubLifted (by change y ∈ Ω at hy; rwa [← hPre] at hy)
          rw [← hA_eq (Dmap y) hxTube, hv_phys_deriv y, hFrobSmul]
        rw [hCongr, integral_const_mul]
        field_simp [hR₀.ne']
      have hRHS_bulk : (∫ x in Dj, ⟪compMomentumResidual br T_b x, v_phys x⟫_ℝ) =
          R₀ ^ 2 * ∫ y in Ω, ⟪F_res y, v y⟫_ℝ := by
        rw [hDil (fun x => ⟪compMomentumResidual br T_b x, v_phys x⟫_ℝ)]
        have hCongr :
            (∫ y in Ω, ⟪compMomentumResidual br T_b (Dmap y), v_phys (Dmap y)⟫_ℝ) =
            ∫ y in Ω, R₀⁻¹ * ⟪F_res y, v y⟫_ℝ := by
          refine setIntegral_congr_fun hOpenΩ.measurableSet fun y _ => ?_
          have hSymm : v_phys (Dmap y) = v y := congrArg v (Dmap.symm_apply_apply y)
          have hF : compMomentumResidual br T_b (Dmap y) = R₀⁻¹ • F_res y := by
            simp [F_res, smul_smul, inv_mul_cancel₀ hR₀.ne', one_smul]
          rw [hSymm, hF, real_inner_smul_left]
        rw [hCongr, integral_const_mul]
        field_simp [hR₀.ne']
      have hφPairCont : Continuous (fun q : ℝ × Real.Angle =>
          ⟪compTractionResidual br T_b (wallPoint br q.2 q.1),
            v_phys (wallPoint br q.2 q.1)⟫_ℝ) :=
        hTrCont.inner (hv_phys_cd_global.continuous.comp hWallCont)
      have hIntWallPair : Integrable (fun q : ℝ × Real.Angle =>
          ⟪v (wallPoint b_tile q.2 q.1), G_res q.2 q.1⟫_ℝ) (lateralMeasure b_tile 1) := by
        have hVWallCont : Continuous (fun q : ℝ × Real.Angle => v (wallPoint b_tile q.2 q.1)) :=
          hv_phys_cd_global.continuous.comp (Dmap.continuous.comp
            (continuous_wallPoint hTileCD.continuous)) |>.congr fun q =>
            congrArg v (Dmap.symm_apply_apply _)
        have hPairCont : Continuous (fun q : ℝ × Real.Angle =>
            ⟪v (wallPoint b_tile q.2 q.1), G_res q.2 q.1⟫_ℝ) :=
          hVWallCont.inner hG_res_cont
        obtain ⟨B, hB⟩ := ((isCompact_Icc (a := -1) (b := 1)).prod (CompactSpace.isCompact_univ :
          IsCompact (univ : Set Real.Angle))).exists_bound_of_continuousOn hPairCont.continuousOn
        refine Integrable.of_bound hPairCont.aestronglyMeasurable (max B 0) ?_
        filter_upwards [lateralMeasure_ae_mem_axial (h := b_tile) (a := 1)] with q hq
        exact (hB q ⟨Ioo_subset_Icc_self hq, trivial⟩).trans (le_max_left _ _)
      have hRHS_wall : -(∫ q in Ej ×ˢ univ,
          ⟪compTractionResidual br T_b (wallPoint br q.2 q.1),
            v_phys (wallPoint br q.2 q.1)⟫_ℝ ∂globalWallMeasure br) =
          R₀ ^ 2 * lateralPairing b_tile 1 v G_res := by
        rw [globalWallMeasure_affine_integral (hbr4.of_le (by norm_num)) hbrp c hφPairCont]
        rw [← mul_neg, ← integral_neg]
        have hCongr : (fun p : ℝ × Real.Angle =>
            -⟪compTractionResidual br T_b (wallPoint br p.2 (c + R₀ * p.1)),
              v_phys (wallPoint br p.2 (c + R₀ * p.1))⟫_ℝ) =
            fun p => ⟪v (wallPoint b_tile p.2 p.1), G_res p.2 p.1⟫_ℝ := by
          funext p
          rw [hWallMap p]
          have hSymm : v_phys (Dmap (wallPoint b_tile p.2 p.1)) = v (wallPoint b_tile p.2 p.1) :=
            congrArg v (Dmap.symm_apply_apply _)
          rw [hSymm, real_inner_comm, ← inner_neg_right, ← hWallMap p]
        rw [hCongr, integral_lateralMeasure_pairing
          (aemeasurable_lateralAreaDensity (hTileCD.of_le one_le_two).contDiffOn)
          (fun z _ => (hTilePos z).le) hIntWallPair]
      rw [hLHS, hRHS_bulk, sub_eq_add_neg, hRHS_wall, ← mul_add] at hDiffWeak
      have hMain := mul_left_cancel₀ (pow_ne_zero 2 hR₀.ne') hDiffWeak
      unfold SlabWeakIdentity
      have hZeroInt : (∫ y in unitSlab b_tile 1,
          frobeniusPairing ((0 : Cartesian → Cartesian →L[ℝ] Cartesian) y) (fderiv ℝ v y)) = 0 := by
        simp_rw [Pi.zero_apply, hFrobZero]
        simp
      rw [hZeroInt, add_zero]
      exact hMain
    have hZero_mem : MemLp (0 : Cartesian → Cartesian →L[ℝ] Cartesian) 2 (volume.restrict Ω) :=
      MemLp.of_bound aestronglyMeasurable_zero 0 (ae_of_all _ fun _ => by simp)
    have hPress := @unitSlabPressureConstant_spec b_tile hTileCD' hTilePos' (fun z hz => hTileBand' z hz)
      hTileD1' hTileD2' Q_res A_res 0 F_res G_res hQ_res_mem hA_res_mem hZero_mem hF_res_mem hG_res_mem hUnitWeak
    have hZ : gradientDensity (0 : Cartesian →L[ℝ] Cartesian) = 0 := by
      unfold gradientDensity; simp
    simp only [Pi.zero_apply, hZ, integral_zero, Real.sqrt_zero, add_zero] at hPress
    have hQEq : (∫ x in Dj, Q x ^ 2) = (R₀ * Real.sqrt R₀) ^ 2 * ∫ y in Ω, Q_res y ^ 2 := by
      rw [setIntegral_rampSlab_dilation hbr4.continuous hbp c (fun x => Q x ^ 2), smul_eq_mul,
        mul_pow, Real.sq_sqrt hR₀.le]
      change _ = R₀ ^ 3 * ∫ y in Ω, Q (Dmap y) ^ 2
      ring
    have hFEq : (∫ x in Dj, ‖compMomentumResidual br T_b x‖ ^ 2) =
        R₀ * ∫ y in Ω, ‖F_res y‖ ^ 2 := by
      rw [setIntegral_rampSlab_dilation hbr4.continuous hbp c
        (fun x => ‖compMomentumResidual br T_b x‖ ^ 2), smul_eq_mul]
      have hFun : (fun y : Cartesian => ‖compMomentumResidual br T_b (Dmap y)‖ ^ 2) =
          fun y => R₀⁻¹ ^ 2 * ‖F_res y‖ ^ 2 := by
        funext y
        have hF : compMomentumResidual br T_b (Dmap y) = R₀⁻¹ • F_res y := by
          simp [F_res, smul_smul, inv_mul_cancel₀ hR₀.ne', one_smul]
        rw [hF, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₀.le), mul_pow]
      rw [hFun, integral_const_mul]
      field_simp [hR₀.ne']
      ring
    have hGEq :
        (∫ q in Ej ×ˢ univ,
          ‖compTractionResidual br T_b (wallPoint br q.2 q.1)‖ ^ 2 ∂globalWallMeasure br) =
          R₀ ^ 2 * ∫ p : ℝ × Real.Angle, ‖G_res p.2 p.1‖ ^ 2 ∂lateralMeasure b_tile 1 := by
      rw [globalWallMeasure_affine_integral (hbr4.of_le (by norm_num)) hbrp c
        (φ := fun q : ℝ × Real.Angle =>
          ‖compTractionResidual br T_b (wallPoint br q.2 q.1)‖ ^ 2)
        (hTrCont.norm.pow 2)]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp [G_res, R₀]
    have hFSqrt : (R₀ * Real.sqrt R₀) * Real.sqrt (∫ y in Ω, ‖F_res y‖ ^ 2) =
        R₀ * Real.sqrt (∫ x in Dj, ‖compMomentumResidual br T_b x‖ ^ 2) := by
      rw [hFEq, Real.sqrt_mul hR₀.le]
      ring
    have hGSqrt : (R₀ * Real.sqrt R₀) *
        Real.sqrt (∫ p : ℝ × Real.Angle, ‖G_res p.2 p.1‖ ^ 2 ∂lateralMeasure b_tile 1) =
        Real.sqrt R₀ * Real.sqrt (∫ q in Ej ×ˢ univ,
          ‖compTractionResidual br T_b (wallPoint br q.2 q.1)‖ ^ 2 ∂globalWallMeasure br) := by
      rw [hGEq, Real.sqrt_mul (sq_nonneg R₀), Real.sqrt_sq hR₀.le]
      ring
    calc
      Real.sqrt (∫ x in Dj, Q x ^ 2)
          = (R₀ * Real.sqrt R₀) * Real.sqrt (∫ y in Ω, Q_res y ^ 2) := by
            rw [hQEq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      _ ≤ (R₀ * Real.sqrt R₀) * (unitSlabPressureConstant *
            (Real.sqrt (∫ y in Ω, strainDensity (A_res y)) + Real.sqrt (∫ y in Ω, ‖F_res y‖ ^ 2) +
              Real.sqrt (∫ p : ℝ × Real.Angle, ‖G_res p.2 p.1‖ ^ 2 ∂lateralMeasure b_tile 1))) :=
            mul_le_mul_of_nonneg_left hPress (by positivity)
      _ = unitSlabPressureConstant *
            ((R₀ * Real.sqrt R₀) * Real.sqrt (∫ y in Ω, strainDensity (A_res y)) +
              (R₀ * Real.sqrt R₀) * Real.sqrt (∫ y in Ω, ‖F_res y‖ ^ 2) +
              (R₀ * Real.sqrt R₀) * Real.sqrt (∫ p : ℝ × Real.Angle,
                ‖G_res p.2 p.1‖ ^ 2 ∂lateralMeasure b_tile 1)) := by ring
      _ = unitSlabPressureConstant *
            (X + R₀ * Real.sqrt (∫ x in Dj, ‖compMomentumResidual br T_b x‖ ^ 2) +
              Real.sqrt R₀ * Real.sqrt (∫ q in Ej ×ˢ univ,
                ‖compTractionResidual br T_b (wallPoint br q.2 q.1)‖ ^ 2 ∂globalWallMeasure br)) := by
            rw [hXUnit, hFSqrt, hGSqrt]
            have hXeq : (R₀ * Real.sqrt R₀) * ((R₀ * Real.sqrt R₀)⁻¹ * X) = X := by
              field_simp [(by positivity : 0 < R₀ * Real.sqrt R₀).ne']
            rw [hXeq]
  exact ⟨hStrain_int, hGrad_int, hWt_sq_int, hQ_sq_int, hF_sq_int, hGradSqrt, hWtSqrt, hWallWtSqrt, hQ_sq_le⟩

set_option maxHeartbeats 900000 in
private theorem tile_local_weak_estimate {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 4 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {u : Velocity L} {p : Pressure L} (hs : ClassicalStokes 1 1 h u p)
    {Z ρ μ : ℝ} (hρ : 0 < ρ) (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 400)
    (hGrade : ∀ z, gradedSize (radiusFrame (liftCircle L h) Z ρ) z ≤ 1)
    (hδ : ∀ z, 4 * |jet (radiusFrame (liftCircle L h) Z ρ) 1 z| ≤ μ ∧
      4 * |jet (radiusFrame (liftCircle L h) Z ρ) 2 z| ≤ μ)
    (T : RadiusTiling (liftCircle (ρ⁻¹ * L) (frameRadius h Z ρ Fact.out hρ)))
    (z₀ : ℝ) (j : ℤ) :
    let hL : 0 < L := Fact.out
    let L' : ℝ := ρ⁻¹ * L
    let b := frameRadius h Z ρ hL hρ
    let br := liftCircle L' b
    let u_b := frameVelocity u Z ρ hL hρ
    let p_b := framePressure p Z ρ hL hρ
    let T_b := S02.Prop01.tension 1 1 (fun _ => h) (fun _ => u) (fun _ => p) 0 / ρ
    let W := fun x => liftField L' u_b x - compVelocity br T_b x
    let Q := fun x => liftField L' p_b x - compPressure br T_b x
    let Dj := doubledSlab T (fun x : Cartesian => x 2) (liftedTube b) j
    let IjSlab := innerSlab T (fun x : Cartesian => x 2) (liftedTube b) j
    let IjWall := innerSlab T (Prod.fst : ℝ × Real.Angle → ℝ) univ j
    let resEnv : ℝ → ℝ := fun z => (1 + |T_b / br z|) * gradedSize br z ^ 2
    let residual : ℝ → ℝ := fun z => tileResidualScale * resEnv z
    let X := Real.sqrt (∫ x in Dj, strainDensity (fderiv ℝ W x))
    let Y := Real.sqrt (∫ z in doubledTile br (T.centre j), residual z ^ 2)
    (∫ x in IjSlab, screeningWeight br μ z₀ (x 2) * ⟪compMomentumResidual br T_b x, W x⟫_ℝ) -
      (∫ q in IjWall, screeningWeight br μ z₀ q.1 *
        ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), W (wallPoint br q.2 q.1)⟫_ℝ
          ∂globalWallMeasure br) -
      (∫ x in IjSlab, deriv (screeningWeight br μ z₀) (x 2) *
        ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ) ≤
      localWeakConstant * tileWeight br μ z₀ (T.centre j) * (X * Y + μ * X * (X + Y)) := by
  intro hL L' b br u_b p_b T_b W Q Dj IjSlab IjWall resEnv residual X Y
  have : Fact (0 < L') := ⟨mul_pos (inv_pos.mpr hρ) hL⟩
  have hbr4 : ContDiff ℝ 4 br := by
    change ContDiff ℝ 4 (liftCircle L' b)
    rw [show liftCircle L' b = fun t => radiusFrame (liftCircle L h) Z ρ t from
      funext (liftCircle_frameRadius h Z ρ hL hρ)]
    exact (hh.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const ρ
  have hbp : ∀ z, 0 < b z := fun z => mul_pos (inv_pos.mpr hρ) (hp _)
  have hbrp : ∀ z, 0 < br z := fun z => hbp (z : AddCircle L')
  have hcb : Continuous b := continuous_coinduced_dom.mpr hbr4.continuous
  have hδ' : ∀ z, 4 * |jet br 1 z| ≤ μ ∧ 4 * |jet br 2 z| ≤ μ := by
    intro z
    rw [show br = radiusFrame (liftCircle L h) Z ρ from funext (liftCircle_frameRadius h Z ρ hL hρ)]
    exact hδ z
  have hGrade' : ∀ z, gradedSize br z ≤ 1 := by
    intro z
    rw [show br = radiusFrame (liftCircle L h) Z ρ from funext (liftCircle_frameRadius h Z ρ hL hρ)]
    exact hGrade z
  have hSlopeμ : ∀ z, |deriv br z| ≤ μ / 4 := fun z => by
    have h1 : 4 * |deriv br z| ≤ μ := by
      have h := (hδ' z).1
      rw [jet, show (1 : ℕ) - 1 = 0 from rfl, pow_zero, one_mul, iteratedDeriv_one] at h
      exact h
    linarith
  have hSlope : ∀ z, |deriv br z| ≤ 1 / 1600 := fun z => (hSlopeμ z).trans (by linarith)
  have hLipμ : ∀ x y, |br x - br y| ≤ (μ / 4) * |x - y| :=
    radius_lipschitz_of_deriv (hbr4.differentiable (by decide)) hSlopeμ
  have hLip : ∀ x y, |br x - br y| ≤ (1 / 40) * |x - y| := fun x y =>
    (hLipμ x y).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  let c := T.centre j
  let R₀ := br c
  have hR₀ : 0 < R₀ := hbrp c
  let Ij := innerTile br c
  let Ej := Ioo (c - R₀) (c + R₀)
  let DjR := rampSlab br Ej
  have hDjEq : Dj = DjR := by
    ext x
    simp only [Dj, DjR, doubledSlab, rampSlab, mem_liftedTube_iff_transverse, mem_ofPred_eq,
      doubledTile, mem_inter_iff, mem_preimage]
    exact and_comm
  have hIjSlabEq : IjSlab = rampSlab br Ij := by
    ext x
    simp only [IjSlab, Ij, innerSlab, rampSlab, mem_liftedTube_iff_transverse, mem_ofPred_eq,
      mem_inter_iff, mem_preimage]
    exact and_comm
  have hIjWallEq : IjWall = Ij ×ˢ univ := by
    ext q
    simp [IjWall, Ij, innerSlab]
    rfl
  have hIjSubEj : Ij ⊆ Ej := fun z hz => by
    have hAbs := abs_sub_le_of_mem_innerTile hz
    have hLt : |z - c| < R₀ := hAbs.trans_lt (by linarith)
    exact abs_lt.mp hLt |>.imp (fun h1 => by linarith) (fun h2 => by linarith)
  have hIjSlabSubDj : IjSlab ⊆ DjR := by
    rw [hIjSlabEq]
    exact fun x hx => ⟨hIjSubEj hx.1, hx.2⟩
  have hMeasIj : MeasurableSet Ij := by
    dsimp only [Ij, innerTile]
    exact measurableSet_Ico
  have hMeasEj : MeasurableSet Ej := measurableSet_Ioo
  have hMeasIjSlab : MeasurableSet IjSlab := by
    rw [hIjSlabEq]
    exact measurableSet_rampSlab hbr4.continuous.measurable hMeasIj
  have hMeasDjR : MeasurableSet DjR :=
    measurableSet_rampSlab hbr4.continuous.measurable hMeasEj
  obtain ⟨hStrain_int, hGrad_int, hWt_sq_int, hQ_sq_int, hF_sq_int,
      hGradSqrt, hWtSqrt, hWallWtSqrt, hQ_sq_le⟩ :=
    tile_unitSlab_estimates hh hp hs hρ hμ hδ c
  have hEqT : rampSlab (liftCircle L' b) (Ioo (c - liftCircle L' b c) (c + liftCircle L' b c)) = Dj :=
    hDjEq.symm
  have hEqEj : Ioo (c - liftCircle L' b c) (c + liftCircle L' b c) = Ej := rfl
  dsimp only at hStrain_int hGrad_int hWt_sq_int hQ_sq_int hF_sq_int hGradSqrt hWtSqrt hWallWtSqrt hQ_sq_le
  rw [hEqT] at hStrain_int hGrad_int hWt_sq_int hQ_sq_int hF_sq_int hGradSqrt hWtSqrt hWallWtSqrt hQ_sq_le
  rw [hEqEj] at hWallWtSqrt hQ_sq_le
  -- Set up `W_tilde` and cancel the axial slice average `m • eAxial`
  let m := (∫ x in Dj, W x 2) / (volume : Measure Cartesian).real Dj
  let W_tilde := fun x => W x - m • eAxial
  have hFrame := frame_classicalStokes (hh.of_le (by norm_num)) hp hs Z ρ hρ
  have hv2_comp : ContDiff ℝ 2 (compVelocity br T_b) := contDiff_compVelocity T_b hbr4 hbrp
  have hp2_comp : ContDiff ℝ 2 (compPressure br T_b) := contDiff_compPressure T_b hbr4 hbrp
  have hW1 : ContDiffOn ℝ 1 W (liftedClosedTube b) :=
    hFrame.velocityClosure.sub (hv2_comp.of_le (by norm_num)).contDiffOn
  have hUniqueCl := uniqueDiffOn_liftedClosedTube hcb hbp (hbr4.of_le (by norm_num)).differentiable_one
  have hDWCl : ContinuousOn (fderivWithin ℝ W (liftedClosedTube b)) (liftedClosedTube b) :=
    hW1.continuousOn_fderivWithin hUniqueCl le_rfl
  have hQ0 : ContinuousOn Q (liftedClosedTube b) :=
    hFrame.pressureClosure.sub hp2_comp.continuous.continuousOn
  have hMomCont : Continuous (compMomentumResidual br T_b) := continuous_compMomentumResidual T_b hbr4 hbrp
  have hTrCont : Continuous (fun q : ℝ × Real.Angle => compTractionResidual br T_b (wallPoint br q.2 q.1)) :=
    continuous_compTractionResidual_wall T_b hbr4 hbp
  have hDjSubLifted : DjR ⊆ liftedTube b := fun x hx => hx.2
  have hKTileCompact : IsCompact ({x : Cartesian | x 2 ∈ Icc (c - R₀) (c + R₀)} ∩ liftedClosedTube b) := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_Icc.preimage (EuclideanSpace.proj 2 : Cartesian →L[ℝ] ℝ).continuous).inter
        (isClosed_closure.preimage (continuous_periodicProjection L'))) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Cartesian))
      (r := |c| + R₀ + 2 * R₀ + 1)).subset ?_
    intro x hx
    have hDist : |x 2 - c| ≤ R₀ := abs_le.mpr ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
    have hDiff := abs_le.mp ((hLip (x 2) c).trans (mul_le_mul_of_nonneg_left hDist (by norm_num)))
    have hRad' : br (x 2) ≤ 2 * R₀ := by linarith [hR₀]
    have hTrans : ‖transversePart x‖ ≤ 2 * R₀ :=
      ((mem_liftedClosedTube_iff_transverse hcb hbp).mp hx.2).trans hRad'
    have hAx : |x 2| ≤ |c| + R₀ := by
      have hT := abs_add_le (x 2 - c) c
      rw [sub_add_cancel] at hT
      linarith
    have hNormSq : ‖x‖ ^ 2 = ‖transversePart x‖ ^ 2 + (x 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three, Fin.sum_univ_two]; rfl
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by positivity)]
    have hSq1 : ‖transversePart x‖ ^ 2 ≤ (2 * R₀) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hTrans
    have hSq2 : (x 2) ^ 2 ≤ (|c| + R₀) ^ 2 := by
      rw [← sq_abs (x 2)]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hAx
    nlinarith [mul_nonneg (by positivity : 0 ≤ |c| + R₀) (by positivity : 0 ≤ 2 * R₀)]
  have hSubU : liftedTube b ⊆ liftedClosedTube b := fun _ hx => subset_closure hx
  have hOpenU : IsOpen (liftedTube b) := isOpen_liftedTube hcb
  have hA_eq (x : Cartesian) (hx : x ∈ liftedTube b) :
      fderivWithin ℝ W (liftedClosedTube b) x = fderiv ℝ W x := by
    rw [← fderivWithin_of_isOpen hOpenU hx,
      ← fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hx)
        (hW1.differentiableOn one_ne_zero _ (hSubU hx))]
  have hBoxInt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Cartesian → F}
      (hf : ContinuousOn f ({x | x 2 ∈ Icc (c - R₀) (c + R₀)} ∩ liftedClosedTube b)) :
      IntegrableOn f DjR :=
    (hf.integrableOn_compact hKTileCompact).mono_set
      (fun x hx => ⟨Ioo_subset_Icc_self hx.1, hSubU (hDjSubLifted hx)⟩)
  -- Weight bounds on `Ej` (hence on `Ij`)
  have hWtCont : Continuous (screeningWeight br μ z₀) := by
    unfold screeningWeight naturalDistance
    have hInv : Continuous (fun z : ℝ => (br z)⁻¹) := hbr4.continuous.inv₀ (fun z => (hbrp z).ne')
    have hCoord : Continuous (fun z => ∫ t in z₀..z, (br t)⁻¹) :=
      intervalIntegral.continuous_primitive (fun _ _ => hInv.continuousOn.intervalIntegrable) z₀
    exact Real.continuous_exp.comp (continuous_const.mul hCoord.abs)
  have hWtBdd (z : ℝ) (hz : z ∈ Ej) :
      screeningWeight br μ z₀ z ≤ Real.exp (1 / 100) * tileWeight br μ z₀ c := by
    have hDistZ : |z - c| ≤ br c := by
      have := abs_lt.mpr (show -(br c) < z - c ∧ z - c < br c from
        ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      exact this.le
    have hLe := screeningWeight_le_on_doubledTile (δ := 1 / 40) (μ := μ) (z₀ := z₀) (c := c)
      (x := z) (y := c) hbr4.continuous hbrp (by norm_num) (by norm_num) hμ0.le hLip hDistZ
      (by simp [(hbrp c).le])
    have hExp : 2 * μ / (1 - (1 / 40 : ℝ)) ≤ 1 / 100 := by
      calc 2 * μ / (1 - (1 / 40 : ℝ))
          ≤ 2 * (1 / 400) / (1 - (1 / 40 : ℝ)) := by gcongr
        _ ≤ 1 / 100 := by norm_num
    have hSW_le_tw : screeningWeight br μ z₀ c ≤ tileWeight br μ z₀ c := by
      have hU : BddAbove (screeningWeight br μ z₀ '' innerTile br c) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨y, _, rfl⟩
        unfold screeningWeight
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ0.le) (abs_nonneg _))
      refine le_csSup hU (mem_image_of_mem _ ?_)
      exact ⟨by unfold leftEndpoint; linarith [hbrp c], by unfold rightEndpoint; linarith [hbrp c]⟩
    exact hLe.trans (mul_le_mul (Real.exp_le_exp.mpr hExp) hSW_le_tw (Real.exp_nonneg _) (Real.exp_nonneg _))
  have htw0 : 0 ≤ tileWeight br μ z₀ c := tileWeight_nonneg hμ0.le (hbrp c)
  have hWtPos (z : ℝ) : 0 ≤ screeningWeight br μ z₀ z := Real.exp_nonneg _
  have hDerivWtBdd : ∀ᵐ x ∂(volume.restrict IjSlab),
      |deriv (screeningWeight br μ z₀) (x 2)| ≤
        2 * μ / R₀ * Real.exp (1 / 100) * tileWeight br μ z₀ c := by
    have hAE_ne : ∀ᵐ x : Cartesian ∂(volume.restrict IjSlab), x 2 ≠ z₀ :=
      ae_restrict_of_ae (ae_axial_ne z₀)
    filter_upwards [hAE_ne, ae_restrict_mem hMeasIjSlab] with x hxNe hxMem
    have hxEj : x 2 ∈ Ej := hIjSubEj (by rw [hIjSlabEq] at hxMem; exact hxMem.1)
    have hEq := abs_deriv_screeningWeight hbr4.continuous hbrp hμ0.le hxNe
    have hComp := radius_comparable_of_mem_doubledTile (δ := 1 / 40) (by norm_num) (by norm_num)
      hR₀.le hLip (h := br) (c := c) (z := x 2) hxEj
    have hBrInv : (br (x 2))⁻¹ ≤ 2 / R₀ := by
      calc (br (x 2))⁻¹ ≤ (R₀ / 2)⁻¹ := inv_anti₀ (half_pos hR₀) (by linarith [hComp.2])
        _ = 2 / R₀ := by field_simp [hR₀.ne']
    have hD1 : |deriv (screeningWeight br μ z₀) (x 2)| =
        μ * screeningWeight br μ z₀ (x 2) * (br (x 2))⁻¹ := by
      have := congrArg (· / br (x 2)) hEq
      field_simp [(hbrp (x 2)).ne'] at this ⊢
      linarith
    rw [hD1]
    calc
      μ * screeningWeight br μ z₀ (x 2) * (br (x 2))⁻¹
          ≤ μ * (Real.exp (1 / 100) * tileWeight br μ z₀ c) * (2 / R₀) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hWtBdd (x 2) hxEj) hμ0.le)
              hBrInv (inv_nonneg.mpr (hbrp _).le)
              (mul_nonneg hμ0.le (mul_nonneg (Real.exp_nonneg _) htw0))
      _ = 2 * μ / R₀ * Real.exp (1 / 100) * tileWeight br μ z₀ c := by ring
  -- Integrability on `IjSlab` and `IjWall` for axial translation cancellation
  have hMom_W_int : IntegrableOn (fun x => screeningWeight br μ z₀ (x 2) *
      ⟪compMomentumResidual br T_b x, W x⟫_ℝ) IjSlab := by
    have hCont : ContinuousOn (fun x => screeningWeight br μ z₀ (x 2) *
        ⟪compMomentumResidual br T_b x, W x⟫_ℝ)
        ({x | x 2 ∈ Icc (c - R₀) (c + R₀)} ∩ liftedClosedTube b) :=
      ((hWtCont.comp (EuclideanSpace.proj 2 : Cartesian →L[ℝ] ℝ).continuous).continuousOn).mul
        (hMomCont.continuousOn.inner (hW1.continuousOn.mono Set.inter_subset_right))
    exact (hBoxInt hCont).mono_set hIjSlabSubDj
  have hMom_2_int : IntegrableOn (fun x => screeningWeight br μ z₀ (x 2) *
      (compMomentumResidual br T_b x).ofLp 2) IjSlab := by
    have hCont : ContinuousOn (fun x => screeningWeight br μ z₀ (x 2) *
        (compMomentumResidual br T_b x).ofLp 2)
        ({x | x 2 ∈ Icc (c - R₀) (c + R₀)} ∩ liftedClosedTube b) :=
      ((hWtCont.comp (EuclideanSpace.proj 2 : Cartesian →L[ℝ] ℝ).continuous).continuousOn).mul
        ((EuclideanSpace.proj 2 : Cartesian →L[ℝ] ℝ).continuous.comp_continuousOn
          hMomCont.continuousOn)
    exact (hBoxInt hCont).mono_set hIjSlabSubDj
  have hStressContOn {s : Set Cartesian} (hq : ContinuousOn Q s)
      (hA : ContinuousOn (fderivWithin ℝ W (liftedClosedTube b)) s) :
      ContinuousOn (fun x => stress 1 (Q x) (fderivWithin ℝ W (liftedClosedTube b) x)) s := by
    unfold stress strain
    exact (hq.neg.smul continuousOn_const).add
      ((hA.add (ContinuousLinearMap.adjoint.continuous.comp_continuousOn hA)).const_smul
        (1 / 2 : ℝ) |>.const_smul (2 * 1 : ℝ))
  have hFinIj : IsFiniteMeasure (volume.restrict IjSlab) := by
    refine isFiniteMeasure_restrict.mpr ?_
    have hSubBox : IjSlab ⊆ {x : Cartesian | x 2 ∈ Icc (c - R₀) (c + R₀)} ∩ liftedClosedTube b :=
      fun x hx => ⟨Ioo_subset_Icc_self (hIjSlabSubDj hx).1, hSubU (hDjSubLifted (hIjSlabSubDj hx))⟩
    exact (lt_of_le_of_lt (measure_mono hSubBox) hKTileCompact.measure_lt_top).ne
  have hAx_W_int : IntegrableOn (fun x => deriv (screeningWeight br μ z₀) (x 2) *
      ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ) IjSlab := by
    have hContInner : ContinuousOn (fun x =>
        ⟪axialStressColumn Q (fderivWithin ℝ W (liftedClosedTube b)) x, W x⟫_ℝ)
        ({x | x 2 ∈ Icc (c - R₀) (c + R₀)} ∩ liftedClosedTube b) := by
      have hSt : ContinuousOn (fun x => axialStressColumn Q (fderivWithin ℝ W (liftedClosedTube b)) x)
          ({x | x 2 ∈ Icc (c - R₀) (c + R₀)} ∩ liftedClosedTube b) :=
        (hStressContOn (hQ0.mono Set.inter_subset_right) (hDWCl.mono Set.inter_subset_right)).clm_apply
          continuousOn_const
      exact hSt.inner (hW1.continuousOn.mono Set.inter_subset_right)
    obtain ⟨B, hB⟩ := hKTileCompact.exists_bound_of_continuousOn hContInner
    have hAE : ∀ᵐ x ∂(volume.restrict IjSlab),
        ‖deriv (screeningWeight br μ z₀) (x 2) *
          ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ‖ ≤
        (2 * μ / R₀ * Real.exp (1 / 100) * tileWeight br μ z₀ c) * max B 0 := by
      filter_upwards [hDerivWtBdd, ae_restrict_mem hMeasIjSlab] with x hxD hxM
      have hxDj : x ∈ DjR := hIjSlabSubDj hxM
      have hxBox : x ∈ {y : Cartesian | y 2 ∈ Icc (c - R₀) (c + R₀)} ∩ liftedClosedTube b :=
        ⟨Ioo_subset_Icc_self hxDj.1, hSubU (hDjSubLifted hxDj)⟩
      dsimp only [axialStressColumn]
      rw [norm_mul, Real.norm_eq_abs, ← hA_eq x (hDjSubLifted hxDj)]
      exact mul_le_mul hxD ((hB x hxBox).trans (le_max_left _ _)) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hμ0.le) hR₀.le)
          (Real.exp_nonneg _)) htw0)
    have hMeas : AEStronglyMeasurable (fun x => deriv (screeningWeight br μ z₀) (x 2) *
        ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ) (volume.restrict IjSlab) := by
      have hDMeas : Measurable (fun x : Cartesian => deriv (screeningWeight br μ z₀) (x 2)) :=
        (measurable_deriv (screeningWeight br μ z₀)).comp
          (EuclideanSpace.proj 2 : Cartesian →L[ℝ] ℝ).continuous.measurable
      have hInnerMeas : AEStronglyMeasurable (fun x =>
          ⟪axialStressColumn Q (fderivWithin ℝ W (liftedClosedTube b)) x, W x⟫_ℝ)
          (volume.restrict IjSlab) := by
        refine (hContInner.mono ?_).aestronglyMeasurable hMeasIjSlab
        intro x hx
        have hxDj := hIjSlabSubDj hx
        exact ⟨Ioo_subset_Icc_self hxDj.1, hSubU (hDjSubLifted hxDj)⟩
      refine (hDMeas.aestronglyMeasurable.mul hInnerMeas).congr ?_
      filter_upwards [ae_restrict_mem hMeasIjSlab] with x hx
      dsimp only [Pi.mul_apply, axialStressColumn]
      rw [hA_eq x (hDjSubLifted (hIjSlabSubDj hx))]
    exact Integrable.of_bound hMeas _ hAE
  have hAx_2_int : IntegrableOn (fun x => deriv (screeningWeight br μ z₀) (x 2) *
      (axialStressColumn Q (fun y => fderiv ℝ W y) x).ofLp 2) IjSlab := by
    have hCont2 : ContinuousOn (fun x =>
        (axialStressColumn Q (fderivWithin ℝ W (liftedClosedTube b)) x).ofLp 2)
        ({x | x 2 ∈ Icc (c - R₀) (c + R₀)} ∩ liftedClosedTube b) :=
      (EuclideanSpace.proj 2 : Cartesian →L[ℝ] ℝ).continuous.comp_continuousOn
        ((hStressContOn (hQ0.mono Set.inter_subset_right)
          (hDWCl.mono Set.inter_subset_right)).clm_apply continuousOn_const)
    obtain ⟨B, hB⟩ := hKTileCompact.exists_bound_of_continuousOn hCont2
    have hMeas : AEStronglyMeasurable (fun x => deriv (screeningWeight br μ z₀) (x 2) *
        (axialStressColumn Q (fun y => fderiv ℝ W y) x).ofLp 2) (volume.restrict IjSlab) := by
      have hDMeas : Measurable (fun x : Cartesian => deriv (screeningWeight br μ z₀) (x 2)) :=
        (measurable_deriv (screeningWeight br μ z₀)).comp
          (EuclideanSpace.proj 2 : Cartesian →L[ℝ] ℝ).continuous.measurable
      have hCMeas : AEStronglyMeasurable (fun x =>
          (axialStressColumn Q (fderivWithin ℝ W (liftedClosedTube b)) x).ofLp 2)
          (volume.restrict IjSlab) := by
        refine (hCont2.mono ?_).aestronglyMeasurable hMeasIjSlab
        intro x hx
        have hxDj := hIjSlabSubDj hx
        exact ⟨Ioo_subset_Icc_self hxDj.1, hSubU (hDjSubLifted hxDj)⟩
      refine (hDMeas.aestronglyMeasurable.mul hCMeas).congr ?_
      filter_upwards [ae_restrict_mem hMeasIjSlab] with x hx
      dsimp only [Pi.mul_apply, axialStressColumn]
      rw [hA_eq x (hDjSubLifted (hIjSlabSubDj hx))]
    refine Integrable.of_bound hMeas ((2 * μ / R₀ * Real.exp (1 / 100) * tileWeight br μ z₀ c) * max B 0) ?_
    filter_upwards [hDerivWtBdd, ae_restrict_mem hMeasIjSlab] with x hxD hxM
    have hxDj : x ∈ DjR := hIjSlabSubDj hxM
    have hxBox : x ∈ {y : Cartesian | y 2 ∈ Icc (c - R₀) (c + R₀)} ∩ liftedClosedTube b :=
      ⟨Ioo_subset_Icc_self hxDj.1, hSubU (hDjSubLifted hxDj)⟩
    dsimp only [axialStressColumn]
    rw [norm_mul, Real.norm_eq_abs, ← hA_eq x (hDjSubLifted hxDj)]
    exact mul_le_mul hxD ((hB x hxBox).trans (le_max_left _ _)) (norm_nonneg _)
      (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hμ0.le) hR₀.le)
        (Real.exp_nonneg _)) htw0)
  -- Replace `W` by `W_tilde` in the axial derivative term (`diff_sliceAxialResidual_eq_zero`)
  have hAxCancel :
      (∫ x in IjSlab, deriv (screeningWeight br μ z₀) (x 2) *
        ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ) =
      ∫ x in IjSlab, deriv (screeningWeight br μ z₀) (x 2) *
        ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W_tilde x⟫_ℝ := by
    rw [hIjSlabEq] at hAx_2_int hAx_W_int ⊢
    symm
    exact setIntegral_sub_axialTranslation hbr4.continuous.measurable hMeasIj hAx_2_int hAx_W_int
      (Eventually.of_forall fun z => diff_sliceAxialResidual_eq_zero hh hp hs Z ρ hρ z) m
  -- Shared globalWallMeasure reduction on bounded open intervals `J = Ioo a₁ a₂`
  have hWallMem (q : ℝ × Real.Angle) : wallPoint br q.2 q.1 ∈ liftedClosedTube b := by
    rw [mem_liftedClosedTube_iff_transverse hcb hbp]
    have hEq0 : (wallPoint br q.2 q.1).ofLp 0 = br q.1 * q.2.cos := by rw [wallPoint_eq]; rfl
    have hEq1 : (wallPoint br q.2 q.1).ofLp 1 = br q.1 * q.2.sin := by rw [wallPoint_eq]; rfl
    have hEq2 : (wallPoint br q.2 q.1).ofLp 2 = q.1 := by rw [wallPoint_eq]; rfl
    have hNorm : ‖transversePart (wallPoint br q.2 q.1)‖ ^ 2 =
        (wallPoint br q.2 q.1).ofLp 0 ^ 2 + (wallPoint br q.2 q.1).ofLp 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
    rw [hEq2, ← sq_le_sq₀ (norm_nonneg _) (hbrp _).le, hNorm, hEq0, hEq1]
    refine le_of_eq ?_
    change (br q.1 * q.2.cos) ^ 2 + (br q.1 * q.2.sin) ^ 2 = liftCircle L' b q.1 ^ 2
    calc
      (br q.1 * q.2.cos) ^ 2 + (br q.1 * q.2.sin) ^ 2
          = br q.1 ^ 2 * (q.2.cos ^ 2 + q.2.sin ^ 2) := by ring
      _ = liftCircle L' b q.1 ^ 2 := by rw [Real.Angle.cos_sq_add_sin_sq, mul_one]
  have hWallCont : Continuous (fun q : ℝ × Real.Angle => wallPoint br q.2 q.1) :=
    continuous_wallPoint hbr4.continuous
  have hWallIntervalInt {J : Set ℝ} (hJ : MeasurableSet J) (hJSub : J ⊆ Icc (c - R₀) (c + R₀))
      (φ : ℝ × Real.Angle → ℝ) (hφ : Continuous φ) :
      (∫ q in J ×ˢ univ, φ q ∂globalWallMeasure br) =
        ∫ z in J, lateralAreaDensity br z * ∫ θ : Real.Angle, φ (z, θ) ∂angleHaar := by
    have hDensCont : Continuous (lateralAreaDensity br) := by
      unfold lateralAreaDensity
      exact (continuous_const.mul hbr4.continuous).mul
        (Real.continuous_sqrt.comp (continuous_const.add
          (((hbr4.of_le (by norm_num) : ContDiff ℝ 1 br).continuous_deriv_one).pow 2)))
    let νJ : Measure ℝ := (volume.restrict J).withDensity
      (fun z => ENNReal.ofReal (lateralAreaDensity br z))
    have hRestr : (globalWallMeasure br).restrict (J ×ˢ univ) = νJ.prod angleHaar := by
      unfold globalWallMeasure
      dsimp only [νJ]
      rw [← Measure.prod_restrict, ← restrict_withDensity hJ, Measure.restrict_univ]
    have hFinJ : IsFiniteMeasure νJ := by
      obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := c - R₀) (b := c + R₀)).exists_bound_of_continuousOn
        hDensCont.continuousOn
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      calc
        ∫⁻ z in J, ENNReal.ofReal (lateralAreaDensity br z)
            ≤ ∫⁻ _z in J, ENNReal.ofReal (max Mp 0) := by
              refine setLIntegral_mono' hJ fun z hz => ENNReal.ofReal_le_ofReal ?_
              have hNonneg : 0 ≤ lateralAreaDensity br z := by
                unfold lateralAreaDensity
                exact mul_nonneg (mul_nonneg (by positivity) (hbrp z).le) (Real.sqrt_nonneg _)
              exact ((Real.norm_of_nonneg hNonneg).symm.trans_le
                (hMp z (hJSub hz))).trans (le_max_left _ _)
        _ = ENNReal.ofReal (max Mp 0) * volume J := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (max Mp 0) * volume (Icc (c - R₀) (c + R₀)) :=
            mul_le_mul_of_nonneg_left (measure_mono hJSub) zero_le
        _ < ⊤ := by
            rw [Real.volume_Icc]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hIntJ : Integrable φ (νJ.prod angleHaar) := by
      obtain ⟨B, hB⟩ := ((isCompact_Icc (a := c - R₀) (b := c + R₀)).prod
        (CompactSpace.isCompact_univ : IsCompact (univ : Set Real.Angle))).exists_bound_of_continuousOn
        hφ.continuousOn
      refine Integrable.of_bound hφ.aestronglyMeasurable (max B 0) ?_
      have hMem : ∀ᵐ q ∂(νJ.prod angleHaar), q ∈ J ×ˢ (univ : Set Real.Angle) := by
        have h1 : νJ {z | z ∉ J} = 0 := by
          rw [← ae_iff]
          dsimp only [νJ]
          exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hJ)
        have h2 : (νJ.prod angleHaar) {q | q.1 ∉ J} = 0 := by
          have hSetEq : {q : ℝ × Real.Angle | q.1 ∉ J} = Prod.fst ⁻¹' Jᶜ := rfl
          have hPre1 (y : Real.Angle) :
              ((fun x => (x, y)) ⁻¹' Prod.fst ⁻¹' Jᶜ) = {z | z ∉ J} := rfl
          rw [hSetEq, Measure.prod_apply_symm (hJ.compl.preimage measurable_fst)]
          simp_rw [hPre1, h1, lintegral_zero]
        filter_upwards [ae_iff.mp h2] with q hq
        exact ⟨hq, trivial⟩
      filter_upwards [hMem] with q hq
      exact (hB q ⟨hJSub hq.1, trivial⟩).trans (le_max_left _ _)
    rw [hRestr, integral_prod _ hIntJ]
    dsimp only [νJ]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hDensCont.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun hJ fun z _ => ?_
    have hNonneg : 0 ≤ lateralAreaDensity br z := by
      unfold lateralAreaDensity
      exact mul_nonneg (mul_nonneg (by positivity) (hbrp z).le) (Real.sqrt_nonneg _)
    rw [ENNReal.toReal_ofReal hNonneg, smul_eq_mul]
  -- Cancel `m • eAxial` between bulk momentum and wall traction on `Ij`
  have hConstMatch :
      (∫ x in IjSlab, screeningWeight br μ z₀ (x 2) *
        ⟪compMomentumResidual br T_b x, m • eAxial⟫_ℝ) =
      ∫ q in IjWall, screeningWeight br μ z₀ q.1 *
        ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), m • eAxial⟫_ℝ ∂globalWallMeasure br := by
    have hBulk :
        (∫ x in IjSlab, screeningWeight br μ z₀ (x 2) *
          ⟪compMomentumResidual br T_b x, m • eAxial⟫_ℝ) =
        ∫ z in Ij, screeningWeight br μ z₀ z * m *
          (lateralAreaDensity br z * compTractionResidual br T_b (wallPoint br 0 z) 2) := by
      have hFunBulk : (fun x : Cartesian => screeningWeight br μ z₀ (x 2) *
          ⟪compMomentumResidual br T_b x, m • eAxial⟫_ℝ) =
          fun x => m * (screeningWeight br μ z₀ (x 2) * (compMomentumResidual br T_b x).ofLp 2) := by
        funext x
        rw [real_inner_smul_right]
        have he : ⟪compMomentumResidual br T_b x, eAxial⟫_ℝ = (compMomentumResidual br T_b x).ofLp 2 := by
          simp [eAxial, EuclideanSpace.inner_single_right]
        rw [he]
        ring
      rw [hFunBulk, hIjSlabEq, integral_const_mul,
        setIntegral_rampSlab_eq_iterated hbr4.continuous.measurable hMeasIj (by rwa [← hIjSlabEq]),
        ← integral_const_mul]
      refine setIntegral_congr_fun hMeasIj fun z _ => ?_
      have hFunSec : (fun y : Transverse =>
          screeningWeight br μ z₀ ((sectionPoint y z).ofLp 2) *
            (compMomentumResidual br T_b (sectionPoint y z)).ofLp 2) =
          fun y => screeningWeight br μ z₀ z * (compMomentumResidual br T_b (sectionPoint y z)).ofLp 2 := rfl
      rw [hFunSec, integral_const_mul,
        slice_compMomentum_sub_compTraction_eq_zero hbr4 hbp T_b z]
      ring
    have hWall :
        (∫ q in IjWall, screeningWeight br μ z₀ q.1 *
          ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), m • eAxial⟫_ℝ ∂globalWallMeasure br) =
        ∫ z in Ij, screeningWeight br μ z₀ z * m *
          (lateralAreaDensity br z * compTractionResidual br T_b (wallPoint br 0 z) 2) := by
      have hφCont : Continuous (fun q : ℝ × Real.Angle => screeningWeight br μ z₀ q.1 *
          ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), m • eAxial⟫_ℝ) :=
        (hWtCont.comp continuous_fst).mul (hTrCont.inner continuous_const)
      rw [hIjWallEq, hWallIntervalInt hMeasIj (hIjSubEj.trans Ioo_subset_Icc_self) _ hφCont]
      refine setIntegral_congr_fun hMeasIj fun z _ => ?_
      have hIn θ : ⟪compTractionResidual br T_b (wallPoint br θ z), m • eAxial⟫_ℝ =
          m * compTractionResidual br T_b (wallPoint br 0 z) 2 := by
        rw [real_inner_smul_right]
        have he : ⟪compTractionResidual br T_b (wallPoint br θ z), eAxial⟫_ℝ =
            compTractionResidual br T_b (wallPoint br θ z) 2 := by
          simp [eAxial, EuclideanSpace.inner_single_right]
        rw [he, compTractionResidual_wall_axial_eq br T_b hbr4 hbrp θ z]
      simp_rw [hIn]
      rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      ring
    exact hBulk.trans hWall.symm
  -- Rewrite weak balance difference on `IjSlab` / `IjWall` using `W_tilde`
  have hMom_Wt_int : IntegrableOn (fun x => screeningWeight br μ z₀ (x 2) *
      ⟪compMomentumResidual br T_b x, W_tilde x⟫_ℝ) IjSlab := by
    have hCont : ContinuousOn (fun x => screeningWeight br μ z₀ (x 2) *
        ⟪compMomentumResidual br T_b x, W_tilde x⟫_ℝ)
        ({x | x 2 ∈ Icc (c - R₀) (c + R₀)} ∩ liftedClosedTube b) :=
      ((hWtCont.comp (EuclideanSpace.proj 2 : Cartesian →L[ℝ] ℝ).continuous).continuousOn).mul
        (hMomCont.continuousOn.inner ((hW1.continuousOn.sub continuousOn_const).mono Set.inter_subset_right))
    exact (hBoxInt hCont).mono_set hIjSlabSubDj
  have hMom_m_int : IntegrableOn (fun x => screeningWeight br μ z₀ (x 2) *
      ⟪compMomentumResidual br T_b x, m • eAxial⟫_ℝ) IjSlab := by
    have hFun : (fun x : Cartesian => screeningWeight br μ z₀ (x 2) *
        ⟪compMomentumResidual br T_b x, m • eAxial⟫_ℝ) =
        fun x => m * (screeningWeight br μ z₀ (x 2) * (compMomentumResidual br T_b x).ofLp 2) := by
      funext x
      rw [real_inner_smul_right]
      have he : ⟪compMomentumResidual br T_b x, eAxial⟫_ℝ = (compMomentumResidual br T_b x).ofLp 2 := by
        simp [eAxial, EuclideanSpace.inner_single_right]
      rw [he]; ring
    rw [hFun]
    exact hMom_2_int.const_mul m
  have hTrInt {g : Cartesian → Cartesian} (hgCont : ContinuousOn g (liftedClosedTube b)) :
      IntegrableOn (fun q : ℝ × Real.Angle => screeningWeight br μ z₀ q.1 *
        ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), g (wallPoint br q.2 q.1)⟫_ℝ)
        IjWall (globalWallMeasure br) := by
    have hContφ : Continuous (fun q : ℝ × Real.Angle => screeningWeight br μ z₀ q.1 *
        ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), g (wallPoint br q.2 q.1)⟫_ℝ) :=
      (hWtCont.comp continuous_fst).mul (hTrCont.inner (hgCont.comp_continuous hWallCont hWallMem))
    have hCompact : IsCompact (Icc (c - R₀) (c + R₀) ×ˢ (univ : Set Real.Angle)) :=
      isCompact_Icc.prod CompactSpace.isCompact_univ
    have hRestrFin : IsFiniteMeasure ((globalWallMeasure br).restrict (Ej ×ˢ univ)) := by
      have hDensCont : Continuous (lateralAreaDensity br) := by
        unfold lateralAreaDensity
        exact (continuous_const.mul hbr4.continuous).mul
          (Real.continuous_sqrt.comp (continuous_const.add
            (((hbr4.of_le (by norm_num) : ContDiff ℝ 1 br).continuous_deriv_one).pow 2)))
      let νJ : Measure ℝ := (volume.restrict Ej).withDensity
        (fun z => ENNReal.ofReal (lateralAreaDensity br z))
      have hRestr : (globalWallMeasure br).restrict (Ej ×ˢ univ) = νJ.prod angleHaar := by
        unfold globalWallMeasure
        dsimp only [νJ]
        rw [← Measure.prod_restrict, ← restrict_withDensity measurableSet_Ioo, Measure.restrict_univ]
      rw [hRestr]
      have hFinJ : IsFiniteMeasure νJ := by
        obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := c - R₀) (b := c + R₀)).exists_bound_of_continuousOn
          hDensCont.continuousOn
        refine ⟨?_⟩
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
        calc
          ∫⁻ z in Ej, ENNReal.ofReal (lateralAreaDensity br z)
              ≤ ∫⁻ _z in Ej, ENNReal.ofReal (max Mp 0) := by
                refine setLIntegral_mono' measurableSet_Ioo fun z hz => ENNReal.ofReal_le_ofReal ?_
                have hNonneg : 0 ≤ lateralAreaDensity br z := by
                  unfold lateralAreaDensity
                  exact mul_nonneg (mul_nonneg (by positivity) (hbrp z).le) (Real.sqrt_nonneg _)
                exact ((Real.norm_of_nonneg hNonneg).symm.trans_le
                  (hMp z (Ioo_subset_Icc_self hz))).trans (le_max_left _ _)
          _ = ENNReal.ofReal (max Mp 0) * volume Ej := setLIntegral_const _ _
          _ < ⊤ := by
              change ENNReal.ofReal (max Mp 0) * volume (Ioo (c - R₀) (c + R₀)) < ⊤
              rw [Real.volume_Ioo]
              exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      have : IsFiniteMeasure νJ := hFinJ
      infer_instance
    obtain ⟨B, hB⟩ := hCompact.exists_bound_of_continuousOn hContφ.continuousOn
    have hEjInt : IntegrableOn (fun q : ℝ × Real.Angle => screeningWeight br μ z₀ q.1 *
        ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), g (wallPoint br q.2 q.1)⟫_ℝ)
        (Ej ×ˢ univ) (globalWallMeasure br) := by
      refine Integrable.of_bound hContφ.aestronglyMeasurable (max B 0) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with q hq
      exact (hB q ⟨Ioo_subset_Icc_self hq.1, trivial⟩).trans (le_max_left _ _)
    exact hEjInt.mono_set (by rw [hIjWallEq]; exact prod_mono_left hIjSubEj)
  have hTr_W_int := hTrInt (g := W) hW1.continuousOn
  have hTr_Wt_int := hTrInt (g := W_tilde) (hW1.continuousOn.sub continuousOn_const)
  have hTr_m_int := hTrInt (g := fun _ => m • eAxial) continuousOn_const
  have hSubMom :
      (∫ x in IjSlab, screeningWeight br μ z₀ (x 2) * ⟪compMomentumResidual br T_b x, W x⟫_ℝ) =
      (∫ x in IjSlab, screeningWeight br μ z₀ (x 2) * ⟪compMomentumResidual br T_b x, W_tilde x⟫_ℝ) +
        (∫ x in IjSlab, screeningWeight br μ z₀ (x 2) * ⟪compMomentumResidual br T_b x, m • eAxial⟫_ℝ) := by
    rw [← integral_add hMom_Wt_int hMom_m_int]
    refine setIntegral_congr_fun hMeasIjSlab fun x _ => ?_
    have hAdd : W x = W_tilde x + m • eAxial := by simp [W_tilde]
    rw [hAdd, inner_add_right, mul_add]
  have hSubTr :
      (∫ q in IjWall, screeningWeight br μ z₀ q.1 *
        ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), W (wallPoint br q.2 q.1)⟫_ℝ
          ∂globalWallMeasure br) =
      (∫ q in IjWall, screeningWeight br μ z₀ q.1 *
        ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), W_tilde (wallPoint br q.2 q.1)⟫_ℝ
          ∂globalWallMeasure br) +
        (∫ q in IjWall, screeningWeight br μ z₀ q.1 *
          ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), m • eAxial⟫_ℝ ∂globalWallMeasure br) := by
    rw [← integral_add hTr_Wt_int hTr_m_int]
    have hMeasW : MeasurableSet IjWall := by
      rw [hIjWallEq]; exact hMeasIj.prod MeasurableSet.univ
    refine setIntegral_congr_fun hMeasW fun q _ => ?_
    have hAdd : W (wallPoint br q.2 q.1) = W_tilde (wallPoint br q.2 q.1) + m • eAxial := by
      simp [W_tilde]
    rw [hAdd, inner_add_right, mul_add]
  -- Bound the three `W_tilde` integrals via Cauchy-Schwarz (`integral_mul_norm_le_sqrt`)
  have hY₀_int : IntegrableOn (fun z : ℝ => resEnv z ^ 2) Ej := by
    have hContRes : Continuous resEnv := by
      have hBrC : Continuous br := hbr4.continuous
      have hGrCont : Continuous (gradedSize br) := continuous_gradedSize hbr4
      exact (continuous_const.add (continuous_const.div hBrC (fun z => (hbrp z).ne')).abs).mul
        (hGrCont.pow 2)
    exact (hContRes.pow 2).continuousOn.integrableOn_compact
      (isCompact_Icc (a := c - R₀) (b := c + R₀)) |>.mono_set Ioo_subset_Icc_self
  have hY₀_res_nonneg : ∀ z, 0 ≤ resEnv z := fun z => by
    unfold resEnv
    exact mul_nonneg (by positivity) (sq_nonneg _)
  let Y₀ := Real.sqrt (∫ z in doubledTile br c, resEnv z ^ 2)
  have hY_eq : Y = tileResidualScale * Y₀ := by
    dsimp only [Y, Y₀, residual]
    have hFun : (fun z => (tileResidualScale * resEnv z) ^ 2) =
        fun z => tileResidualScale ^ 2 * resEnv z ^ 2 := by funext z; ring
    rw [hFun, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq tileResidualScale_nonneg]
  have hMomTile :
      R₀ * Real.sqrt (∫ x in Dj, ‖compMomentumResidual br T_b x‖ ^ 2) ≤
        4 * max compMomentumConst 0 * Y₀ := by
    rw [hDjEq]
    have hPt (x : Cartesian) (hx : x ∈ DjR) :
        ‖compMomentumResidual br T_b x‖ ^ 2 ≤
          (4 * max compMomentumConst 0 / R₀) ^ 2 * (resEnv (x 2) ^ 2 / 4 * (1 / br (x 2) ^ 2)) := by
      have hNorm : ‖transversePart x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
      have hxTube : x 0 ^ 2 + x 1 ^ 2 ≤ br (x 2) ^ 2 := by
        rw [← hNorm]
        exact (sq_le_sq₀ (norm_nonneg _) (hbrp _).le).mpr hx.2.le
      have hN := norm_compMomentumResidual_le T_b hbr4 hbrp x hxTube (hGrade' (x 2))
      have hN' : ‖compMomentumResidual br T_b x‖ ≤
          max compMomentumConst 0 * resEnv (x 2) / br (x 2) ^ 2 := by
        refine hN.trans ?_
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hY₀_res_nonneg (x 2))) (sq_nonneg _)
      have hComp := radius_comparable_of_mem_doubledTile (δ := 1 / 40) (by norm_num) (by norm_num)
        hR₀.le hLip (h := br) (c := c) (z := x 2) hx.1
      have hBrInv : (br (x 2))⁻¹ ≤ 2 / R₀ := by
        calc (br (x 2))⁻¹ ≤ (R₀ / 2)⁻¹ := inv_anti₀ (half_pos hR₀) (by linarith [hComp.2])
          _ = 2 / R₀ := by field_simp [hR₀.ne']
      have hSq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hN'
      calc
        ‖compMomentumResidual br T_b x‖ ^ 2
            ≤ (max compMomentumConst 0 * resEnv (x 2)) ^ 2 * ((br (x 2))⁻¹ ^ 2) * ((br (x 2))⁻¹ ^ 2) := by
              refine hSq.trans_eq ?_
              field_simp [(hbrp (x 2)).ne']
        _ ≤ (max compMomentumConst 0 * resEnv (x 2)) ^ 2 * ((2 / R₀) ^ 2) * ((br (x 2))⁻¹ ^ 2) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                ((sq_le_sq₀ (inv_nonneg.mpr (hbrp _).le) (by positivity)).mpr hBrInv)
                (sq_nonneg _)) (sq_nonneg _)
        _ = (4 * max compMomentumConst 0 / R₀) ^ 2 * (resEnv (x 2) ^ 2 / 4 * (1 / br (x 2) ^ 2)) := by
              field_simp [hR₀.ne', (hbrp (x 2)).ne']
              ring
    have hRhsInt : IntegrableOn (fun x : Cartesian =>
        (4 * max compMomentumConst 0 / R₀) ^ 2 * (resEnv (x 2) ^ 2 / 4 * (1 / br (x 2) ^ 2))) DjR := by
      have hCont : ContinuousOn (fun x : Cartesian =>
          (4 * max compMomentumConst 0 / R₀) ^ 2 * (resEnv (x 2) ^ 2 / 4 * (1 / br (x 2) ^ 2)))
          ({y | y 2 ∈ Icc (c - R₀) (c + R₀)} ∩ liftedClosedTube b) := by
        have hBrC : Continuous br := hbr4.continuous
        have hGrCont : Continuous (gradedSize br) := continuous_gradedSize hbr4
        have hResC : Continuous resEnv :=
          (continuous_const.add (continuous_const.div hBrC (fun z => (hbrp z).ne')).abs).mul
            (hGrCont.pow 2)
        have hAxCont := (hResC.comp (EuclideanSpace.proj 2 : Cartesian →L[ℝ] ℝ).continuous)
        have hDenC := hBrC.comp (EuclideanSpace.proj 2 : Cartesian →L[ℝ] ℝ).continuous
        exact (continuous_const.mul ((hAxCont.pow 2).div_const 4 |>.mul
          (continuous_const.div (hDenC.pow 2) fun y => pow_ne_zero 2 (hbrp _).ne'))).continuousOn
      exact hBoxInt hCont
    have hMono := setIntegral_mono_on (by rwa [hDjEq] at hF_sq_int) hRhsInt hMeasDjR hPt
    rw [setIntegral_rampSlab_eq_iterated hbr4.continuous.measurable hMeasEj hRhsInt] at hMono
    have hBallScale (r : ℝ) (hr : 0 < r) :
        (volume : Measure Transverse).real (Metric.ball (0 : Transverse) r) =
          r ^ 2 * (volume : Measure Transverse).real (Metric.ball (0 : Transverse) 1) := by
      have hBall : r • Metric.ball (0 : Transverse) 1 = Metric.ball (0 : Transverse) r := by
        ext y
        simp only [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', Metric.mem_ball,
          dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
        exact ⟨fun h => by simpa only [one_mul] using (inv_mul_lt_iff₀' hr).mp h,
          fun h => (inv_mul_lt_iff₀' hr).mpr (by simpa only [one_mul] using h)⟩
      have hSc := Measure.setIntegral_comp_smul_of_pos (volume : Measure Transverse)
        (fun _ => (1 : ℝ)) (Metric.ball (0 : Transverse) 1) hr
      rw [hBall, finrank_euclideanSpace_fin, smul_eq_mul] at hSc
      simp only [setIntegral_const, smul_eq_mul, mul_one] at hSc
      rw [hSc]
      field_simp [hr.ne']
    have hBall1 : (volume : Measure Transverse).real (Metric.ball (0 : Transverse) 1) ≤ 4 := by
      simpa using volume_ball_transverse_le (by norm_num : (0 : ℝ) ≤ 1)
    have hIter : (∫ z in Ej, ∫ _y in Metric.ball (0 : Transverse) (br z),
        (4 * max compMomentumConst 0 / R₀) ^ 2 * (resEnv z ^ 2 / 4 * (1 / br z ^ 2))) ≤
        (4 * max compMomentumConst 0 / R₀) ^ 2 * ∫ z in Ej, resEnv z ^ 2 := by
      rw [← integral_const_mul]
      have hLeftInt : IntegrableOn (fun z : ℝ =>
          ∫ _y in Metric.ball (0 : Transverse) (br z),
            (4 * max compMomentumConst 0 / R₀) ^ 2 * (resEnv z ^ 2 / 4 * (1 / br z ^ 2))) Ej := by
        have hEqFun : (fun z : ℝ =>
            ∫ _y in Metric.ball (0 : Transverse) (br z),
              (4 * max compMomentumConst 0 / R₀) ^ 2 * (resEnv z ^ 2 / 4 * (1 / br z ^ 2))) =
            fun z => (volume : Measure Transverse).real (Metric.ball (0 : Transverse) 1) / 4 *
              ((4 * max compMomentumConst 0 / R₀) ^ 2 * resEnv z ^ 2) := by
          funext z
          rw [setIntegral_const, smul_eq_mul, hBallScale (br z) (hbrp z)]
          field_simp [(hbrp z).ne']
        rw [hEqFun]
        exact (hY₀_int.const_mul _).const_mul _
      refine setIntegral_mono_on hLeftInt (hY₀_int.const_mul _) hMeasEj fun z _ => ?_
      rw [setIntegral_const, smul_eq_mul, hBallScale (br z) (hbrp z)]
      have h1 : br z ^ 2 * (volume : Measure Transverse).real (Metric.ball (0 : Transverse) 1) *
          ((4 * max compMomentumConst 0 / R₀) ^ 2 * (resEnv z ^ 2 / 4 * (1 / br z ^ 2))) ≤
          br z ^ 2 * 4 *
            ((4 * max compMomentumConst 0 / R₀) ^ 2 * (resEnv z ^ 2 / 4 * (1 / br z ^ 2))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hBall1 (sq_nonneg _)) (by positivity)
      refine h1.trans_eq ?_
      field_simp [(hbrp z).ne']
    have hSq : R₀ ^ 2 * ∫ x in DjR, ‖compMomentumResidual br T_b x‖ ^ 2 ≤
        (4 * max compMomentumConst 0) ^ 2 * ∫ z in doubledTile br c, resEnv z ^ 2 := by
      calc
        R₀ ^ 2 * ∫ x in DjR, ‖compMomentumResidual br T_b x‖ ^ 2
            ≤ R₀ ^ 2 * ((4 * max compMomentumConst 0 / R₀) ^ 2 * ∫ z in Ej, resEnv z ^ 2) :=
              mul_le_mul_of_nonneg_left (hMono.trans hIter) (sq_nonneg _)
        _ = (4 * max compMomentumConst 0) ^ 2 * ∫ z in doubledTile br c, resEnv z ^ 2 := by
              change _ = (4 * max compMomentumConst 0) ^ 2 * ∫ z in Ej, resEnv z ^ 2
              field_simp [hR₀.ne']
    have hSqrt := Real.sqrt_le_sqrt hSq
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR₀.le,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hSqrt
    exact hSqrt
  have hTrTile :
      Real.sqrt R₀ * Real.sqrt (∫ q in Ej ×ˢ univ,
        ‖compTractionResidual br T_b (wallPoint br q.2 q.1)‖ ^ 2 ∂globalWallMeasure br) ≤
        6 * max compTractionConst 0 * Y₀ := by
    rw [hWallIntervalInt hMeasEj Ioo_subset_Icc_self
      (fun q : ℝ × Real.Angle => ‖compTractionResidual br T_b (wallPoint br q.2 q.1)‖ ^ 2)
      (hTrCont.norm.pow 2)]
    have hPt (z : ℝ) (hz : z ∈ Ej) :
        lateralAreaDensity br z * ∫ θ : Real.Angle,
          ‖compTractionResidual br T_b (wallPoint br θ z)‖ ^ 2 ∂angleHaar ≤
        (36 * max compTractionConst 0 ^ 2 / R₀) * resEnv z ^ 2 := by
      have hθ (θ : Real.Angle) :
          ‖compTractionResidual br T_b (wallPoint br θ z)‖ ^ 2 ≤
            (max compTractionConst 0) ^ 2 * resEnv z ^ 2 / br z ^ 2 := by
        have hSurf : (wallPoint br θ z).ofLp 0 ^ 2 + (wallPoint br θ z).ofLp 1 ^ 2 =
            br ((wallPoint br θ z).ofLp 2) ^ 2 := by
          rw [wallPoint_eq]
          calc
            (br z * θ.cos) ^ 2 + (br z * θ.sin) ^ 2 = br z ^ 2 * (θ.cos ^ 2 + θ.sin ^ 2) := by ring
            _ = br z ^ 2 := by rw [Real.Angle.cos_sq_add_sin_sq, mul_one]
        have hzEq : (wallPoint br θ z).ofLp 2 = z := by rw [wallPoint_eq]; rfl
        have hN := norm_compTractionResidual_le T_b hbr4 hbrp hSurf (by rw [hzEq]; exact hGrade' z)
        rw [hzEq] at hN
        have hN' : ‖compTractionResidual br T_b (wallPoint br θ z)‖ ≤
            max compTractionConst 0 * resEnv z / br z :=
          hN.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (hY₀_res_nonneg z)) (hbrp z).le)
        calc
          ‖compTractionResidual br T_b (wallPoint br θ z)‖ ^ 2
              ≤ (max compTractionConst 0 * resEnv z / br z) ^ 2 :=
                (sq_le_sq₀ (norm_nonneg _) (div_nonneg
                  (mul_nonneg (le_max_right _ _) (hY₀_res_nonneg z)) (hbrp z).le)).mpr hN'
          _ = (max compTractionConst 0) ^ 2 * resEnv z ^ 2 / br z ^ 2 := by ring
      have hAng : (∫ θ : Real.Angle,
          ‖compTractionResidual br T_b (wallPoint br θ z)‖ ^ 2 ∂angleHaar) ≤
          (max compTractionConst 0) ^ 2 * resEnv z ^ 2 / br z ^ 2 := by
        have hContAng : Continuous (fun θ : Real.Angle =>
            ‖compTractionResidual br T_b (wallPoint br θ z)‖ ^ 2) :=
          (hTrCont.comp (continuous_const.prodMk continuous_id)).norm.pow 2
        calc
          (∫ θ : Real.Angle, ‖compTractionResidual br T_b (wallPoint br θ z)‖ ^ 2 ∂angleHaar)
              ≤ ∫ _θ : Real.Angle, ((max compTractionConst 0) ^ 2 * resEnv z ^ 2 / br z ^ 2)
                  ∂angleHaar :=
                integral_mono (hContAng.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)) (integrable_const _) hθ
          _ = (max compTractionConst 0) ^ 2 * resEnv z ^ 2 / br z ^ 2 := by
                rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      have hDensNonneg : 0 ≤ lateralAreaDensity br z := by
        unfold lateralAreaDensity
        exact mul_nonneg (mul_nonneg (by positivity) (hbrp z).le) (Real.sqrt_nonneg _)
      have hSqrt2 : Real.sqrt (1 + deriv br z ^ 2) ≤ 2 := by
        have hD := hSlope z
        have h1 : 1 + deriv br z ^ 2 ≤ 4 := by
          have : deriv br z ^ 2 ≤ (1 / 1600) ^ 2 := by
            rw [← sq_abs]
            exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hD
          linarith
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      have hDensBdd : lateralAreaDensity br z ≤ 4 * Real.pi * br z := by
        unfold lateralAreaDensity
        calc
          2 * Real.pi * br z * Real.sqrt (1 + deriv br z ^ 2)
              ≤ 2 * Real.pi * br z * 2 :=
                mul_le_mul_of_nonneg_left hSqrt2
                  (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (hbrp z).le)
          _ = 4 * Real.pi * br z := by ring
      have hComp := radius_comparable_of_mem_doubledTile (δ := 1 / 40) (by norm_num) (by norm_num)
        hR₀.le hLip (h := br) (c := c) (z := z) hz
      have hBrInv : (br z)⁻¹ ≤ 2 / R₀ := by
        calc (br z)⁻¹ ≤ (R₀ / 2)⁻¹ := inv_anti₀ (half_pos hR₀) (by linarith [hComp.2])
          _ = 2 / R₀ := by field_simp [hR₀.ne']
      have hPi : 8 * Real.pi ≤ 36 := by linarith [Real.pi_lt_four]
      calc
        lateralAreaDensity br z * ∫ θ : Real.Angle,
            ‖compTractionResidual br T_b (wallPoint br θ z)‖ ^ 2 ∂angleHaar
            ≤ (4 * Real.pi * br z) * ((max compTractionConst 0) ^ 2 * resEnv z ^ 2 / br z ^ 2) :=
              mul_le_mul hDensBdd hAng (integral_nonneg fun _ => sq_nonneg _)
                (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (hbrp z).le)
        _ = 4 * Real.pi * (max compTractionConst 0) ^ 2 * resEnv z ^ 2 * (br z)⁻¹ := by
              field_simp [(hbrp z).ne']
        _ ≤ 4 * Real.pi * (max compTractionConst 0) ^ 2 * resEnv z ^ 2 * (2 / R₀) :=
              mul_le_mul_of_nonneg_left hBrInv (by positivity)
        _ = (8 * Real.pi) * ((max compTractionConst 0) ^ 2 * resEnv z ^ 2 / R₀) := by ring
        _ ≤ 36 * ((max compTractionConst 0) ^ 2 * resEnv z ^ 2 / R₀) :=
              mul_le_mul_of_nonneg_right hPi (by positivity)
        _ = (36 * max compTractionConst 0 ^ 2 / R₀) * resEnv z ^ 2 := by ring
    have hLhsInt : IntegrableOn (fun z : ℝ => lateralAreaDensity br z *
        ∫ θ : Real.Angle, ‖compTractionResidual br T_b (wallPoint br θ z)‖ ^ 2 ∂angleHaar) Ej := by
      have hDensMeas : AEStronglyMeasurable (lateralAreaDensity br) (volume.restrict Ej) := by
        have hCont : Continuous (lateralAreaDensity br) := by
          unfold lateralAreaDensity
          exact (continuous_const.mul hbr4.continuous).mul
            (Real.continuous_sqrt.comp (continuous_const.add
              (((hbr4.of_le (by norm_num) : ContDiff ℝ 1 br).continuous_deriv_one).pow 2)))
        exact hCont.aestronglyMeasurable
      have hAngMeas : AEStronglyMeasurable (fun z : ℝ =>
          ∫ θ : Real.Angle, ‖compTractionResidual br T_b (wallPoint br θ z)‖ ^ 2 ∂angleHaar)
          (volume.restrict Ej) := by
        have hJoint : Continuous (fun q : ℝ × Real.Angle =>
            ‖compTractionResidual br T_b (wallPoint br q.2 q.1)‖ ^ 2) :=
          (hTrCont.comp (continuous_fst.prodMk continuous_snd)).norm.pow 2
        exact hJoint.aestronglyMeasurable.integral_prod_right'
      refine (hY₀_int.const_mul (36 * max compTractionConst 0 ^ 2 / R₀)).mono'
        (hDensMeas.mul hAngMeas) ?_
      filter_upwards [ae_restrict_mem hMeasEj] with z hz
      rw [Real.norm_of_nonneg (mul_nonneg (by
        unfold lateralAreaDensity
        exact mul_nonneg (mul_nonneg (by positivity) (hbrp z).le) (Real.sqrt_nonneg _))
        (integral_nonneg fun _ => sq_nonneg _))]
      exact hPt z hz
    have hMono := setIntegral_mono_on hLhsInt (hY₀_int.const_mul _) hMeasEj hPt
    rw [integral_const_mul] at hMono
    have hSq : R₀ * ∫ z in Ej, lateralAreaDensity br z *
        ∫ θ : Real.Angle, ‖compTractionResidual br T_b (wallPoint br θ z)‖ ^ 2 ∂angleHaar ≤
        (6 * max compTractionConst 0) ^ 2 * ∫ z in doubledTile br c, resEnv z ^ 2 := by
      calc
        R₀ * _ ≤ R₀ * ((36 * max compTractionConst 0 ^ 2 / R₀) * ∫ z in Ej, resEnv z ^ 2) :=
          mul_le_mul_of_nonneg_left hMono hR₀.le
        _ = (6 * max compTractionConst 0) ^ 2 * ∫ z in doubledTile br c, resEnv z ^ 2 := by
          change _ = (6 * max compTractionConst 0) ^ 2 * ∫ z in Ej, resEnv z ^ 2
          field_simp [hR₀.ne']
          ring
    have hSqrt := Real.sqrt_le_sqrt hSq
    rw [Real.sqrt_mul hR₀.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hSqrt
    exact hSqrt
  have hSumRes : 4 * max compMomentumConst 0 * Y₀ + 6 * max compTractionConst 0 * Y₀ = Y := by
    rw [hY_eq]
    unfold tileResidualScale
    ring
  have hQ_le : Real.sqrt (∫ x in Dj, Q x ^ 2) ≤ unitSlabPressureConstant * (X + Y) :=
    hQ_sq_le.trans (mul_le_mul_of_nonneg_left
      (by linarith [hMomTile, hTrTile, hSumRes]) unitSlabPressureConstant_pos.le)
  have hAxStress :
      Real.sqrt (∫ x in Dj, ‖axialStressColumn Q (fun y => fderiv ℝ W y) x‖ ^ 2) ≤
        (unitSlabPressureConstant + 2 * unitSlabKornConstant) * (X + Y) := by
    have hPtAx (x : Cartesian) :
        ‖axialStressColumn Q (fun y => fderiv ℝ W y) x‖ ≤
          |Q x| + 2 * Real.sqrt (gradientDensity (fderiv ℝ W x)) := by
      have hEq : axialStressColumn Q (fun y => fderiv ℝ W y) x =
          stress 1 (Q x) (fderiv ℝ W x) eAxial := rfl
      rw [hEq]
      unfold stress strain
      have hSplit : ((-Q x • ContinuousLinearMap.id ℝ Cartesian +
            (2 * 1 : ℝ) • ((1 / 2 : ℝ) • (fderiv ℝ W x + ContinuousLinearMap.adjoint (fderiv ℝ W x))))
          eAxial) =
          (-Q x) • eAxial + fderiv ℝ W x eAxial +
            ContinuousLinearMap.adjoint (fderiv ℝ W x) eAxial := by
        simp [smul_smul, add_assoc]
      rw [hSplit]
      have hE : ‖eAxial‖ = 1 := by simp [eAxial, PiLp.norm_single]
      have hN1 : ‖(-Q x) • eAxial‖ = |Q x| := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, hE, mul_one]
      have hN2 : ‖fderiv ℝ W x eAxial‖ ≤ Real.sqrt (gradientDensity (fderiv ℝ W x)) := by
        have hSq : ‖fderiv ℝ W x eAxial‖ ^ 2 ≤ gradientDensity (fderiv ℝ W x) := by
          change ‖fderiv ℝ W x eAxial‖ ^ 2 ≤
            ∑ k : Fin 3, ‖fderiv ℝ W x (EuclideanSpace.single k 1)‖ ^ 2
          exact Finset.single_le_sum (f := fun k : Fin 3 => ‖fderiv ℝ W x (EuclideanSpace.single k 1)‖ ^ 2)
            (fun k _ => sq_nonneg _) (Finset.mem_univ (2 : Fin 3))
        exact (Real.sqrt_le_sqrt hSq).trans_eq' (Real.sqrt_sq (norm_nonneg _))
      have hN3 : ‖ContinuousLinearMap.adjoint (fderiv ℝ W x) eAxial‖ ≤
          Real.sqrt (gradientDensity (fderiv ℝ W x)) := by
        have hSq : ‖ContinuousLinearMap.adjoint (fderiv ℝ W x) eAxial‖ ^ 2 ≤
            gradientDensity (fderiv ℝ W x) := by
          rw [EuclideanSpace.real_norm_sq_eq]
          change ∑ k : Fin 3, ((ContinuousLinearMap.adjoint (fderiv ℝ W x) eAxial).ofLp k) ^ 2 ≤
            ∑ k : Fin 3, ‖fderiv ℝ W x (EuclideanSpace.single k 1)‖ ^ 2
          refine Finset.sum_le_sum fun k _ => ?_
          have hComp : (ContinuousLinearMap.adjoint (fderiv ℝ W x) eAxial).ofLp k =
              ⟪eAxial, fderiv ℝ W x (EuclideanSpace.single k 1)⟫_ℝ := by
            rw [← ContinuousLinearMap.adjoint_inner_left]
            simp [EuclideanSpace.inner_single_right]
          rw [hComp]
          have hCS := abs_real_inner_le_norm eAxial (fderiv ℝ W x (EuclideanSpace.single k 1))
          rw [hE, one_mul] at hCS
          rw [← sq_abs]
          exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hCS
        exact (Real.sqrt_le_sqrt hSq).trans_eq' (Real.sqrt_sq (norm_nonneg _))
      calc
        ‖(-Q x) • eAxial + fderiv ℝ W x eAxial +
            ContinuousLinearMap.adjoint (fderiv ℝ W x) eAxial‖
            ≤ ‖(-Q x) • eAxial + fderiv ℝ W x eAxial‖ +
                ‖ContinuousLinearMap.adjoint (fderiv ℝ W x) eAxial‖ := norm_add_le _ _
        _ ≤ ‖(-Q x) • eAxial‖ + ‖fderiv ℝ W x eAxial‖ +
              ‖ContinuousLinearMap.adjoint (fderiv ℝ W x) eAxial‖ :=
              add_le_add (norm_add_le _ _) le_rfl
        _ ≤ |Q x| + Real.sqrt (gradientDensity (fderiv ℝ W x)) +
              Real.sqrt (gradientDensity (fderiv ℝ W x)) :=
              add_le_add (add_le_add hN1.le hN2) hN3
        _ = |Q x| + 2 * Real.sqrt (gradientDensity (fderiv ℝ W x)) := by ring
    have hQAbsInt : IntegrableOn (fun x => |Q x| ^ 2) Dj := by
      simpa only [sq_abs] using hQ_sq_int
    have hGr4Int : IntegrableOn (fun x => (2 * Real.sqrt (gradientDensity (fderiv ℝ W x))) ^ 2) Dj := by
      have hFun : (fun x => (2 * Real.sqrt (gradientDensity (fderiv ℝ W x))) ^ 2) =
          fun x => 4 * gradientDensity (fderiv ℝ W x) := by
        funext x
        rw [mul_pow, Real.sq_sqrt (gradientDensity_nonneg _)]
        norm_num
      rw [hFun]
      exact hGrad_int.const_mul 4
    have hGrAESM : AEStronglyMeasurable (fun x => Real.sqrt (gradientDensity (fderiv ℝ W x)))
        (volume.restrict Dj) :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hGrad_int.aestronglyMeasurable
    have hCross := integral_mul_norm_le_sqrt (ν := volume.restrict Dj)
      (f := fun x => |Q x|) (g := fun x => 2 * Real.sqrt (gradientDensity (fderiv ℝ W x)))
      (fun _ => abs_nonneg _) (fun _ => by positivity) hQAbsInt hGr4Int
      (((Real.continuous_sqrt.comp_aestronglyMeasurable hQ_sq_int.aestronglyMeasurable).congr
        (Eventually.of_forall fun x => Real.sqrt_sq_eq_abs (Q x))).mul (hGrAESM.const_mul 2))
    have hAxInt : IntegrableOn (fun x => ‖axialStressColumn Q (fun y => fderiv ℝ W y) x‖ ^ 2) Dj := by
      have hCont : ContinuousOn (fun x =>
          ‖axialStressColumn Q (fderivWithin ℝ W (liftedClosedTube b)) x‖ ^ 2)
          ({x | x 2 ∈ Icc (c - R₀) (c + R₀)} ∩ liftedClosedTube b) :=
        ((hStressContOn (hQ0.mono Set.inter_subset_right)
          (hDWCl.mono Set.inter_subset_right)).clm_apply continuousOn_const).norm.pow 2
      rw [hDjEq]
      refine (hBoxInt hCont).congr_fun (fun x hx => ?_) hMeasDjR
      · simp [axialStressColumn, hA_eq x (hDjSubLifted hx)]
    have hSumSq : (∫ x in Dj, ‖axialStressColumn Q (fun y => fderiv ℝ W y) x‖ ^ 2) ≤
        (Real.sqrt (∫ x in Dj, Q x ^ 2) +
          2 * Real.sqrt (∫ x in Dj, gradientDensity (fderiv ℝ W x))) ^ 2 := by
      have hPtSq (x : Cartesian) :
          ‖axialStressColumn Q (fun y => fderiv ℝ W y) x‖ ^ 2 ≤
            |Q x| ^ 2 + 2 * (|Q x| * (2 * Real.sqrt (gradientDensity (fderiv ℝ W x)))) +
              (2 * Real.sqrt (gradientDensity (fderiv ℝ W x))) ^ 2 := by
        have := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hPtAx x)
        linarith
      have hIntRhs : IntegrableOn (fun x =>
          |Q x| ^ 2 + 2 * (|Q x| * (2 * Real.sqrt (gradientDensity (fderiv ℝ W x)))) +
            (2 * Real.sqrt (gradientDensity (fderiv ℝ W x))) ^ 2) Dj :=
        (hQAbsInt.add (hCross.1.const_mul 2)).add hGr4Int
      have hM : (∫ x in Dj, ‖axialStressColumn Q (fun y => fderiv ℝ W y) x‖ ^ 2) ≤
          (∫ x in Dj, Q x ^ 2) + 2 * (∫ x in Dj, |Q x| * (2 * Real.sqrt (gradientDensity (fderiv ℝ W x)))) +
            4 * ∫ x in Dj, gradientDensity (fderiv ℝ W x) := by
        refine (setIntegral_mono_on hAxInt hIntRhs (by rw [hDjEq]; exact hMeasDjR) fun x _ => hPtSq x).trans_eq ?_
        have hAdd1 : (∫ x in Dj, |Q x| ^ 2 + 2 * (|Q x| * (2 * Real.sqrt (gradientDensity (fderiv ℝ W x)))) +
            (2 * Real.sqrt (gradientDensity (fderiv ℝ W x))) ^ 2) =
            (∫ x in Dj, |Q x| ^ 2 + 2 * (|Q x| * (2 * Real.sqrt (gradientDensity (fderiv ℝ W x))))) +
              ∫ x in Dj, (2 * Real.sqrt (gradientDensity (fderiv ℝ W x))) ^ 2 :=
          integral_add (hQAbsInt.add (hCross.1.const_mul 2)) hGr4Int
        have hAdd2 : (∫ x in Dj, |Q x| ^ 2 + 2 * (|Q x| * (2 * Real.sqrt (gradientDensity (fderiv ℝ W x))))) =
            (∫ x in Dj, |Q x| ^ 2) +
              ∫ x in Dj, 2 * (|Q x| * (2 * Real.sqrt (gradientDensity (fderiv ℝ W x)))) :=
          integral_add hQAbsInt (hCross.1.const_mul 2)
        rw [hAdd1, hAdd2, integral_const_mul]
        simp_rw [sq_abs]
        have hG4 : (∫ x in Dj, (2 * Real.sqrt (gradientDensity (fderiv ℝ W x))) ^ 2) =
            4 * ∫ x in Dj, gradientDensity (fderiv ℝ W x) := by
          have : (fun x => (2 * Real.sqrt (gradientDensity (fderiv ℝ W x))) ^ 2) =
              fun x => 4 * gradientDensity (fderiv ℝ W x) := by
            funext x; rw [mul_pow, Real.sq_sqrt (gradientDensity_nonneg _)]; norm_num
          rw [this, integral_const_mul]
        rw [hG4]
      have hC := hCross.2
      simp_rw [sq_abs] at hC
      have hG4Sqrt : Real.sqrt (∫ x in Dj, (2 * Real.sqrt (gradientDensity (fderiv ℝ W x))) ^ 2) =
          2 * Real.sqrt (∫ x in Dj, gradientDensity (fderiv ℝ W x)) := by
        have : (fun x => (2 * Real.sqrt (gradientDensity (fderiv ℝ W x))) ^ 2) =
            fun x => 4 * gradientDensity (fderiv ℝ W x) := by
          funext x; rw [mul_pow, Real.sq_sqrt (gradientDensity_nonneg _)]; norm_num
        rw [this, integral_const_mul, Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by norm_num]
      rw [hG4Sqrt] at hC
      have hIQ : 0 ≤ ∫ x in Dj, Q x ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have hIG : 0 ≤ ∫ x in Dj, gradientDensity (fderiv ℝ W x) :=
        integral_nonneg fun _ => gradientDensity_nonneg _
      calc
        (∫ x in Dj, ‖axialStressColumn Q (fun y => fderiv ℝ W y) x‖ ^ 2)
            ≤ (∫ x in Dj, Q x ^ 2) +
                2 * (Real.sqrt (∫ x in Dj, Q x ^ 2) *
                  (2 * Real.sqrt (∫ x in Dj, gradientDensity (fderiv ℝ W x)))) +
                4 * ∫ x in Dj, gradientDensity (fderiv ℝ W x) := by linarith
        _ = (Real.sqrt (∫ x in Dj, Q x ^ 2) +
              2 * Real.sqrt (∫ x in Dj, gradientDensity (fderiv ℝ W x))) ^ 2 := by
              rw [add_sq, Real.sq_sqrt hIQ, mul_pow, Real.sq_sqrt hIG]
              ring
    have hMain := (Real.sqrt_le_sqrt hSumSq).trans_eq
      (Real.sqrt_sq (by positivity))
    refine hMain.trans ?_
    calc
      Real.sqrt (∫ x in Dj, Q x ^ 2) + 2 * Real.sqrt (∫ x in Dj, gradientDensity (fderiv ℝ W x))
          ≤ unitSlabPressureConstant * (X + Y) + 2 * (unitSlabKornConstant * X) :=
            add_le_add hQ_le (mul_le_mul_of_nonneg_left hGradSqrt (by norm_num))
      _ ≤ unitSlabPressureConstant * (X + Y) + 2 * unitSlabKornConstant * (X + Y) := by
            have hXle : X ≤ X + Y := le_add_of_nonneg_right (Real.sqrt_nonneg _)
            nlinarith [unitSlabKornConstant_pos]
      _ = (unitSlabPressureConstant + 2 * unitSlabKornConstant) * (X + Y) := by ring
  have hExpLe : Real.exp (1 / 100) ≤ 2 := by
    have hNeg := Real.add_one_lt_exp (by norm_num : (-(1 / 100) : ℝ) ≠ 0)
    rw [Real.exp_neg] at hNeg
    have hPos : (0 : ℝ) < -(1 / 100) + 1 := by norm_num
    have hInv := (inv_lt_inv₀ (inv_pos.mpr (Real.exp_pos (1 / 100))) hPos).mpr hNeg
    rw [inv_inv] at hInv
    linarith
  let tw := tileWeight br μ z₀ c
  have htw : 0 ≤ tw := htw0
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  -- Term 1 bound
  have hTerm1 : |∫ x in IjSlab, screeningWeight br μ z₀ (x 2) *
      ⟪compMomentumResidual br T_b x, W_tilde x⟫_ℝ| ≤
      2 * unitSlabKornConstant * tw * X * Y := by
    have hPt1 (x : Cartesian) (hx : x ∈ IjSlab) :
        ‖screeningWeight br μ z₀ (x 2) * ⟪compMomentumResidual br T_b x, W_tilde x⟫_ℝ‖ ≤
          2 * tw * (‖compMomentumResidual br T_b x‖ * ‖W_tilde x‖) := by
      rw [norm_mul, Real.norm_of_nonneg (hWtPos (x 2))]
      have hxEj : x 2 ∈ Ej := hIjSubEj (by rw [hIjSlabEq] at hx; exact hx.1)
      have hWLe : screeningWeight br μ z₀ (x 2) ≤ 2 * tw :=
        (hWtBdd (x 2) hxEj).trans (mul_le_mul_of_nonneg_right hExpLe htw)
      exact mul_le_mul hWLe (abs_real_inner_le_norm _ _) (abs_nonneg _) (mul_nonneg zero_le_two htw)
    have hCS := integral_mul_norm_le_sqrt (ν := volume.restrict Dj)
      (f := fun x => ‖compMomentumResidual br T_b x‖) (g := fun x => ‖W_tilde x‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hF_sq_int hWt_sq_int
      (((Real.continuous_sqrt.comp_aestronglyMeasurable hF_sq_int.aestronglyMeasurable).mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable hWt_sq_int.aestronglyMeasurable)).congr
        (Eventually.of_forall fun x => by
          dsimp only [Pi.mul_apply]
          rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]))
    have hIntProdDj : IntegrableOn (fun x => 2 * tw * (‖compMomentumResidual br T_b x‖ * ‖W_tilde x‖)) Dj :=
      hCS.1.const_mul _
    calc
      |∫ x in IjSlab, screeningWeight br μ z₀ (x 2) * ⟪compMomentumResidual br T_b x, W_tilde x⟫_ℝ|
          = ‖∫ x in IjSlab, screeningWeight br μ z₀ (x 2) *
              ⟪compMomentumResidual br T_b x, W_tilde x⟫_ℝ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in IjSlab, ‖screeningWeight br μ z₀ (x 2) *
              ⟪compMomentumResidual br T_b x, W_tilde x⟫_ℝ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in IjSlab, 2 * tw * (‖compMomentumResidual br T_b x‖ * ‖W_tilde x‖) :=
            setIntegral_mono_on hMom_Wt_int.norm (hIntProdDj.mono_set (by rw [hDjEq]; exact hIjSlabSubDj))
              hMeasIjSlab hPt1
      _ ≤ ∫ x in Dj, 2 * tw * (‖compMomentumResidual br T_b x‖ * ‖W_tilde x‖) :=
            setIntegral_mono_set hIntProdDj
              (Eventually.of_forall fun _ => mul_nonneg (mul_nonneg zero_le_two htw)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
              (by rw [hDjEq]; exact hIjSlabSubDj.eventuallyLE)
      _ = 2 * tw * ∫ x in Dj, ‖compMomentumResidual br T_b x‖ * ‖W_tilde x‖ := integral_const_mul _ _
      _ ≤ 2 * tw * (Real.sqrt (∫ x in Dj, ‖compMomentumResidual br T_b x‖ ^ 2) *
            Real.sqrt (∫ x in Dj, ‖W_tilde x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hCS.2 (mul_nonneg zero_le_two htw)
      _ ≤ 2 * tw * ((4 * max compMomentumConst 0 * Y₀ / R₀) * (R₀ * unitSlabKornConstant * X)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ hWtSqrt (Real.sqrt_nonneg _)
              (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (Real.sqrt_nonneg _)) hR₀.le))
              (mul_nonneg zero_le_two htw)
            exact (le_div_iff₀ hR₀).mpr (by simpa only [mul_comm] using hMomTile)
      _ = 2 * unitSlabKornConstant * tw * X * (4 * max compMomentumConst 0 * Y₀) := by
            field_simp [hR₀.ne']
      _ ≤ 2 * unitSlabKornConstant * tw * X * Y := by
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two unitSlabKornConstant_pos.le) htw) hX0)
            linarith [hSumRes, show 0 ≤ 6 * max compTractionConst 0 * Y₀ by positivity]
  -- Term 2 bound
  have hTerm2 : |∫ q in IjWall, screeningWeight br μ z₀ q.1 *
      ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), W_tilde (wallPoint br q.2 q.1)⟫_ℝ
        ∂globalWallMeasure br| ≤
      4 * unitSlabKornConstant * tw * X * Y := by
    have hEjWallCont : Continuous (fun q : ℝ × Real.Angle =>
        ‖compTractionResidual br T_b (wallPoint br q.2 q.1)‖ ^ 2) :=
      hTrCont.norm.pow 2
    have hWtWallCont : Continuous (fun q : ℝ × Real.Angle =>
        ‖W_tilde (wallPoint br q.2 q.1)‖ ^ 2) :=
      ((hW1.continuousOn.sub continuousOn_const).comp_continuous hWallCont hWallMem).norm.pow 2
    have hFinEj : IsFiniteMeasure ((globalWallMeasure br).restrict (Ej ×ˢ univ)) := by
      have hDensCont : Continuous (lateralAreaDensity br) := by
        unfold lateralAreaDensity
        exact (continuous_const.mul hbr4.continuous).mul
          (Real.continuous_sqrt.comp (continuous_const.add
            (((hbr4.of_le (by norm_num) : ContDiff ℝ 1 br).continuous_deriv_one).pow 2)))
      let νJ : Measure ℝ := (volume.restrict Ej).withDensity
        (fun z => ENNReal.ofReal (lateralAreaDensity br z))
      have hRestr : (globalWallMeasure br).restrict (Ej ×ˢ univ) = νJ.prod angleHaar := by
        unfold globalWallMeasure
        dsimp only [νJ]
        rw [← Measure.prod_restrict, ← restrict_withDensity measurableSet_Ioo, Measure.restrict_univ]
      rw [hRestr]
      have hFinJ : IsFiniteMeasure νJ := by
        obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := c - R₀) (b := c + R₀)).exists_bound_of_continuousOn
          hDensCont.continuousOn
        refine ⟨?_⟩
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
        calc
          ∫⁻ z in Ej, ENNReal.ofReal (lateralAreaDensity br z)
              ≤ ∫⁻ _z in Ej, ENNReal.ofReal (max Mp 0) := by
                refine setLIntegral_mono' measurableSet_Ioo fun z hz => ENNReal.ofReal_le_ofReal ?_
                have hNonneg : 0 ≤ lateralAreaDensity br z := by
                  unfold lateralAreaDensity
                  exact mul_nonneg (mul_nonneg (by positivity) (hbrp z).le) (Real.sqrt_nonneg _)
                exact ((Real.norm_of_nonneg hNonneg).symm.trans_le
                  (hMp z (Ioo_subset_Icc_self hz))).trans (le_max_left _ _)
          _ = ENNReal.ofReal (max Mp 0) * volume Ej := setLIntegral_const _ _
          _ < ⊤ := by
              change ENNReal.ofReal (max Mp 0) * volume (Ioo (c - R₀) (c + R₀)) < ⊤
              rw [Real.volume_Ioo]
              exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      have : IsFiniteMeasure νJ := hFinJ
      infer_instance
    have hEjInt1 : IntegrableOn (fun q : ℝ × Real.Angle =>
        ‖compTractionResidual br T_b (wallPoint br q.2 q.1)‖ ^ 2) (Ej ×ˢ univ)
        (globalWallMeasure br) := by
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod (CompactSpace.isCompact_univ :
        IsCompact (univ : Set Real.Angle))).exists_bound_of_continuousOn hEjWallCont.continuousOn
      refine Integrable.of_bound hEjWallCont.aestronglyMeasurable (max B 0) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with q hq
      exact (hB q ⟨Ioo_subset_Icc_self hq.1, trivial⟩).trans (le_max_left _ _)
    have hEjInt2 : IntegrableOn (fun q : ℝ × Real.Angle =>
        ‖W_tilde (wallPoint br q.2 q.1)‖ ^ 2) (Ej ×ˢ univ) (globalWallMeasure br) := by
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod (CompactSpace.isCompact_univ :
        IsCompact (univ : Set Real.Angle))).exists_bound_of_continuousOn hWtWallCont.continuousOn
      refine Integrable.of_bound hWtWallCont.aestronglyMeasurable (max B 0) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with q hq
      exact (hB q ⟨Ioo_subset_Icc_self hq.1, trivial⟩).trans (le_max_left _ _)
    have hCS := integral_mul_norm_le_sqrt (ν := (globalWallMeasure br).restrict (Ej ×ˢ univ))
      (f := fun q => ‖compTractionResidual br T_b (wallPoint br q.2 q.1)‖)
      (g := fun q => ‖W_tilde (wallPoint br q.2 q.1)‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hEjInt1 hEjInt2
      ((hTrCont.norm.mul
        ((hW1.continuousOn.sub continuousOn_const).comp_continuous hWallCont
          hWallMem).norm).aestronglyMeasurable)
    have hSubWall : IjWall ⊆ Ej ×ˢ univ := by
      rw [hIjWallEq]
      exact prod_mono_left hIjSubEj
    have hMeasW : MeasurableSet IjWall := by
      rw [hIjWallEq]; exact hMeasIj.prod MeasurableSet.univ
    have hPt2 (q : ℝ × Real.Angle) (hq : q ∈ IjWall) :
        ‖screeningWeight br μ z₀ q.1 *
            ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), W_tilde (wallPoint br q.2 q.1)⟫_ℝ‖ ≤
          2 * tw * (‖compTractionResidual br T_b (wallPoint br q.2 q.1)‖ *
            ‖W_tilde (wallPoint br q.2 q.1)‖) := by
      rw [norm_mul, Real.norm_of_nonneg (hWtPos q.1)]
      have hqEj : q.1 ∈ Ej := (hSubWall hq).1
      have hWLe : screeningWeight br μ z₀ q.1 ≤ 2 * tw :=
        (hWtBdd q.1 hqEj).trans (mul_le_mul_of_nonneg_right hExpLe htw)
      exact mul_le_mul hWLe (abs_real_inner_le_norm _ _) (abs_nonneg _) (mul_nonneg zero_le_two htw)
    have hIntProdEj : IntegrableOn (fun q => 2 * tw *
        (‖compTractionResidual br T_b (wallPoint br q.2 q.1)‖ * ‖W_tilde (wallPoint br q.2 q.1)‖))
        (Ej ×ˢ univ) (globalWallMeasure br) := hCS.1.const_mul _
    calc
      |∫ q in IjWall, screeningWeight br μ z₀ q.1 *
          ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), W_tilde (wallPoint br q.2 q.1)⟫_ℝ
            ∂globalWallMeasure br|
          = ‖∫ q in IjWall, screeningWeight br μ z₀ q.1 *
              ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), W_tilde (wallPoint br q.2 q.1)⟫_ℝ
                ∂globalWallMeasure br‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ q in IjWall, ‖screeningWeight br μ z₀ q.1 *
              ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), W_tilde (wallPoint br q.2 q.1)⟫_ℝ‖
                ∂globalWallMeasure br := norm_integral_le_integral_norm _
      _ ≤ ∫ q in IjWall, 2 * tw * (‖compTractionResidual br T_b (wallPoint br q.2 q.1)‖ *
            ‖W_tilde (wallPoint br q.2 q.1)‖) ∂globalWallMeasure br :=
            setIntegral_mono_on hTr_Wt_int.norm (hIntProdEj.mono_set hSubWall) hMeasW hPt2
      _ ≤ ∫ q in Ej ×ˢ univ, 2 * tw * (‖compTractionResidual br T_b (wallPoint br q.2 q.1)‖ *
            ‖W_tilde (wallPoint br q.2 q.1)‖) ∂globalWallMeasure br :=
            setIntegral_mono_set hIntProdEj
              (Eventually.of_forall fun _ => mul_nonneg (mul_nonneg zero_le_two htw)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
              hSubWall.eventuallyLE
      _ = 2 * tw * ∫ q in Ej ×ˢ univ, ‖compTractionResidual br T_b (wallPoint br q.2 q.1)‖ *
            ‖W_tilde (wallPoint br q.2 q.1)‖ ∂globalWallMeasure br := integral_const_mul _ _
      _ ≤ 2 * tw * (Real.sqrt (∫ q in Ej ×ˢ univ,
              ‖compTractionResidual br T_b (wallPoint br q.2 q.1)‖ ^ 2 ∂globalWallMeasure br) *
            Real.sqrt (∫ q in Ej ×ˢ univ,
              ‖W_tilde (wallPoint br q.2 q.1)‖ ^ 2 ∂globalWallMeasure br)) :=
            mul_le_mul_of_nonneg_left hCS.2 (mul_nonneg zero_le_two htw)
      _ ≤ 2 * tw * ((6 * max compTractionConst 0 * Y₀ / Real.sqrt R₀) *
            (2 * Real.sqrt R₀ * unitSlabKornConstant * X)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ hWallWtSqrt (Real.sqrt_nonneg _)
              (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (Real.sqrt_nonneg _))
                (Real.sqrt_nonneg _))) (mul_nonneg zero_le_two htw)
            exact (le_div_iff₀ (Real.sqrt_pos.mpr hR₀)).mpr
              (by simpa only [mul_comm] using hTrTile)
      _ = 4 * unitSlabKornConstant * tw * X * (6 * max compTractionConst 0 * Y₀) := by
            field_simp [(Real.sqrt_pos.mpr hR₀).ne']
            ring
      _ ≤ 4 * unitSlabKornConstant * tw * X * Y := by
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) unitSlabKornConstant_pos.le) htw) hX0)
            linarith [hSumRes, show 0 ≤ 4 * max compMomentumConst 0 * Y₀ by positivity]
  -- Term 3 bound
  have hTerm3 : |∫ x in IjSlab, deriv (screeningWeight br μ z₀) (x 2) *
      ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W_tilde x⟫_ℝ| ≤
      4 * unitSlabKornConstant * (unitSlabPressureConstant + 2 * unitSlabKornConstant) *
        tw * μ * X * (X + Y) := by
    have hAx_Wt_int : IntegrableOn (fun x => deriv (screeningWeight br μ z₀) (x 2) *
        ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W_tilde x⟫_ℝ) IjSlab := by
      have hFun : (fun x => deriv (screeningWeight br μ z₀) (x 2) *
          ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W_tilde x⟫_ℝ) =
          fun x => deriv (screeningWeight br μ z₀) (x 2) *
            ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ -
            m * (deriv (screeningWeight br μ z₀) (x 2) *
              (axialStressColumn Q (fun y => fderiv ℝ W y) x).ofLp 2) := by
        funext x
        have hW : W_tilde x = W x - m • eAxial := rfl
        rw [hW, inner_sub_right, real_inner_smul_right]
        have he : ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, eAxial⟫_ℝ =
            (axialStressColumn Q (fun y => fderiv ℝ W y) x).ofLp 2 := by
          simp [eAxial, EuclideanSpace.inner_single_right]
        rw [he]; ring
      rw [hFun]
      exact hAx_W_int.sub (hAx_2_int.const_mul m)
    have hAxInt : IntegrableOn (fun x => ‖axialStressColumn Q (fun y => fderiv ℝ W y) x‖ ^ 2) Dj := by
      have hCont : ContinuousOn (fun x =>
          ‖axialStressColumn Q (fderivWithin ℝ W (liftedClosedTube b)) x‖ ^ 2)
          ({x | x 2 ∈ Icc (c - R₀) (c + R₀)} ∩ liftedClosedTube b) :=
        ((hStressContOn (hQ0.mono Set.inter_subset_right)
          (hDWCl.mono Set.inter_subset_right)).clm_apply continuousOn_const).norm.pow 2
      rw [hDjEq]
      refine (hBoxInt hCont).congr_fun (fun x hx => ?_) hMeasDjR
      · simp [axialStressColumn, hA_eq x (hDjSubLifted hx)]
    have hCS := integral_mul_norm_le_sqrt (ν := volume.restrict Dj)
      (f := fun x => ‖axialStressColumn Q (fun y => fderiv ℝ W y) x‖) (g := fun x => ‖W_tilde x‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hAxInt hWt_sq_int
      (((Real.continuous_sqrt.comp_aestronglyMeasurable hAxInt.aestronglyMeasurable).mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable hWt_sq_int.aestronglyMeasurable)).congr
        (Eventually.of_forall fun x => by
          dsimp only [Pi.mul_apply]
          rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]))
    have hIntProdDj : IntegrableOn (fun x => (4 * μ / R₀ * tw) *
        (‖axialStressColumn Q (fun y => fderiv ℝ W y) x‖ * ‖W_tilde x‖)) Dj := hCS.1.const_mul _
    have hAE3 : ∀ᵐ x ∂(volume.restrict IjSlab),
        ‖deriv (screeningWeight br μ z₀) (x 2) *
          ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W_tilde x⟫_ℝ‖ ≤
        (4 * μ / R₀ * tw) * (‖axialStressColumn Q (fun y => fderiv ℝ W y) x‖ * ‖W_tilde x‖) := by
      filter_upwards [hDerivWtBdd] with x hxD
      rw [norm_mul, Real.norm_eq_abs]
      have hDLe : |deriv (screeningWeight br μ z₀) (x 2)| ≤ 4 * μ / R₀ * tw :=
        hxD.trans (by
          rw [show 2 * μ / R₀ * Real.exp (1 / 100) * tw = (2 * μ / R₀ * tw) * Real.exp (1 / 100) by ring]
          calc
            (2 * μ / R₀ * tw) * Real.exp (1 / 100) ≤ (2 * μ / R₀ * tw) * 2 :=
              mul_le_mul_of_nonneg_left hExpLe (mul_nonneg (div_nonneg (mul_nonneg zero_le_two hμ0.le) hR₀.le) htw)
            _ = 4 * μ / R₀ * tw := by ring)
      exact mul_le_mul hDLe (abs_real_inner_le_norm _ _) (abs_nonneg _)
        (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hμ0.le) hR₀.le) htw)
    calc
      |∫ x in IjSlab, deriv (screeningWeight br μ z₀) (x 2) *
          ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W_tilde x⟫_ℝ|
          = ‖∫ x in IjSlab, deriv (screeningWeight br μ z₀) (x 2) *
              ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W_tilde x⟫_ℝ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in IjSlab, ‖deriv (screeningWeight br μ z₀) (x 2) *
              ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W_tilde x⟫_ℝ‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ x in IjSlab, (4 * μ / R₀ * tw) *
            (‖axialStressColumn Q (fun y => fderiv ℝ W y) x‖ * ‖W_tilde x‖) :=
            setIntegral_mono_ae_restrict hAx_Wt_int.norm
              (hIntProdDj.mono_set (by rw [hDjEq]; exact hIjSlabSubDj)) hAE3
      _ ≤ ∫ x in Dj, (4 * μ / R₀ * tw) *
            (‖axialStressColumn Q (fun y => fderiv ℝ W y) x‖ * ‖W_tilde x‖) :=
            setIntegral_mono_set hIntProdDj
              (Eventually.of_forall fun _ => mul_nonneg
                (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hμ0.le) hR₀.le) htw)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
              (by rw [hDjEq]; exact hIjSlabSubDj.eventuallyLE)
      _ = (4 * μ / R₀ * tw) * ∫ x in Dj,
            ‖axialStressColumn Q (fun y => fderiv ℝ W y) x‖ * ‖W_tilde x‖ := integral_const_mul _ _
      _ ≤ (4 * μ / R₀ * tw) * (Real.sqrt (∫ x in Dj,
              ‖axialStressColumn Q (fun y => fderiv ℝ W y) x‖ ^ 2) *
            Real.sqrt (∫ x in Dj, ‖W_tilde x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hCS.2
              (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hμ0.le) hR₀.le) htw)
      _ ≤ (4 * μ / R₀ * tw) *
            (((unitSlabPressureConstant + 2 * unitSlabKornConstant) * (X + Y)) *
              (R₀ * unitSlabKornConstant * X)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hAxStress hWtSqrt (Real.sqrt_nonneg _)
              (mul_nonneg (add_nonneg unitSlabPressureConstant_pos.le
                (mul_nonneg zero_le_two unitSlabKornConstant_pos.le)) (add_nonneg hX0 hY0)))
              (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hμ0.le) hR₀.le) htw)
      _ = 4 * unitSlabKornConstant * (unitSlabPressureConstant + 2 * unitSlabKornConstant) *
            tw * μ * X * (X + Y) := by
            field_simp [hR₀.ne']
  -- Combine all three terms
  have hDiffEq :
      (∫ x in IjSlab, screeningWeight br μ z₀ (x 2) * ⟪compMomentumResidual br T_b x, W x⟫_ℝ) -
        (∫ q in IjWall, screeningWeight br μ z₀ q.1 *
          ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), W (wallPoint br q.2 q.1)⟫_ℝ
            ∂globalWallMeasure br) -
        (∫ x in IjSlab, deriv (screeningWeight br μ z₀) (x 2) *
          ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ) =
      (∫ x in IjSlab, screeningWeight br μ z₀ (x 2) *
          ⟪compMomentumResidual br T_b x, W_tilde x⟫_ℝ) -
        (∫ q in IjWall, screeningWeight br μ z₀ q.1 *
          ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), W_tilde (wallPoint br q.2 q.1)⟫_ℝ
            ∂globalWallMeasure br) -
        (∫ x in IjSlab, deriv (screeningWeight br μ z₀) (x 2) *
          ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W_tilde x⟫_ℝ) := by
    rw [hSubMom, hSubTr, hAxCancel, hConstMatch]
    ring
  rw [hDiffEq]
  have h1 := (le_abs_self _).trans hTerm1
  have h2 := (neg_le_abs _).trans hTerm2
  have h3 := (neg_le_abs _).trans hTerm3
  have hK := unitSlabKornConstant_pos
  have hP := unitSlabPressureConstant_pos
  have hK1 : unitSlabKornConstant ≤ (unitSlabKornConstant + 1) ^ 2 := by
    nlinarith only [hK, sq_nonneg unitSlabKornConstant]
  have hP1 : unitSlabPressureConstant ≤ (unitSlabPressureConstant + 1) ^ 2 := by
    nlinarith only [hP, sq_nonneg unitSlabPressureConstant]
  have hOneK : 1 ≤ (unitSlabKornConstant + 1) ^ 2 := by
    nlinarith only [hK, sq_nonneg unitSlabKornConstant]
  have hOneP : 1 ≤ (unitSlabPressureConstant + 1) ^ 2 := by
    nlinarith only [hP, sq_nonneg unitSlabPressureConstant]
  have hKP : unitSlabKornConstant * unitSlabPressureConstant ≤
      (unitSlabKornConstant + 1) ^ 2 * (unitSlabPressureConstant + 1) ^ 2 := by
    gcongr
  have hK2P : unitSlabKornConstant ^ 2 ≤
      (unitSlabKornConstant + 1) ^ 2 * (unitSlabPressureConstant + 1) ^ 2 := by
    calc unitSlabKornConstant ^ 2 ≤ (unitSlabKornConstant + 1) ^ 2 * 1 := by
          nlinarith only [hK, sq_nonneg unitSlabKornConstant]
      _ ≤ (unitSlabKornConstant + 1) ^ 2 * (unitSlabPressureConstant + 1) ^ 2 := by gcongr
  have hC1 : 6 * unitSlabKornConstant ≤ localWeakConstant := by
    unfold localWeakConstant
    calc 6 * unitSlabKornConstant
        ≤ 6 * (unitSlabKornConstant + 1) ^ 2 * 1 := by linarith only [hK1]
      _ ≤ 256 * (unitSlabKornConstant + 1) ^ 2 * (unitSlabPressureConstant + 1) ^ 2 := by
        refine mul_le_mul ?_ hOneP zero_le_one (by positivity)
        exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  have hProd0 : 0 ≤ (unitSlabKornConstant + 1) ^ 2 * (unitSlabPressureConstant + 1) ^ 2 :=
    by positivity
  have hC2 : 4 * unitSlabKornConstant * (unitSlabPressureConstant + 2 * unitSlabKornConstant) ≤
      localWeakConstant := by
    unfold localWeakConstant
    calc 4 * unitSlabKornConstant * (unitSlabPressureConstant + 2 * unitSlabKornConstant)
        = 4 * (unitSlabKornConstant * unitSlabPressureConstant) + 8 * unitSlabKornConstant ^ 2 := by ring
      _ ≤ 4 * ((unitSlabKornConstant + 1) ^ 2 * (unitSlabPressureConstant + 1) ^ 2) +
            8 * ((unitSlabKornConstant + 1) ^ 2 * (unitSlabPressureConstant + 1) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hKP (by norm_num))
            (mul_le_mul_of_nonneg_left hK2P (by norm_num))
      _ ≤ 256 * (unitSlabKornConstant + 1) ^ 2 * (unitSlabPressureConstant + 1) ^ 2 := by
        linarith only [hProd0]
  have hXY : 0 ≤ tw * (X * Y) := mul_nonneg htw (mul_nonneg hX0 hY0)
  have hXXY : 0 ≤ tw * (μ * X * (X + Y)) :=
    mul_nonneg htw (mul_nonneg (mul_nonneg hμ0.le hX0) (add_nonneg hX0 hY0))
  calc
    (∫ x in IjSlab, screeningWeight br μ z₀ (x 2) *
        ⟪compMomentumResidual br T_b x, W_tilde x⟫_ℝ) -
      (∫ q in IjWall, screeningWeight br μ z₀ q.1 *
        ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), W_tilde (wallPoint br q.2 q.1)⟫_ℝ
          ∂globalWallMeasure br) -
      (∫ x in IjSlab, deriv (screeningWeight br μ z₀) (x 2) *
        ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W_tilde x⟫_ℝ)
        ≤ 6 * unitSlabKornConstant * (tw * (X * Y)) +
            4 * unitSlabKornConstant * (unitSlabPressureConstant + 2 * unitSlabKornConstant) *
              (tw * (μ * X * (X + Y))) := by
          calc
            _ ≤ 2 * unitSlabKornConstant * tw * X * Y +
                  4 * unitSlabKornConstant * tw * X * Y +
                  4 * unitSlabKornConstant * (unitSlabPressureConstant + 2 * unitSlabKornConstant) *
                    tw * μ * X * (X + Y) := by linarith only [h1, h2, h3]
            _ = _ := by ring
    _ ≤ localWeakConstant * (tw * (X * Y)) +
          localWeakConstant * (tw * (μ * X * (X + Y))) :=
          add_le_add (mul_le_mul_of_nonneg_right hC1 hXY) (mul_le_mul_of_nonneg_right hC2 hXXY)
    _ = localWeakConstant * tw * (X * Y + μ * X * (X + Y)) := by ring

/-! ### Main Appendix B energy bound for classical periodic Stokes slices -/

set_option maxHeartbeats 1200000 in
theorem windowEnergyEstimate_of_classicalStokes {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 4 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {u : Velocity L} {p : Pressure L} (hs : ClassicalStokes 1 1 h u p)
    {Z ρ M μ c : ℝ} (hρ : 0 < ρ) (hM : 1 ≤ M) (hμ0 : 0 < μ) (hμ : μ ≤ μC) :
    WindowEnergyEstimate (radiusFrame (liftCircle L h) Z ρ)
      (S02.Prop01.tension 1 1 (fun _ => h) (fun _ => u) (fun _ => p) 0 / ρ)
      (windowVelocity u Z ρ c) M μ energyConstant := by
  intro hBand hGrade hδ
  have hL : 0 < L := Fact.out
  let L' : ℝ := ρ⁻¹ * L
  have : Fact (0 < L') := ⟨mul_pos (inv_pos.mpr hρ) hL⟩
  let b := frameRadius h Z ρ hL hρ
  let br := liftCircle L' b
  let u_b := frameVelocity u Z ρ hL hρ
  let p_b := framePressure p Z ρ hL hρ
  let T_b := S02.Prop01.tension 1 1 (fun _ => h) (fun _ => u) (fun _ => p) 0 / ρ
  let W := fun x => liftField L' u_b x - compVelocity br T_b x
  have hEqBr : br = radiusFrame (liftCircle L h) Z ρ :=
    funext (liftCircle_frameRadius h Z ρ hL hρ)
  have hδOrig := hδ
  rw [← hEqBr] at hBand hGrade hδ ⊢
  have hFrame := frame_classicalStokes (hh.of_le (by norm_num)) hp hs Z ρ hρ
  have hbr4 : ContDiff ℝ 4 br := by
    rw [hEqBr]
    exact (hh.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const ρ
  have hbp : ∀ z, 0 < b z := fun z => mul_pos (inv_pos.mpr hρ) (hp _)
  have hbrp : ∀ z, 0 < br z := fun z => hbp (z : AddCircle L')
  have hcb : Continuous b := continuous_coinduced_dom.mpr hbr4.continuous
  have hOpenU : IsOpen (liftedTube b) := isOpen_liftedTube hcb
  have hSubU : liftedTube b ⊆ liftedClosedTube b := fun _ hx => subset_closure hx
  have hv2_comp : ContDiff ℝ 2 (compVelocity br T_b) := contDiff_compVelocity T_b hbr4 hbrp
  have hW1 : ContDiffOn ℝ 1 W (liftedClosedTube b) :=
    hFrame.velocityClosure.sub (hv2_comp.of_le (by norm_num)).contDiffOn
  have hμ400 : μ ≤ 1 / 400 := hμ.trans μC_le_inv400
  have hμAbs : μ ≤ min (1 / 400) (1 + localWeakConstant * (12 * Real.exp (1 / 100)))⁻¹ :=
    le_absorption_of_le_μC (C₀ := localWeakConstant)
      (by unfold localWeakConstant; positivity) le_rfl hμ
  have hSlopeμ : ∀ z, |deriv br z| ≤ μ / 4 := fun z => by
    have h1 : 4 * |deriv br z| ≤ μ := by
      have h := (hδ z).1
      rw [jet, show (1 : ℕ) - 1 = 0 from rfl, pow_zero, one_mul, iteratedDeriv_one] at h
      exact h
    linarith
  have hSlope : ∀ z, |deriv br z| ≤ 1 / 1600 := fun z => (hSlopeμ z).trans (by linarith)
  have hLipμ : ∀ x y, |br x - br y| ≤ (μ / 4) * |x - y| :=
    radius_lipschitz_of_deriv (hbr4.differentiable (by decide)) hSlopeμ
  have hLip1600 : ∀ x y, |br x - br y| ≤ (1 / 1600) * |x - y| :=
    radius_lipschitz_of_deriv (hbr4.differentiable (by decide)) hSlope
  have hLip40 : ∀ x y, |br x - br y| ≤ (1 / 40) * |x - y| := fun x y =>
    (hLip1600 x y).trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  -- Periodic lower and upper bounds on `br`
  have hPerB : Function.Periodic br L' := fun x => by
    change b ((x + L' : ℝ) : AddCircle L') = b (x : AddCircle L')
    simp only [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
  obtain ⟨m_b, hmb_pos, hm_min⟩ : ∃ m_b > 0, ∀ z : ℝ, m_b ≤ br z := by
    obtain ⟨z_min, _, hz_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨(0 : ℝ), left_mem_Icc.mpr (Fact.out : 0 < L').le⟩ hbr4.continuous.continuousOn
    refine ⟨br z_min, hbrp z_min, fun z => ?_⟩
    let y₀ := AddCircle.equivIco L' 0 (z : AddCircle L')
    have hCoe : ((y₀ : ℝ) : AddCircle L') = (z : AddCircle L') := AddCircle.coe_equivIco
    have hEq : br z = br (y₀ : ℝ) := (congrArg b hCoe).symm
    rw [hEq]
    exact hz_min ⟨y₀.2.1, by linarith [y₀.2.2]⟩
  obtain ⟨H_raw, hH_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hbr4.continuous.continuousOn : ContinuousOn br (Icc 0 L'))
  let H_b := max H_raw m_b
  have hHb_pos : 0 < H_b := lt_of_lt_of_le hmb_pos (le_max_right _ _)
  have hMax_b : ∀ z : ℝ, br z ≤ H_b := by
    intro z
    let y₀ := AddCircle.equivIco L' 0 (z : AddCircle L')
    have hCoe : ((y₀ : ℝ) : AddCircle L') = (z : AddCircle L') := AddCircle.coe_equivIco
    have hEq : br z = br (y₀ : ℝ) := (congrArg b hCoe).symm
    rw [hEq]
    exact ((Real.norm_of_nonneg (hbrp _).le).symm.trans_le
      (hH_raw (y₀ : ℝ) ⟨y₀.2.1, by linarith [y₀.2.2]⟩)).trans (le_max_left _ _)
  -- Construct periodic tiling and finite window subcover
  obtain ⟨T, _⟩ := exists_periodic_tiling_of_deriv (Fact.out : 0 < L') (by norm_num : (1 / 1600 : ℝ) < 2)
    hPerB (hbr4.differentiable (by decide)) hbrp hSlope 0
  obtain ⟨J, hJ_iff, hJ_sum⟩ := finite_window_tiles_and_sum_lengths T (δ := 1 / 1600)
    (z := 0) (R := 1) (M := M) (m := m_b) (by norm_num) (by norm_num) one_pos (by linarith)
    hmb_pos hm_min hLip1600 (fun x hx => by
      have := hBand x (by simpa using hx)
      linarith [this.2])
  -- Residual envelope and screened energy bound on every tile `j₀ ∈ J`
  let resEnv : ℝ → ℝ := fun z => (1 + |T_b / br z|) * gradedSize br z ^ 2
  let residual : ℝ → ℝ := fun z => tileResidualScale * resEnv z
  have hResCont : Continuous resEnv := by
    have hGrCont : Continuous (gradedSize br) := continuous_gradedSize hbr4
    exact (continuous_const.add (continuous_const.div hbr4.continuous
      (fun z => (hbrp z).ne')).abs).mul (hGrCont.pow 2)
  have hResidMeas : Measurable residual := (continuous_const.mul hResCont).measurable
  have hResidNonneg : ∀ z, 0 ≤ residual z := fun z =>
    mul_nonneg tileResidualScale_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
  have hBddScr : BddAbove {r : ℝ | ∃ x y, |y| < M + 201 / 100 ∧
      r = Real.exp (-μ * naturalDistance br x y / 4) *
        ((1 + |T_b / br x|) * gradedSize br x ^ 2)} := by
    refine ⟨1 + |T_b| / m_b, ?_⟩
    rintro r ⟨x, y, _, rfl⟩
    have hDistNN : 0 ≤ naturalDistance br x y := abs_nonneg _
    have hExp1 : Real.exp (-μ * naturalDistance br x y / 4) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    have hGr1 : gradedSize br x ^ 2 ≤ 1 := by
      have hG0 : 0 ≤ gradedSize br x := by
        unfold gradedSize
        exact le_max_of_le_left (abs_nonneg _)
      have := (sq_le_sq₀ hG0 one_pos.le).mpr (hGrade x)
      simpa using this
    have hDiv : |T_b / br x| ≤ |T_b| / m_b := by
      rw [abs_div, abs_of_pos (hbrp x)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hmb_pos (hm_min x)
    calc
      Real.exp (-μ * naturalDistance br x y / 4) *
          ((1 + |T_b / br x|) * gradedSize br x ^ 2)
          ≤ 1 * ((1 + |T_b| / m_b) * 1) := by
            refine mul_le_mul hExp1 (mul_le_mul (by linarith) hGr1 (sq_nonneg _) (by positivity))
              (by positivity) (by norm_num)
      _ = 1 + |T_b| / m_b := by ring
  let C_loc := (2 * localWeakConstant * (12 * Real.exp (1 / 100))) ^ 2
  let K₀ : ℝ := 2 * (unitSlabKornConstant ^ 2 * 8 * Real.exp 1 * C_loc * tileResidualScale ^ 2)
  let axial : Cartesian → ℝ := fun x => x.ofLp 2
  have hAxMeas : Measurable axial := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).measurable
  have hTileGradLe (j₀ : ℤ) (hj₀ : j₀ ∈ J) :
      ∫ x in innerSlab T (fun x : Cartesian => x 2) (liftedTube b) j₀,
        gradientDensity (fderiv ℝ W x) ≤
      (unitSlabKornConstant ^ 2 * 8 * Real.exp 1 * C_loc * tileResidualScale ^ 2) *
        br (T.centre j₀) * μ⁻¹ * screenedSize br T_b μ M ^ 2 := by
    obtain ⟨x₀, hx₀Mem, hx₀M⟩ := (hJ_iff j₀).mp hj₀
    have hx₀Band : br x₀ ≤ 2 := (hBand x₀ (by simpa only [sub_zero, mul_one] using hx₀M)).2
    have hCenterWin := (innerTile_subset_expanded_window (δ := 1 / 1600) (by norm_num) (by norm_num)
      one_pos hLip1600 hx₀Mem (by simpa only [mul_one] using hx₀M) (by linarith)).2.1
    let z₀ := T.centre j₀
    have hz₀Win : |z₀| < M + 201 / 100 := by
      simpa only [sub_zero] using hCenterWin.trans_le (by linarith)
    have hPointScr (z : ℝ) :
        screeningWeight br (μ / 4) z₀ z * residual z ≤
          tileResidualScale * screenedSize br T_b μ M := by
      dsimp only [residual]
      rw [mul_left_comm (screeningWeight br (μ / 4) z₀ z) tileResidualScale (resEnv z)]
      refine mul_le_mul_of_nonneg_left ?_ tileResidualScale_nonneg
      have hDistSymm : naturalDistance br z₀ z = naturalDistance br z z₀ := by
        unfold naturalDistance
        rw [intervalIntegral.integral_symm, abs_neg]
      have hMemSet : screeningWeight br (μ / 4) z₀ z * resEnv z ∈
          {r : ℝ | ∃ x y, |y| < M + 201 / 100 ∧
            r = Real.exp (-μ * naturalDistance br x y / 4) *
              ((1 + |T_b / br x|) * gradedSize br x ^ 2)} := by
        refine ⟨z, z₀, hz₀Win, ?_⟩
        unfold screeningWeight resEnv
        rw [hDistSymm]
        ring_nf
      exact le_csSup hBddScr hMemSet
    have hResIntAll := (screening_residual_integral_le (hbr4.of_le (by norm_num)) hbrp hHb_pos
      hMax_b hSlopeμ hμ0 (by linarith) hResidMeas hResidNonneg hPointScr).1
    have hTileStrainInt (j : ℤ) :
        IntegrableOn (fun x => strainDensity (fderiv ℝ W x))
          (doubledSlab T axial (liftedTube b) j)
          (volume.restrict (liftedTube b)) := by
      unfold IntegrableOn
      rw [Measure.restrict_restrict (measurableSet_doubledSlab T hAxMeas hOpenU.measurableSet j),
        inter_eq_left.mpr (fun x hx => hx.1)]
      have hDjEq : doubledSlab T axial (liftedTube b) j =
          rampSlab br (Ioo (T.centre j - br (T.centre j)) (T.centre j + br (T.centre j))) := by
        ext x
        simp only [doubledSlab, rampSlab, mem_liftedTube_iff_transverse, mem_ofPred_eq, doubledTile,
          mem_inter_iff, mem_preimage]
        exact and_comm
      rw [hDjEq]
      exact (tile_unitSlab_estimates hh hp hs hρ hμ400
        hδOrig (T.centre j)).1
    have hTileGInt (j : ℤ) :
        IntegrableOn (fun z => residual z ^ 2) (doubledTile br (T.centre j)) volume :=
      ((continuous_const.mul hResCont).pow 2).continuousOn.integrableOn_compact isCompact_Icc
        |>.mono_set Ioo_subset_Icc_self
    obtain ⟨hInt1, hInt2, hInt3, hInt4, hId⟩ :=
      diff_screenedEnergy_identity hh hp hs Z ρ μ z₀ hρ hμ0
    have hInt1' : Integrable (fun x => screeningWeight br μ z₀ (axial x) * strainDensity (fderiv ℝ W x))
        (volume.restrict (liftedTube b)) := hInt1
    have hHasSum : HasSum (fun j =>
        (∫ x in innerSlab T axial (liftedTube b) j,
          screeningWeight br μ z₀ (axial x) * ⟪compMomentumResidual br T_b x, W x⟫_ℝ) -
        (∫ q in innerSlab T (Prod.fst : ℝ × Real.Angle → ℝ) univ j,
          screeningWeight br μ z₀ q.1 *
            ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), W (wallPoint br q.2 q.1)⟫_ℝ
              ∂globalWallMeasure br) -
        (∫ x in innerSlab T axial (liftedTube b) j,
          deriv (screeningWeight br μ z₀) (axial x) *
            ⟪axialStressColumn (fun x => liftField L' p_b x - compPressure br T_b x)
              (fun y => fderiv ℝ W y) x, W x⟫_ℝ))
        (2 * ∫ x in liftedTube b, screeningWeight br μ z₀ (axial x) * strainDensity (fderiv ℝ W x)) :=
      hasSum_innerSlab_weak_contributions T hAxMeas continuous_fst.measurable
        hOpenU.measurableSet MeasurableSet.univ hInt2 hInt3.integrableOn hInt4
        (by simpa only [Measure.restrict_univ] using hId)
    have hTileWeakLe (j : ℤ) :
        (∫ x in innerSlab T axial (liftedTube b) j,
          screeningWeight br μ z₀ (axial x) * ⟪compMomentumResidual br T_b x, W x⟫_ℝ) -
        (∫ q in innerSlab T (Prod.fst : ℝ × Real.Angle → ℝ) univ j,
          screeningWeight br μ z₀ q.1 *
            ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), W (wallPoint br q.2 q.1)⟫_ℝ
              ∂globalWallMeasure br) -
        (∫ x in innerSlab T axial (liftedTube b) j,
          deriv (screeningWeight br μ z₀) (axial x) *
            ⟪axialStressColumn (fun x => liftField L' p_b x - compPressure br T_b x)
              (fun y => fderiv ℝ W y) x, W x⟫_ℝ) ≤
        localWeakConstant * tileWeight br μ z₀ (T.centre j) *
          (Real.sqrt (∫ x in doubledSlab T axial (liftedTube b) j,
              strainDensity (fderiv ℝ W x) ∂(volume.restrict (liftedTube b))) *
            Real.sqrt (∫ z in doubledTile br (T.centre j), residual z ^ 2) +
            μ * Real.sqrt (∫ x in doubledSlab T axial (liftedTube b) j,
              strainDensity (fderiv ℝ W x) ∂(volume.restrict (liftedTube b))) *
              (Real.sqrt (∫ x in doubledSlab T axial (liftedTube b) j,
                strainDensity (fderiv ℝ W x) ∂(volume.restrict (liftedTube b))) +
                Real.sqrt (∫ z in doubledTile br (T.centre j), residual z ^ 2))) := by
      have hSubEq : (∫ x in doubledSlab T axial (liftedTube b) j,
          strainDensity (fderiv ℝ W x) ∂(volume.restrict (liftedTube b))) =
          ∫ x in doubledSlab T axial (liftedTube b) j, strainDensity (fderiv ℝ W x) := by
        rw [Measure.restrict_restrict (measurableSet_doubledSlab T hAxMeas hOpenU.measurableSet j),
          inter_eq_left.mpr (fun x hx => hx.1)]
      rw [hSubEq]
      exact tile_local_weak_estimate hh hp hs hρ hμ0 hμ400
        (fun z => by simpa only [← hEqBr] using hGrade z)
        hδOrig T z₀ j
    have hScrLe := strainEnergy_le_of_radius_tiling T (C := localWeakConstant) hAxMeas
      hOpenU.measurableSet hbr4.continuous hbrp (by linarith) (by linarith) hLip40
      (by unfold localWeakConstant; positivity) hμ0 hμAbs
      (fun _ => strainDensity_nonneg _) (fun _ => sq_nonneg _) hInt1' hResIntAll
      hTileStrainInt hTileGInt
      (by simpa only [Measure.restrict_restrict hOpenU.measurableSet, inter_self] using hHasSum)
      hTileWeakLe
    have hPreStrainInt : IntegrableOn (fun x => strainDensity (fderiv ℝ W x))
        (axial ⁻¹' Ioo (z₀ - br z₀) (z₀ + br z₀)) (volume.restrict (liftedTube b)) := by
      unfold IntegrableOn
      rw [Measure.restrict_restrict ((measurableSet_Ioo).preimage hAxMeas)]
      have hEqSet : (axial ⁻¹' Ioo (z₀ - br z₀) (z₀ + br z₀)) ∩
          liftedTube b = rampSlab br (Ioo (z₀ - br z₀) (z₀ + br z₀)) := by
        ext x; rfl
      rw [hEqSet]
      exact (tile_unitSlab_estimates hh hp hs hρ hμ400
        hδOrig z₀).1
    have hScrLe' : (∫ x, screeningWeight br μ z₀ (axial x) *
        strainDensity (fderiv ℝ W x) ∂(volume.restrict (liftedTube b))) ≤
        (2 * localWeakConstant * (12 * Real.exp (1 / 100))) ^ 2 *
          ∫ z, screeningWeight br μ z₀ z * residual z ^ 2 := hScrLe
    have hLoc := local_strainEnergy_le hAxMeas (hbr4.of_le (by norm_num)) hbrp hHb_pos hMax_b
      hSlopeμ hμ0 hμ400 (by linarith) hResidMeas hResidNonneg hPointScr
      (sq_nonneg (2 * localWeakConstant * (12 * Real.exp (1 / 100))))
      (fun _ => strainDensity_nonneg _) hPreStrainInt hInt1' hScrLe'
    have hEqPre : (axial ⁻¹' Ioo (z₀ - br z₀) (z₀ + br z₀)) ∩
        liftedTube b = rampSlab br (Ioo (z₀ - br z₀) (z₀ + br z₀)) := by
      ext x; rfl
    rw [Measure.restrict_restrict ((measurableSet_Ioo).preimage hAxMeas), hEqPre] at hLoc
    have hTileEst := tile_unitSlab_estimates hh hp hs hρ hμ400
      hδOrig z₀
    have hGradSq : ∫ x in rampSlab br (Ioo (z₀ - br z₀) (z₀ + br z₀)),
        gradientDensity (fderiv ℝ W x) ≤
        unitSlabKornConstant ^ 2 * ∫ x in rampSlab br (Ioo (z₀ - br z₀) (z₀ + br z₀)),
          strainDensity (fderiv ℝ W x) := by
      have hS0 : 0 ≤ ∫ x in rampSlab br (Ioo (z₀ - br z₀) (z₀ + br z₀)),
          strainDensity (fderiv ℝ W x) := integral_nonneg fun _ => strainDensity_nonneg _
      have hG0 : 0 ≤ ∫ x in rampSlab br (Ioo (z₀ - br z₀) (z₀ + br z₀)),
          gradientDensity (fderiv ℝ W x) := integral_nonneg fun _ => gradientDensity_nonneg _
      have hSq := (sq_le_sq₀ (Real.sqrt_nonneg _)
        (mul_nonneg unitSlabKornConstant_pos.le (Real.sqrt_nonneg _))).mpr hTileEst.2.2.2.2.2.1
      rwa [Real.sq_sqrt hG0, mul_pow, Real.sq_sqrt hS0] at hSq
    have hInnerSub : innerSlab T (fun x : Cartesian => x 2) (liftedTube b) j₀ ⊆
        rampSlab br (Ioo (z₀ - br z₀) (z₀ + br z₀)) := by
      intro x hx
      have hAbs := abs_sub_le_of_mem_innerTile hx.2
      have hLt : |x 2 - z₀| < br z₀ := hAbs.trans_lt (by linarith [hbrp z₀])
      exact ⟨abs_lt.mp hLt |>.imp (fun h1 => by linarith) (fun h2 => by linarith),
        mem_liftedTube_iff_transverse.mp hx.1⟩
    have hTileGradInt₀ : IntegrableOn (fun x => gradientDensity (fderiv ℝ W x))
        (rampSlab br (Ioo (z₀ - br z₀) (z₀ + br z₀))) := hTileEst.2.1
    have hMonoGrad : ∫ x in innerSlab T (fun x : Cartesian => x 2) (liftedTube b) j₀,
        gradientDensity (fderiv ℝ W x) ≤
        ∫ x in rampSlab br (Ioo (z₀ - br z₀) (z₀ + br z₀)), gradientDensity (fderiv ℝ W x) :=
      setIntegral_mono_set hTileGradInt₀ (Eventually.of_forall fun _ => gradientDensity_nonneg _)
        hInnerSub.eventuallyLE
    have hStrainTile : ∫ x in rampSlab br (Ioo (z₀ - br z₀) (z₀ + br z₀)),
        strainDensity (fderiv ℝ W x) ≤
        br z₀ * (8 * Real.exp 1 * C_loc * (tileResidualScale * screenedSize br T_b μ M) ^ 2 / μ) := by
      have := mul_le_mul_of_nonneg_left hLoc (hbrp z₀).le
      rwa [← mul_assoc, mul_inv_cancel₀ (hbrp z₀).ne', one_mul] at this
    calc
      ∫ x in innerSlab T (fun x : Cartesian => x 2) (liftedTube b) j₀,
          gradientDensity (fderiv ℝ W x)
          ≤ unitSlabKornConstant ^ 2 * ∫ x in rampSlab br (Ioo (z₀ - br z₀) (z₀ + br z₀)),
              strainDensity (fderiv ℝ W x) := hMonoGrad.trans hGradSq
      _ ≤ unitSlabKornConstant ^ 2 *
            (br z₀ * (8 * Real.exp 1 * C_loc *
              (tileResidualScale * screenedSize br T_b μ M) ^ 2 / μ)) :=
            mul_le_mul_of_nonneg_left hStrainTile (sq_nonneg _)
      _ = (unitSlabKornConstant ^ 2 * 8 * Real.exp 1 * C_loc * tileResidualScale ^ 2) *
            br z₀ * μ⁻¹ * screenedSize br T_b μ M ^ 2 := by ring
  -- Bound `defectEnergy` on `windowDomain br M`
  have hOpenWin : IsOpen (windowDomain br M) := by
    have h1 : IsOpen {x : Cartesian | |x.ofLp 2| < M} :=
      isOpen_lt (EuclideanSpace.proj 2 : Cartesian →L[ℝ] ℝ).continuous.abs continuous_const
    have h2 : IsOpen {x : Cartesian | x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 < br (x.ofLp 2) ^ 2} :=
      isOpen_lt ((EuclideanSpace.proj 0 : Cartesian →L[ℝ] ℝ).continuous.pow 2 |>.add
        ((EuclideanSpace.proj 1 : Cartesian →L[ℝ] ℝ).continuous.pow 2))
        (hbr4.continuous.comp (EuclideanSpace.proj 2 : Cartesian →L[ℝ] ℝ).continuous |>.pow 2)
    exact h1.inter h2
  have hWinSubTube : windowDomain br M ⊆ liftedTube b := fun x hx => by
    rw [mem_liftedTube_iff_transverse]
    have hNorm : ‖transversePart x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
    rw [← sq_lt_sq₀ (norm_nonneg _) (hbrp _).le, hNorm]
    exact hx.2
  have hDefectEq : defectEnergy br (windowVelocity u Z ρ 0) M (compWindowMatrix br T_b) =
      ∫⁻ x in windowDomain br M, ENNReal.ofReal (gradientDensity (fderiv ℝ W x)) := by
    unfold defectEnergy
    refine setLIntegral_congr_fun hOpenWin.measurableSet fun x hx => ?_
    have hV0 : windowVelocity u Z ρ 0 = liftField L' u_b :=
      funext fun y => (liftField_frameVelocity u Z ρ hL hρ y).symm
    have hCompW := windowGradient_compVelocity_eq T_b M hbr4 hbrp hx
    rw [← hCompW]
    have hd1 : DifferentiableAt ℝ (liftField L' u_b) x :=
      ((hFrame.velocityInterior.of_le (by norm_num)).contDiffAt
        (hOpenU.mem_nhds (hWinSubTube hx))).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (compVelocity br T_b) x := hv2_comp.differentiable (by decide) _
    have hMatDiff (j i : Fin 3) :
        (windowGradient br (windowVelocity u Z ρ 0) M x -
          windowGradient br (compVelocity br T_b) M x) j i =
          (fderiv ℝ W x (EuclideanSpace.single j 1)).ofLp i := by
      change ((fderivWithin ℝ (windowVelocity u Z ρ 0) (windowDomain br M) x)
          (EuclideanSpace.single j 1)).ofLp i -
          ((fderivWithin ℝ (compVelocity br T_b) (windowDomain br M) x)
            (EuclideanSpace.single j 1)).ofLp i = _
      rw [hV0, fderivWithin_of_isOpen hOpenWin hx, fderivWithin_of_isOpen hOpenWin hx]
      have hSub : fderiv ℝ W x = fderiv ℝ (liftField L' u_b) x - fderiv ℝ (compVelocity br T_b) x :=
        fderiv_sub hd1 hd2
      rw [hSub]
      simp
    unfold matrixEnergy gradientDensity
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hMatDiff j i]
    rfl
  have hDefectLe : defectEnergy br (windowVelocity u Z ρ 0) M (compWindowMatrix br T_b) ≤
      ENNReal.ofReal (K₀ * ((M + 3) * μ⁻¹ * screenedSize br T_b μ M ^ 2)) := by
    rw [hDefectEq, ← lintegral_indicator hOpenWin.measurableSet]
    let f : Cartesian → ℝ≥0∞ := fun x => ENNReal.ofReal (gradientDensity (fderiv ℝ W x))
    have hCover : ∀ x : Cartesian,
        (windowDomain br M).indicator f x ≤
          ∑ j₀ ∈ J, (innerSlab T (fun y : Cartesian => y 2) (liftedTube b) j₀).indicator f x := by
      intro x
      by_cases hx : x ∈ windowDomain br M
      · rw [Set.indicator_of_mem hx]
        obtain ⟨j₀, hj₀⟩ := T.covers (x 2)
        have hj₀J : j₀ ∈ J := (hJ_iff j₀).mpr ⟨x 2, hj₀, by simpa using hx.1⟩
        have hxSlab : x ∈ innerSlab T (fun y : Cartesian => y 2) (liftedTube b) j₀ :=
          ⟨hWinSubTube hx, hj₀⟩
        calc
          f x = (innerSlab T (fun y : Cartesian => y 2) (liftedTube b) j₀).indicator f x :=
                (Set.indicator_of_mem hxSlab f).symm
          _ ≤ ∑ j ∈ J, (innerSlab T (fun y : Cartesian => y 2) (liftedTube b) j).indicator f x :=
                Finset.single_le_sum
                  (f := fun j => (innerSlab T (fun y : Cartesian => y 2) (liftedTube b) j).indicator f x)
                  (fun j _ => zero_le) hj₀J
      · rw [Set.indicator_of_notMem hx]
        exact zero_le
    have hMeasTile (j₀ : ℤ) :
        MeasurableSet (innerSlab T (fun y : Cartesian => y 2) (liftedTube b) j₀) :=
      measurableSet_innerSlab T (EuclideanSpace.proj 2 : Cartesian →L[ℝ] ℝ).continuous.measurable
        hOpenU.measurableSet j₀
    have hInnerSub (j₀ : ℤ) :
        innerSlab T (fun y : Cartesian => y 2) (liftedTube b) j₀ ⊆
          rampSlab br (Ioo (T.centre j₀ - br (T.centre j₀)) (T.centre j₀ + br (T.centre j₀))) := by
      intro x hx
      have hAbs := abs_sub_le_of_mem_innerTile hx.2
      have hLt : |x 2 - T.centre j₀| < br (T.centre j₀) :=
        hAbs.trans_lt (by linarith [hbrp (T.centre j₀)])
      exact ⟨abs_lt.mp hLt |>.imp (fun h1 => by linarith) (fun h2 => by linarith),
        mem_liftedTube_iff_transverse.mp hx.1⟩
    have hTileGradInt (j₀ : ℤ) :
        IntegrableOn (fun x => gradientDensity (fderiv ℝ W x))
          (innerSlab T (fun y : Cartesian => y 2) (liftedTube b) j₀) :=
      (tile_unitSlab_estimates hh hp hs hρ hμ400
        hδOrig (T.centre j₀)).2.1.mono_set (hInnerSub j₀)
    have hLIntLe :
        (∫⁻ x, (windowDomain br M).indicator f x) ≤
          ∑ j₀ ∈ J, ENNReal.ofReal (∫ x in innerSlab T (fun y : Cartesian => y 2) (liftedTube b) j₀,
            gradientDensity (fderiv ℝ W x)) := by
      calc
        (∫⁻ x, (windowDomain br M).indicator f x)
            ≤ ∫⁻ x, ∑ j₀ ∈ J,
                (innerSlab T (fun y : Cartesian => y 2) (liftedTube b) j₀).indicator f x :=
              lintegral_mono hCover
        _ = ∑ j₀ ∈ J, ∫⁻ x,
              (innerSlab T (fun y : Cartesian => y 2) (liftedTube b) j₀).indicator f x :=
              lintegral_finsetSum' _ fun j₀ _ =>
                (aemeasurable_indicator_iff (hMeasTile j₀)).mpr
                  ((hTileGradInt j₀).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
        _ = ∑ j₀ ∈ J, ENNReal.ofReal
              (∫ x in innerSlab T (fun y : Cartesian => y 2) (liftedTube b) j₀,
                gradientDensity (fderiv ℝ W x)) := by
              refine Finset.sum_congr rfl fun j₀ _ => ?_
              rw [lintegral_indicator (hMeasTile j₀)]
              exact (ofReal_integral_eq_lintegral_ofReal (hTileGradInt j₀)
                (Eventually.of_forall fun _ => gradientDensity_nonneg _)).symm
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg fun _ => gradientDensity_nonneg _)]
      at hLIntLe
    refine hLIntLe.trans (ENNReal.ofReal_le_ofReal ?_)
    let coeff := unitSlabKornConstant ^ 2 * 8 * Real.exp 1 * C_loc * tileResidualScale ^ 2
    calc
      ∑ j₀ ∈ J, ∫ x in innerSlab T (fun y : Cartesian => y 2) (liftedTube b) j₀,
          gradientDensity (fderiv ℝ W x)
          ≤ ∑ j₀ ∈ J, coeff * br (T.centre j₀) * μ⁻¹ * screenedSize br T_b μ M ^ 2 :=
            Finset.sum_le_sum fun j₀ hj₀ => hTileGradLe j₀ hj₀
      _ = coeff * (∑ j₀ ∈ J, br (T.centre j₀)) * μ⁻¹ * screenedSize br T_b μ M ^ 2 := by
            rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.mul_sum]
      _ ≤ coeff * (2 * (M + 2.01) * 1) * μ⁻¹ * screenedSize br T_b μ M ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hJ_sum (by positivity)) (by positivity)) (sq_nonneg _)
      _ ≤ K₀ * ((M + 3) * μ⁻¹ * screenedSize br T_b μ M ^ 2) := by
            have hM3 : 2 * (M + 2.01) * 1 ≤ 2 * (M + 3) := by linarith
            calc
              coeff * (2 * (M + 2.01) * 1) * μ⁻¹ * screenedSize br T_b μ M ^ 2
                  ≤ coeff * (2 * (M + 3)) * μ⁻¹ * screenedSize br T_b μ M ^ 2 :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hM3 (by positivity)) (by positivity)) (sq_nonneg _)
              _ = K₀ * ((M + 3) * μ⁻¹ * screenedSize br T_b μ M ^ 2) := by
                    dsimp only [K₀, coeff]
                    ring
  have hWinComp : ∀ x ∈ windowDomain br M,
      matrixEnergy (compWindowMatrix br T_b x -
        AppB.WindowEnergy.stretchMatrix (AppB.WindowEnergy.axialStrain br T_b (x.ofLp 2))) ≤
      max (4 * compGradientConst) 0 * localSize br T_b M ^ 2 := by
    intro x hx
    have hCG := compGradient_window_le T_b M hbr4 hbrp hBand hGrade x hx
    rw [windowGradient_compVelocity_eq T_b M hbr4 hbrp hx] at hCG
    exact hCG.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hWinZero := windowEnergy_le_of_screenedComparison (compWindowMatrix br T_b) hM hμ0
    (by positivity) (le_max_right _ _) (hbr4.differentiable (by decide)) hBand hGrade
    hDefectLe hWinComp
  have hWinShift : windowEnergy br T_b (windowVelocity u Z ρ c) M =
      windowEnergy br T_b (windowVelocity u Z ρ 0) M := by
    unfold windowEnergy
    refine setLIntegral_congr_fun hOpenWin.measurableSet fun x hx => ?_
    have hVSub : windowVelocity u Z ρ c = fun y => windowVelocity u Z ρ 0 y - EuclideanSpace.single 2 c := by
      funext y
      ext i
      fin_cases i <;> simp [windowVelocity, PiLp.sub_apply]
    have hV0Diff : DifferentiableAt ℝ (windowVelocity u Z ρ 0) x := by
      have hV0 : windowVelocity u Z ρ 0 = liftField L' u_b :=
        funext fun y => (liftField_frameVelocity u Z ρ hL hρ y).symm
      rw [hV0]
      exact ((hFrame.velocityInterior.of_le (by norm_num)).contDiffAt
        (hOpenU.mem_nhds (hWinSubTube hx))).differentiableAt one_ne_zero
    have hFderivEq :
        fderivWithin ℝ (windowVelocity u Z ρ c) (windowDomain br M) x =
          fderivWithin ℝ (windowVelocity u Z ρ 0) (windowDomain br M) x := by
      rw [hVSub, fderivWithin_of_isOpen hOpenWin hx, fderivWithin_of_isOpen hOpenWin hx,
        fderiv_sub_const]
    rw [hFderivEq]
  rw [hWinShift]
  refine hWinZero.trans (ENNReal.ofReal_le_ofReal ?_)
  have hCoeff : max (3 * K₀) (96 * (max (4 * compGradientConst) 0 + 14)) ≤ energyConstant :=
    le_rfl
  exact mul_le_mul_of_nonneg_right hCoeff (by positivity)

end

end DropFormation.Manuscript.AppF.Lemma03LocalEstimates
