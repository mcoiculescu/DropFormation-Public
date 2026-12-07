import DropFormation.Manuscript.AppA.Lemma03EndExtension
import DropFormation.Manuscript.AppA.Lemma03MollifierConvergence
import DropFormation.Manuscript.AppB.Lemma01AverageDerivative
import DropFormation.Manuscript.AppC.WindowSetting
import DropFormation.Manuscript.AppC.Lemma02TubeDecay
import DropFormation.Manuscript.AppC.Lemma03PhysicalCapillaryLoad
import DropFormation.Manuscript.AppC.Lemma03PhysicalWallLoad
import DropFormation.Manuscript.AppC.Lemma03SectionalForce
import DropFormation.Manuscript.AppC.Lemma03SectionalL2
import DropFormation.Manuscript.AppC.Lemma03TubeAverage
import DropFormation.Manuscript.AppC.Lemma03WallPolar
import DropFormation.Manuscript.AppC.Lemma03WeakTestEndExtension
import DropFormation.Manuscript.AppC.Prop01GraphL2
import DropFormation.Manuscript.AppC.Prop01GraphWeakPullback
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# WindowSetting bridges for Lemma C.3

Provides the `WindowSetting` interface pieces for `AppC/Lemma03.lean` that do
not depend on the slab Korn inequality:
1. Agreement of `WindowSetting.stretchingGradient` and `Prop01GraphBoundary.stretchGradient`.
2. Existence of a continuous representative for `WindowSetting.sectionMean` of any
   `H¹_loc` field on `graphTube h`, and axial-shift normalization to `m(0) = 0`.
3. The divergence identity on `graphTube h` for the constant background stress
   `stretchStress 1 e` paired with any `IsTubeTest` field.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Interval Pointwise Topology

namespace DropFormation.Manuscript.AppC.Lemma03WindowBridge

open AppA.Lemma03AffineTransport
open AppA.Lemma03EndExtension (weakDerivative_restrict)
open AppA.Lemma03LocalMollify (WeakDerivative contDiff_mollify fderiv_mollify_eq mollify)
open AppA.Lemma03MollifierConvergence (tendsto_eLpNorm_mollify_sub)
open AppA.Lemma03PhysicalH1 (weakDerivative_congr)
open AppB.Lemma01AverageDerivative (contDiff_one_orthogonalAverage)
open AppB.Lemma01MeanSubtraction (axialUnit)
open AppB.Lemma01OrthogonalAction (angleHaar reflection rotation rotation_real)
open AppB.Lemma01VectorAverage (orthogonalAverage rotationAverage vectorPull)
open Lemma02RampCancellation (rampSlab measurableSet_rampSlab)
open Lemma02Stress (frobeniusPairing)
open Lemma02TubeDecay (EndSupportedWeakTraction)
open Lemma03CapillaryBound (capillaryResidual)
open Lemma03PhysicalCapillaryLoad
open Lemma03PhysicalWallLoad
open Lemma03WallPolar
open Lemma03WeakTestEndExtension (integral_graphTube_eq_rampSlab_of_endSupport
  memLp_graphTube_of_endSupport weakDerivative_graphTube_of_endSupport)
open Prop01GraphBoundary
open Prop01GraphChange
open Prop01GraphL2
open Prop01GraphSurfaceMeasure (graphWallMeasure wallParameters)
open Prop01GraphWeakPullback
open S02.Prop01Balance (sectionPoint)
open WindowSetting

noncomputable section

theorem stretchingGradient_eq_stretchGradient (e : ℝ) :
    stretchingGradient e = stretchGradient e := by
  ext v i
  rw [stretchingGradient_apply]
  fin_cases i <;>
    (simp [stretchingRate, stretchGradient, axialProjection_apply, axialVector]; try ring)

theorem stretchingVelocity_eq_stretchGradient (e : ℝ) (x : Cartesian) :
    stretchingVelocity e x = stretchGradient e x := by
  rw [stretchingVelocity, stretchingGradient_eq_stretchGradient]

/-! ### Continuous section mean for `H¹_loc` fields on `graphTube h` -/

private theorem graphChart_sectionPoint {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hc : Continuous h)
    (hh : ∀ z, 0 < h z) (y : Transverse) (z : ℝ) :
    graphChart hR hc hh (sectionPoint y z) = sectionPoint ((h z / R) • y) z := by
  ext i
  fin_cases i <;> rfl

private theorem ball_smul_unit {r : ℝ} (hr : 0 < r) :
    r • Metric.ball (0 : Transverse) 1 = Metric.ball (0 : Transverse) r := by
  ext y
  rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne', Metric.mem_ball, Metric.mem_ball,
    dist_zero_right, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  constructor <;> intro h
  · rw [inv_mul_lt_one₀ hr] at h; exact h
  · rw [inv_mul_lt_one₀ hr]; exact h

private theorem sectionMean_eq_unitDisc_integral {h : ℝ → ℝ} (hc : Continuous h)
    (hh : ∀ z, 0 < h z) (u : Cartesian → Cartesian) (z : ℝ) :
    sectionMean h u z =
      (∫ y in Metric.ball (0 : Transverse) 1,
        u (graphChart zero_lt_one hc hh (sectionPoint y z)) 2) / Real.pi := by
  have hz : 0 < h z := hh z
  have hFinrank : Module.finrank ℝ Transverse = 2 := by
    simp [Transverse]
  have hScaled : (∫ y in Metric.ball (0 : Transverse) 1,
      u (graphChart zero_lt_one hc hh (sectionPoint y z)) 2) =
      ((h z) ^ 2)⁻¹ * ∫ y in Metric.ball (0 : Transverse) (h z), u (sectionPoint y z) 2 := by
    have hEq : (fun y : Transverse => u (graphChart zero_lt_one hc hh (sectionPoint y z)) 2) =
        fun y : Transverse => u (sectionPoint (h z • y) z) 2 := by
      funext y
      rw [graphChart_sectionPoint zero_lt_one hc hh, div_one]
    rw [hEq]
    have hs := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure Transverse))
      (fun y : Transverse => u (sectionPoint y z) 2) (Metric.ball (0 : Transverse) 1) hz
    rw [hFinrank, ball_smul_unit hz, smul_eq_mul] at hs
    exact hs
  unfold sectionMean
  rw [hScaled]
  field_simp [Real.pi_ne_zero, hz.ne']

private theorem exists_compact_primitive {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (hqK : HasCompactSupport q) (hIntegral : (∫ x, q x) = 0) :
    ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ HasCompactSupport P ∧ deriv P = q := by
  obtain ⟨a, ha⟩ := hqK.bddBelow
  obtain ⟨b, hb⟩ := hqK.bddAbove
  let A := min a b - 1
  let B := max a b + 1
  let P (x : ℝ) := ∫ t in A..x, q t
  have hD (x : ℝ) : HasDerivAt P (q x) x :=
    intervalIntegral.integral_hasDerivAt_right (hq.continuous.intervalIntegrable A x)
      hq.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuous.continuousAt
  have hd : deriv P = q := funext fun x => (hD x).deriv
  have hP : ContDiff ℝ ∞ P := contDiff_infty_iff_deriv.mpr
    ⟨fun x => (hD x).differentiableAt, by rwa [hd]⟩
  refine ⟨P, hP, HasCompactSupport.of_support_subset_isCompact (K := Icc A B) isCompact_Icc ?_, hd⟩
  intro x hx
  by_contra hOutside
  have hA : A < a := by dsimp [A]; linarith [min_le_left a b]
  have hB : b < B := by dsimp [B]; linarith [le_max_right a b]
  rcases not_and_or.mp hOutside with hLeft | hRight
  · apply hx
    have hxA : x ≤ A := le_of_lt (lt_of_not_ge hLeft)
    have hZero : EqOn q (fun _ => 0) [[A, x]] := by
      intro y hy
      rw [uIcc_comm, uIcc_of_le hxA] at hy
      exact image_eq_zero_of_notMem_tsupport fun hz => (not_lt_of_ge (ha hz)) (hy.2.trans_lt hA)
    change (∫ t in A..x, q t) = 0
    rw [intervalIntegral.integral_congr hZero, intervalIntegral.integral_zero]
  · apply hx
    have hBx : B < x := lt_of_not_ge hRight
    have hAx : A ≤ x := by
      dsimp only [A, B] at hBx ⊢
      linarith [min_le_left a b, le_max_left a b]
    change (∫ t in A..x, q t) = 0
    rw [intervalIntegral.integral_of_le hAx, setIntegral_eq_integral_of_forall_compl_eq_zero,
      hIntegral]
    intro y hy
    exact image_eq_zero_of_notMem_tsupport fun hz =>
      hy ⟨hA.trans_le (ha hz), (hb hz).trans (hB.trans hBx).le⟩

theorem ae_eq_const_of_integral_deriv_mul_eq_zero {F : ℝ → ℝ}
    (hF : LocallyIntegrable F volume)
    (hWeak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, deriv φ x * F x) = 0) :
    ∃ c : ℝ, F =ᵐ[volume] fun _ => c := by
  let bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let β := bump.normed (volume : Measure ℝ)
  have hβ : ContDiff ℝ ∞ β := bump.contDiff_normed
  have hβK : HasCompactSupport β := bump.hasCompactSupport_normed
  have hβMean : (∫ x, β x) = 1 := bump.integral_normed
  let c := ∫ x, β x * F x
  have hPair (φ : ℝ → ℝ) (hφ : Continuous φ) (hφK : HasCompactSupport φ) :
      Integrable (fun x => φ x * F x) := by
    obtain ⟨B, hB⟩ := hφK.exists_bound_of_continuousOn hφ.continuousOn
    have hLoc : IntegrableOn F (tsupport φ) := hF.integrableOn_isCompact hφK
    have hOn : IntegrableOn (fun x => φ x * F x) (tsupport φ) := by
      refine (hLoc.norm.const_mul (max B 0)).mono'
        ((hφ.aestronglyMeasurable.restrict).mul hLoc.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (isClosed_tsupport φ).measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hB x hx).trans (le_max_left _ _)) (abs_nonneg _)
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero hOn ?_
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  refine ⟨c, ?_⟩
  have hLocal : LocallyIntegrable (fun x => F x - c) volume :=
    hF.sub (locallyIntegrable_const c)
  have he := ae_eq_zero_of_integral_contDiff_smul_eq_zero hLocal (fun φ hφ hφK => by
    let m := ∫ x, φ x
    let q := φ - m • β
    have hq : ContDiff ℝ ∞ q := hφ.sub (contDiff_const.smul hβ)
    have hscaled : HasCompactSupport (fun x => m * β x) := hβK.mul_left
    have hqK : HasCompactSupport q := hφK.sub hscaled
    have hqMean : (∫ x, q x) = 0 := by
      change (∫ x, φ x - m * β x) = 0
      rw [integral_sub (hφ.continuous.integrable_of_hasCompactSupport hφK)
        ((hβ.continuous.integrable_of_hasCompactSupport hβK).const_mul m),
        integral_const_mul, hβMean, mul_one, sub_self]
    obtain ⟨P, hP, hPK, hD⟩ := exists_compact_primitive hq hqK hqMean
    have hEq := hWeak P hP hPK
    rw [hD] at hEq
    change (∫ x, (φ x - m * β x) * F x) = 0 at hEq
    simp_rw [sub_mul, mul_assoc m] at hEq
    rw [integral_sub (hPair φ hφ.continuous hφK)
      ((hPair β hβ.continuous hβK).const_mul m), integral_const_mul] at hEq
    change (∫ x, φ x * (F x - c)) = 0
    simp_rw [mul_sub]
    exact (integral_sub (hPair φ hφ.continuous hφK)
      ((hφ.continuous.integrable_of_hasCompactSupport hφK).mul_const c)).trans (by
        rw [integral_mul_const]
        exact hEq))
  exact he.mono fun _ hx => sub_eq_zero.mp hx

private theorem rampSlab_eq_preimage_Ioo {h : ℝ → ℝ} (a b : ℝ) :
    rampSlab h (Ioo a b) = graphTube h ∩ (EuclideanSpace.proj (2 : Fin 3)) ⁻¹' Ioo a b := by
  ext x
  exact ⟨fun hx => ⟨hx.2, hx.1⟩, fun hx => ⟨hx.2, hx.1⟩⟩

private theorem isOpen_rampSlab_Ioo {h : ℝ → ℝ} (hc : Continuous h) (a b : ℝ) :
    IsOpen (rampSlab h (Ioo a b)) := by
  rw [rampSlab_eq_preimage_Ioo]
  exact (isOpen_graphTube hc).inter (isOpen_Ioo.preimage (EuclideanSpace.proj (2 : Fin 3)).continuous)

private theorem graphChart_preimage_rampSlab {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ}
    (hc : Continuous h) (hh : ∀ z, 0 < h z) (J : Set ℝ) :
    graphChart hR hc hh ⁻¹' rampSlab h J = rampSlab (fun _ => R) J := by
  ext x
  change (x 2 ∈ J ∧ graphChart hR hc hh x ∈ graphTube h) ↔ (x 2 ∈ J ∧ x ∈ graphTube (fun _ => R))
  have ht : graphChart hR hc hh x ∈ graphTube h ↔ x ∈ graphTube (fun _ => R) := by
    change x ∈ graphChart hR hc hh ⁻¹' graphTube h ↔ _
    rw [graphChart_preimage_tube hR hc hh]
  exact and_congr_right fun _ => ht

private theorem mem_unitTube_iff {y : Transverse} {z : ℝ} :
    sectionPoint y z ∈ graphTube (fun _ => 1) ↔ y ∈ Metric.ball (0 : Transverse) 1 := by
  have hy : (WithLp.toLp 2 ![y 0, y 1] : Transverse) = y := by
    ext i
    fin_cases i <;> rfl
  change ‖(WithLp.toLp 2 ![y 0, y 1] : Transverse)‖ < 1 ↔ _
  rw [hy, Metric.mem_ball, dist_zero_right]

private theorem mem_unitSlab_iff {J : Set ℝ} {y : Transverse} {z : ℝ} :
    sectionPoint y z ∈ rampSlab (fun _ => 1) J ↔ z ∈ J ∧ y ∈ Metric.ball (0 : Transverse) 1 := by
  change (z ∈ J ∧ sectionPoint y z ∈ graphTube (fun _ => 1)) ↔ _
  rw [mem_unitTube_iff]

private theorem sectionPoint_cartesianSplit (p : Transverse × ℝ) :
    (cartesianSplit (Fin.last 2)).symm p = sectionPoint p.1 p.2 := by
  rw [cartesianSplit_symm_apply, Fin.insertNth_last']
  ext i
  fin_cases i <;> rfl

open Classical in
private theorem integrableOn_unitSlab_iff {J : Set ℝ} (hJ : MeasurableSet J)
    {F : Cartesian → ℝ} :
    IntegrableOn F (rampSlab (fun _ => 1) J) ↔
      Integrable (fun p : Transverse × ℝ =>
        if p.2 ∈ J ∧ p.1 ∈ Metric.ball (0 : Transverse) 1 then F (sectionPoint p.1 p.2) else 0)
        ((volume : Measure Transverse).prod (volume : Measure ℝ)) := by
  let U := rampSlab (fun _ => 1) J
  have hU : MeasurableSet U :=
    Lemma02RampCancellation.measurableSet_rampSlab measurable_const hJ
  let e := (cartesianSplit (Fin.last 2)).toHomeomorph.toMeasurableEquiv.symm
  have hMP : MeasurePreserving e ((volume : Measure Transverse).prod (volume : Measure ℝ)) volume :=
    (measurePreserving_cartesianSplit (Fin.last 2)).symm _
  have hEq : (fun p : Transverse × ℝ => U.indicator F (sectionPoint p.1 p.2)) =
      fun p => if p.2 ∈ J ∧ p.1 ∈ Metric.ball (0 : Transverse) 1 then F (sectionPoint p.1 p.2) else 0 := by
    funext p
    by_cases hp : p.2 ∈ J ∧ p.1 ∈ Metric.ball (0 : Transverse) 1
    · rw [indicator_of_mem (mem_unitSlab_iff.2 hp)]
      simp only [hp, and_self, ↓reduceIte]
    · rw [indicator_of_notMem (fun h => hp (mem_unitSlab_iff.1 h))]
      simp only [hp, ↓reduceIte]
  change IntegrableOn F U volume ↔ _
  rw [← integrable_indicator_iff hU, ← hMP.integrable_comp_emb e.measurableEmbedding]
  have hEq2 : ((U.indicator F) ∘ e) =
      fun p : Transverse × ℝ => U.indicator F (sectionPoint p.1 p.2) :=
    funext fun p => congrArg (U.indicator F) (sectionPoint_cartesianSplit p)
  rw [hEq2, hEq]

open Classical in
private theorem integrableOn_section_of_unitSlab {J : Set ℝ} (hJ : MeasurableSet J)
    {F : Cartesian → ℝ} (hI : IntegrableOn F (rampSlab (fun _ => 1) J)) :
    IntegrableOn (fun z => ∫ y in Metric.ball (0 : Transverse) 1, F (sectionPoint y z)) J := by
  have hInd := (integrableOn_unitSlab_iff hJ).1 hI
  have hProd := hInd.integral_prod_right
  rw [← integrable_indicator_iff hJ]
  refine hProd.congr (Eventually.of_forall fun z => ?_)
  dsimp only
  by_cases hz : z ∈ J
  · rw [indicator_of_mem hz]
    have hSlice : (fun y : Transverse =>
        if z ∈ J ∧ y ∈ Metric.ball (0 : Transverse) 1 then F (sectionPoint y z) else 0) =
        (Metric.ball (0 : Transverse) 1).indicator (fun y => F (sectionPoint y z)) := by
      funext y
      by_cases hy : y ∈ Metric.ball (0 : Transverse) 1 <;> simp [hz, hy]
    rw [hSlice, integral_indicator Metric.isOpen_ball.measurableSet]
  · rw [indicator_of_notMem hz]
    have hSlice : (fun y : Transverse =>
        if z ∈ J ∧ y ∈ Metric.ball (0 : Transverse) 1 then F (sectionPoint y z) else 0) = 0 := by
      funext y
      simp [hz]
    rw [hSlice]
    exact integral_zero Transverse ℝ

open Classical in
private theorem integral_unitSlab_eq_iterated {J : Set ℝ} (hJ : MeasurableSet J)
    {F : Cartesian → ℝ} (hI : IntegrableOn F (rampSlab (fun _ => 1) J)) :
    (∫ x in rampSlab (fun _ => 1) J, F x) =
      ∫ z in J, ∫ y in Metric.ball (0 : Transverse) 1, F (sectionPoint y z) := by
  let U := rampSlab (fun _ => 1) J
  have hU : MeasurableSet U :=
    Lemma02RampCancellation.measurableSet_rampSlab measurable_const hJ
  let e := (cartesianSplit (Fin.last 2)).toHomeomorph.toMeasurableEquiv.symm
  have hMP : MeasurePreserving e ((volume : Measure Transverse).prod (volume : Measure ℝ)) volume :=
    (measurePreserving_cartesianSplit (Fin.last 2)).symm _
  have hInd : Integrable (fun p : Transverse × ℝ => U.indicator F (sectionPoint p.1 p.2))
      ((volume : Measure Transverse).prod (volume : Measure ℝ)) := by
    have hp := (hMP.integrable_comp_emb e.measurableEmbedding).2 ((integrable_indicator_iff hU).2 hI)
    have hEq : ((U.indicator F) ∘ e) =
        fun p : Transverse × ℝ => U.indicator F (sectionPoint p.1 p.2) :=
      funext fun p => congrArg (U.indicator F) (sectionPoint_cartesianSplit p)
    exact hEq ▸ hp
  have hSlice (z : ℝ) : (fun y : Transverse => U.indicator F (sectionPoint y z)) =
      if z ∈ J then (Metric.ball (0 : Transverse) 1).indicator (fun y => F (sectionPoint y z))
      else 0 := by
    funext y
    by_cases hz : z ∈ J
    · simp only [hz, ↓reduceIte]
      by_cases hy : y ∈ Metric.ball (0 : Transverse) 1
      · rw [indicator_of_mem (mem_unitSlab_iff.2 ⟨hz, hy⟩), indicator_of_mem hy]
      · rw [indicator_of_notMem (fun h => hy (mem_unitSlab_iff.1 h).2), indicator_of_notMem hy]
    · simp only [hz, ↓reduceIte]
      rw [indicator_of_notMem (fun h => hz (mem_unitSlab_iff.1 h).1)]
      rfl
  calc
    _ = ∫ x, U.indicator F x := (integral_indicator hU).symm
    _ = ∫ p : Transverse × ℝ, U.indicator F (sectionPoint p.1 p.2) := by
      have hp := hMP.integral_comp' (g := U.indicator F)
      have hEq : (fun p : Transverse × ℝ => U.indicator F (e p)) =
          fun p => U.indicator F (sectionPoint p.1 p.2) :=
        funext fun p => congrArg (U.indicator F) (sectionPoint_cartesianSplit p)
      exact hp.symm.trans (integral_congr_ae (Eventually.of_forall fun p => congrFun hEq p))
    _ = ∫ z, ∫ y : Transverse, U.indicator F (sectionPoint y z) := integral_prod_symm _ hInd
    _ = ∫ z, (if z ∈ J then ∫ y in Metric.ball (0 : Transverse) 1, F (sectionPoint y z) else 0) := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [hSlice z]
      by_cases hz : z ∈ J
      · simp [hz, integral_indicator Metric.isOpen_ball.measurableSet]
      · simp [hz]
    _ = ∫ z in J, ∫ y in Metric.ball (0 : Transverse) 1, F (sectionPoint y z) := by
      rw [← integral_indicator hJ]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ J <;> simp [hz]

private theorem graphChart_quasiMeasurePreserving {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ}
    (hc : ContDiff ℝ 1 h) (hh : ∀ z, 0 < h z) {U : Set Cartesian} (hU : MeasurableSet U) :
    Measure.QuasiMeasurePreserving (graphChart hR hc.continuous hh)
      (volume.restrict U) (volume.restrict (graphChart hR hc.continuous hh '' U)) := by
  let F := graphChart hR hc.continuous hh
  refine ⟨F.continuous.measurable, Measure.AbsolutelyContinuous.mk fun A hA hZero => ?_⟩
  rw [Measure.map_apply F.continuous.measurable hA,
    Measure.restrict_apply (hA.preimage F.continuous.measurable)]
  rw [Measure.restrict_apply hA, inter_comm] at hZero
  have hInt : (∫⁻ x in U ∩ F ⁻¹' A, ENNReal.ofReal |(fderiv ℝ F x).det|) = 0 := by
    have hDer (x : Cartesian) (_ : x ∈ U ∩ F ⁻¹' A) :
        HasFDerivWithinAt F (fderiv ℝ F x) (U ∩ F ⁻¹' A) x :=
      ((graphChart_contDiff hR hc hh).differentiable_one x).hasFDerivAt.hasFDerivWithinAt
    have hImg := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (hU.inter (hA.preimage F.continuous.measurable)) hDer F.injective.injOn (fun _ => 1)
    have hSub : F '' (U ∩ F ⁻¹' A) ⊆ F '' U ∩ A := by
      rintro y ⟨x, ⟨hxU, hxA⟩, rfl⟩
      exact ⟨⟨x, hxU, rfl⟩, hxA⟩
    have hZeroImg : (∫⁻ _ in F '' (U ∩ F ⁻¹' A), (1 : ℝ≥0∞)) = 0 := by
      rw [setLIntegral_one]
      exact measure_mono_null hSub hZero
    rw [hZeroImg] at hImg
    simpa only [mul_one] using hImg.symm
  have hPosDet (x : Cartesian) : 0 < |(fderiv ℝ F x).det| := by
    rw [← AppA.Lemma01Piola.jacobian, graphChart_jacobian hR hc hh x]
    exact sq_pos_of_pos (div_pos (hh (x 2)) hR)
  have hAE : ∀ᵐ x ∂volume.restrict (U ∩ F ⁻¹' A),
      ENNReal.ofReal |(fderiv ℝ F x).det| = 0 :=
    (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp ((ContinuousLinearMap.continuous_det.comp
      ((graphChart_contDiff hR hc hh).continuous_fderiv one_ne_zero)).abs.measurable))).1 hInt
  have hEmpty : volume (U ∩ F ⁻¹' A) = 0 := by
    rw [ae_restrict_iff' (hU.inter (hA.preimage F.continuous.measurable))] at hAE
    refine measure_mono_null (fun x hx => ?_) hAE
    intro hEq
    exact (hPosDet x).ne' ((ENNReal.ofReal_eq_zero.1 (hEq hx)).antisymm (abs_nonneg _))
  simpa only [inter_comm] using hEmpty

private theorem ae_eq_pullback {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hc : ContDiff ℝ 1 h)
    (hh : ∀ z, 0 < h z) {E : Type*} {Ω : Set Cartesian} (hΩ : MeasurableSet Ω)
    {u u' : Cartesian → E} (hu : u =ᵐ[volume.restrict Ω] u') :
    u ∘ graphChart hR hc.continuous hh =ᵐ[volume.restrict (graphChart hR hc.continuous hh ⁻¹' Ω)]
      u' ∘ graphChart hR hc.continuous hh := by
  let F := graphChart hR hc.continuous hh
  have hImg : F '' (F ⁻¹' Ω) = Ω := Set.image_preimage_eq _ F.surjective
  have hQMP := graphChart_quasiMeasurePreserving hR hc hh (hΩ.preimage F.continuous.measurable)
  rw [hImg] at hQMP
  exact hQMP.ae_eq_comp hu

private theorem intervalIntegral_mul_primitive_fubini {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {g ψ : ℝ → ℝ} (hg : IntegrableOn g (Icc a b))
    (hψ : ContDiff ℝ 1 ψ) (hψa : ψ a = 0) (hψb : ψ b = 0) :
    (∫ z in a..b, deriv ψ z * (∫ t in (0 : ℝ)..z, g t)) =
      -(∫ z in a..b, ψ z * g z) := by
  have hab : a ≤ b := ha.trans hb
  have hgInt {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
      IntervalIntegrable g volume x y :=
    (hg.mono_set (uIcc_subset_Icc hx hy)).intervalIntegrable
  have h0 : (0 : ℝ) ∈ Icc a b := ⟨ha, hb⟩
  have haM : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbM : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hg0a : IntervalIntegrable g volume 0 a := hgInt h0 haM
  have hDerivψ : Continuous (deriv ψ) := hψ.continuous_deriv_one
  have hSplit (z : ℝ) (hz : z ∈ Icc a b) :
      (∫ t in (0 : ℝ)..z, g t) = (∫ t in (0 : ℝ)..a, g t) + ∫ t in a..z, g t :=
    (intervalIntegral.integral_add_adjacent_intervals hg0a (hgInt haM hz)).symm
  have hConstTerm : (∫ z in a..b, deriv ψ z * (∫ t in (0 : ℝ)..a, g t)) = 0 := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z _ => (hψ.differentiable_one z).hasDerivAt)
        (hDerivψ.intervalIntegrable a b), hψb, hψa, sub_self, zero_mul]
  let ν : Measure ℝ := volume.restrict (Ioc a b)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (measure_Ioc_lt_top).ne
  have hgν : Integrable g ν := hg.mono_set Ioc_subset_Icc_self
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hDerivψ.continuousOn
  have hB₀ : 0 ≤ max B 0 := le_max_right _ _
  let K (p : ℝ × ℝ) : ℝ := if p.2 ≤ p.1 then deriv ψ p.1 * g p.2 else 0
  have hK_meas : AEStronglyMeasurable K (ν.prod ν) := by
    have hEq : K = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => deriv ψ p.1 * g p.2) := by
      funext p
      by_cases hle : p.2 ≤ p.1 <;> simp [K, hle]
    rw [hEq]
    refine AEStronglyMeasurable.indicator ?_ (measurableSet_le measurable_snd measurable_fst)
    exact (hDerivψ.measurable.comp measurable_fst).aestronglyMeasurable.mul
      (hgν.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hK_int : Integrable K (ν.prod ν) := by
    have hDom : Integrable (fun p : ℝ × ℝ => max B 0 * ‖g p.2‖) (ν.prod ν) :=
      ((integrable_const (1 : ℝ)).mul_prod (hgν.norm.const_mul (max B 0))).congr
        (Eventually.of_forall fun p => by simp)
    refine hDom.mono' hK_meas ?_
    have hProdMem : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν), p.1 ∈ Ioc a b := by
      dsimp only [ν]
      rw [Measure.prod_restrict]
      exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono fun p hp => hp.1
    filter_upwards [hProdMem] with p hp1mem
    have hp1 : |deriv ψ p.1| ≤ max B 0 := by
      have hp1' := hB p.1 (Ioc_subset_Icc_self hp1mem)
      rw [Real.norm_eq_abs] at hp1'
      exact hp1'.trans (le_max_left _ _)
    by_cases hle : p.2 ≤ p.1
    · simp only [K, hle, ↓reduceIte, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hp1 (abs_nonneg _)
    · simp only [K, hle, ↓reduceIte, norm_zero]
      exact mul_nonneg hB₀ (norm_nonneg _)
  have hLHS_eq : (∫ z in a..b, deriv ψ z * ∫ t in a..z, g t) =
      ∫ z, ∫ t, K (z, t) ∂ν ∂ν := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
    have hzIcc : z ∈ Icc a b := Ioc_subset_Icc_self hz
    rw [intervalIntegral.integral_of_le hzIcc.1, ← integral_const_mul]
    symm
    change (∫ t in Ioc a b, K (z, t)) = ∫ t in Ioc a z, deriv ψ z * g t
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht1 : t ∈ Ioc a z
    · have ht2 : t ∈ Ioc a b := Ioc_subset_Ioc_right hz.2 ht1
      rw [indicator_of_mem ht2, indicator_of_mem ht1]
      simp [K, ht1.2]
    · rw [indicator_of_notMem ht1]
      by_cases ht2 : t ∈ Ioc a b
      · rw [indicator_of_mem ht2]
        have hgt : ¬ t ≤ z := fun hle => ht1 ⟨ht2.1, hle⟩
        simp [K, hgt]
      · rw [indicator_of_notMem ht2]
  have hRHS_eq : (∫ t, ∫ z, K (z, t) ∂ν ∂ν) = -(∫ t in a..b, ψ t * g t) := by
    rw [intervalIntegral.integral_of_le hab, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have hIcc_eq : (volume : Measure ℝ).restrict (Ioc t b) = volume.restrict (Ici t ∩ Ioc a b) := by
      apply Measure.restrict_congr_set
      have h1 : (Ioc t b : Set ℝ) =ᵐ[volume] Icc t b := Ioc_ae_eq_Icc
      have h2 : (Ici t ∩ Ioc a b : Set ℝ) = Icc t b := by
        ext z
        simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
        exact ⟨fun ⟨hzt, _, hzb⟩ => ⟨hzt, hzb⟩, fun ⟨hzt, hzb⟩ => ⟨hzt, ht.1.trans_le hzt, hzb⟩⟩
      rw [h2]
      exact h1
    calc
      (∫ z in Ioc a b, K (z, t)) = ∫ z in Ici t ∩ Ioc a b, deriv ψ z * g t := by
        rw [← integral_indicator measurableSet_Ioc,
          ← integral_indicator (measurableSet_Ici.inter measurableSet_Ioc)]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz1 : z ∈ Ici t ∩ Ioc a b
        · rw [indicator_of_mem hz1.2, indicator_of_mem hz1]
          have hle : t ≤ z := hz1.1
          simp [K, hle]
        · rw [indicator_of_notMem hz1]
          by_cases hz2 : z ∈ Ioc a b
          · rw [indicator_of_mem hz2]
            have hgt : ¬ t ≤ z := fun hle => hz1 ⟨hle, hz2⟩
            simp [K, hgt]
          · rw [indicator_of_notMem hz2]
      _ = ∫ z in Ioc t b, deriv ψ z * g t := by rw [← hIcc_eq]
      _ = (∫ z in t..b, deriv ψ z) * g t := by
        rw [← intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_mul_const]
      _ = (ψ b - ψ t) * g t := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun z _ => (hψ.differentiable_one z).hasDerivAt)
          (hDerivψ.intervalIntegrable t b)]
      _ = -(ψ t * g t) := by rw [hψb, zero_sub, neg_mul]
  have hFubini := integral_integral_swap (f := fun z t => K (z, t)) hK_int
  have hSplitInt : (∫ z in a..b, deriv ψ z * ∫ t in (0 : ℝ)..z, g t) =
      (∫ z in a..b, deriv ψ z * ∫ t in (0 : ℝ)..a, g t) +
      (∫ z in a..b, deriv ψ z * ∫ t in a..z, g t) := by
    have h1 : IntervalIntegrable (fun z => deriv ψ z * ∫ t in (0 : ℝ)..a, g t) volume a b :=
      (hDerivψ.mul_const _).intervalIntegrable a b
    have h2 : IntervalIntegrable (fun z => deriv ψ z * ∫ t in a..z, g t) volume a b := by
      have hgU : IntegrableOn g [[a, b]] := by rwa [uIcc_of_le hab]
      have hgPrim : ContinuousOn (fun z => ∫ t in a..z, g t) (Icc a b) := by
        rw [← uIcc_of_le hab]
        exact intervalIntegral.continuousOn_primitive_interval hgU
      exact (hDerivψ.continuousOn.mul hgPrim).intervalIntegrable_of_Icc hab
    rw [← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le hab] at hz
    rw [hSplit z hz, mul_add]
  rw [hSplitInt, hConstTerm, zero_add, hLHS_eq, hFubini, hRHS_eq]

private def projT : Cartesian →L[ℝ] Transverse :=
  (ContinuousLinearMap.fst ℝ Transverse ℝ).comp
    (cartesianSplit (Fin.last 2)).toContinuousLinearEquiv.toContinuousLinearMap

private def proj₂ : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)

@[simp] private theorem projT_apply (x : Cartesian) (i : Fin 2) :
    projT x i = x i.castSucc := by
  fin_cases i <;> rfl

@[simp] private theorem projT_add_smul_e2 (x : Cartesian) (t : ℝ) :
    projT (x + t • (EuclideanSpace.single 2 1 : Cartesian)) = projT x := by
  ext i
  fin_cases i <;> simp [projT_apply]

private theorem norm_sq_eq_projT_add_sq (x : Cartesian) :
    ‖x‖ ^ 2 = ‖projT x‖ ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, projT_apply, Fin.castSucc_zero,
    Fin.castSucc_one, Fin.isValue]

private def radialBump (k : ℕ) : ContDiffBump (0 : Transverse) where
  rIn := 1 - 2 / ((k : ℝ) + 3)
  rOut := 1 - 1 / ((k : ℝ) + 3)
  rIn_pos := by
    have hk : (3 : ℝ) ≤ (k : ℝ) + 3 := by linarith
    have : 2 / ((k : ℝ) + 3) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hk
    linarith
  rIn_lt_rOut := by
    have hk : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    have hlt : 1 / ((k : ℝ) + 3) < 2 / ((k : ℝ) + 3) :=
      div_lt_div_of_pos_right (by norm_num) hk
    linarith only [hlt]

@[simp] private theorem radialBump_rIn (k : ℕ) :
    (radialBump k).rIn = 1 - 2 / ((k : ℝ) + 3) := rfl

@[simp] private theorem radialBump_rOut (k : ℕ) :
    (radialBump k).rOut = 1 - 1 / ((k : ℝ) + 3) := rfl

private theorem section_weak_deriv_eq
    {v : Cartesian → Cartesian} {G : Cartesian → Cartesian →L[ℝ] Cartesian}
    {f g : ℝ → ℝ}
    (hf_def : f = fun z => ∫ y in Metric.ball (0 : Transverse) 1, v (sectionPoint y z) 2)
    (hg_def : g = fun z => ∫ y in Metric.ball (0 : Transverse) 1,
      G (sectionPoint y z) (EuclideanSpace.single 2 1) 2)
    (hf_int : ∀ a b : ℝ, IntegrableOn f (Icc a b))
    (hg_int : ∀ a b : ℝ, IntegrableOn g (Icc a b))
    (hSlabMem : ∀ a b : ℝ, MemLp v 2 (volume.restrict (rampSlab (fun _ => 1) (Icc a b))) ∧
      MemLp G 2 (volume.restrict (rampSlab (fun _ => 1) (Icc a b))))
    (hSlabFin : ∀ a b : ℝ, volume (rampSlab (fun _ => 1) (Icc a b)) < ⊤)
    (hPull : ∀ M : ℝ, 0 < M →
      WeakDerivative volume (rampSlab (fun _ => 1) (Ioo (-M) M)) v G)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψK : HasCompactSupport ψ) :
    (∫ z, deriv ψ z * (f z - ∫ t in (0 : ℝ)..z, g t)) = 0 := by
  let e₂ : Cartesian := EuclideanSpace.single 2 1
  have hg_interval (a b : ℝ) : IntervalIntegrable g volume a b :=
    (hg_int (min a b) (max a b)).intervalIntegrable
  let G₀ (z : ℝ) : ℝ := ∫ t in (0 : ℝ)..z, g t
  have hG₀_cont : Continuous G₀ := intervalIntegral.continuous_primitive hg_interval 0
  obtain ⟨R, hR⟩ := hψK.exists_bound_of_continuousOn
    (continuous_id : Continuous (id : ℝ → ℝ)).continuousOn
  let M : ℝ := max R 0 + 1
  have hMpos : 0 < M := by dsimp only [M]; positivity
  have hSupp : tsupport ψ ⊆ Ioo (-M) M := fun z hz => by
    have hzR : |z| ≤ R := by simpa only [id_eq, Real.norm_eq_abs] using hR z hz
    exact abs_lt.mp (hzR.trans_lt (by dsimp only [M]; linarith only [le_max_left R 0]))
  have hPullM := hPull M hMpos
  let η (k : ℕ) : Transverse → ℝ := radialBump k
  let Φ (k : ℕ) (x : Cartesian) : ℝ := η k (projT x) * ψ (x 2)
  have hΦ_smooth (k : ℕ) : ContDiff ℝ ∞ (Φ k) :=
    ((radialBump k).contDiff.comp projT.contDiff).mul (hψ.comp proj₂.contDiff)
  have hΦ_box (k : ℕ) :
      tsupport (Φ k) ⊆ projT ⁻¹' Metric.closedBall 0 (1 - 1 / ((k : ℝ) + 3)) ∩
        proj₂ ⁻¹' tsupport ψ := by
    have hClosed : IsClosed (projT ⁻¹' Metric.closedBall 0 (1 - 1 / ((k : ℝ) + 3)) ∩
        proj₂ ⁻¹' tsupport ψ) :=
      (Metric.isClosed_closedBall.preimage projT.continuous).inter
        ((isClosed_tsupport ψ).preimage proj₂.continuous)
    refine closure_minimal (fun x hx => ⟨?_, ?_⟩) hClosed
    · have hη0 : η k (projT x) ≠ 0 := fun h => hx (by simp [Φ, h])
      have hMem := Metric.ball_subset_closedBall
        ((radialBump k).support_eq.subset (Function.mem_support.mpr hη0))
      rwa [radialBump_rOut] at hMem
    · have hψ0 : ψ (x 2) ≠ 0 := fun h => hx (by simp [Φ, h])
      exact subset_tsupport ψ hψ0
  have hΦ_compact (k : ℕ) : HasCompactSupport (Φ k) := by
    let K := projT ⁻¹' Metric.closedBall (0 : Transverse) (1 - 1 / ((k : ℝ) + 3)) ∩
      proj₂ ⁻¹' tsupport ψ
    have hK_closed : IsClosed K :=
      (Metric.isClosed_closedBall.preimage projT.continuous).inter
        ((isClosed_tsupport ψ).preimage proj₂.continuous)
    have hK_bounded : K ⊆ Metric.closedBall (0 : Cartesian) (1 + M) := by
      intro x hx
      have hx1 : projT x ∈ Metric.closedBall (0 : Transverse) (1 - 1 / ((k : ℝ) + 3)) := hx.1
      have hx2 : x 2 ∈ tsupport ψ := hx.2
      have h1 : ‖projT x‖ ≤ 1 := by
        have hDist := Metric.mem_closedBall.1 hx1
        rw [dist_zero_right] at hDist
        have hpos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 3) := by positivity
        linarith only [hDist, hpos]
      have h2 : |x 2| ≤ M := (abs_lt.2 (hSupp hx2)).le
      rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
        norm_sq_eq_projT_add_sq]
      have h1' := (sq_le_sq₀ (norm_nonneg _) zero_le_one).2 h1
      have h2' := (sq_le_sq₀ (abs_nonneg _) hMpos.le).2 h2
      rw [sq_abs] at h2'
      nlinarith only [h1', h2', hMpos]
    have hK_comp : IsCompact K := (isCompact_closedBall _ _).of_isClosed_subset hK_closed hK_bounded
    exact HasCompactSupport.of_support_subset_isCompact hK_comp
      (subset_closure.trans (hΦ_box k))
  have hΦ_supp (k : ℕ) : tsupport (Φ k) ⊆ rampSlab (fun _ => 1) (Ioo (-M) M) := by
    intro x hx
    have hxb := hΦ_box k hx
    have hxb1 : projT x ∈ Metric.closedBall (0 : Transverse) (1 - 1 / ((k : ℝ) + 3)) := hxb.1
    have hxb2 : x 2 ∈ tsupport ψ := hxb.2
    refine ⟨hSupp hxb2, ?_⟩
    have hBall := Metric.mem_closedBall.1 hxb1
    rw [dist_zero_right] at hBall
    have hk : 0 < 1 / ((k : ℝ) + 3) := by positivity
    have hEqT : (WithLp.toLp 2 ![x 0, x 1] : Transverse) = projT x := by
      ext i
      fin_cases i <;> rfl
    change ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < 1
    rw [hEqT]
    linarith only [hBall, hk]
  have hΦ_deriv (k : ℕ) (x : Cartesian) :
      fderiv ℝ (Φ k) x e₂ = η k (projT x) * deriv ψ (x 2) := by
    have hLine : HasDerivAt (fun t : ℝ => Φ k (x + t • e₂)) (η k (projT x) * deriv ψ (x 2)) 0 := by
      have hT : ∀ t : ℝ, projT (x + t • e₂) = projT x := fun t => projT_add_smul_e2 x t
      have hZ : ∀ t : ℝ, (x + t • e₂) 2 = x 2 + t := fun t => by simp [e₂]
      simp_rw [Φ, hT, hZ]
      have hComp := (((hψ.differentiable (by simp) (x 2 + 0)).hasDerivAt).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_add (x 2))).const_mul (η k (projT x))
      simpa only [add_zero, mul_one, Function.comp_def] using hComp
    have hF : HasDerivAt (fun t : ℝ => Φ k (x + t • e₂)) (fderiv ℝ (Φ k) x e₂) 0 := by
      have hD := (((hΦ_smooth k).differentiable (by simp) (x + (0 : ℝ) • e₂)).hasFDerivAt).comp_hasDerivAt 0
        ((hasDerivAt_id (0 : ℝ)).smul_const e₂ |>.const_add x)
      simpa only [zero_smul, add_zero, one_smul, Function.comp_def, id_eq] using hD
    exact hF.unique hLine
  let U := rampSlab (fun _ => 1) (Ioo (-M) M)
  have hSubU : U ⊆ rampSlab (fun _ => 1) (Icc (-M) M) := fun x hx => ⟨Ioo_subset_Icc_self hx.1, hx.2⟩
  have hSlabIoo_fin : volume U < ⊤ := (measure_mono hSubU).trans_lt (hSlabFin (-M) M)
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hSlabIoo_fin.ne
  have hvIoo : MemLp v 2 (volume.restrict U) :=
    (hSlabMem (-M) M).1.mono_measure (Measure.restrict_mono_set volume hSubU)
  have hGIoo : MemLp G 2 (volume.restrict U) :=
    (hSlabMem (-M) M).2.mono_measure (Measure.restrict_mono_set volume hSubU)
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  obtain ⟨Bψ, hBψ⟩ := hψK.exists_bound_of_continuousOn hψ.continuous.continuousOn
  obtain ⟨Bdψ, hBdψ⟩ := hψK.deriv.exists_bound_of_continuousOn
    hψ₁.continuous_deriv_one.continuousOn
  have hη_bound (k : ℕ) (y : Transverse) : |η k y| ≤ 1 := by
    rw [abs_of_nonneg (radialBump k).nonneg]
    exact (radialBump k).le_one
  have hWeak_k (k : ℕ) :
      (∫ x in U, η k (projT x) * deriv ψ (x 2) * v x 2) =
        -(∫ x in U, η k (projT x) * ψ (x 2) * G x e₂ 2) := by
    have hInt1 : IntegrableOn (fun x => fderiv ℝ (Φ k) x e₂ • v x) U := by
      have hFCont : Continuous (fun x => fderiv ℝ (Φ k) x e₂) :=
        ((hΦ_smooth k).continuous_fderiv (by simp)).clm_apply continuous_const
      have hFLp : MemLp (fun x => fderiv ℝ (Φ k) x e₂) 2 (volume.restrict U) :=
        hFCont.memLp_of_hasCompactSupport ((hΦ_compact k).fderiv_apply ℝ e₂) |>.mono_measure
          Measure.restrict_le_self
      exact memLp_one_iff_integrable.mp (hvIoo.smul hFLp)
    have hInt2 : IntegrableOn (fun x => Φ k x • G x e₂) U := by
      have hΦLp : MemLp (Φ k) 2 (volume.restrict U) :=
        ((hΦ_smooth k).continuous.memLp_of_hasCompactSupport (hΦ_compact k)).mono_measure
          Measure.restrict_le_self
      have hGeLp : MemLp (fun x => G x e₂) 2 (volume.restrict U) :=
        (ContinuousLinearMap.apply ℝ Cartesian e₂).comp_memLp' hGIoo
      exact memLp_one_iff_integrable.mp (hGeLp.smul hΦLp)
    have hW := congrArg (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))
      (hPullM e₂ (Φ k) (hΦ_smooth k) (hΦ_compact k) (hΦ_supp k))
    change (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (∫ x in U, fderiv ℝ (Φ k) x e₂ • v x) =
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (-∫ x in U, Φ k x • G x e₂) at hW
    rw [← ContinuousLinearMap.integral_comp_comm _ hInt1, map_neg,
      ← ContinuousLinearMap.integral_comp_comm _ hInt2] at hW
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).symm.trans
      (hW.trans (congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x => ?_))))
    · change (fderiv ℝ (Φ k) x e₂ • v x) 2 = _
      rw [hΦ_deriv k x, PiLp.smul_apply, smul_eq_mul]
    · change (Φ k x • G x e₂) 2 = _
      rw [PiLp.smul_apply, smul_eq_mul]
  have hD_mem : MemLp (fun x : Cartesian => deriv ψ (x 2)) 2 (volume.restrict U) :=
    MemLp.of_bound (hψ₁.continuous_deriv_one.comp proj₂.continuous).aestronglyMeasurable
      (max Bdψ 0) (Eventually.of_forall fun x => by
        by_cases hx : x 2 ∈ tsupport (deriv ψ)
        · exact (hBdψ (x 2) hx).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _)
  have hψ_mem : MemLp (fun x : Cartesian => ψ (x 2)) 2 (volume.restrict U) :=
    MemLp.of_bound (hψ.continuous.comp proj₂.continuous).aestronglyMeasurable
      (max Bψ 0) (Eventually.of_forall fun x => by
        by_cases hx : x 2 ∈ tsupport ψ
        · exact (hBψ (x 2) hx).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _)
  have hv2 : MemLp (fun x => v x 2) 2 (volume.restrict U) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp_memLp' hvIoo
  have hG22 : MemLp (fun x => G x e₂ 2) 2 (volume.restrict U) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (ContinuousLinearMap.apply ℝ Cartesian e₂)).comp_memLp'
      hGIoo
  have hv2_int : IntegrableOn (fun x => deriv ψ (x 2) * v x 2) U :=
    memLp_one_iff_integrable.mp (hv2.smul hD_mem)
  have hG22_int : IntegrableOn (fun x => ψ (x 2) * G x e₂ 2) U :=
    memLp_one_iff_integrable.mp (hG22.smul hψ_mem)
  have hUMeas : MeasurableSet U := (isOpen_rampSlab_Ioo continuous_const (-M) M).measurableSet
  have hη_lim (x : Cartesian) (hx : x ∈ U) :
      Tendsto (fun k : ℕ => η k (projT x)) atTop (𝓝 1) := by
    have hEqT : (WithLp.toLp 2 ![x 0, x 1] : Transverse) = projT x := by
      ext i
      fin_cases i <;> rfl
    have hxT : ‖projT x‖ < 1 := by
      simpa only [hEqT] using hx.2
    have hArch : ∃ K : ℕ, 2 / ((K : ℝ) + 3) < 1 - ‖projT x‖ := by
      obtain ⟨K, hK⟩ := exists_nat_gt (2 / (1 - ‖projT x‖))
      refine ⟨K, ?_⟩
      have hpos : 0 < 1 - ‖projT x‖ := sub_pos.mpr hxT
      have hKpos : 0 < (K : ℝ) + 3 := by positivity
      rw [div_lt_iff₀ hKpos]
      calc
        2 = (2 / (1 - ‖projT x‖)) * (1 - ‖projT x‖) := by field_simp [hpos.ne']
        _ < (K : ℝ) * (1 - ‖projT x‖) := mul_lt_mul_of_pos_right hK hpos
        _ ≤ ((K : ℝ) + 3) * (1 - ‖projT x‖) := mul_le_mul_of_nonneg_right (by linarith) hpos.le
        _ = (1 - ‖projT x‖) * ((K : ℝ) + 3) := mul_comm _ _
    obtain ⟨K, hK⟩ := hArch
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨K, fun k hk => ?_⟩)
    have hk1 : 2 / ((k : ℝ) + 3) ≤ 2 / ((K : ℝ) + 3) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 3)
    have hk2 : ‖projT x‖ ≤ 1 - 2 / ((k : ℝ) + 3) := by linarith only [hK, hk1]
    exact ((radialBump k).one_of_mem_closedBall (by
      rwa [radialBump_rIn, Metric.mem_closedBall, dist_zero_right])).symm
  have hLimL : Tendsto (fun k : ℕ =>
      ∫ x in U, η k (projT x) * deriv ψ (x 2) * v x 2) atTop
      (𝓝 (∫ x in U, deriv ψ (x 2) * v x 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |deriv ψ (x 2) * v x 2|)
      (fun k => (((radialBump k).continuous.comp projT.continuous).aestronglyMeasurable.mul
        (hψ₁.continuous_deriv_one.comp proj₂.continuous).aestronglyMeasurable).mul hv2.aestronglyMeasurable)
      hv2_int.norm (fun k => ?_) ?_
    · filter_upwards [ae_restrict_mem hUMeas] with x _
      rw [Real.norm_eq_abs, mul_assoc, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hη_bound k (projT x))
    · filter_upwards [ae_restrict_mem hUMeas] with x hx
      simpa only [one_mul] using ((hη_lim x hx).mul_const (deriv ψ (x 2) * v x 2)) |>.congr
        fun k => (mul_assoc _ _ _).symm
  have hLimR : Tendsto (fun k : ℕ =>
      -(∫ x in U, η k (projT x) * ψ (x 2) * G x e₂ 2)) atTop
      (𝓝 (-(∫ x in U, ψ (x 2) * G x e₂ 2))) := by
    apply Tendsto.neg
    refine tendsto_integral_of_dominated_convergence (fun x => |ψ (x 2) * G x e₂ 2|)
      (fun k => (((radialBump k).continuous.comp projT.continuous).aestronglyMeasurable.mul
        (hψ.continuous.comp proj₂.continuous).aestronglyMeasurable).mul hG22.aestronglyMeasurable)
      hG22_int.norm (fun k => ?_) ?_
    · filter_upwards [ae_restrict_mem hUMeas] with x _
      rw [Real.norm_eq_abs, mul_assoc, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hη_bound k (projT x))
    · filter_upwards [ae_restrict_mem hUMeas] with x hx
      simpa only [one_mul] using ((hη_lim x hx).mul_const (ψ (x 2) * G x e₂ 2)) |>.congr
        fun k => (mul_assoc _ _ _).symm
  have hLimEq : (∫ x in U, deriv ψ (x 2) * v x 2) = -(∫ x in U, ψ (x 2) * G x e₂ 2) :=
    tendsto_nhds_unique (hLimL.congr fun k => hWeak_k k) hLimR
  rw [integral_unitSlab_eq_iterated measurableSet_Ioo hv2_int,
    integral_unitSlab_eq_iterated measurableSet_Ioo hG22_int] at hLimEq
  have hF_eq : (∫ z in Ioo (-M) M, ∫ y in Metric.ball (0 : Transverse) 1,
      deriv ψ z * v (sectionPoint y z) 2) = ∫ z, deriv ψ z * f z := by
    have h1 : (∫ z in Ioo (-M) M, ∫ y in Metric.ball (0 : Transverse) 1,
        deriv ψ z * v (sectionPoint y z) 2) = ∫ z in Ioo (-M) M, deriv ψ z * f z := by
      refine setIntegral_congr_fun measurableSet_Ioo fun z _ => ?_
      rw [hf_def]
      exact integral_const_mul _ _
    rw [h1]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [deriv_of_notMem_tsupport (fun h => hz (hSupp h)), zero_mul]
  have hG_eq : (∫ z in Ioo (-M) M, ∫ y in Metric.ball (0 : Transverse) 1,
      ψ z * G (sectionPoint y z) e₂ 2) = ∫ z, ψ z * g z := by
    have h1 : (∫ z in Ioo (-M) M, ∫ y in Metric.ball (0 : Transverse) 1,
        ψ z * G (sectionPoint y z) e₂ 2) = ∫ z in Ioo (-M) M, ψ z * g z := by
      refine setIntegral_congr_fun measurableSet_Ioo fun z _ => ?_
      rw [hg_def]
      exact integral_const_mul _ _
    rw [h1]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hSupp h)), zero_mul]
  have hSec2 (y : Transverse) (z : ℝ) : sectionPoint y z 2 = z := by rfl
  simp_rw [hSec2] at hLimEq
  rw [hF_eq, hG_eq] at hLimEq
  have hψM_neg : ψ (-M) = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hSupp h).1.ne rfl)
  have hψM_pos : ψ M = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hSupp h).2.ne rfl)
  have hG₀_eq := intervalIntegral_mul_primitive_fubini (a := -M) (b := M)
    (by linarith only [hMpos]) hMpos.le (hg_int (-M) M) hψ₁ hψM_neg hψM_pos
  have hG₀_full : (∫ z, deriv ψ z * G₀ z) = ∫ z in (-M)..M, deriv ψ z * G₀ z := by
    rw [intervalIntegral.integral_of_le (by linarith only [hMpos]), ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro z hz
    rw [deriv_of_notMem_tsupport (fun h => hz (Ioo_subset_Ioc_self (hSupp h))), zero_mul]
  have hG_full : (∫ z, ψ z * g z) = ∫ z in (-M)..M, ψ z * g z := by
    rw [intervalIntegral.integral_of_le (by linarith only [hMpos]), ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (Ioo_subset_Ioc_self (hSupp h))), zero_mul]
  rw [← hG₀_full, ← hG_full] at hG₀_eq
  have hIntF : Integrable (fun z => deriv ψ z * f z) := by
    have hOn : IntegrableOn (fun z => deriv ψ z * f z) (Icc (-M) M) := by
      refine ((hf_int (-M) M).norm.const_mul (max Bdψ 0)).mono'
        (((hψ₁.continuous_deriv_one).aestronglyMeasurable.restrict).mul
          (hf_int (-M) M).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with z _
      rw [Real.norm_eq_abs, abs_mul]
      have hzB : |deriv ψ z| ≤ max Bdψ 0 := by
        by_cases hz : z ∈ tsupport (deriv ψ)
        · have hB := hBdψ z hz
          rw [Real.norm_eq_abs] at hB
          exact hB.trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero]; exact le_max_right _ _
      exact mul_le_mul_of_nonneg_right hzB (abs_nonneg _)
    exact IntegrableOn.integrable_of_forall_notMem_eq_zero hOn fun z hz => by
      rw [deriv_of_notMem_tsupport (fun h => hz (Ioo_subset_Icc_self (hSupp h))), zero_mul]
  have hIntG₀ : Integrable (fun z => deriv ψ z * G₀ z) :=
    (hψ₁.continuous_deriv_one.mul hG₀_cont).integrable_of_hasCompactSupport
      (hψK.deriv.mul_right)
  simp_rw [mul_sub]
  rw [integral_sub hIntF hIntG₀, hLimEq, hG₀_eq, sub_self]

/-- Every `H¹_loc` vector field on `graphTube h` has a continuous axial section
mean `m₀ : ℝ → ℝ` agreeing with `sectionMean h u` almost everywhere. -/
theorem exists_continuous_sectionMean {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hLo : ∀ z, (9 / 10 : ℝ) ≤ h z)
    {u : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hWeak : WeakDerivative volume (graphTube h) u A)
    (hLoc : ∀ a b : ℝ, MemLp u 2 (volume.restrict (rampSlab h (Icc a b))) ∧
      MemLp A 2 (volume.restrict (rampSlab h (Icc a b)))) :
    ∃ m₀ : ℝ → ℝ, Continuous m₀ ∧ ∀ᵐ z, sectionMean h u z = m₀ z := by
  have hh₁ : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hPos (z : ℝ) : 0 < h z := by linarith only [hLo z]
  let Θ := graphChart zero_lt_one hh.continuous hPos
  let v : Cartesian → Cartesian := u ∘ Θ
  let G : Cartesian → Cartesian →L[ℝ] Cartesian := pulledWeakDerivative zero_lt_one hh.continuous hPos A
  let e₂ : Cartesian := EuclideanSpace.single 2 1
  let f (z : ℝ) : ℝ := ∫ y in Metric.ball (0 : Transverse) 1, v (sectionPoint y z) 2
  let g (z : ℝ) : ℝ := ∫ y in Metric.ball (0 : Transverse) 1, G (sectionPoint y z) e₂ 2
  have hInvBound (y : Cartesian) (_ : y ∈ rampSlab h (univ : Set ℝ)) :
      (1 / h (y 2)) ^ 2 ≤ (10 / 9 : ℝ) ^ 2 := by
    have h1 : 1 / h (y 2) ≤ 10 / 9 := by
      rw [div_le_div_iff₀ (hPos (y 2)) (by norm_num)]
      linarith only [hLo (y 2)]
    exact (sq_le_sq₀ (div_nonneg zero_le_one (hPos (y 2)).le) (by norm_num)).mpr h1
  have hDiffCont : Continuous (differential 1 h) := by
    have hEq : differential 1 h = fderiv ℝ Θ := funext fun x =>
      (hasFDerivAt_graphChart zero_lt_one hh.continuous hPos
        (hh₁.differentiable_one (x 2))).fderiv.symm
    rw [hEq]
    exact (graphChart_contDiff zero_lt_one hh₁ hPos).continuous_fderiv one_ne_zero
  have hSubBall (a b : ℝ) : rampSlab (fun _ => 1) (Icc a b) ⊆
      Metric.closedBall (0 : Cartesian) (|a| + |b| + 1) := by
    intro x hx
    have hCoord : ‖x‖ ^ 2 = ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ^ 2 + (x 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_three, Fin.sum_univ_two]
    have hTr : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ≤ 1 := le_of_lt hx.2
    have hAx : |x 2| ≤ |a| + |b| := by
      rcases le_or_gt 0 (x 2) with h0 | h0
      · rw [abs_of_nonneg h0]; exact hx.1.2.trans (by linarith [abs_nonneg a, le_abs_self b])
      · rw [abs_of_neg h0]; linarith [hx.1.1, neg_abs_le a, abs_nonneg b]
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by positivity), hCoord]
    have hTr2 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).2 hTr
    have hAx2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hAx
    rw [sq_abs] at hAx2
    nlinarith only [hTr2, hAx2, abs_nonneg a, abs_nonneg b]
  have hSlabMem (a b : ℝ) :
      MemLp v 2 (volume.restrict (rampSlab (fun _ => 1) (Icc a b))) ∧
      MemLp G 2 (volume.restrict (rampSlab (fun _ => 1) (Icc a b))) := by
    let Ω := rampSlab h (Icc a b)
    have hU := (hLoc a b).1
    have hA := (hLoc a b).2
    have hMeasΩ : MeasurableSet Ω :=
      Lemma02RampCancellation.measurableSet_rampSlab hh.continuous.measurable measurableSet_Icc
    have hPre : Θ ⁻¹' Ω = rampSlab (fun _ => 1) (Icc a b) :=
      graphChart_preimage_rampSlab zero_lt_one hh.continuous hPos (Icc a b)
    let um := hU.aestronglyMeasurable.stronglyMeasurable_mk
    let Am := hA.aestronglyMeasurable.stronglyMeasurable_mk
    have hu_ae : u =ᵐ[volume.restrict Ω] hU.aestronglyMeasurable.mk u :=
      hU.aestronglyMeasurable.ae_eq_mk
    have hA_ae : A =ᵐ[volume.restrict Ω] hA.aestronglyMeasurable.mk A :=
      hA.aestronglyMeasurable.ae_eq_mk
    have hv_mk : MemLp (hU.aestronglyMeasurable.mk u ∘ Θ) 2
        (volume.restrict (rampSlab (fun _ => 1) (Icc a b))) := by
      rw [← hPre]
      exact (memLp_graphPullback zero_lt_one hh₁ hPos hMeasΩ um.measurable
        (hU.ae_eq hu_ae) (fun y hy => hInvBound y ⟨mem_univ _, hy.2⟩)).1
    have hv_ae : v =ᵐ[volume.restrict (rampSlab (fun _ => 1) (Icc a b))]
        hU.aestronglyMeasurable.mk u ∘ Θ := by
      rw [← hPre]
      exact ae_eq_pullback zero_lt_one hh₁ hPos hMeasΩ hu_ae
    have hCompact : IsCompact (Metric.closedBall (0 : Cartesian) (|a| + |b| + 1)) :=
      isCompact_closedBall _ _
    obtain ⟨B, hB⟩ := hCompact.exists_bound_of_continuousOn hDiffCont.continuousOn
    have hG_mk : MemLp (fun x => (hA.aestronglyMeasurable.mk A (Θ x)).comp (differential 1 h x)) 2
        (volume.restrict (rampSlab (fun _ => 1) (Icc a b))) := by
      rw [← hPre]
      exact memLp_graphPullback_gradient zero_lt_one hh₁ hPos hMeasΩ Am.measurable
        (hA.ae_eq hA_ae) (fun y hy => hInvBound y ⟨mem_univ _, hy.2⟩)
        (fun x hx => hB x (hSubBall a b (hPre ▸ hx)))
    have hG_ae : G =ᵐ[volume.restrict (rampSlab (fun _ => 1) (Icc a b))]
        fun x => (hA.aestronglyMeasurable.mk A (Θ x)).comp (differential 1 h x) := by
      have hA_pb := ae_eq_pullback zero_lt_one hh₁ hPos hMeasΩ hA_ae
      rw [hPre] at hA_pb
      exact hA_pb.mono fun x hx => by
        change (A (Θ x)).comp (differential 1 h x) = _
        rw [show A (Θ x) = hA.aestronglyMeasurable.mk A (Θ x) from hx]
    exact ⟨hv_mk.ae_eq hv_ae.symm, hG_mk.ae_eq hG_ae.symm⟩
  have hSlabFin (a b : ℝ) : volume (rampSlab (fun _ => 1) (Icc a b)) < ⊤ :=
    (Metric.isBounded_closedBall.subset (hSubBall a b)).measure_lt_top
  have hf_int (a b : ℝ) : IntegrableOn f (Icc a b) := by
    have : IsFiniteMeasure (volume.restrict (rampSlab (fun _ => 1) (Icc a b))) :=
      isFiniteMeasure_restrict.mpr (hSlabFin a b).ne
    have hv2 : MemLp (fun x => v x 2) 2 (volume.restrict (rampSlab (fun _ => 1) (Icc a b))) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp_memLp' (hSlabMem a b).1
    exact integrableOn_section_of_unitSlab measurableSet_Icc (hv2.integrable (by norm_num))
  have hg_int (a b : ℝ) : IntegrableOn g (Icc a b) := by
    have : IsFiniteMeasure (volume.restrict (rampSlab (fun _ => 1) (Icc a b))) :=
      isFiniteMeasure_restrict.mpr (hSlabFin a b).ne
    have hG22 : MemLp (fun x => G x e₂ 2) 2 (volume.restrict (rampSlab (fun _ => 1) (Icc a b))) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (ContinuousLinearMap.apply ℝ Cartesian e₂)).comp_memLp'
        (hSlabMem a b).2
    exact integrableOn_section_of_unitSlab measurableSet_Icc (hG22.integrable (by norm_num))
  have hf_loc : LocallyIntegrable f volume :=
    locallyIntegrable_iff.mpr fun K hK => by
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
      exact (hf_int (-R) R).mono_set fun z hz => by
        have hz' := hR hz
        rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hz'
  have hg_interval (a b : ℝ) : IntervalIntegrable g volume a b := by
    have hI : IntegrableOn g (uIcc a b) := hg_int (min a b) (max a b)
    exact hI.intervalIntegrable
  let G₀ (z : ℝ) : ℝ := ∫ t in (0 : ℝ)..z, g t
  have hG₀_cont : Continuous G₀ := intervalIntegral.continuous_primitive hg_interval 0
  have hWeakEq (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψK : HasCompactSupport ψ) :
      (∫ z, deriv ψ z * (f z - G₀ z)) = 0 :=
    section_weak_deriv_eq rfl rfl hf_int hg_int hSlabMem hSlabFin (fun M hMpos => by
      let Ω := rampSlab h (Ioo (-M) M)
      have hΩOpen : IsOpen Ω := isOpen_rampSlab_Ioo hh.continuous (-M) M
      have hSubΩ : Ω ⊆ graphTube h := fun _ hx => hx.2
      have hWeakΩ := weakDerivative_restrict hSubΩ hWeak
      have hSubIcc : Ω ⊆ rampSlab h (Icc (-M) M) := fun x hx => ⟨Ioo_subset_Icc_self hx.1, hx.2⟩
      have hMeasΩ : volume.restrict Ω ≤ volume.restrict (rampSlab h (Icc (-M) M)) :=
        Measure.restrict_mono_set volume hSubIcc
      have hPreIoo : Θ ⁻¹' Ω = rampSlab (fun _ => 1) (Ioo (-M) M) :=
        graphChart_preimage_rampSlab zero_lt_one hh.continuous hPos (Ioo (-M) M)
      have hPull := weakDerivative_graphPullback zero_lt_one hh hPos hΩOpen hWeakΩ
        ((hLoc (-M) M).1.mono_measure hMeasΩ) ((hLoc (-M) M).2.mono_measure hMeasΩ)
      dsimp only at hPull
      rwa [hPreIoo] at hPull) hψ hψK
  have hDiffLoc : LocallyIntegrable (fun z => f z - G₀ z) volume :=
    hf_loc.sub hG₀_cont.locallyIntegrable
  obtain ⟨c, hcAE⟩ := ae_eq_const_of_integral_deriv_mul_eq_zero hDiffLoc hWeakEq
  refine ⟨fun z => (G₀ z + c) / Real.pi, (hG₀_cont.add continuous_const).div_const _, ?_⟩
  filter_upwards [hcAE] with z hz
  rw [sectionMean_eq_unitDisc_integral hh.continuous hPos]
  have hfz : f z = G₀ z + c := eq_add_of_sub_eq' hz
  change f z / Real.pi = (G₀ z + c) / Real.pi
  rw [hfz]

/-! ### Divergence identity for `stretchStress` on `IsTubeTest` fields -/

private theorem intervalIntegral_swap_continuous {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  let μa : Measure ℝ := volume.restrict (Ioc a b)
  let μc : Measure ℝ := volume.restrict (Ioc c d)
  have : IsFiniteMeasure μa := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have : IsFiniteMeasure μc := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf
  have hInt : Integrable (Function.uncurry f) (μa.prod μc) := by
    refine (integrable_const (max B 0)).mono' ?_ ?_
    · have hMeas : AEStronglyMeasurable (Function.uncurry f)
          ((volume.prod volume).restrict (Ioc a b ×ˢ Ioc c d)) :=
        (hf.mono (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).aestronglyMeasurable
          (measurableSet_Ioc.prod measurableSet_Ioc)
      simpa only [μa, μc, Measure.prod_restrict] using hMeas
    · have hMem : ∀ᵐ p : ℝ × ℝ ∂(μa.prod μc), p ∈ Ioc a b ×ˢ Ioc c d := by
        dsimp only [μa, μc]
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      filter_upwards [hMem] with p hp
      exact (hB p (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self hp)).trans (le_max_left _ _)
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have h1 : (∫ x in Ioc a b, ∫ y in c..d, f x y) = ∫ x, ∫ y, f x y ∂μc ∂μa := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    exact intervalIntegral.integral_of_le hcd
  have h2 : (∫ y in Ioc c d, ∫ x in a..b, f x y) = ∫ y, ∫ x, f x y ∂μa ∂μc := by
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
    exact intervalIntegral.integral_of_le hab
  rw [h1, h2, integral_integral_swap hInt]

private theorem hasDerivAt_toLp3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun x => (WithLp.toLp 2 ![f₀ x, f₁ x, f₂ x] : Cartesian))
      (WithLp.toLp 2 ![d₀, d₁, d₂]) t := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap
  have hPi : HasDerivAt (fun x => ![f₀ x, f₁ x, f₂ x]) ![d₀, d₁, d₂] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i <;> assumption
  exact L.hasFDerivAt.comp_hasDerivAt t hPi

private theorem fderiv_apply_toLp3 (T : Cartesian →L[ℝ] Cartesian) (a b c : ℝ) (i : Fin 3) :
    T (WithLp.toLp 2 ![a, b, c]) i =
      a * T (EuclideanSpace.single 0 1) i +
      b * T (EuclideanSpace.single 1 1) i +
      c * T (EuclideanSpace.single 2 1) i := by
  have hVec : (WithLp.toLp 2 ![a, b, c] : Cartesian) =
      a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 +
      c • EuclideanSpace.single 2 1 := by
    ext j
    fin_cases j <;> simp
  rw [hVec, map_add, map_add, map_smul, map_smul, map_smul]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private theorem stretchStress_adjoint_inner (e : ℝ) (u v : Cartesian) :
    ⟪stretchStress 1 e u, v⟫_ℝ = ⟪u, stretchStress 1 e v⟫_ℝ := by
  simp only [stretchStress, div_one, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, axialProjection_apply, axialVector, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, RCLike.conj_to_real]
  ring

private theorem frobeniusPairing_stretchStress (e : ℝ) (D : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing (stretchStress 1 e) D =
      divergenceOf ((stretchStress 1 e).comp D) := by
  change ∑ j : Fin 3, ⟪stretchStress 1 e (EuclideanSpace.single j 1),
      D (EuclideanSpace.single j 1)⟫_ℝ = divergenceOf ((stretchStress 1 e).comp D)
  simp only [divergenceOf, Fin.sum_univ_three, ContinuousLinearMap.comp_apply,
    stretchStress_adjoint_inner, EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]

/-- Divergence theorem on `graphTube h` for any `IsTubeTest` vector field. -/
theorem integral_divergence_tubeTest {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hPos : ∀ z, 0 < h z) {ψ : Cartesian → Cartesian} (hψ : IsTubeTest ψ) :
    (∫ x in graphTube h, divergenceOf (fderiv ℝ ψ x)) =
      ∫ z, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪wallNormal h θ z, ψ (wallParam h θ z)⟫_ℝ * (h z * normalFactor h z) := by
  obtain ⟨hψ₁, N₀, hSupp⟩ := hψ
  let M : ℝ := max N₀ 0 + 1
  have hMpos : 0 < M := by dsimp only [M]; positivity
  have hMgt : N₀ + 1 ≤ M := by dsimp only [M]; linarith only [le_max_left N₀ 0]
  have hFderivZero : ∀ x : Cartesian, M ≤ |x 2| → fderiv ℝ ψ x = 0 := by
    intro x hx
    have hBallZero : ∀ y ∈ Metric.ball x (1 / 2), ψ y = 0 := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hCoord : |y 2 - x 2| < 1 / 2 := by
        have h1 : |y 2 - x 2| = ‖(y - x) 2‖ := by simp [Real.norm_eq_abs]
        rw [h1]
        exact (PiLp.norm_apply_le (y - x) 2).trans_lt hy
      have hyN : N₀ ≤ |y 2| := by
        have htri := abs_sub_abs_le_abs_sub (x 2) (y 2)
        rw [abs_sub_comm] at htri
        linarith only [hx, hCoord, htri, hMgt]
      exact hSupp y hyN
    have hLocal : ψ =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds x (by norm_num)) hBallZero
    rw [hLocal.fderiv_eq, fderiv_const_apply]
  have hDivZero : ∀ x : Cartesian, M ≤ |x 2| → divergenceOf (fderiv ℝ ψ x) = 0 := by
    intro x hx
    simp only [divergenceOf, hFderivZero x hx, zero_apply, PiLp.zero_apply,
      Finset.sum_const_zero]
  let J : Set ℝ := Icc (-M) M
  have hJ : MeasurableSet J := measurableSet_Icc
  have hTubeEqSlab : (∫ x in graphTube h, divergenceOf (fderiv ℝ ψ x)) =
      ∫ x in volumeCut h J, divergenceOf (fderiv ℝ ψ x) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (isOpen_graphTube hh.continuous).measurableSet
      (fun _ hx => hx.2) ?_
    intro x ⟨hxTube, hxNot⟩
    have hxOut : x 2 ∉ J := fun hz => hxNot ⟨hz, hxTube⟩
    have hAbs : M < |x 2| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hxOut
      rcases hxOut with hLt | hGt
      · exact (lt_of_lt_of_le (by linarith only [hLt]) (neg_le_abs _))
      · exact hGt.trans_le (le_abs_self _)
    exact hDivZero x hAbs.le
  have hMP := measurePreserving_radialLift hh hPos hJ
  have hDivCont : Continuous (fun x : Cartesian => divergenceOf (fderiv ℝ ψ x)) := by
    have hfCont : Continuous (fderiv ℝ ψ) := hψ₁.continuous_fderiv one_ne_zero
    unfold divergenceOf
    exact continuous_finsetSum _ fun i _ =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hfCont.clm_apply continuous_const)
  have hLiftCont : Continuous (radialLift h) := by
    unfold radialLift wallParam
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact ((continuous_snd.mul (hh.continuous.comp (continuous_snd.comp continuous_fst))).mul
        (Real.continuous_cos.comp (continuous_fst.comp continuous_fst)))
    · exact ((continuous_snd.mul (hh.continuous.comp (continuous_snd.comp continuous_fst))).mul
        (Real.continuous_sin.comp (continuous_fst.comp continuous_fst)))
    · exact continuous_snd.comp continuous_fst
  have hBaseFin : IsFiniteMeasure (radialBaseMeasure h J) := by
    let μ0 : Measure WallParameter := wallParameterMeasure J
    have : IsFiniteMeasure μ0 := by
      dsimp only [μ0, wallParameterMeasure]
      infer_instance
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hh.continuous.pow 2).continuousOn
    refine ⟨?_⟩
    rw [radialBaseMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hLe : ∀ᵐ p ∂μ0, ENNReal.ofReal (h p.2 ^ 2) ≤ ENNReal.ofReal (max B 0) := by
      dsimp only [μ0, wallParameterMeasure]
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Icc)] with p hp
      have hBp := hB p.2 hp.2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hBp
      exact ENNReal.ofReal_le_ofReal (hBp.trans (le_max_left _ _))
    exact (lintegral_mono_ae hLe).trans_lt (by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ0 univ))
  have hUnitFin : IsFiniteMeasure unitRadialMeasure := by
    refine ⟨?_⟩
    rw [unitRadialMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hLe : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) 1)), ENNReal.ofReal s ≤ ENNReal.ofReal 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact ENNReal.ofReal_le_ofReal hs.2
    exact (lintegral_mono_ae hLe).trans_lt (by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hProdFin : IsFiniteMeasure ((radialBaseMeasure h J).prod unitRadialMeasure) :=
    inferInstance
  have hBoxCompact : IsCompact ((Icc (0 : ℝ) (2 * Real.pi) ×ˢ J) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨Bdiv, hBdiv⟩ := hBoxCompact.exists_bound_of_continuousOn
    (hDivCont.comp hLiftCont).continuousOn
  have hIntegrable : Integrable (fun q : RadialParameter => divergenceOf (fderiv ℝ ψ (radialLift h q)))
      ((radialBaseMeasure h J).prod unitRadialMeasure) := by
    refine (integrable_const (max Bdiv 0)).mono' (hDivCont.comp hLiftCont).aestronglyMeasurable ?_
    have hSupport : ∀ᵐ q ∂((radialBaseMeasure h J).prod unitRadialMeasure),
        q ∈ (Ioc (0 : ℝ) (2 * Real.pi) ×ˢ J) ×ˢ Ioc (0 : ℝ) 1 := by
      have h1 : ∀ᵐ p ∂radialBaseMeasure h J, p ∈ Ioc (0 : ℝ) (2 * Real.pi) ×ˢ J := by
        have hMeasBase : Measurable (fun p : WallParameter => ENNReal.ofReal (h p.2 ^ 2)) :=
          ENNReal.measurable_ofReal.comp ((hh.continuous.comp continuous_snd).pow 2).measurable
        rw [radialBaseMeasure, ae_withDensity_iff hMeasBase]
        filter_upwards [show ∀ᵐ p ∂wallParameterMeasure J, p ∈ Ioc (0 : ℝ) (2 * Real.pi) ×ˢ J by
          rw [wallParameterMeasure, Measure.prod_restrict]
          exact ae_restrict_mem (measurableSet_Ioc.prod hJ)] with p hp _
        exact hp
      have h2 : ∀ᵐ s ∂unitRadialMeasure, s ∈ Ioc (0 : ℝ) 1 := by
        have hMeasUnit : Measurable (fun s : ℝ => ENNReal.ofReal s) := ENNReal.measurable_ofReal
        rw [unitRadialMeasure, ae_withDensity_iff hMeasUnit]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs _
        exact hs
      exact (Measure.ae_prod_iff_ae_ae ((measurableSet_Ioc.prod hJ).prod measurableSet_Ioc)).2
        (h1.mono fun p hp => h2.mono fun s hs => ⟨hp, hs⟩)
    filter_upwards [hSupport] with q hq
    exact (hBdiv q ⟨⟨Ioc_subset_Icc_self hq.1.1, hq.1.2⟩, Ioc_subset_Icc_self hq.2⟩).trans
      (le_max_left _ _)
  let P (s θ z : ℝ) : Cartesian := radialLift h ((θ, z), s)
  let divP (s θ z : ℝ) : ℝ := s * h z ^ 2 * divergenceOf (fderiv ℝ ψ (P s θ z))
  have hVolumeEq : (∫ x in graphTube h, divergenceOf (fderiv ℝ ψ x)) =
      ∫ z in (-M)..M, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, divP s θ z := by
    rw [hTubeEqSlab, ← hMP.map_eq,
      integral_map hLiftCont.measurable.aemeasurable hDivCont.aestronglyMeasurable]
    rw [integral_prod _ hIntegrable]
    have hInner (p : WallParameter) :
        (∫ s, divergenceOf (fderiv ℝ ψ (radialLift h (p, s))) ∂unitRadialMeasure) =
          ∫ s in (0 : ℝ)..1, s * divergenceOf (fderiv ℝ ψ (P s p.1 p.2)) := by
      have hMeasUnit : Measurable (fun s : ℝ => ENNReal.ofReal s) := ENNReal.measurable_ofReal
      rw [unitRadialMeasure, integral_withDensity_eq_integral_toReal_smul hMeasUnit
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      rw [ENNReal.toReal_ofReal hs.1.le, smul_eq_mul]
    simp_rw [hInner]
    have hMeasBase : Measurable (fun p : WallParameter => ENNReal.ofReal (h p.2 ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((hh.continuous.comp continuous_snd).pow 2).measurable
    rw [radialBaseMeasure, integral_withDensity_eq_integral_toReal_smul hMeasBase
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hOuter :
        (∫ p : WallParameter,
          ENNReal.toReal (ENNReal.ofReal (h p.2 ^ 2)) •
            (∫ s in (0 : ℝ)..1, s * divergenceOf (fderiv ℝ ψ (P s p.1 p.2))) ∂wallParameterMeasure J) =
        ∫ p : WallParameter,
          (∫ s in (0 : ℝ)..1, divP s p.1 p.2) ∂wallParameterMeasure J := by
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      dsimp only [divP]
      ring
    rw [hOuter]
    have hDivPCont : Continuous (fun q : WallParameter × ℝ => divP q.2 q.1.1 q.1.2) := by
      refine (continuous_snd.mul ((hh.continuous.pow 2).comp
        (continuous_snd.comp continuous_fst))).mul ?_
      exact hDivCont.comp (hLiftCont.comp (continuous_fst.prodMk continuous_snd))
    have hOuterInt : Integrable (fun p : WallParameter => ∫ s in (0 : ℝ)..1, divP s p.1 p.2)
        (wallParameterMeasure J) := by
      let μw := wallParameterMeasure J
      have hμw : IsFiniteMeasure μw := by
        dsimp only [μw, wallParameterMeasure]
        infer_instance
      have hMeas : AEStronglyMeasurable
          (fun p : WallParameter => ∫ s in (0 : ℝ)..1, divP s p.1 p.2) μw := by
        have hEq : (fun p : WallParameter => ∫ s in (0 : ℝ)..1, divP s p.1 p.2) =
            fun p => ∫ s, divP s p.1 p.2 ∂(volume.restrict (Ioc (0 : ℝ) 1)) := by
          funext p
          exact intervalIntegral.integral_of_le zero_le_one
        rw [hEq]
        exact (hDivPCont.aestronglyMeasurable.integral_prod_right')
      obtain ⟨BdivP, hBdivP⟩ := hBoxCompact.exists_bound_of_continuousOn hDivPCont.continuousOn
      refine (integrable_const (max BdivP 0)).mono' hMeas ?_
      have hMem : ∀ᵐ p ∂μw, p ∈ Ioc (0 : ℝ) (2 * Real.pi) ×ˢ J := by
        dsimp only [μw, wallParameterMeasure]
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod hJ)
      filter_upwards [hMem] with p hp
      rw [Real.norm_eq_abs]
      have hBd : ∀ s ∈ Ι (0 : ℝ) 1, ‖divP s p.1 p.2‖ ≤ max BdivP 0 := fun s hs => by
        rw [uIoc_of_le zero_le_one] at hs
        exact (hBdivP (p, s) ⟨⟨Ioc_subset_Icc_self hp.1, hp.2⟩, Ioc_subset_Icc_self hs⟩).trans
          (le_max_left _ _)
      have hLe := intervalIntegral.norm_integral_le_of_norm_le_const hBd
      simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hLe
    rw [wallParameterMeasure, integral_prod_symm _ hOuterInt]
    have hZeq : (volume.restrict J) = volume.restrict (Ioc (-M) M) :=
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
    rw [hZeq, ← intervalIntegral.integral_of_le (by linarith only [hMpos])]
    refine intervalIntegral.integral_congr fun z _ => ?_
    exact (intervalIntegral.integral_of_le (by positivity)).symm
  let F (s θ z : ℝ) : ℝ :=
    s * h z * (ψ (P s θ z) 0 * Real.cos θ + ψ (P s θ z) 1 * Real.sin θ -
      s * deriv h z * ψ (P s θ z) 2)
  let G (s θ z : ℝ) : ℝ :=
    h z * (-ψ (P s θ z) 0 * Real.sin θ + ψ (P s θ z) 1 * Real.cos θ)
  let H (s θ z : ℝ) : ℝ := s * h z ^ 2 * ψ (P s θ z) 2
  let P_s (s θ z : ℝ) : Cartesian := WithLp.toLp 2 ![h z * Real.cos θ, h z * Real.sin θ, 0]
  let P_θ (s θ z : ℝ) : Cartesian :=
    WithLp.toLp 2 ![-(s * h z * Real.sin θ), s * h z * Real.cos θ, 0]
  let P_z (s θ z : ℝ) : Cartesian :=
    WithLp.toLp 2 ![s * deriv h z * Real.cos θ, s * deriv h z * Real.sin θ, 1]
  have hP_s (s θ z : ℝ) : HasDerivAt (fun t => P t θ z) (P_s s θ z) s := by
    have hEq : (fun t => P t θ z) = fun t =>
        (WithLp.toLp 2 ![t * h z * Real.cos θ, t * h z * Real.sin θ, z] : Cartesian) := rfl
    rw [hEq]
    exact hasDerivAt_toLp3
      (((hasDerivAt_id s).mul_const (h z)).mul_const (Real.cos θ) |>.congr_deriv (by simp))
      (((hasDerivAt_id s).mul_const (h z)).mul_const (Real.sin θ) |>.congr_deriv (by simp))
      (hasDerivAt_const s z)
  have hP_θ (s θ z : ℝ) : HasDerivAt (fun t => P s t z) (P_θ s θ z) θ := by
    have hEq : (fun t => P s t z) = fun t =>
        (WithLp.toLp 2 ![s * h z * Real.cos t, s * h z * Real.sin t, z] : Cartesian) := rfl
    rw [hEq]
    exact hasDerivAt_toLp3
      (((Real.hasDerivAt_cos θ).const_mul (s * h z)).congr_deriv (by ring))
      (((Real.hasDerivAt_sin θ).const_mul (s * h z)).congr_deriv (by ring))
      (hasDerivAt_const θ z)
  have hP_z (s θ z : ℝ) : HasDerivAt (fun t => P s θ t) (P_z s θ z) z := by
    have hEq : (fun t => P s θ t) = fun t =>
        (WithLp.toLp 2 ![s * h t * Real.cos θ, s * h t * Real.sin θ, t] : Cartesian) := rfl
    rw [hEq]
    have hhD : HasDerivAt h (deriv h z) z := (hh.differentiable one_ne_zero z).hasDerivAt
    exact hasDerivAt_toLp3
      (((hhD.const_mul s).mul_const (Real.cos θ)).congr_deriv (by ring))
      (((hhD.const_mul s).mul_const (Real.sin θ)).congr_deriv (by ring))
      (hasDerivAt_id z)
  have hComp {f : ℝ → Cartesian} {f' x₀ : Cartesian} {t : ℝ}
      (hf : HasDerivAt f f' t) (hfx : f t = x₀) (i : Fin 3) :
      HasDerivAt (fun u => ψ (f u) i) (fderiv ℝ ψ x₀ f' i) t := by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
      (((hψ₁.differentiable one_ne_zero (f t)).hasFDerivAt).comp_hasDerivAt t hf)
    exact h1.congr_deriv (by simp only [hfx]; rfl)
  let dF (s θ z : ℝ) : ℝ :=
    h z * (ψ (P s θ z) 0 * Real.cos θ + ψ (P s θ z) 1 * Real.sin θ -
      s * deriv h z * ψ (P s θ z) 2) +
    s * h z * (fderiv ℝ ψ (P s θ z) (P_s s θ z) 0 * Real.cos θ +
      fderiv ℝ ψ (P s θ z) (P_s s θ z) 1 * Real.sin θ -
      deriv h z * ψ (P s θ z) 2 -
      s * deriv h z * fderiv ℝ ψ (P s θ z) (P_s s θ z) 2)
  let dG (s θ z : ℝ) : ℝ :=
    h z * (-(fderiv ℝ ψ (P s θ z) (P_θ s θ z) 0) * Real.sin θ -
      ψ (P s θ z) 0 * Real.cos θ +
      fderiv ℝ ψ (P s θ z) (P_θ s θ z) 1 * Real.cos θ -
      ψ (P s θ z) 1 * Real.sin θ)
  let dH (s θ z : ℝ) : ℝ :=
    s * (2 * h z * deriv h z) * ψ (P s θ z) 2 +
      s * h z ^ 2 * fderiv ℝ ψ (P s θ z) (P_z s θ z) 2
  have hDerivF (s θ z : ℝ) : HasDerivAt (fun t => F t θ z) (dF s θ z) s := by
    have h0 := hComp (hP_s s θ z) rfl 0
    have h1 := hComp (hP_s s θ z) rfl 1
    have h2 := hComp (hP_s s θ z) rfl 2
    have hBr := (((h0.mul_const (Real.cos θ)).add (h1.mul_const (Real.sin θ))).sub
      (((hasDerivAt_id s).mul_const (deriv h z)).mul h2))
    have hPre := ((hasDerivAt_id s).mul_const (h z)).mul hBr
    exact hPre.congr_deriv (by simp only [dF, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]; ring)
  have hDerivG (s θ z : ℝ) : HasDerivAt (fun t => G s t z) (dG s θ z) θ := by
    have h0 := hComp (hP_θ s θ z) rfl 0
    have h1 := hComp (hP_θ s θ z) rfl 1
    have hBr := ((h0.neg.mul (Real.hasDerivAt_sin θ)).add (h1.mul (Real.hasDerivAt_cos θ)))
    exact (hBr.const_mul (h z)).congr_deriv (by simp only [dG, Pi.neg_apply]; ring)
  have hDerivH (s θ z : ℝ) : HasDerivAt (fun t => H s θ t) (dH s θ z) z := by
    have h2 := hComp (hP_z s θ z) rfl 2
    have hhD : HasDerivAt h (deriv h z) z := (hh.differentiable one_ne_zero z).hasDerivAt
    have hPre := ((hhD.pow 2).const_mul s).mul h2
    exact hPre.congr_deriv (by simp only [dH, Pi.pow_apply]; ring)
  have hSum (s θ z : ℝ) : dF s θ z + dG s θ z + dH s θ z = divP s θ z := by
    let T := fderiv ℝ ψ (P s θ z)
    have hs0 : T (P_s s θ z) 0 =
        h z * Real.cos θ * T (EuclideanSpace.single 0 1) 0 +
        h z * Real.sin θ * T (EuclideanSpace.single 1 1) 0 := by
      simpa only [zero_mul, add_zero] using
        fderiv_apply_toLp3 T (h z * Real.cos θ) (h z * Real.sin θ) 0 0
    have hs1 : T (P_s s θ z) 1 =
        h z * Real.cos θ * T (EuclideanSpace.single 0 1) 1 +
        h z * Real.sin θ * T (EuclideanSpace.single 1 1) 1 := by
      simpa only [zero_mul, add_zero] using
        fderiv_apply_toLp3 T (h z * Real.cos θ) (h z * Real.sin θ) 0 1
    have hs2 : T (P_s s θ z) 2 =
        h z * Real.cos θ * T (EuclideanSpace.single 0 1) 2 +
        h z * Real.sin θ * T (EuclideanSpace.single 1 1) 2 := by
      simpa only [zero_mul, add_zero] using
        fderiv_apply_toLp3 T (h z * Real.cos θ) (h z * Real.sin θ) 0 2
    have hθ0 : T (P_θ s θ z) 0 =
        -(s * h z * Real.sin θ) * T (EuclideanSpace.single 0 1) 0 +
        s * h z * Real.cos θ * T (EuclideanSpace.single 1 1) 0 := by
      simpa only [zero_mul, add_zero] using
        fderiv_apply_toLp3 T (-(s * h z * Real.sin θ)) (s * h z * Real.cos θ) 0 0
    have hθ1 : T (P_θ s θ z) 1 =
        -(s * h z * Real.sin θ) * T (EuclideanSpace.single 0 1) 1 +
        s * h z * Real.cos θ * T (EuclideanSpace.single 1 1) 1 := by
      simpa only [zero_mul, add_zero] using
        fderiv_apply_toLp3 T (-(s * h z * Real.sin θ)) (s * h z * Real.cos θ) 0 1
    have hz2 : T (P_z s θ z) 2 =
        s * deriv h z * Real.cos θ * T (EuclideanSpace.single 0 1) 2 +
        s * deriv h z * Real.sin θ * T (EuclideanSpace.single 1 1) 2 +
        T (EuclideanSpace.single 2 1) 2 := by
      simpa only [one_mul] using
        fderiv_apply_toLp3 T (s * deriv h z * Real.cos θ) (s * deriv h z * Real.sin θ) 1 2
    dsimp only [dF, dG, dH, divP, divergenceOf]
    rw [Fin.sum_univ_three]
    dsimp only [T] at hs0 hs1 hs2 hθ0 hθ1 hz2
    rw [hs0, hs1, hs2, hθ0, hθ1, hz2]
    have hTrig := Real.cos_sq_add_sin_sq θ
    linear_combination s * h z ^ 2 * (fderiv ℝ ψ (P s θ z) (EuclideanSpace.single 0 1) 0 +
      fderiv ℝ ψ (P s θ z) (EuclideanSpace.single 1 1) 1) * hTrig
  have hPCont' : Continuous (fun q : ℝ × ℝ × ℝ => P q.1 q.2.1 q.2.2) := by
    unfold P radialLift wallParam
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact (continuous_fst.mul (hh.continuous.comp (continuous_snd.comp continuous_snd))).mul
        (Real.continuous_cos.comp (continuous_fst.comp continuous_snd))
    · exact (continuous_fst.mul (hh.continuous.comp (continuous_snd.comp continuous_snd))).mul
        (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))
    · exact continuous_snd.comp continuous_snd
  have hfCont : Continuous (fderiv ℝ ψ) := hψ₁.continuous_fderiv one_ne_zero
  have hhDerivCont : Continuous (deriv h) := hh.continuous_deriv_one
  have hFDerivCont : Continuous (fun q : ℝ × ℝ × ℝ => dF q.1 q.2.1 q.2.2) := by
    let eval (k : Fin 3) (v : ℝ × ℝ × ℝ → Cartesian) : ℝ × ℝ × ℝ → ℝ :=
      fun q => (EuclideanSpace.proj (𝕜 := ℝ) k) (fderiv ℝ ψ (P q.1 q.2.1 q.2.2) (v q))
    have hPsi (k : Fin 3) : Continuous (fun q : ℝ × ℝ × ℝ => ψ (P q.1 q.2.1 q.2.2) k) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (hψ₁.continuous.comp hPCont')
    have hPsCont : Continuous (fun q : ℝ × ℝ × ℝ => P_s q.1 q.2.1 q.2.2) := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i
      · exact (hh.continuous.comp (continuous_snd.comp continuous_snd)).mul
          (Real.continuous_cos.comp (continuous_fst.comp continuous_snd))
      · exact (hh.continuous.comp (continuous_snd.comp continuous_snd)).mul
          (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))
      · exact continuous_const
    have hEv (k : Fin 3) : Continuous (fun q : ℝ × ℝ × ℝ =>
        fderiv ℝ ψ (P q.1 q.2.1 q.2.2) (P_s q.1 q.2.1 q.2.2) k) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
        ((hfCont.comp hPCont').clm_apply hPsCont)
    have hZ : Continuous (fun q : ℝ × ℝ × ℝ => q.2.2) := continuous_snd.comp continuous_snd
    have hTh : Continuous (fun q : ℝ × ℝ × ℝ => q.2.1) := continuous_fst.comp continuous_snd
    have hS : Continuous (fun q : ℝ × ℝ × ℝ => q.1) := continuous_fst
    exact ((hh.continuous.comp hZ).mul ((((hPsi 0).mul (Real.continuous_cos.comp hTh)).add
      ((hPsi 1).mul (Real.continuous_sin.comp hTh))).sub
      ((hS.mul (hhDerivCont.comp hZ)).mul (hPsi 2)))).add
      ((hS.mul (hh.continuous.comp hZ)).mul (((((hEv 0).mul (Real.continuous_cos.comp hTh)).add
      ((hEv 1).mul (Real.continuous_sin.comp hTh))).sub
      ((hhDerivCont.comp hZ).mul (hPsi 2))).sub
      ((hS.mul (hhDerivCont.comp hZ)).mul (hEv 2))))
  have hGDerivCont : Continuous (fun q : ℝ × ℝ × ℝ => dG q.1 q.2.1 q.2.2) := by
    have hPsi (k : Fin 3) : Continuous (fun q : ℝ × ℝ × ℝ => ψ (P q.1 q.2.1 q.2.2) k) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (hψ₁.continuous.comp hPCont')
    have hPθCont : Continuous (fun q : ℝ × ℝ × ℝ => P_θ q.1 q.2.1 q.2.2) := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i
      · exact ((continuous_fst.mul (hh.continuous.comp (continuous_snd.comp continuous_snd))).mul
          (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))).neg
      · exact (continuous_fst.mul (hh.continuous.comp (continuous_snd.comp continuous_snd))).mul
          (Real.continuous_cos.comp (continuous_fst.comp continuous_snd))
      · exact continuous_const
    have hEv (k : Fin 3) : Continuous (fun q : ℝ × ℝ × ℝ =>
        fderiv ℝ ψ (P q.1 q.2.1 q.2.2) (P_θ q.1 q.2.1 q.2.2) k) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
        ((hfCont.comp hPCont').clm_apply hPθCont)
    have hZ : Continuous (fun q : ℝ × ℝ × ℝ => q.2.2) := continuous_snd.comp continuous_snd
    have hTh : Continuous (fun q : ℝ × ℝ × ℝ => q.2.1) := continuous_fst.comp continuous_snd
    exact (hh.continuous.comp hZ).mul (((((hEv 0).neg.mul (Real.continuous_sin.comp hTh)).sub
      ((hPsi 0).mul (Real.continuous_cos.comp hTh))).add
      ((hEv 1).mul (Real.continuous_cos.comp hTh))).sub
      ((hPsi 1).mul (Real.continuous_sin.comp hTh)))
  have hHDerivCont : Continuous (fun q : ℝ × ℝ × ℝ => dH q.1 q.2.1 q.2.2) := by
    have hPsi2 : Continuous (fun q : ℝ × ℝ × ℝ => ψ (P q.1 q.2.1 q.2.2) 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (hψ₁.continuous.comp hPCont')
    have hPzCont : Continuous (fun q : ℝ × ℝ × ℝ => P_z q.1 q.2.1 q.2.2) := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i
      · exact (continuous_fst.mul (hhDerivCont.comp (continuous_snd.comp continuous_snd))).mul
          (Real.continuous_cos.comp (continuous_fst.comp continuous_snd))
      · exact (continuous_fst.mul (hhDerivCont.comp (continuous_snd.comp continuous_snd))).mul
          (Real.continuous_sin.comp (continuous_fst.comp continuous_snd))
      · exact continuous_const
    have hEv2 : Continuous (fun q : ℝ × ℝ × ℝ =>
        fderiv ℝ ψ (P q.1 q.2.1 q.2.2) (P_z q.1 q.2.1 q.2.2) 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        ((hfCont.comp hPCont').clm_apply hPzCont)
    have hZ : Continuous (fun q : ℝ × ℝ × ℝ => q.2.2) := continuous_snd.comp continuous_snd
    have hS : Continuous (fun q : ℝ × ℝ × ℝ => q.1) := continuous_fst
    exact ((hS.mul (((continuous_const.mul (hh.continuous.comp hZ)).mul (hhDerivCont.comp hZ)))).mul
      hPsi2).add ((hS.mul ((hh.continuous.comp hZ).pow 2)).mul hEv2)
  have hSplitS (θ z : ℝ) :
      (∫ s in (0 : ℝ)..1, divP s θ z) =
        (∫ s in (0 : ℝ)..1, dF s θ z) + (∫ s in (0 : ℝ)..1, dG s θ z) +
          (∫ s in (0 : ℝ)..1, dH s θ z) := by
    have hI1 : IntervalIntegrable (fun s => dF s θ z) volume 0 1 :=
      (hFDerivCont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).intervalIntegrable 0 1
    have hI2 : IntervalIntegrable (fun s => dG s θ z) volume 0 1 :=
      (hGDerivCont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).intervalIntegrable 0 1
    have hI3 : IntervalIntegrable (fun s => dH s θ z) volume 0 1 :=
      (hHDerivCont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).intervalIntegrable 0 1
    have hAdd : (fun s => divP s θ z) = fun s => (dF s θ z + dG s θ z) + dH s θ z :=
      funext fun s => (hSum s θ z).symm
    rw [hAdd, intervalIntegral.integral_add (hI1.add hI2) hI3,
      intervalIntegral.integral_add hI1 hI2]
  have hIntInner {g : ℝ → ℝ → ℝ → ℝ} (hg : Continuous (fun q : ℝ × ℝ × ℝ => g q.1 q.2.1 q.2.2)) :
      Continuous (fun p : ℝ × ℝ => ∫ s in (0 : ℝ)..1, g s p.1 p.2) := by
    have hC := continuous_parametric_integral_of_continuous (μ := volume) (s := Icc (0 : ℝ) 1)
      (f := fun p : ℝ × ℝ => fun s : ℝ => g s p.1 p.2)
      (hg.comp (continuous_snd.prodMk continuous_fst)) isCompact_Icc
    have hEq : (fun p : ℝ × ℝ => ∫ s in (0 : ℝ)..1, g s p.1 p.2) =
        fun p : ℝ × ℝ => ∫ s in Icc (0 : ℝ) 1, g s p.1 p.2 ∂volume := by
      funext p
      rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    simpa only [hEq] using hC
  have hContF := hIntInner hFDerivCont
  have hContG := hIntInner hGDerivCont
  have hContH := hIntInner hHDerivCont
  have hIntθCont {g : ℝ → ℝ → ℝ → ℝ} (hg : Continuous (fun q : ℝ × ℝ × ℝ => g q.1 q.2.1 q.2.2)) :
      Continuous (fun z : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, g s θ z) := by
    have hIn := hIntInner hg
    have hC := continuous_parametric_integral_of_continuous (μ := volume)
      (s := Icc (0 : ℝ) (2 * Real.pi))
      (f := fun z θ => ∫ s in (0 : ℝ)..1, g s θ z)
      (hIn.comp (continuous_snd.prodMk continuous_fst)) isCompact_Icc
    have hEq : (fun z : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, g s θ z) =
        fun z : ℝ => ∫ θ in Icc (0 : ℝ) (2 * Real.pi), ∫ s in (0 : ℝ)..1, g s θ z ∂volume := by
      funext z
      rw [intervalIntegral.integral_of_le (by positivity), Measure.restrict_congr_set Ioc_ae_eq_Icc]
    simpa only [hEq] using hC
  have hIF_int : IntervalIntegrable (fun z => ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, dF s θ z)
      volume (-M) M := (hIntθCont hFDerivCont).intervalIntegrable (-M) M
  have hIG_int : IntervalIntegrable (fun z => ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, dG s θ z)
      volume (-M) M := (hIntθCont hGDerivCont).intervalIntegrable (-M) M
  have hIH_int : IntervalIntegrable (fun z => ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, dH s θ z)
      volume (-M) M := (hIntθCont hHDerivCont).intervalIntegrable (-M) M
  have hSplitθ (z : ℝ) :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, divP s θ z) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, dF s θ z) +
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, dG s θ z) +
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, dH s θ z) := by
    have hI1 : IntervalIntegrable (fun θ => ∫ s in (0 : ℝ)..1, dF s θ z) volume 0 (2 * Real.pi) :=
      (hContF.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 (2 * Real.pi)
    have hI2 : IntervalIntegrable (fun θ => ∫ s in (0 : ℝ)..1, dG s θ z) volume 0 (2 * Real.pi) :=
      (hContG.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 (2 * Real.pi)
    have hI3 : IntervalIntegrable (fun θ => ∫ s in (0 : ℝ)..1, dH s θ z) volume 0 (2 * Real.pi) :=
      (hContH.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 (2 * Real.pi)
    simp_rw [hSplitS]
    rw [intervalIntegral.integral_add (hI1.add hI2) hI3, intervalIntegral.integral_add hI1 hI2]
  have hSplitZ :
      (∫ z in (-M)..M, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, divP s θ z) =
        (∫ z in (-M)..M, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, dF s θ z) +
        (∫ z in (-M)..M, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, dG s θ z) +
        (∫ z in (-M)..M, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, dH s θ z) := by
    simp_rw [hSplitθ]
    rw [intervalIntegral.integral_add (hIF_int.add hIG_int) hIH_int,
      intervalIntegral.integral_add hIF_int hIG_int]
  have hTermF :
      (∫ z in (-M)..M, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, dF s θ z) =
        ∫ z, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ⟪wallNormal h θ z, ψ (wallParam h θ z)⟫_ℝ * (h z * normalFactor h z) := by
    have hInnerF (θ z : ℝ) : (∫ s in (0 : ℝ)..1, dF s θ z) =
        ⟪wallNormal h θ z, ψ (wallParam h θ z)⟫_ℝ * (h z * normalFactor h z) := by
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hDerivF s θ z)
        ((hFDerivCont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).intervalIntegrable 0 1)
      have hF0 : F 0 θ z = 0 := by simp [F]
      have hP1 : P 1 θ z = wallParam h θ z := by
        simp [P, radialLift, wallParam]
      have hNpos : 0 < normalFactor h z := by
        unfold normalFactor
        exact Real.sqrt_pos.mpr (by positivity)
      have hF1 : F 1 θ z =
          ⟪wallNormal h θ z, ψ (wallParam h θ z)⟫_ℝ * (h z * normalFactor h z) := by
        simp only [F, hP1, one_mul]
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
        simp [wallNormal]
        have hNormNe : normalFactor h z ≠ 0 := hNpos.ne'
        field_simp [hNormNe]
        ring
      rw [hFTC, hF0, sub_zero, hF1]
    simp_rw [hInnerF]
    rw [intervalIntegral.integral_of_le (by linarith only [hMpos]),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have hzAbs : N₀ ≤ |z| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hz
      rcases hz with hLt | hGt
      · exact (by linarith only [hMgt] : N₀ ≤ M).trans (le_trans (by linarith only [hLt]) (neg_le_abs z))
      · exact (by linarith only [hMgt] : N₀ ≤ M).trans (hGt.le.trans (le_abs_self z))
    have hZeroθ (θ : ℝ) :
        ⟪wallNormal h θ z, ψ (wallParam h θ z)⟫_ℝ * (h z * normalFactor h z) = 0 := by
      have hWz : ψ (wallParam h θ z) = 0 := hSupp _ (by simpa [wallParam] using hzAbs)
      rw [hWz, inner_zero_right, zero_mul]
    simp only [hZeroθ, intervalIntegral.integral_zero]
  have hTermG :
      (∫ z in (-M)..M, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, dG s θ z) = 0 := by
    have hInnerG (z : ℝ) :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, dG s θ z) = 0 := by
      have hSwap := intervalIntegral_swap_continuous (a := 0) (b := 2 * Real.pi)
        (c := 0) (d := 1) (by positivity) zero_le_one
        (f := fun θ s => dG s θ z)
        ((hGDerivCont.comp (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))).continuousOn)
      rw [hSwap]
      have hZeroS (s : ℝ) : (∫ θ in (0 : ℝ)..(2 * Real.pi), dG s θ z) = 0 := by
        have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun θ _ => hDerivG s θ z)
          ((hGDerivCont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).intervalIntegrable
            0 (2 * Real.pi))
        have hPer : P s (2 * Real.pi) z = P s 0 z := by
          simp [P, radialLift, wallParam, Real.cos_two_pi, Real.sin_two_pi]
        have hGeq : G s (2 * Real.pi) z = G s 0 z := by
          simp [G, hPer, Real.cos_two_pi, Real.sin_two_pi]
        rw [hFTC, hGeq, sub_self]
      simp only [hZeroS, intervalIntegral.integral_zero]
    simp only [hInnerG, intervalIntegral.integral_zero]
  have hTermH :
      (∫ z in (-M)..M, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, dH s θ z) = 0 := by
    have hSwap1 := intervalIntegral_swap_continuous (a := -M) (b := M) (c := 0) (d := 2 * Real.pi)
      (by linarith only [hMpos]) (by positivity)
      (f := fun z θ => ∫ s in (0 : ℝ)..1, dH s θ z)
      ((hContH.comp (continuous_snd.prodMk continuous_fst)).continuousOn)
    rw [hSwap1]
    have hInnerH (θ : ℝ) : (∫ z in (-M)..M, ∫ s in (0 : ℝ)..1, dH s θ z) = 0 := by
      have hSwap2 := intervalIntegral_swap_continuous (a := -M) (b := M) (c := 0) (d := 1)
        (by linarith only [hMpos]) zero_le_one
        (f := fun z s => dH s θ z)
        ((hHDerivCont.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))).continuousOn)
      rw [hSwap2]
      have hZeroS (s : ℝ) : (∫ z in (-M)..M, dH s θ z) = 0 := by
        have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun z _ => hDerivH s θ z)
          ((hHDerivCont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable
            (-M) M)
        have hHM : ψ (P s θ M) = 0 := hSupp _ (by
          change N₀ ≤ |M|
          rw [abs_of_pos hMpos]
          linarith only [hMgt])
        have hHNegM : ψ (P s θ (-M)) = 0 := hSupp _ (by
          change N₀ ≤ |-M|
          rw [abs_neg, abs_of_pos hMpos]
          linarith only [hMgt])
        have hH1 : H s θ M = 0 := by simp [H, hHM]
        have hH2 : H s θ (-M) = 0 := by simp [H, hHNegM]
        rw [hFTC, hH1, hH2, sub_zero]
      simp only [hZeroS, intervalIntegral.integral_zero]
    simp only [hInnerH, intervalIntegral.integral_zero]
  rw [hVolumeEq, hSplitZ, hTermF, hTermG, hTermH, add_zero, add_zero]

/-- Divergence pairing of the constant background stress `stretchStress 1 e`
with an `IsTubeTest` field on `graphTube h`. -/
theorem integral_stretchStress_tubeTest (e : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hPos : ∀ z, 0 < h z) {φ : Cartesian → Cartesian} (hφ : IsTubeTest φ) :
    (∫ x in graphTube h, frobeniusPairing (stretchStress 1 e) (fderiv ℝ φ x)) =
      ∫ z, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪stretchStress 1 e (wallNormal h θ z), φ (wallParam h θ z)⟫_ℝ * (h z * normalFactor h z) := by
  let ψ : Cartesian → Cartesian := fun x => stretchStress 1 e (φ x)
  have hψ : IsTubeTest ψ := by
    refine ⟨(stretchStress 1 e).contDiff.comp hφ.1, ?_⟩
    obtain ⟨N, hN⟩ := hφ.2
    exact ⟨N, fun x hx => by simp [ψ, hN x hx]⟩
  have hDivEq (x : Cartesian) :
      frobeniusPairing (stretchStress 1 e) (fderiv ℝ φ x) = divergenceOf (fderiv ℝ ψ x) := by
    rw [frobeniusPairing_stretchStress]
    have hFd : fderiv ℝ ψ x = (stretchStress 1 e).comp (fderiv ℝ φ x) :=
      (stretchStress 1 e).hasFDerivAt.comp x (hφ.1.differentiable one_ne_zero x).hasFDerivAt |>.fderiv
    rw [hFd]
  have hInnerEq (θ z : ℝ) :
      ⟪stretchStress 1 e (wallNormal h θ z), φ (wallParam h θ z)⟫_ℝ =
        ⟪wallNormal h θ z, ψ (wallParam h θ z)⟫_ℝ :=
    stretchStress_adjoint_inner e (wallNormal h θ z) (φ (wallParam h θ z))
  simp_rw [hDivEq, hInnerEq]
  exact integral_divergence_tubeTest hh hPos hψ

/-! ### Wall pairing equivalence and `orthogonalAverage` invariance -/

private theorem wallParam_rotation {h : ℝ → ℝ} (a θ z : ℝ) :
    rotation (a : Real.Angle) (wallParam h θ z) = wallParam h (θ + a) z := by
  rw [rotation_real]
  ext i
  fin_cases i
  · change Real.cos a * (h z * Real.cos θ) - Real.sin a * (h z * Real.sin θ) = h z * Real.cos (θ + a)
    rw [Real.cos_add]; ring
  · change Real.sin a * (h z * Real.cos θ) + Real.cos a * (h z * Real.sin θ) = h z * Real.sin (θ + a)
    rw [Real.sin_add]; ring
  · rfl

private theorem wallParam_reflection {h : ℝ → ℝ} (θ z : ℝ) :
    reflection (wallParam h θ z) = wallParam h (-θ) z := by
  ext i
  fin_cases i
  · change h z * Real.cos θ = h z * Real.cos (-θ)
    rw [Real.cos_neg]
  · change -(h z * Real.sin θ) = h z * Real.sin (-θ)
    rw [Real.sin_neg, mul_neg]
  · rfl

private theorem wallNormal_rotation {h : ℝ → ℝ} (a θ z : ℝ) :
    rotation (a : Real.Angle) (wallNormal h θ z) = wallNormal h (θ + a) z := by
  rw [rotation_real]
  ext i
  fin_cases i
  · change Real.cos a * (Real.cos θ / normalFactor h z) -
        Real.sin a * (Real.sin θ / normalFactor h z) = Real.cos (θ + a) / normalFactor h z
    rw [Real.cos_add]; ring
  · change Real.sin a * (Real.cos θ / normalFactor h z) +
        Real.cos a * (Real.sin θ / normalFactor h z) = Real.sin (θ + a) / normalFactor h z
    rw [Real.sin_add]; ring
  · rfl

private theorem wallNormal_reflection {h : ℝ → ℝ} (θ z : ℝ) :
    reflection (wallNormal h θ z) = wallNormal h (-θ) z := by
  ext i
  fin_cases i
  · change Real.cos θ / normalFactor h z = Real.cos (-θ) / normalFactor h z
    rw [Real.cos_neg]
  · change -(Real.sin θ / normalFactor h z) = Real.sin (-θ) / normalFactor h z
    rw [Real.sin_neg, neg_div]
  · rfl

/-- Pairing any equivariant field along the wall with `orthogonalAverage φ`
gives the same angular integral as pairing with `φ`. -/
theorem integral_equivariant_inner_orthogonalAverage {h : ℝ → ℝ}
    {w : ℝ → Cartesian} (hwCont : Continuous w)
    (hwRot : ∀ a θ : ℝ, w (θ + a) = rotation (a : Real.Angle) (w θ))
    (hwRef : ∀ θ : ℝ, w (-θ) = reflection (w θ))
    (hwPer : Function.Periodic w (2 * Real.pi))
    (z : ℝ) {φ : Cartesian → Cartesian} (hφ : Continuous φ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ⟪w θ, orthogonalAverage φ (wallParam h θ z)⟫_ℝ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ⟪w θ, φ (wallParam h θ z)⟫_ℝ := by
  have hWallCont : Continuous (fun θ : ℝ => wallParam h θ z) := by
    unfold wallParam
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const.mul Real.continuous_cos
    · exact continuous_const.mul Real.continuous_sin
    · exact continuous_const
  have hWallPer : Function.Periodic (fun θ : ℝ => wallParam h θ z) (2 * Real.pi) := fun θ => by
    simp [wallParam, Real.cos_add_two_pi, Real.sin_add_two_pi]
  let f (θ : ℝ) : ℝ := ⟪w θ, φ (wallParam h θ z)⟫_ℝ
  have hfCont : Continuous f := hwCont.inner (hφ.comp hWallCont)
  have hfPer : Function.Periodic f (2 * Real.pi) := fun θ => by
    dsimp only [f]
    have h1 := hWallPer θ
    dsimp only at h1
    rw [hwPer θ, h1]
  have hRotFixed (α : Real.Angle) :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪w θ, vectorPull (rotation α) φ (wallParam h θ z)⟫_ℝ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
    refine Real.Angle.induction_on α fun a => ?_
    have hIntegrand (θ : ℝ) :
        ⟪w θ, vectorPull (rotation (a : Real.Angle)) φ (wallParam h θ z)⟫_ℝ = f (θ + a) := by
      rw [vectorPull, ← (rotation (a : Real.Angle)).inner_map_eq_flip,
        ← hwRot a θ, wallParam_rotation]
    simp_rw [hIntegrand]
    rw [intervalIntegral.integral_comp_add_right f a, zero_add, add_comm (2 * Real.pi) a]
    simpa only [zero_add] using hfPer.intervalIntegral_add_eq a 0
  have hRotAvg :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪w θ, rotationAverage φ (wallParam h θ z)⟫_ℝ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
    let G : ℝ × Real.Angle → ℝ := fun q =>
      ⟪w q.1, vectorPull (rotation q.2) φ (wallParam h q.1 z)⟫_ℝ
    have hOrbit : Continuous (fun q : ℝ × Real.Angle => rotation q.2 (wallParam h q.1 z)) :=
      AppB.Lemma01OrthogonalAction.continuous_rotation_uncurry.comp
        (continuous_snd.prodMk (hWallCont.comp continuous_fst))
    have hPullCont : Continuous (fun q : ℝ × Real.Angle =>
        vectorPull (rotation q.2) φ (wallParam h q.1 z)) := by
      have hNeg : Continuous (fun q : ℝ × Real.Angle => -q.2) := continuous_neg.comp continuous_snd
      unfold vectorPull
      simp only [AppB.Lemma01OrthogonalAction.rotation_symm]
      exact AppB.Lemma01OrthogonalAction.continuous_rotation_uncurry.comp
        (hNeg.prodMk (hφ.comp hOrbit))
    have hGCont : Continuous G := (hwCont.comp continuous_fst).inner hPullCont
    have hInner (θ : ℝ) :
        ⟪w θ, rotationAverage φ (wallParam h θ z)⟫_ℝ =
          ∫ α : Real.Angle, G (θ, α) ∂angleHaar := by
      unfold rotationAverage
      have hInt : Integrable (fun α : Real.Angle => vectorPull (rotation α) φ (wallParam h θ z))
          angleHaar :=
        (hPullCont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      exact (ContinuousLinearMap.integral_comp_comm (innerSL ℝ (w θ)) hInt).symm
    simp_rw [hInner]
    let μθ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
    have : IsFiniteMeasure μθ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    obtain ⟨BG, hBG⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
      hGCont.continuousOn
    have hGInt : Integrable G (μθ.prod angleHaar) := by
      refine (integrable_const (max BG 0)).mono' hGCont.aestronglyMeasurable ?_
      have hMem : ∀ᵐ q : ℝ × Real.Angle ∂(μθ.prod angleHaar), q.1 ∈ Ioc (0 : ℝ) (2 * Real.pi) := by
        dsimp only [μθ]
        have h1 : ∀ᵐ θ ∂μθ, θ ∈ Ioc (0 : ℝ) (2 * Real.pi) := ae_restrict_mem measurableSet_Ioc
        exact ((Measure.ae_prod_iff_ae_ae (μ := μθ) (ν := angleHaar)
          (measurableSet_Ioc.prod MeasurableSet.univ)).2
          (h1.mono fun θ hθ => Eventually.of_forall fun _ => ⟨hθ, mem_univ _⟩)).mono
          fun _ hq => hq.1
      filter_upwards [hMem] with q hq
      exact (hBG q ⟨Ioc_subset_Icc_self hq, mem_univ _⟩).trans (le_max_left _ _)
    have hSwap := integral_integral_swap (f := fun θ α => G (θ, α)) hGInt
    rw [intervalIntegral.integral_of_le (by positivity)]
    change (∫ θ, ∫ α : Real.Angle, G (θ, α) ∂angleHaar ∂μθ) = _
    rw [hSwap]
    have hSlice (α : Real.Angle) :
        (∫ θ, G (θ, α) ∂μθ) = ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
      rw [← intervalIntegral.integral_of_le (by positivity)]
      exact hRotFixed α
    simp_rw [hSlice, integral_const, probReal_univ, one_smul]
  have hRotWallCont : Continuous (fun θ : ℝ => rotationAverage φ (wallParam h θ z)) := by
    have hOrbit : Continuous (fun q : ℝ × Real.Angle => rotation q.2 (wallParam h q.1 z)) :=
      AppB.Lemma01OrthogonalAction.continuous_rotation_uncurry.comp
        (continuous_snd.prodMk (hWallCont.comp continuous_fst))
    let P : ℝ × Real.Angle → Cartesian := fun q => vectorPull (rotation q.2) φ (wallParam h q.1 z)
    have hPCont : Continuous P := by
      have hNeg : Continuous (fun q : ℝ × Real.Angle => -q.2) := continuous_neg.comp continuous_snd
      show Continuous (fun q : ℝ × Real.Angle => vectorPull (rotation q.2) φ (wallParam h q.1 z))
      unfold vectorPull
      simp only [AppB.Lemma01OrthogonalAction.rotation_symm]
      exact AppB.Lemma01OrthogonalAction.continuous_rotation_uncurry.comp
        (hNeg.prodMk (hφ.comp hOrbit))
    rw [continuous_iff_continuousAt]
    intro θ₀
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
      (hPCont.continuousOn : ContinuousOn P (Icc (θ₀ - 1) (θ₀ + 1) ×ˢ univ))
    change ContinuousAt (fun θ => ∫ α : Real.Angle, P (θ, α) ∂angleHaar) θ₀
    apply continuousAt_of_dominated (bound := fun _ => max M 0)
    · filter_upwards with θ using
        (hPCont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [Icc_mem_nhds (by linarith : θ₀ - 1 < θ₀) (by linarith : θ₀ < θ₀ + 1)]
        with θ hθ
      filter_upwards with α using
        (hM (θ, α) ⟨hθ, mem_univ α⟩).trans (le_max_left _ _)
    · exact integrable_const (max M 0)
    · filter_upwards with α using
        (hPCont.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hRefAvg :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪w θ, reflection (rotationAverage φ (reflection (wallParam h θ z)))⟫_ℝ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
    have hIntegrand (θ : ℝ) :
        ⟪w θ, reflection (rotationAverage φ (reflection (wallParam h θ z)))⟫_ℝ =
          ⟪w (-θ), rotationAverage φ (wallParam h (-θ) z)⟫_ℝ := by
      rw [← reflection.inner_map_map (w θ), AppB.Lemma01OrthogonalAction.reflection_involution,
        ← hwRef θ, wallParam_reflection]
    simp_rw [hIntegrand]
    rw [intervalIntegral.integral_comp_neg (fun θ => ⟪w θ, rotationAverage φ (wallParam h θ z)⟫_ℝ),
      neg_zero]
    let g (θ : ℝ) := ⟪w θ, rotationAverage φ (wallParam h θ z)⟫_ℝ
    have hgCont : Continuous g := hwCont.inner hRotWallCont
    have hgPer : Function.Periodic g (2 * Real.pi) := fun θ => by
      dsimp only [g]
      have h1 := hWallPer θ
      dsimp only at h1
      rw [hwPer θ, h1]
    have hPerEq := hgPer.intervalIntegral_add_eq (-(2 * Real.pi)) 0
    have hShift : ∫ θ in (-(2 * Real.pi))..0, g θ = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
      simpa only [neg_add_cancel, zero_add] using hPerEq
    exact hShift.trans hRotAvg
  have hI1 : IntervalIntegrable (fun θ => ⟪w θ, rotationAverage φ (wallParam h θ z)⟫_ℝ)
      volume 0 (2 * Real.pi) :=
    (hwCont.inner hRotWallCont).intervalIntegrable 0 (2 * Real.pi)
  have hI2 : IntervalIntegrable (fun θ =>
      ⟪w θ, reflection (rotationAverage φ (reflection (wallParam h θ z)))⟫_ℝ)
      volume 0 (2 * Real.pi) := by
    have hRefCont : Continuous (fun θ : ℝ =>
        reflection (rotationAverage φ (reflection (wallParam h θ z)))) := by
      have hEq : (fun θ : ℝ => reflection (rotationAverage φ (reflection (wallParam h θ z)))) =
          fun θ => reflection (rotationAverage φ (wallParam h (-θ) z)) := by
        funext θ
        rw [wallParam_reflection]
      rw [hEq]
      exact reflection.continuous.comp (hRotWallCont.comp continuous_neg)
    exact (hwCont.inner hRefCont).intervalIntegrable 0 (2 * Real.pi)
  have hOrtho (θ : ℝ) :
      ⟪w θ, orthogonalAverage φ (wallParam h θ z)⟫_ℝ =
        (1 / 2 : ℝ) * (⟪w θ, rotationAverage φ (wallParam h θ z)⟫_ℝ +
          ⟪w θ, reflection (rotationAverage φ (reflection (wallParam h θ z)))⟫_ℝ) := by
    simp only [orthogonalAverage, inner_smul_right, inner_add_right]
  simp_rw [hOrtho, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hI1 hI2,
    hRotAvg, hRefAvg]
  ring

private theorem wallCutMeasure_eq_density {h : ℝ → ℝ} {J : Set ℝ} (hJ : MeasurableSet J)
    (hPos : ∀ z, 0 ≤ h z) :
    wallCutMeasure h J =
      (wallParameterMeasure J).withDensity
        (fun p => ENNReal.ofReal (h p.2 * normalFactor h p.2)) := by
  have hRect : Prod.snd ⁻¹' J = (univ : Set ℝ) ×ˢ J := by ext p; simp
  have hMeasure : wallParameters.restrict (Prod.snd ⁻¹' J) = wallParameterMeasure J := by
    rw [hRect, wallParameters, wallParameterMeasure, ← Measure.prod_restrict, Measure.restrict_univ]
  unfold wallCutMeasure graphWallMeasure
  rw [restrict_withDensity (hJ.preimage measurable_snd), hMeasure]
  apply congrArg (fun d => (wallParameterMeasure J).withDensity d)
  funext p
  rw [wallDensity_eq (hPos p.2) p.1]

/-- Connecting the physical capillary wall integral of `orthogonalAverage φ` plus the
`stretchStress` tube pairing to `-capillaryWallPairing h φ`. -/
theorem capillaryWallPairing_eq_integral_wallCut (T : ℝ) {M : ℝ} (hM : 0 ≤ M)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hPos : ∀ z, 0 < h z)
    (hFlat : ∀ z ∉ Icc (-M) M, h z = 1)
    {φ : Cartesian → Cartesian} (hφ : IsTubeTest φ) :
    (∫ q, ⟪physicalCapillaryLoad T h q, orthogonalAverage φ (wallParam h q.1 q.2)⟫_ℝ
        ∂wallCutMeasure h (Icc (-M) M)) +
      (∫ x in graphTube h, frobeniusPairing (stretchStress 1 ((T - 1) / 3)) (fderiv ℝ φ x)) =
      -capillaryWallPairing h φ := by
  have hh₁ : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  obtain ⟨hφ₁, N₀, hSupp⟩ := hφ
  let N : ℝ := max (max N₀ M) 0 + 1
  have hMleN : M ≤ N := by dsimp only [N]; linarith only [le_max_right N₀ M, le_max_left (max N₀ M) 0]
  have hNpos : 0 < N := by dsimp only [N]; positivity
  have hLoadZero : ∀ q : WallParameter, q.2 ∉ Icc (-M) M → physicalCapillaryLoad T h q = 0 :=
    fun _ hq => physicalCapillaryLoad_eq_zero_off_band T hFlat hq
  have hContOrth : Continuous (orthogonalAverage φ) :=
    (contDiff_one_orthogonalAverage hφ₁).continuous
  have hWallMeasEq :
      (∫ q, ⟪physicalCapillaryLoad T h q, orthogonalAverage φ (wallParam h q.1 q.2)⟫_ℝ
        ∂wallCutMeasure h (Icc (-M) M)) =
      ∫ z in (-N)..N, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪physicalCapillaryLoad T h (θ, z), orthogonalAverage φ (wallParam h θ z)⟫_ℝ *
          (h z * normalFactor h z) := by
    let J := Icc (-M) M
    let F (q : WallParameter) : ℝ :=
      ⟪physicalCapillaryLoad T h q, orthogonalAverage φ (wallParam h q.1 q.2)⟫_ℝ *
        (h q.2 * normalFactor h q.2)
    have hDensityCont : Continuous (fun z : ℝ => h z * normalFactor h z) := by
      have hh' : Continuous (deriv h) := hh₁.continuous_deriv_one
      exact hh.continuous.mul (continuous_const.add (hh'.pow 2)).sqrt
    have hLoadCont : Continuous (physicalCapillaryLoad T h) := by
      have hh' : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv (n := 1)).mp hh |>.2.2
      have hNCont : Continuous (normalFactor h) := (continuous_const.add (hh'.continuous.pow 2)).sqrt
      have hh2Cont : Continuous (deriv (deriv h)) := hh'.continuous_deriv_one
      have hCurvCont : Continuous (graphCurvature h) := by
        unfold graphCurvature
        exact (continuous_const.div (hh.continuous.mul hNCont) fun z =>
          (mul_pos (hPos z) (Real.sqrt_pos.mpr (by positivity))).ne').sub
          (hh2Cont.div (hNCont.pow 3) fun z =>
            (pow_pos (Real.sqrt_pos.mpr (by positivity)) 3).ne')
      have hWNormCont : Continuous (fun q : WallParameter => wallNormal h q.1 q.2) := by
        unfold wallNormal
        apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        apply continuous_pi
        intro i
        fin_cases i
        · exact (Real.continuous_cos.comp continuous_fst).div (hNCont.comp continuous_snd)
            fun q => (Real.sqrt_pos.mpr (by positivity)).ne'
        · exact (Real.continuous_sin.comp continuous_fst).div (hNCont.comp continuous_snd)
            fun q => (Real.sqrt_pos.mpr (by positivity)).ne'
        · exact (hh'.continuous.comp continuous_snd).neg.div (hNCont.comp continuous_snd)
            fun q => (Real.sqrt_pos.mpr (by positivity)).ne'
      have hEq : physicalCapillaryLoad T h = fun q =>
          (1 - graphCurvature h q.2) • wallNormal h q.1 q.2 -
            ((T - 1) * wallNormal h q.1 q.2 2) • axialVector := rfl
      rw [hEq]
      have hWNz : Continuous (fun q : WallParameter => wallNormal h q.1 q.2 2) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hWNormCont
      exact ((continuous_const.sub (hCurvCont.comp continuous_snd)).smul hWNormCont).sub
        ((continuous_const.mul hWNz).smul continuous_const)
    have hWallParamCont : Continuous (fun q : WallParameter => wallParam h q.1 q.2) := by
      unfold wallParam
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i
      · exact (hh.continuous.comp continuous_snd).mul (Real.continuous_cos.comp continuous_fst)
      · exact (hh.continuous.comp continuous_snd).mul (Real.continuous_sin.comp continuous_fst)
      · exact continuous_snd
    have hFCont : Continuous F :=
      (hLoadCont.inner (hContOrth.comp hWallParamCont)).mul (hDensityCont.comp continuous_snd)
    have hCutEq : wallCutMeasure h J = (wallParameterMeasure J).withDensity
        (fun p => ENNReal.ofReal (h p.2 * normalFactor h p.2)) :=
      wallCutMeasure_eq_density measurableSet_Icc (fun z => (hPos z).le)
    have hMeasD : Measurable (fun p : WallParameter => ENNReal.ofReal (h p.2 * normalFactor h p.2)) :=
      ENNReal.measurable_ofReal.comp (hDensityCont.comp continuous_snd).measurable
    rw [hCutEq, integral_withDensity_eq_integral_toReal_smul hMeasD
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hSmul (q : WallParameter) :
        ENNReal.toReal (ENNReal.ofReal (h q.2 * normalFactor h q.2)) •
          ⟪physicalCapillaryLoad T h q, orthogonalAverage φ (wallParam h q.1 q.2)⟫_ℝ = F q := by
      have hNonneg : 0 ≤ h q.2 * normalFactor h q.2 :=
        mul_nonneg (hPos q.2).le (Real.sqrt_nonneg _)
      rw [ENNReal.toReal_ofReal hNonneg, smul_eq_mul, mul_comm]
    simp_rw [hSmul]
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
      isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    have : IsFiniteMeasure (volume.restrict J) :=
      isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    have : IsFiniteMeasure (wallParameterMeasure J) := by
      dsimp only [wallParameterMeasure]
      infer_instance
    obtain ⟨BF, hBF⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      hFCont.continuousOn
    have hFInt : Integrable F (wallParameterMeasure J) := by
      refine (integrable_const (max BF 0)).mono' hFCont.aestronglyMeasurable ?_
      have hMem : ∀ᵐ q : WallParameter ∂wallParameterMeasure J, q ∈ Ioc (0 : ℝ) (2 * Real.pi) ×ˢ J := by
        rw [wallParameterMeasure, Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Icc)
      filter_upwards [hMem] with q hq
      exact (hBF q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left _ _)
    rw [wallParameterMeasure, integral_prod_symm _ hFInt]
    have hZeq : (volume.restrict J) = volume.restrict (Ioc (-M) M) :=
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
    rw [hZeq, ← intervalIntegral.integral_of_le (by linarith only [hM])]
    have hGeq : (∫ z in (-M)..M, ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), F (θ, z)) =
        ∫ z in (-N)..N, ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), F (θ, z) := by
      rw [intervalIntegral.integral_of_le (by linarith only [hM]),
        intervalIntegral.integral_of_le (by linarith only [hNpos]),
        Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := -M) (b := M)),
        Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := -N) (b := N))]
      symm
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
        (Icc_subset_Icc (neg_le_neg hMleN) hMleN) fun z hz => ?_
      have hZeroF (θ : ℝ) : F (θ, z) = 0 := by
        simp only [F, hLoadZero (θ, z) hz.2, inner_zero_left, zero_mul]
      simp [hZeroF]
    rw [hGeq]
    refine intervalIntegral.integral_congr fun z _ => ?_
    exact (intervalIntegral.integral_of_le (by positivity)).symm
  have hDropOrth (z : ℝ) :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪physicalCapillaryLoad T h (θ, z), orthogonalAverage φ (wallParam h θ z)⟫_ℝ *
          (h z * normalFactor h z)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪physicalCapillaryLoad T h (θ, z), φ (wallParam h θ z)⟫_ℝ *
          (h z * normalFactor h z) := by
    simp_rw [intervalIntegral.integral_mul_const]
    apply congrArg (· * (h z * normalFactor h z))
    let w : ℝ → Cartesian := fun θ => physicalCapillaryLoad T h (θ, z)
    have hwCont : Continuous w := by
      have hWN : Continuous (fun θ : ℝ => wallNormal h θ z) := by
        unfold wallNormal
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
        apply continuous_pi
        intro i
        fin_cases i
        · exact Real.continuous_cos.div_const _
        · exact Real.continuous_sin.div_const _
        · exact continuous_const
      have hEq : w = fun θ => (1 - graphCurvature h z) • wallNormal h θ z -
          ((T - 1) * wallNormal h θ z 2) • axialVector := rfl
      rw [hEq]
      have hWNz : Continuous (fun θ : ℝ => wallNormal h θ z 2) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hWN
      exact (hWN.const_smul (1 - graphCurvature h z)).sub
        ((hWNz.const_smul (T - 1)).smul continuous_const)
    have hRotAx (a : Real.Angle) : rotation a axialVector = axialVector := by
      rw [AppB.Lemma01OrthogonalAction.rotation_apply]
      ext i
      fin_cases i <;> simp [axialVector]
    have hRefAx : reflection axialVector = axialVector := by
      rw [AppB.Lemma01OrthogonalAction.reflection_apply]
      ext i
      fin_cases i <;> simp [axialVector]
    have hwRot (a θ : ℝ) : w (θ + a) = rotation (a : Real.Angle) (w θ) := by
      have h2 : wallNormal h (θ + a) z 2 = wallNormal h θ z 2 := by
        rw [← wallNormal_rotation a θ z, AppB.Lemma01OrthogonalAction.rotation_axial]
      simp only [w, physicalCapillaryLoad, capillaryResidual, map_sub, map_smul,
        wallNormal_rotation, hRotAx, h2]
    have hwRef (θ : ℝ) : w (-θ) = reflection (w θ) := by
      have h2 : wallNormal h (-θ) z 2 = wallNormal h θ z 2 := by
        rw [← wallNormal_reflection θ z, AppB.Lemma01OrthogonalAction.reflection_axial]
      simp only [w, physicalCapillaryLoad, capillaryResidual, map_sub, map_smul,
        wallNormal_reflection, hRefAx, h2]
    have hwPer : Function.Periodic w (2 * Real.pi) := fun θ => by
      simp [w, physicalCapillaryLoad, capillaryResidual, wallNormal,
        Real.cos_add_two_pi, Real.sin_add_two_pi]
    exact integral_equivariant_inner_orthogonalAverage hwCont hwRot hwRef hwPer z hφ₁.continuous
  simp_rw [hDropOrth] at hWallMeasEq
  rw [hWallMeasEq, integral_stretchStress_tubeTest ((T - 1) / 3) hh₁ hPos ⟨hφ₁, N₀, hSupp⟩]
  have hStretchCompact :
      (∫ z : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪stretchStress 1 ((T - 1) / 3) (wallNormal h θ z), φ (wallParam h θ z)⟫_ℝ *
          (h z * normalFactor h z)) =
      ∫ z in (-N)..N, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪stretchStress 1 ((T - 1) / 3) (wallNormal h θ z), φ (wallParam h θ z)⟫_ℝ *
          (h z * normalFactor h z) := by
    rw [intervalIntegral.integral_of_le (by linarith only [hNpos]),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have hZero (θ : ℝ) :
        ⟪stretchStress 1 ((T - 1) / 3) (wallNormal h θ z), φ (wallParam h θ z)⟫_ℝ *
          (h z * normalFactor h z) = 0 := by
      have hzAbs : N₀ ≤ |z| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hz
        have hN₀leN : N₀ ≤ N := by dsimp only [N]; linarith [le_max_left N₀ M, le_max_left (max N₀ M) 0]
        rcases hz with hLt | hGt
        · exact hN₀leN.trans (le_trans (by linarith only [hLt]) (neg_le_abs z))
        · exact hN₀leN.trans (hGt.le.trans (le_abs_self z))
      have hWz : φ (wallParam h θ z) = 0 := hSupp _ (by simpa [wallParam] using hzAbs)
      rw [hWz, inner_zero_right, zero_mul]
    simp [hZero]
  have hCapCompact :
      capillaryWallPairing h φ =
      ∫ z in (-N)..N, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        graphCurvature h z * ⟪wallNormal h θ z, φ (wallParam h θ z)⟫_ℝ *
          (h z * normalFactor h z) := by
    unfold capillaryWallPairing
    rw [intervalIntegral.integral_of_le (by linarith only [hNpos]),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have hZero (θ : ℝ) :
        graphCurvature h z * ⟪wallNormal h θ z, φ (wallParam h θ z)⟫_ℝ *
          (h z * normalFactor h z) = 0 := by
      have hzAbs : N₀ ≤ |z| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hz
        have hN₀leN : N₀ ≤ N := by dsimp only [N]; linarith [le_max_left N₀ M, le_max_left (max N₀ M) 0]
        rcases hz with hLt | hGt
        · exact hN₀leN.trans (le_trans (by linarith only [hLt]) (neg_le_abs z))
        · exact hN₀leN.trans (hGt.le.trans (le_abs_self z))
      have hWz : φ (wallParam h θ z) = 0 := hSupp _ (by simpa [wallParam] using hzAbs)
      rw [hWz, inner_zero_right, mul_zero, zero_mul]
    simp [hZero]
  rw [hStretchCompact, hCapCompact]
  have hLoadEq (z θ : ℝ) :
      ⟪physicalCapillaryLoad T h (θ, z), φ (wallParam h θ z)⟫_ℝ * (h z * normalFactor h z) +
        ⟪stretchStress 1 ((T - 1) / 3) (wallNormal h θ z), φ (wallParam h θ z)⟫_ℝ *
          (h z * normalFactor h z) =
      -(graphCurvature h z * ⟪wallNormal h θ z, φ (wallParam h θ z)⟫_ℝ *
        (h z * normalFactor h z)) := by
    have hRes : (-graphCurvature h z) • wallNormal h θ z -
        stretchStress 1 ((T - 1) / 3) (wallNormal h θ z) =
        physicalCapillaryLoad T h (θ, z) := by
      have hCap : -graphCurvature h z - (-1) = 1 - graphCurvature h z := by ring
      have hStr : 3 * ((T - 1) / 3) = T - 1 := by ring
      simp only [physicalCapillaryLoad, capillaryResidual, stretchStress, div_one,
        add_apply, smul_apply,
        ContinuousLinearMap.id_apply, axialProjection_apply, smul_smul, sub_add_eq_sub_sub,
        ← sub_smul, hCap, hStr]
    rw [← hRes, inner_sub_left, real_inner_smul_left]
    ring
  have hCombCont : Continuous (fun z : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ⟪physicalCapillaryLoad T h (θ, z), φ (wallParam h θ z)⟫_ℝ * (h z * normalFactor h z)) := by
    have hh' : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv (n := 1)).mp hh |>.2.2
    have hNCont : Continuous (normalFactor h) := (continuous_const.add (hh'.continuous.pow 2)).sqrt
    have hh2Cont : Continuous (deriv (deriv h)) := hh'.continuous_deriv_one
    have hCurvCont : Continuous (graphCurvature h) := by
      unfold graphCurvature
      exact (continuous_const.div (hh.continuous.mul hNCont) fun z =>
        (mul_pos (hPos z) (Real.sqrt_pos.mpr (by positivity))).ne').sub
        (hh2Cont.div (hNCont.pow 3) fun z =>
          (pow_pos (Real.sqrt_pos.mpr (by positivity)) 3).ne')
    have hLoadCont : Continuous (fun p : ℝ × ℝ => physicalCapillaryLoad T h (p.2, p.1)) := by
      have hWN : Continuous (fun p : ℝ × ℝ => wallNormal h p.2 p.1) := by
        unfold wallNormal
        apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        apply continuous_pi
        intro i
        fin_cases i
        · exact (Real.continuous_cos.comp continuous_snd).div (hNCont.comp continuous_fst)
            fun p => (Real.sqrt_pos.mpr (by positivity)).ne'
        · exact (Real.continuous_sin.comp continuous_snd).div (hNCont.comp continuous_fst)
            fun p => (Real.sqrt_pos.mpr (by positivity)).ne'
        · exact (hh'.continuous.comp continuous_fst).neg.div (hNCont.comp continuous_fst)
            fun p => (Real.sqrt_pos.mpr (by positivity)).ne'
      have hEq : (fun p : ℝ × ℝ => physicalCapillaryLoad T h (p.2, p.1)) = fun p =>
          (1 - graphCurvature h p.1) • wallNormal h p.2 p.1 -
            ((T - 1) * wallNormal h p.2 p.1 2) • axialVector := rfl
      rw [hEq]
      have hWNz : Continuous (fun p : ℝ × ℝ => wallNormal h p.2 p.1 2) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hWN
      exact ((continuous_const.sub (hCurvCont.comp continuous_fst)).smul hWN).sub
        ((continuous_const.mul hWNz).smul continuous_const)
    have hWP : Continuous (fun p : ℝ × ℝ => wallParam h p.2 p.1) := by
      unfold wallParam
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i
      · exact (hh.continuous.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)
      · exact (hh.continuous.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd)
      · exact continuous_fst
    have hAll : Continuous (fun p : ℝ × ℝ =>
        ⟪physicalCapillaryLoad T h (p.2, p.1), φ (wallParam h p.2 p.1)⟫_ℝ *
          (h p.1 * normalFactor h p.1)) :=
      (hLoadCont.inner (hφ₁.continuous.comp hWP)).mul
        ((hh.continuous.comp continuous_fst).mul (hNCont.comp continuous_fst))
    have hC := continuous_parametric_integral_of_continuous (μ := volume)
      (s := Icc (0 : ℝ) (2 * Real.pi))
      (f := fun z θ => ⟪physicalCapillaryLoad T h (θ, z), φ (wallParam h θ z)⟫_ℝ *
        (h z * normalFactor h z))
      hAll isCompact_Icc
    have hEq : (fun z : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ⟪physicalCapillaryLoad T h (θ, z), φ (wallParam h θ z)⟫_ℝ *
            (h z * normalFactor h z)) =
        fun z => ∫ θ in Icc (0 : ℝ) (2 * Real.pi),
          ⟪physicalCapillaryLoad T h (θ, z), φ (wallParam h θ z)⟫_ℝ *
            (h z * normalFactor h z) ∂volume := by
      funext z
      rw [intervalIntegral.integral_of_le (by positivity), Measure.restrict_congr_set Ioc_ae_eq_Icc]
    simpa only [hEq] using hC
  have hStretchCont : Continuous (fun z : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ⟪stretchStress 1 ((T - 1) / 3) (wallNormal h θ z), φ (wallParam h θ z)⟫_ℝ *
        (h z * normalFactor h z)) := by
    have hh' : Continuous (deriv h) := hh₁.continuous_deriv_one
    have hNCont : Continuous (normalFactor h) := (continuous_const.add (hh'.pow 2)).sqrt
    have hWN : Continuous (fun p : ℝ × ℝ => wallNormal h p.2 p.1) := by
      unfold wallNormal
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i
      · exact (Real.continuous_cos.comp continuous_snd).div (hNCont.comp continuous_fst)
          fun p => (Real.sqrt_pos.mpr (by positivity)).ne'
      · exact (Real.continuous_sin.comp continuous_snd).div (hNCont.comp continuous_fst)
          fun p => (Real.sqrt_pos.mpr (by positivity)).ne'
      · exact (hh'.comp continuous_fst).neg.div (hNCont.comp continuous_fst)
          fun p => (Real.sqrt_pos.mpr (by positivity)).ne'
    have hWP : Continuous (fun p : ℝ × ℝ => wallParam h p.2 p.1) := by
      unfold wallParam
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i
      · exact (hh.continuous.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)
      · exact (hh.continuous.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd)
      · exact continuous_fst
    have hAll : Continuous (fun p : ℝ × ℝ =>
        ⟪stretchStress 1 ((T - 1) / 3) (wallNormal h p.2 p.1), φ (wallParam h p.2 p.1)⟫_ℝ *
          (h p.1 * normalFactor h p.1)) :=
      (((stretchStress 1 ((T - 1) / 3)).continuous.comp hWN).inner (hφ₁.continuous.comp hWP)).mul
        ((hh.continuous.comp continuous_fst).mul (hNCont.comp continuous_fst))
    have hC := continuous_parametric_integral_of_continuous (μ := volume)
      (s := Icc (0 : ℝ) (2 * Real.pi))
      (f := fun z θ => ⟪stretchStress 1 ((T - 1) / 3) (wallNormal h θ z), φ (wallParam h θ z)⟫_ℝ *
        (h z * normalFactor h z))
      hAll isCompact_Icc
    have hEq : (fun z : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ⟪stretchStress 1 ((T - 1) / 3) (wallNormal h θ z), φ (wallParam h θ z)⟫_ℝ *
            (h z * normalFactor h z)) =
        fun z => ∫ θ in Icc (0 : ℝ) (2 * Real.pi),
          ⟪stretchStress 1 ((T - 1) / 3) (wallNormal h θ z), φ (wallParam h θ z)⟫_ℝ *
            (h z * normalFactor h z) ∂volume := by
      funext z
      rw [intervalIntegral.integral_of_le (by positivity), Measure.restrict_congr_set Ioc_ae_eq_Icc]
    simpa only [hEq] using hC
  rw [← intervalIntegral.integral_add (hCombCont.intervalIntegrable (-N) N)
    (hStretchCont.intervalIntegrable (-N) N), ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun z _ => ?_
  have hθ1 : IntervalIntegrable (fun θ =>
      ⟪physicalCapillaryLoad T h (θ, z), φ (wallParam h θ z)⟫_ℝ * (h z * normalFactor h z))
      volume 0 (2 * Real.pi) := by
    have hh' : Continuous (deriv h) := hh₁.continuous_deriv_one
    have hN : 0 < normalFactor h z := Real.sqrt_pos.mpr (by positivity)
    have hWN : Continuous (fun θ => wallNormal h θ z) := by
      unfold wallNormal
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i
      · exact Real.continuous_cos.div_const _
      · exact Real.continuous_sin.div_const _
      · exact continuous_const
    have hWP : Continuous (fun θ => wallParam h θ z) := by
      unfold wallParam
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_const.mul Real.continuous_cos
      · exact continuous_const.mul Real.continuous_sin
      · exact continuous_const
    have hLC : Continuous (fun θ => physicalCapillaryLoad T h (θ, z)) := by
      have hEq : (fun θ => physicalCapillaryLoad T h (θ, z)) = fun θ =>
          (1 - graphCurvature h z) • wallNormal h θ z -
            ((T - 1) * wallNormal h θ z 2) • axialVector := rfl
      rw [hEq]
      have hWNz : Continuous (fun θ : ℝ => wallNormal h θ z 2) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hWN
      exact (hWN.const_smul (1 - graphCurvature h z)).sub
        ((hWNz.const_smul (T - 1)).smul continuous_const)
    exact ((hLC.inner (hφ₁.continuous.comp hWP)).mul continuous_const).intervalIntegrable
      0 (2 * Real.pi)
  have hθ2 : IntervalIntegrable (fun θ =>
      ⟪stretchStress 1 ((T - 1) / 3) (wallNormal h θ z), φ (wallParam h θ z)⟫_ℝ *
        (h z * normalFactor h z))
      volume 0 (2 * Real.pi) := by
    have hWN : Continuous (fun θ => wallNormal h θ z) := by
      unfold wallNormal
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i
      · exact Real.continuous_cos.div_const _
      · exact Real.continuous_sin.div_const _
      · exact continuous_const
    have hWP : Continuous (fun θ => wallParam h θ z) := by
      unfold wallParam
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_const.mul Real.continuous_cos
      · exact continuous_const.mul Real.continuous_sin
      · exact continuous_const
    exact ((((stretchStress 1 ((T - 1) / 3)).continuous.comp hWN).inner
      (hφ₁.continuous.comp hWP)).mul continuous_const).intervalIntegrable 0 (2 * Real.pi)
  rw [← intervalIntegral.integral_add hθ1 hθ2, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun θ _ => hLoadEq z θ

/-! ### Approximation of end-supported slab tests by `IsTubeTest` fields -/

private def transverseScaleFun (l : ℝ) (x : Cartesian) : Cartesian :=
  WithLp.toLp 2 ![l * x 0, l * x 1, x 2]

private def transverseScaleCLM (l : ℝ) : Cartesian →L[ℝ] Cartesian :=
  LinearMap.toContinuousLinearMap
    { toFun := transverseScaleFun l
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [transverseScaleFun, PiLp.add_apply] <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [transverseScaleFun, PiLp.smul_apply, smul_eq_mul] <;> ring }

private def transverseScaleEquiv (l : ℝ) (hl : l ≠ 0) : Cartesian ≃L[ℝ] Cartesian :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := transverseScaleFun l
      invFun := transverseScaleFun l⁻¹
      left_inv := fun x => by
        ext i
        fin_cases i <;> simp [transverseScaleFun, hl]
      right_inv := fun x => by
        ext i
        fin_cases i <;> simp [transverseScaleFun, hl]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [transverseScaleFun, PiLp.add_apply] <;> ring
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp [transverseScaleFun, PiLp.smul_apply, smul_eq_mul] <;> ring }

private theorem transverseScaleEquiv_symm (l : ℝ) (hl : l ≠ 0) :
    (transverseScaleEquiv l hl).symm = transverseScaleEquiv l⁻¹ (inv_ne_zero hl) := by
  ext x i
  rfl

private theorem transverseScaleEquiv_apply (l : ℝ) (hl : l ≠ 0) (x : Cartesian) :
    transverseScaleEquiv l hl x = transverseScaleFun l x := rfl

private theorem det_transverseScaleEquiv (l : ℝ) (hl : l ≠ 0) :
    LinearMap.det ((transverseScaleEquiv l hl : Cartesian →ₗ[ℝ] Cartesian)) = l ^ 2 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hDiag : LinearMap.toMatrix b b (transverseScaleEquiv l hl : Cartesian →ₗ[ℝ] Cartesian) =
      Matrix.diagonal ![l, l, 1] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    have hb (k : Fin 3) : b k = EuclideanSpace.single k 1 :=
      EuclideanSpace.basisFun_apply (Fin 3) ℝ k
    have hrep (v : Cartesian) (k : Fin 3) : b.repr v k = v k := rfl
    rw [hrep, hb j]
    fin_cases i <;> fin_cases j <;>
      simp [transverseScaleEquiv_apply, transverseScaleFun, Matrix.diagonal]
  rw [hDiag, Matrix.det_diagonal, Fin.prod_univ_three]
  simp [sq]

private theorem measurePreserving_transverseScale {l : ℝ} (hl : 0 < l) :
    MeasurePreserving (affineChart (transverseScaleEquiv l hl.ne') 0)
      (ENNReal.ofReal (l ^ 2) • (volume : Measure Cartesian)) (volume : Measure Cartesian) := by
  let T := transverseScaleEquiv l hl.ne'
  have hFun : (affineChart T 0 : Cartesian → Cartesian) = T := by
    ext x i; simp [affineChart]
  have hDet : |LinearMap.det (T.symm : Cartesian →ₗ[ℝ] Cartesian)| = l⁻¹ ^ 2 := by
    rw [transverseScaleEquiv_symm, det_transverseScaleEquiv l⁻¹ (inv_ne_zero hl.ne'),
      abs_of_nonneg (sq_nonneg _)]
  refine ⟨by rw [hFun]; exact T.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (by rw [hFun]; exact T.continuous.measurable) hs, Measure.smul_apply,
    smul_eq_mul, hFun, Measure.addHaar_preimage_continuousLinearEquiv, hDet,
    ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), show l ^ 2 * l⁻¹ ^ 2 = 1 by field_simp [hl.ne'],
    ENNReal.ofReal_one, one_mul]

private theorem weakDerivative_smul_volume {c : ℝ} (hc : 0 < c) {Ω : Set Cartesian}
    {u : Cartesian → Cartesian} {D : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hu : WeakDerivative (ENNReal.ofReal c • (volume : Measure Cartesian)) Ω u D) :
    WeakDerivative (volume : Measure Cartesian) Ω u D := by
  intro e ψ hψ hψc hψs
  have h := hu e ψ hψ hψc hψs
  change (∫ x in Ω, fderiv ℝ ψ x e • u x ∂(ENNReal.ofReal c • volume)) =
    -(∫ x in Ω, ψ x • D x e ∂(ENNReal.ofReal c • volume)) at h
  rw [Measure.restrict_smul, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hc.le, ← smul_neg] at h
  exact smul_right_injective Cartesian hc.ne' h

private theorem eLpNorm_comp_transverseScale {E : Type*} [NormedAddCommGroup E]
    {l : ℝ} (hl : 0 < l) {f : Cartesian → E} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x => f (transverseScaleEquiv l hl.ne' x)) 2 volume =
      ENNReal.ofReal l⁻¹ * eLpNorm f 2 volume := by
  let T := transverseScaleEquiv l hl.ne'
  have hMP := measurePreserving_transverseScale hl
  have hFun : (affineChart T 0 : Cartesian → Cartesian) = T := by
    ext x i; simp [affineChart]
  have heq : eLpNorm (f ∘ affineChart T 0) 2 (ENNReal.ofReal (l ^ 2) • (volume : Measure Cartesian)) =
      eLpNorm f 2 volume :=
    eLpNorm_comp_measurePreserving hf hMP
  have hLHS : eLpNorm (f ∘ affineChart T 0) 2
      (ENNReal.ofReal (l ^ 2) • (volume : Measure Cartesian)) =
      ENNReal.ofReal l * eLpNorm (fun x => f (T x)) 2 volume := by
    rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hl)).ne']
    have hEq2 : (fun x => f (affineChart T 0 x)) = fun x => f (T x) := by
      funext x; rw [hFun]
    rw [show f ∘ affineChart T 0 = fun x => f (T x) from hEq2]
    congr 1
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le]
    norm_num
  rw [hLHS] at heq
  calc
    eLpNorm (fun x => f (T x)) 2 volume =
        ENNReal.ofReal l⁻¹ * (ENNReal.ofReal l * eLpNorm (fun x => f (T x)) 2 volume) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hl.le), inv_mul_cancel₀ hl.ne',
        ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal l⁻¹ * eLpNorm f 2 volume := by rw [heq]

private theorem norm_transverseScale_sub_id (l : ℝ) (hl : l ≠ 0) :
    ‖(transverseScaleEquiv l hl : Cartesian →L[ℝ] Cartesian) - ContinuousLinearMap.id ℝ Cartesian‖ ≤
      |l - 1| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x => ?_
  have hSq : ‖((transverseScaleEquiv l hl : Cartesian →L[ℝ] Cartesian) -
      ContinuousLinearMap.id ℝ Cartesian) x‖ ^ 2 ≤ (|l - 1| * ‖x‖) ^ 2 := by
    rw [sub_apply, ContinuousLinearMap.id_apply, EuclideanSpace.real_norm_sq_eq,
      mul_pow, sq_abs, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_three, PiLp.sub_apply]
    change (l * x 0 - x 0) ^ 2 + (l * x 1 - x 1) ^ 2 + (x 2 - x 2) ^ 2 ≤
      (l - 1) ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)
    nlinarith [sq_nonneg (l - 1), sq_nonneg (x 2)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp hSq

private theorem frobeniusPairing_abs_le (S M : Cartesian →L[ℝ] Cartesian) :
    |frobeniusPairing S M| ≤ 3 * ‖S‖ * ‖M‖ := by
  unfold frobeniusPairing
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hEach (j : Fin 3) :
      |⟪S (EuclideanSpace.single j 1), M (EuclideanSpace.single j 1)⟫_ℝ| ≤ ‖S‖ * ‖M‖ := by
    have hUnit : ‖(EuclideanSpace.single j (1 : ℝ) : Cartesian)‖ = 1 := by
      simp [PiLp.norm_single]
    calc
      _ ≤ ‖S (EuclideanSpace.single j 1)‖ * ‖M (EuclideanSpace.single j 1)‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ (‖S‖ * ‖(EuclideanSpace.single j (1 : ℝ) : Cartesian)‖) *
          (‖M‖ * ‖(EuclideanSpace.single j (1 : ℝ) : Cartesian)‖) :=
        mul_le_mul (S.le_opNorm _) (M.le_opNorm _) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖S‖ * ‖M‖ := by rw [hUnit, mul_one, mul_one]
  calc
    (∑ j : Fin 3, |⟪S (EuclideanSpace.single j 1), M (EuclideanSpace.single j 1)⟫_ℝ|)
      ≤ ∑ _ : Fin 3, ‖S‖ * ‖M‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact hEach j
    _ = 3 * ‖S‖ * ‖M‖ := by simp; ring

private theorem memLp_of_smul_measure {E : Type*} [NormedAddCommGroup E] {c : ℝ}
    (hc : 0 < c) {f : Cartesian → E}
    (hf : MemLp f 2 (ENNReal.ofReal (c ^ 2) • (volume : Measure Cartesian))) :
    MemLp f 2 volume := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have h0 : ENNReal.ofReal (c ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hc2).ne'
  have hTop : ENNReal.ofReal (c ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨?_, ?_⟩
  · have hVol : (volume : Measure Cartesian) =
        (ENNReal.ofReal (c ^ 2))⁻¹ • (ENNReal.ofReal (c ^ 2) • (volume : Measure Cartesian)) := by
      rw [← mul_smul, ENNReal.inv_mul_cancel h0 hTop, one_smul]
    rw [hVol]
    exact hf.1.mono_ac (Measure.smul_absolutelyContinuous)
  · have hf2 := hf.2
    rw [eLpNorm_smul_measure_of_ne_zero h0, smul_eq_mul] at hf2
    have hPowPos : 0 < (ENNReal.ofReal (c ^ 2)) ^ ((1 / 2 : ℝ≥0∞).toReal) :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hc2) ENNReal.ofReal_ne_top
    have hPow0 : (ENNReal.ofReal (c ^ 2)) ^ ((1 / 2 : ℝ≥0∞).toReal) ≠ 0 := hPowPos.ne'
    have hPowTop : (ENNReal.ofReal (c ^ 2)) ^ ((1 / 2 : ℝ≥0∞).toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
    have hMul := ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hPowPos) hf2
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hPow0 hPowTop, one_mul] at hMul

private theorem eLpNorm_add4_le {E : Type*} [NormedAddCommGroup E] {μ : Measure Cartesian}
    {f₁ f₂ f₃ f₄ : Cartesian → E}
    (h₁ : AEStronglyMeasurable f₁ μ) (h₂ : AEStronglyMeasurable f₂ μ)
    (h₃ : AEStronglyMeasurable f₃ μ) (h₄ : AEStronglyMeasurable f₄ μ) :
    eLpNorm (f₁ + (f₂ + (f₃ + f₄))) 2 μ ≤
      eLpNorm f₁ 2 μ + (eLpNorm f₂ 2 μ + (eLpNorm f₃ 2 μ + eLpNorm f₄ 2 μ)) := by
  have h34 : eLpNorm (f₃ + f₄) 2 μ ≤ eLpNorm f₃ 2 μ + eLpNorm f₄ 2 μ :=
    eLpNorm_add_le h₃ h₄ (by norm_num)
  have h234 : eLpNorm (f₂ + (f₃ + f₄)) 2 μ ≤ eLpNorm f₂ 2 μ + eLpNorm (f₃ + f₄) 2 μ :=
    eLpNorm_add_le h₂ (h₃.add h₄) (by norm_num)
  have h1234 : eLpNorm (f₁ + (f₂ + (f₃ + f₄))) 2 μ ≤
      eLpNorm f₁ 2 μ + eLpNorm (f₂ + (f₃ + f₄)) 2 μ :=
    eLpNorm_add_le h₁ (h₂.add (h₃.add h₄)) (by norm_num)
  exact h1234.trans (add_le_add le_rfl (h234.trans (add_le_add le_rfl h34)))

private theorem integrable_frobeniusPairing {μ : Measure Cartesian}
    {S M : Cartesian → Cartesian →L[ℝ] Cartesian} (hS : MemLp S 2 μ) (hM : MemLp M 2 μ) :
    Integrable (fun x => frobeniusPairing (S x) (M x)) μ := by
  have hSM : Integrable (fun x => ‖S x‖ * ‖M x‖) μ := hS.norm.integrable_mul hM.norm
  refine Integrable.mono' (hSM.const_mul 3) ?_ (Eventually.of_forall fun x => ?_)
  · have hEq : (fun x => frobeniusPairing (S x) (M x)) = fun x =>
        (⟪S x (EuclideanSpace.single 0 1), M x (EuclideanSpace.single 0 1)⟫_ℝ +
         ⟪S x (EuclideanSpace.single 1 1), M x (EuclideanSpace.single 1 1)⟫_ℝ) +
        ⟪S x (EuclideanSpace.single 2 1), M x (EuclideanSpace.single 2 1)⟫_ℝ := by
      funext x
      change ∑ j : Fin 3, ⟪S x (EuclideanSpace.single j 1), M x (EuclideanSpace.single j 1)⟫_ℝ = _
      rw [Fin.sum_univ_three]
    rw [hEq]
    exact (((hS.aestronglyMeasurable.apply_continuousLinearMap _).inner
      (hM.aestronglyMeasurable.apply_continuousLinearMap _)).add
      ((hS.aestronglyMeasurable.apply_continuousLinearMap _).inner
      (hM.aestronglyMeasurable.apply_continuousLinearMap _))).add
      ((hS.aestronglyMeasurable.apply_continuousLinearMap _).inner
      (hM.aestronglyMeasurable.apply_continuousLinearMap _))
  · rw [Real.norm_eq_abs, ← mul_assoc]
    exact frobeniusPairing_abs_le (S x) (M x)

private theorem integral_frobeniusPairing_abs_le {μ : Measure Cartesian}
    {S M : Cartesian → Cartesian →L[ℝ] Cartesian} (hS : MemLp S 2 μ) (hM : MemLp M 2 μ) :
    |∫ x, frobeniusPairing (S x) (M x) ∂μ| ≤
      3 * (eLpNorm S 2 μ).toReal * (eLpNorm M 2 μ).toReal := by
  have hSM : Integrable (fun x => ‖S x‖ * ‖M x‖) μ := hS.norm.integrable_mul hM.norm
  have hPairInt : Integrable (fun x => frobeniusPairing (S x) (M x)) μ :=
    integrable_frobeniusPairing hS hM
  have hCS : (∫ x, ‖S x‖ * ‖M x‖ ∂μ) ≤ (eLpNorm S 2 μ).toReal * (eLpNorm M 2 μ).toReal := by
    have hPos : 0 ≤ ∫ x, ‖S x‖ * ‖M x‖ ∂μ :=
      integral_nonneg fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [← ENNReal.toReal_ofReal hPos, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top hS.eLpNorm_ne_top hM.eLpNorm_ne_top) ?_
    rw [ofReal_integral_eq_lintegral_ofReal hSM
      (Eventually.of_forall fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      hS.aestronglyMeasurable.enorm hM.aestronglyMeasurable.enorm
    refine (le_trans ?_ hHolder).trans_eq ?_
    · refine lintegral_mono fun x => ?_
      rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
      rfl
    · congr 1
      · simp [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞))]
      · simp [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞))]
  calc
    |∫ x, frobeniusPairing (S x) (M x) ∂μ|
      ≤ ∫ x, |frobeniusPairing (S x) (M x)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, 3 * (‖S x‖ * ‖M x‖) ∂μ := by
        refine integral_mono hPairInt.abs (hSM.const_mul 3) fun x => ?_
        rw [← mul_assoc]
        exact frobeniusPairing_abs_le (S x) (M x)
    _ = 3 * ∫ x, ‖S x‖ * ‖M x‖ ∂μ := integral_const_mul _ _
    _ ≤ 3 * ((eLpNorm S 2 μ).toReal * (eLpNorm M 2 μ).toReal) :=
        mul_le_mul_of_nonneg_left hCS (by norm_num)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
private theorem tendsto_eLpNorm_affinePullback_transverseScale
    {B₀ : Cartesian → Cartesian →L[ℝ] Cartesian} (hB₀Mem : MemLp B₀ 2 volume) :
    Tendsto (fun l : ℝ =>
      eLpNorm (fun x => (B₀ (transverseScaleFun l x)).comp (transverseScaleCLM l) - B₀ x) 2 volume)
      (𝓝[<] 1) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  rcases ENNReal.lt_iff_exists_real_btwn.1 hε with ⟨εR, _, hεR_pos, hεR_lt⟩
  have hεR_pos' : 0 < εR := ENNReal.ofReal_pos.mp hεR_pos
  let η₁R : ℝ := εR / (4 * (1 + (eLpNorm B₀ 2 volume).toReal + 1))
  have hη₁R_pos : 0 < η₁R := by dsimp only [η₁R]; positivity
  have hη₁_pos : (ENNReal.ofReal η₁R) ≠ 0 := (ENNReal.ofReal_pos.mpr hη₁R_pos).ne'
  obtain ⟨g, hgSupp, hgErr, hgCont, hgMem⟩ :=
    hB₀Mem.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hη₁_pos
  have hHalf1 : ∀ᶠ l : ℝ in 𝓝 1, (1 / 2 : ℝ) < l := Ioi_mem_nhds (by norm_num)
  have hIoo : ∀ᶠ l : ℝ in 𝓝[<] 1, (1 / 2 : ℝ) ≤ l ∧ l < 1 :=
    eventually_nhdsWithin_iff.2 (hHalf1.mono fun l hl hlLt => ⟨hl.le, hlLt⟩)
  have hOp : ∀ᶠ l : ℝ in 𝓝[<] 1, |l - 1| * 2 * (eLpNorm B₀ 2 volume).toReal ≤ εR / 4 := by
    have hT : Tendsto (fun l : ℝ => |l - 1| * 2 * (eLpNorm B₀ 2 volume).toReal) (𝓝[<] 1)
        (𝓝 0) := by
      have hc : Continuous (fun l : ℝ => |l - 1| * 2 * (eLpNorm B₀ 2 volume).toReal) :=
        ((continuous_id.sub continuous_const).abs.mul continuous_const).mul continuous_const
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    exact (hT.eventually (ge_mem_nhds (by linarith only [hεR_pos']))).mono fun _ h => h
  have hCompG : ∀ᶠ l : ℝ in 𝓝[<] 1,
      eLpNorm (fun x => g (transverseScaleFun l x) - g x) 2 volume ≤ ENNReal.ofReal (εR / 4) := by
    obtain ⟨R, hR⟩ := hgSupp.isCompact.isBounded.subset_closedBall 0
    let Kbox : Set Cartesian := Metric.closedBall 0 (2 * max R 1)
    have hKbox : IsCompact Kbox := isCompact_closedBall 0 _
    let δg : ℝ := (εR / 4) / (Real.sqrt (volume Kbox).toReal + 1)
    have hδgPos : 0 < δg := by dsimp only [δg]; positivity
    obtain ⟨ηg, hηgPos, hUnif⟩ :=
      Metric.uniformContinuousOn_iff.1 (hKbox.uniformContinuousOn_of_continuous hgCont.continuousOn)
        δg hδgPos
    have hScale : ∀ᶠ l : ℝ in 𝓝[<] 1, (1 / 2 : ℝ) ≤ l ∧ l < 1 ∧
        |l - 1| * (2 * max R 1) < ηg := by
      have h1 : ∀ᶠ l : ℝ in 𝓝[<] 1, |l - 1| * (2 * max R 1) < ηg := by
        have hc : Continuous (fun l : ℝ => |l - 1| * (2 * max R 1)) :=
          (continuous_id.sub continuous_const).abs.mul continuous_const
        have hT : Tendsto (fun l : ℝ => |l - 1| * (2 * max R 1)) (𝓝[<] 1) (𝓝 0) := by
          simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
        exact hT.eventually (gt_mem_nhds hηgPos)
      exact hIoo.and h1 |>.mono fun l ⟨⟨hl1, hl2⟩, hl3⟩ => ⟨hl1, hl2, hl3⟩
    refine hScale.mono fun l ⟨hl1, hl2, hl3⟩ => ?_
    have hSuppOut (x : Cartesian) (hx : x ∉ Kbox) :
        g (transverseScaleFun l x) - g x = 0 := by
      have hRx : 2 * max R 1 < ‖x‖ := by
        simpa [Kbox, Metric.mem_closedBall, dist_zero_right] using hx
      have hg1 : g x = 0 := by
        by_contra hne
        have hIn := hR (subset_tsupport g hne)
        rw [Metric.mem_closedBall, dist_zero_right] at hIn
        linarith only [hRx, hIn, le_max_left R 1, le_max_right R 1]
      have hg2 : g (transverseScaleFun l x) = 0 := by
        by_contra hne
        have hIn := hR (subset_tsupport g hne)
        rw [Metric.mem_closedBall, dist_zero_right] at hIn
        have hNorm : ‖x‖ ≤ 2 * ‖transverseScaleFun l x‖ := by
          have hSq : ‖x‖ ^ 2 ≤ (2 * ‖transverseScaleFun l x‖) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq]
            simp only [Fin.sum_univ_three]
            change x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤
              2 ^ 2 * ((l * x 0) ^ 2 + (l * x 1) ^ 2 + x 2 ^ 2)
            have hl1sq : 1 ≤ (2 * l) ^ 2 := by nlinarith only [hl1]
            nlinarith [hl1sq, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
          exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp hSq
        linarith only [hRx, hIn, hNorm, le_max_left R 1, le_max_right R 1]
      rw [hg1, hg2, sub_zero]
    have hPt (x : Cartesian) : ‖g (transverseScaleFun l x) - g x‖ ≤ δg := by
      by_cases hx : x ∈ Kbox
      · have hTx : transverseScaleFun l x ∈ Kbox := by
          rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
          have hLe : ‖transverseScaleFun l x‖ ≤ ‖x‖ := by
            have hSq : ‖transverseScaleFun l x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
              simp only [Fin.sum_univ_three]
              have hl2sq : l ^ 2 ≤ 1 := by nlinarith only [hl1, hl2]
              have h0sq : (l * x 0) ^ 2 ≤ x 0 ^ 2 := by
                rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hl2sq
              have h1sq : (l * x 1) ^ 2 ≤ x 1 ^ 2 := by
                rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hl2sq
              change (l * x 0) ^ 2 + (l * x 1) ^ 2 + x 2 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
              linarith only [h0sq, h1sq]
            exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq
          exact hLe.trans hx
        have hDist : dist (transverseScaleFun l x) x < ηg := by
          rw [dist_eq_norm]
          have hEqD : transverseScaleFun l x - x =
              ((transverseScaleEquiv l (by linarith only [hl1]) : Cartesian →L[ℝ] Cartesian) -
                ContinuousLinearMap.id ℝ Cartesian) x := by
            ext i; simp [transverseScaleEquiv_apply]
          rw [hEqD]
          calc
            _ ≤ ‖(transverseScaleEquiv l (by linarith only [hl1]) : Cartesian →L[ℝ] Cartesian) -
                ContinuousLinearMap.id ℝ Cartesian‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ |l - 1| * (2 * max R 1) := by
                refine mul_le_mul (norm_transverseScale_sub_id l (by linarith only [hl1])) ?_
                  (norm_nonneg _) (abs_nonneg _)
                simpa [Kbox, Metric.mem_closedBall, dist_zero_right] using hx
            _ < ηg := hl3
        rw [← dist_eq_norm]
        exact (hUnif (transverseScaleFun l x) hTx x hx hDist).le
      · rw [hSuppOut x hx, norm_zero]
        exact hδgPos.le
    have hEst : eLpNorm (fun x => g (transverseScaleFun l x) - g x) 2 volume ≤
        ENNReal.ofReal δg * volume Kbox ^ (1 / 2 : ℝ) := by
      have hInd : (fun x => g (transverseScaleFun l x) - g x) =
          Kbox.indicator (fun x => g (transverseScaleFun l x) - g x) := by
        funext x
        by_cases hx : x ∈ Kbox
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx, hSuppOut x hx]
      have hKboxMeas : MeasurableSet Kbox := measurableSet_closedBall
      rw [hInd, eLpNorm_indicator_eq_eLpNorm_restrict
        (f := fun x => g (transverseScaleFun l x) - g x) hKboxMeas]
      refine (eLpNorm_le_of_ae_bound (ae_of_all _ fun x => hPt x)).trans ?_
      rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, mul_comm, one_div]
    refine hEst.trans ?_
    rw [← ENNReal.ofReal_toReal hKbox.measure_lt_top.ne,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ← ENNReal.ofReal_mul hδgPos.le, ← Real.sqrt_eq_rpow,
      ENNReal.ofReal_le_ofReal_iff (by positivity)]
    dsimp only [δg]
    calc
      _ = (εR / 4) * (Real.sqrt (volume Kbox).toReal / (Real.sqrt (volume Kbox).toReal + 1)) := by ring
      _ ≤ (εR / 4) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by positivity)]
          linarith only
      _ = εR / 4 := mul_one _
  have hNear := hIoo.and (hOp.and hCompG)
  refine hNear.mono fun l ⟨⟨hl1, hl2⟩, hOpL, hGL⟩ => ?_
  have hlpos : 0 < l := by linarith only [hl1]
  let T := transverseScaleEquiv l hlpos.ne'
  have hTCLM : (T : Cartesian →L[ℝ] Cartesian) = transverseScaleCLM l := by
    ext x i; rfl
  have hSub1 : eLpNorm (fun x => (B₀ (T x)).comp (T : Cartesian →L[ℝ] Cartesian) - B₀ (T x)) 2
      volume ≤ ENNReal.ofReal (εR / 4) := by
    have hPt : ∀ x : Cartesian,
        ‖(B₀ (T x)).comp (T : Cartesian →L[ℝ] Cartesian) - B₀ (T x)‖ ≤ |l - 1| * ‖B₀ (T x)‖ := by
      intro x
      have hComp : (B₀ (T x)).comp (T : Cartesian →L[ℝ] Cartesian) - B₀ (T x) =
          (B₀ (T x)).comp ((T : Cartesian →L[ℝ] Cartesian) - ContinuousLinearMap.id ℝ Cartesian) := by
        ext v; simp
      rw [hComp]
      calc
        _ ≤ ‖B₀ (T x)‖ * ‖(T : Cartesian →L[ℝ] Cartesian) - ContinuousLinearMap.id ℝ Cartesian‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖B₀ (T x)‖ * |l - 1| :=
          mul_le_mul_of_nonneg_left (norm_transverseScale_sub_id l hlpos.ne') (norm_nonneg _)
        _ = |l - 1| * ‖B₀ (T x)‖ := mul_comm _ _
    have hSubA : eLpNorm (fun x => (B₀ (T x)).comp (T : Cartesian →L[ℝ] Cartesian) - B₀ (T x)) 2
        volume ≤ ENNReal.ofReal |l - 1| * eLpNorm (fun x => B₀ (T x)) 2 volume := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ hPt) 2
    have hScaleB : eLpNorm (fun x => B₀ (T x)) 2 volume ≤
        ENNReal.ofReal 2 * eLpNorm B₀ 2 volume := by
      rw [eLpNorm_comp_transverseScale hlpos hB₀Mem.aestronglyMeasurable]
      refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by positivity)
      rw [inv_le_comm₀ hlpos (by norm_num)]
      linarith only [hl1]
    refine (hSubA.trans (mul_le_mul_of_nonneg_left hScaleB (by positivity))).trans ?_
    rw [← ENNReal.ofReal_toReal hB₀Mem.eLpNorm_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hOpL
  have hSub2 : eLpNorm (fun x => B₀ (T x) - g (T x)) 2 volume ≤ ENNReal.ofReal (εR / 4) := by
    have hEqDiff : (fun x => B₀ (T x) - g (T x)) = fun x => (B₀ - g) (T x) := rfl
    rw [hEqDiff, eLpNorm_comp_transverseScale hlpos
      (hB₀Mem.aestronglyMeasurable.sub hgMem.aestronglyMeasurable)]
    have hL2 : ENNReal.ofReal l⁻¹ ≤ ENNReal.ofReal 2 :=
      ENNReal.ofReal_le_ofReal (by rw [inv_le_comm₀ hlpos (by norm_num)]; linarith only [hl1])
    calc
      _ ≤ ENNReal.ofReal 2 * eLpNorm (B₀ - g) 2 volume :=
          mul_le_mul_of_nonneg_right hL2 (by positivity)
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal η₁R :=
          mul_le_mul_of_nonneg_left hgErr (by positivity)
      _ = ENNReal.ofReal (2 * η₁R) := (ENNReal.ofReal_mul (by norm_num)).symm
      _ ≤ ENNReal.ofReal (εR / 4) := by
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [η₁R]
          have hDen : 0 < 1 + (eLpNorm B₀ 2 volume).toReal + 1 := by positivity
          calc
            2 * (εR / (4 * (1 + (eLpNorm B₀ 2 volume).toReal + 1))) =
                (εR / 4) * (2 / (1 + (eLpNorm B₀ 2 volume).toReal + 1)) := by field_simp
            _ ≤ (εR / 4) * 1 := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [div_le_one hDen]
                linarith only [ENNReal.toReal_nonneg (a := eLpNorm B₀ 2 volume)]
            _ = εR / 4 := mul_one _
  have hSub3 : eLpNorm (fun x => g x - B₀ x) 2 volume ≤ ENNReal.ofReal (εR / 4) := by
    have hEqNeg : (fun x => g x - B₀ x) = -(B₀ - g) := by
      ext x v; simp [neg_sub]
    rw [hEqNeg, eLpNorm_neg]
    refine hgErr.trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp only [η₁R]
    have hDen : 1 ≤ 1 + (eLpNorm B₀ 2 volume).toReal + 1 := by
      linarith only [ENNReal.toReal_nonneg (a := eLpNorm B₀ 2 volume)]
    calc
      εR / (4 * (1 + (eLpNorm B₀ 2 volume).toReal + 1)) ≤ εR / (4 * 1) := by
          refine div_le_div_of_nonneg_left hεR_pos'.le (by positivity)
            (mul_le_mul_of_nonneg_left hDen (by norm_num))
      _ = εR / 4 := by ring
  have hBTMeas : AEStronglyMeasurable (fun x => B₀ (T x)) volume := by
    have hBase : MemLp (fun x => B₀ (T x)) 2
        (ENNReal.ofReal (l ^ 2) • (volume : Measure Cartesian)) := by
      have hEqT : (fun x => B₀ (T x)) = B₀ ∘ affineChart T 0 := by
        funext x; simp [affineChart, T]
      rw [hEqT]
      exact hB₀Mem.comp_measurePreserving (measurePreserving_transverseScale hlpos)
    exact (memLp_of_smul_measure hlpos hBase).aestronglyMeasurable
  have hBcompMeas : AEStronglyMeasurable
      (fun x => (B₀ (T x)).comp (T : Cartesian →L[ℝ] Cartesian)) volume :=
    ((ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).flip
      (T : Cartesian →L[ℝ] Cartesian)).continuous.comp_aestronglyMeasurable hBTMeas
  have hgTMeas : AEStronglyMeasurable (fun x => g (T x)) volume :=
    (hgCont.comp T.continuous).aestronglyMeasurable
  have hM1 : AEStronglyMeasurable
      (fun x => (B₀ (T x)).comp (T : Cartesian →L[ℝ] Cartesian) - B₀ (T x)) volume :=
    hBcompMeas.sub hBTMeas
  have hM2 : AEStronglyMeasurable (fun x => B₀ (T x) - g (T x)) volume := hBTMeas.sub hgTMeas
  have hM3 : AEStronglyMeasurable (fun x => g (T x) - g x) volume :=
    hgTMeas.sub hgCont.aestronglyMeasurable
  have hM4 : AEStronglyMeasurable (fun x => g x - B₀ x) volume :=
    hgCont.aestronglyMeasurable.sub hB₀Mem.aestronglyMeasurable
  let f₁ : Cartesian → Cartesian →L[ℝ] Cartesian :=
    fun x => (B₀ (T x)).comp (T : Cartesian →L[ℝ] Cartesian) - B₀ (T x)
  let f₂ : Cartesian → Cartesian →L[ℝ] Cartesian := fun x => B₀ (T x) - g (T x)
  let f₃ : Cartesian → Cartesian →L[ℝ] Cartesian := fun x => g (T x) - g x
  let f₄ : Cartesian → Cartesian →L[ℝ] Cartesian := fun x => g x - B₀ x
  have hSplit :
      (fun x => (B₀ (transverseScaleFun l x)).comp (transverseScaleCLM l) - B₀ x) =
        f₁ + (f₂ + (f₃ + f₄)) := by
    ext x v
    simp [f₁, f₂, f₃, f₄, hTCLM, T, transverseScaleEquiv_apply]
  rw [hSplit]
  have hSumLe : eLpNorm (f₁ + (f₂ + (f₃ + f₄))) 2 volume ≤ ENNReal.ofReal εR := by
    calc
      _ ≤ eLpNorm f₁ 2 volume + (eLpNorm f₂ 2 volume + (eLpNorm f₃ 2 volume + eLpNorm f₄ 2 volume)) :=
          eLpNorm_add4_le hM1 hM2 hM3 hM4
      _ ≤ ENNReal.ofReal (εR / 4) + (ENNReal.ofReal (εR / 4) +
            (ENNReal.ofReal (εR / 4) + ENNReal.ofReal (εR / 4))) := by
          refine add_le_add hSub1 (add_le_add hSub2 (add_le_add ?_ hSub3))
          simpa [f₃, T, transverseScaleEquiv_apply] using hGL
      _ = ENNReal.ofReal εR := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  exact (hSumLe.trans_lt hεR_lt).le

private def transverseVec (x : Cartesian) : Transverse := WithLp.toLp 2 ![x 0, x 1]

private theorem isCompact_closedRampSlab {h : ℝ → ℝ} (hc : Continuous h) (c d : ℝ) :
    IsCompact {x : Cartesian | x 2 ∈ Icc c d ∧ ‖transverseVec x‖ ≤ h (x 2)} := by
  let Scd : Set Cartesian := {x : Cartesian | x 2 ∈ Icc c d ∧ ‖transverseVec x‖ ≤ h (x 2)}
  have hTrCont : Continuous transverseVec := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 3)).continuous
    · exact (EuclideanSpace.proj (1 : Fin 3)).continuous
  have hClosed : IsClosed Scd :=
    (isClosed_Icc.preimage (EuclideanSpace.proj (2 : Fin 3)).continuous).inter
      (isClosed_le hTrCont.norm (hc.comp (EuclideanSpace.proj (2 : Fin 3)).continuous))
  have hBdd : Bornology.IsBounded Scd := by
    by_cases hcd : c ≤ d
    · obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hc.continuousOn : ContinuousOn h (Icc c d))
      refine isBounded_iff_forall_norm_le.2 ⟨max Mh 0 + max (|c|) (|d|), fun x hx => ?_⟩
      have h2 : |x 2| ≤ max (|c|) (|d|) := by
        rcases le_or_gt 0 (x 2) with hx0 | hx0
        · rw [abs_of_nonneg hx0]
          exact hx.1.2.trans ((le_abs_self d).trans (le_max_right _ _))
        · rw [abs_of_neg hx0]
          exact (neg_le_neg hx.1.1).trans ((neg_le_abs c).trans (le_max_left _ _))
      have hTr : ‖transverseVec x‖ ≤ max Mh 0 := by
        have hHz : h (x 2) ≤ Mh :=
          (le_abs_self (h (x 2))).trans (by simpa [Real.norm_eq_abs] using hMh (x 2) hx.1)
        exact hx.2.trans (hHz.trans (le_max_left _ _))
      have hSq : ‖x‖ ^ 2 ≤ (max Mh 0 + max (|c|) (|d|)) ^ 2 := by
        have hNorm : ‖x‖ ^ 2 = ‖transverseVec x‖ ^ 2 + (x 2) ^ 2 := by
          simp [transverseVec, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
        rw [hNorm]
        have hTr2 : ‖transverseVec x‖ ^ 2 ≤ (max Mh 0) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (le_max_right _ _)).mpr hTr
        have h2sq : (x 2) ^ 2 ≤ (max (|c|) (|d|)) ^ 2 := by
          rw [← sq_abs (x 2)]
          exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h2
        nlinarith [le_max_right Mh 0, show (0 : ℝ) ≤ max (|c|) (|d|) by positivity]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hSq
    · have hEmpty : Scd = ∅ := by
        ext x
        simp only [mem_empty_iff_false, iff_false]
        intro hx
        exact hcd (hx.1.1.trans hx.1.2)
      rw [hEmpty]; exact Bornology.isBounded_empty
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hClosed, hBdd⟩

private theorem mollify_eq_zero_of_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Cartesian → ℝ) (f : Cartesian → E) {r : ℝ} (hK : Function.support K ⊆ Metric.ball 0 r)
    {x : Cartesian} (hf : ∀ y : Cartesian, x - y ∈ Metric.ball (0 : Cartesian) r → f y = 0) :
    mollify volume K f x = 0 := by
  unfold mollify
  have hInt : ∀ y : Cartesian, K (x - y) • f y = 0 := fun y => by
    by_cases hy : x - y ∈ Function.support K
    · rw [hf y (hK hy), smul_zero]
    · rw [Function.notMem_support.mp hy, zero_smul]
  simp [hInt]

private theorem exists_small_mollifier_approx
    {B_l : Cartesian → Cartesian →L[ℝ] Cartesian} (hB_l_Mem : MemLp B_l 2 volume)
    {r₀ η : ℝ} (hr₀_pos : 0 < r₀) (hη_pos : 0 < η) :
    ∃ (r : ℝ) (b : ContDiffBump (0 : Cartesian)),
      0 < r ∧ r ≤ r₀ / 2 ∧
      b.rIn = r / 2 ∧ b.rOut = r ∧
      eLpNorm (fun x => mollify volume (b.normed volume) B_l x - B_l x) 2 volume <
        ENNReal.ofReal η := by
  let rseq (n : ℕ) : ℝ := r₀ / (2 * ((n : ℝ) + 1))
  have hrseq_pos (n : ℕ) : 0 < rseq n := by dsimp only [rseq]; positivity
  let bseq (n : ℕ) : ContDiffBump (0 : Cartesian) :=
    ⟨rseq n / 2, rseq n, half_pos (hrseq_pos n), half_lt_self (hrseq_pos n)⟩
  let Kseq (n : ℕ) : Cartesian → ℝ := (bseq n).normed volume
  have hKsmall : Tendsto (fun n : ℕ => Function.support (Kseq n)) atTop (𝓝 (0 : Cartesian)).smallSets := by
    rw [tendsto_smallSets_iff]
    intro V hV
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
    obtain ⟨N, hN⟩ := exists_nat_gt (r₀ / (2 * ε))
    rw [eventually_atTop]
    refine ⟨N, fun n hn t ht => hεV ?_⟩
    rw [(bseq n).support_normed_eq] at ht
    change t ∈ Metric.ball (0 : Cartesian) (rseq n) at ht
    rw [Metric.mem_ball, dist_zero_right] at ht ⊢
    refine ht.trans ?_
    dsimp only [rseq]
    have hN' : r₀ / (2 * ε) < (n : ℝ) + 1 := hN.trans_le (by
      have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith only [this])
    rw [div_lt_iff₀ (by positivity)] at hN' ⊢
    nlinarith only [hN', hε]
  have hMollConv : Tendsto (fun n : ℕ => eLpNorm (fun x => mollify volume (Kseq n) B_l x - B_l x)
      2 volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_mollify_sub volume hB_l_Mem
      (fun n => (bseq n).continuous_normed) (fun n => (bseq n).hasCompactSupport_normed)
      (fun n => (bseq n).nonneg_normed) (fun n => (bseq n).integral_normed) hKsmall
  obtain ⟨n, hn⟩ := (hMollConv.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη_pos))).exists
  refine ⟨rseq n, bseq n, hrseq_pos n, ?_, rfl, rfl, hn⟩
  dsimp only [rseq]
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact div_le_div_of_nonneg_left hr₀_pos.le (by norm_num) (by linarith only [h1])

private theorem tubeTest_mollify_properties {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    {a b M₀ : ℝ} {K : Set ℝ} (hK : IsCompact K) (hKBand : K ⊆ Ioo a b) (hMa : max (|a|) (|b|) + 1 = M₀)
    {r₁ r₂ r₀ rn : ℝ} {bn : ContDiffBump (0 : Cartesian)}
    {T : Cartesian ≃L[ℝ] Cartesian} {Ω_l : Set Cartesian}
    {φ₀ φ_l : Cartesian → Cartesian} {B₀ B_l : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hTz : ∀ x : Cartesian, (T x) 2 = x 2)
    (hφ_l_eq : ∀ x : Cartesian, φ_l x = φ₀ (T x))
    (hB_l_eq : ∀ x v, B_l x v = B₀ (T x) (T v))
    (hφ₀Zero : ∀ x : Cartesian, x 2 ∉ K → φ₀ x = 0)
    (hB₀Zero : ∀ x : Cartesian, x 2 ∉ K → B₀ x = 0)
    (hφ_l_Mem : MemLp φ_l 2 volume) (hB_l_Mem : MemLp B_l 2 volume)
    (hWeak_l : WeakDerivative volume Ω_l φ_l B_l)
    (hr₁_sub : Metric.thickening r₁ {x : Cartesian | x 2 ∈ Icc a b ∧ ‖transverseVec x‖ ≤ h (x 2)} ⊆ Ω_l)
    (hr₂_sub : Metric.thickening r₂ K ⊆ Ioo a b)
    (hr₁_pos : 0 < r₁) (hr₀_pos : 0 < r₀) (hr₀_le_r1 : r₀ ≤ r₁ / 2)
    (hr₀_le_r2 : r₀ ≤ r₂ / 2) (hr₀_le_half : r₀ ≤ 1 / 2) (hrn_le : rn ≤ r₀ / 2)
    (hrOut : bn.rOut = rn) {η : ℝ}
    (hn : eLpNorm (fun x => mollify volume (bn.normed volume) B_l x - B_l x) 2 volume <
      ENNReal.ofReal (η / 2)) :
    ∃ (ψ : Cartesian → Cartesian) (G : Cartesian → Cartesian →L[ℝ] Cartesian),
      IsTubeTest ψ ∧ (∀ x ∈ graphTube h, fderiv ℝ ψ x = G x) ∧
      (∀ x : Cartesian, x 2 ∉ Icc (-M₀) M₀ → G x = 0) ∧
      MemLp G 2 (volume.restrict (rampSlab h (Icc (-M₀) M₀))) ∧
      AEStronglyMeasurable G volume ∧
      eLpNorm (fun x => B_l x - G x) 2 volume ≤ ENNReal.ofReal (η / 2) := by
  have _ := hK
  let Kker : Cartesian → ℝ := bn.normed volume
  let ψ : Cartesian → Cartesian := mollify volume Kker φ_l
  let G : Cartesian → Cartesian →L[ℝ] Cartesian := mollify volume Kker B_l
  let U : Set Cartesian := rampSlab h (Icc (-M₀) M₀)
  have hUMeas : MeasurableSet U := measurableSet_rampSlab hh.continuous.measurable measurableSet_Icc
  have hKsupp : Function.support Kker ⊆ Metric.ball 0 rn := by
    rw [bn.support_normed_eq, hrOut]
  have hrn_lt_r1 : rn < r₁ := by linarith only [hrn_le, hr₀_le_r1, hr₁_pos]
  have hrn_lt_r2 : rn + r₀ / 2 < r₂ := by linarith only [hrn_le, hr₀_le_r2, hr₀_pos]
  have hrn_lt_1 : rn < 1 := by linarith only [hrn_le, hr₀_le_half]
  have hOutOfK (x y : Cartesian) (hx : M₀ ≤ |x 2|) (hxy : |x 2 - y 2| < 1) : y 2 ∉ K := by
    intro hIn
    have hInAB := hKBand hIn
    have hAbs : |y 2| ≤ max (|a|) (|b|) := by
      rcases le_or_gt 0 (y 2) with hy0 | hy0
      · rw [abs_of_nonneg hy0]; exact hInAB.2.le.trans ((le_abs_self b).trans (le_max_right _ _))
      · rw [abs_of_neg hy0]
        exact (neg_le_neg hInAB.1.le).trans ((neg_le_abs a).trans (le_max_left _ _))
    have hTri : |x 2| ≤ |y 2| + |x 2 - y 2| := by
      calc |x 2| = |y 2 + (x 2 - y 2)| := by ring_nf
      _ ≤ |y 2| + |x 2 - y 2| := abs_add_le _ _
    linarith only [hx, hAbs, hxy, hTri, hMa]
  have hNotIcc (x : Cartesian) (hx : x 2 ∉ Icc (-M₀) M₀) : M₀ < |x 2| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hLt | hGt
    · exact lt_of_lt_of_le (by linarith only [hLt]) (neg_le_abs _)
    · exact hGt.trans_le (le_abs_self _)
  have hψTest : IsTubeTest ψ := by
    refine ⟨contDiff_mollify (n := (1 : ℕ∞)) volume bn.contDiff_normed
      bn.hasCompactSupport_normed (hφ_l_Mem.locallyIntegrable (by norm_num)),
      M₀, fun x hx => mollify_eq_zero_of_ball _ _ hKsupp fun y hy => ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hxy2 : |x 2 - y 2| < 1 := by
      rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (x - y) 2).trans_lt (hy.trans hrn_lt_1)
    rw [hφ_l_eq, hφ₀Zero _ (by rw [hTz]; exact hOutOfK x y hx hxy2)]
  have hGradEq : ∀ x ∈ graphTube h, fderiv ℝ ψ x = G x := by
    intro x hxG
    by_cases hxab : x 2 ∈ Icc a b
    · have hxC : x ∈ {x : Cartesian | x 2 ∈ Icc a b ∧ ‖transverseVec x‖ ≤ h (x 2)} :=
        ⟨hxab, (hxG : ‖transverseVec x‖ < h (x 2)).le⟩
      have hBall : Metric.closedBall x rn ⊆ Ω_l := fun y hy => hr₁_sub
        (Metric.mem_thickening_iff.mpr ⟨x, hxC, (Metric.mem_closedBall.mp hy).trans_lt hrn_lt_r1⟩)
      have hKa : tsupport Kker ⊆ Metric.closedBall 0 rn := by rw [bn.tsupport_normed_eq, hrOut]
      exact fderiv_mollify_eq volume bn.contDiff_normed
        bn.hasCompactSupport_normed (hφ_l_Mem.locallyIntegrable (by norm_num))
        (hB_l_Mem.locallyIntegrable (by norm_num)) hKa hBall hWeak_l
    · have hNearZero : ∀ z ∈ Metric.ball x (r₀ / 2), ψ z = 0 := fun z hz =>
        mollify_eq_zero_of_ball _ _ hKsupp fun y hy => by
          rw [Metric.mem_ball, dist_zero_right] at hy
          have hz2 : |z 2 - x 2| < r₀ / 2 := by
            rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (z - x) 2).trans_lt (Metric.mem_ball.mp hz)
          have hzy2 : |z 2 - y 2| < rn := by
            rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (z - y) 2).trans_lt hy
          have hDist : |y 2 - x 2| < r₂ := by
            calc |y 2 - x 2| = |(z 2 - x 2) - (z 2 - y 2)| := by ring_nf
            _ ≤ |z 2 - x 2| + |z 2 - y 2| := abs_sub _ _
            _ < r₀ / 2 + rn := add_lt_add hz2 hzy2
            _ < r₂ := by linarith only [hrn_lt_r2]
          rw [hφ_l_eq, hφ₀Zero _ (by
            rw [hTz]
            exact fun hIn => hxab (Ioo_subset_Icc_self (hr₂_sub
              (Metric.mem_thickening_iff.mpr ⟨y 2, hIn, by rw [Real.dist_eq, abs_sub_comm]; exact hDist⟩))))]
      have hLocal : ψ =ᶠ[𝓝 x] fun _ => 0 :=
        Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds x (half_pos hr₀_pos)) hNearZero
      have hFdZero : fderiv ℝ ψ x = 0 := by rw [hLocal.fderiv_eq, fderiv_const_apply]
      have hGZero : G x = 0 := mollify_eq_zero_of_ball _ _ hKsupp fun y hy => by
        rw [Metric.mem_ball, dist_zero_right] at hy
        have hxy2 : |x 2 - y 2| < rn := by
          rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (x - y) 2).trans_lt hy
        have hDist : |y 2 - x 2| < r₂ := by
          rw [abs_sub_comm]; exact hxy2.trans (by linarith only [hrn_lt_r2, hr₀_pos])
        have hOut : (T y) 2 ∉ K := by
          rw [hTz]
          exact fun hIn => hxab (Ioo_subset_Icc_self (hr₂_sub
            (Metric.mem_thickening_iff.mpr ⟨y 2, hIn, by rw [Real.dist_eq, abs_sub_comm]; exact hDist⟩)))
        ext v
        rw [hB_l_eq, hB₀Zero _ hOut]; simp
      rw [hFdZero, hGZero]
  have hGSuppU : ∀ x : Cartesian, x 2 ∉ Icc (-M₀) M₀ → G x = 0 := fun x hxM₀ =>
    mollify_eq_zero_of_ball _ _ hKsupp fun y hy => by
      rw [Metric.mem_ball, dist_zero_right] at hy
      have hxy2 : |x 2 - y 2| < 1 := by
        rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (x - y) 2).trans_lt (hy.trans hrn_lt_1)
      ext v
      rw [hB_l_eq, hB₀Zero _ (by rw [hTz]; exact hOutOfK x y (hNotIcc x hxM₀).le hxy2)]; simp
  have hGCont : Continuous G :=
    (contDiff_mollify (n := (0 : ℕ∞)) volume bn.contDiff_normed
      bn.hasCompactSupport_normed (hB_l_Mem.locallyIntegrable (by norm_num))).continuous
  have hGMem : MemLp G 2 (volume.restrict U) := by
    have hUCpct : IsCompact {x : Cartesian | x 2 ∈ Icc (-M₀) M₀ ∧ ‖transverseVec x‖ ≤ h (x 2)} :=
      isCompact_closedRampSlab hh.continuous (-M₀) M₀
    obtain ⟨MG, hMG⟩ := hUCpct.exists_bound_of_continuousOn hGCont.continuousOn
    have hUFin : volume U < ⊤ := (measure_mono (fun x (hx : x ∈ U) =>
      (⟨hx.1, hx.2.le⟩ : x 2 ∈ Icc (-M₀) M₀ ∧ ‖transverseVec x‖ ≤ h (x 2)))).trans_lt
      hUCpct.measure_lt_top
    have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUFin.ne
    refine MemLp.of_bound hGCont.aestronglyMeasurable MG ?_
    filter_upwards [ae_restrict_mem hUMeas] with x hx
    exact hMG x ⟨hx.1, hx.2.le⟩
  have hE5 : eLpNorm (fun x => B_l x - G x) 2 volume ≤ ENNReal.ofReal (η / 2) := by
    have hEqNeg : (fun x => B_l x - G x) = -(fun x => G x - B_l x) := by
      ext x v; simp [neg_sub]
    rw [hEqNeg, eLpNorm_neg]
    exact hn.le
  exact ⟨ψ, G, hψTest, hGradEq, hGSuppU, hGMem, hGCont.aestronglyMeasurable, hE5⟩

private theorem exists_scaled_weak_setup {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hPos : ∀ z, 0 < h z) {a b : ℝ} {φ φ₀ : Cartesian → Cartesian}
    {B B₀ : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hφ₀Eq : φ₀ = (graphTube h).indicator φ)
    (hB₀Eq : B₀ = (graphTube h).indicator B)
    (hφ₀Mem : MemLp φ₀ 2 (volume : Measure Cartesian))
    (hB₀Mem : MemLp B₀ 2 (volume : Measure Cartesian))
    (hWeakTube : WeakDerivative volume (graphTube h) φ B)
    {l : ℝ} (hl1 : (1 / 2 : ℝ) ≤ l) (hl2 : l < 1) :
    ∃ (T : Cartesian ≃L[ℝ] Cartesian) (Ω_l : Set Cartesian)
      (φ_l : Cartesian → Cartesian) (B_l : Cartesian → Cartesian →L[ℝ] Cartesian),
      IsOpen Ω_l ∧ (∀ x : Cartesian, (T x) 2 = x 2) ∧
      (∀ x : Cartesian, φ_l x = φ₀ (T x)) ∧
      (∀ x v : Cartesian, B_l x v = B₀ (T x) (T v)) ∧
      (fun x => B_l x - B₀ x) =
        (fun x => (B₀ (transverseScaleFun l x)).comp (transverseScaleCLM l) - B₀ x) ∧
      MemLp φ_l 2 volume ∧ MemLp B_l 2 volume ∧
      WeakDerivative volume Ω_l φ_l B_l ∧
      {x : Cartesian | x 2 ∈ Icc a b ∧ ‖transverseVec x‖ ≤ h (x 2)} ⊆ Ω_l := by
  have hlpos : 0 < l := by linarith only [hl1]
  let T := transverseScaleEquiv l hlpos.ne'
  let Ω_l : Set Cartesian := (affineChart T 0) ⁻¹' (graphTube h)
  have hT0 : (affineChart T 0 : Cartesian → Cartesian) = T := by
    ext x i; simp [affineChart]
  have hΩ_open : IsOpen Ω_l := (isOpen_graphTube hh.continuous).preimage
    (by rw [hT0]; exact T.continuous)
  let φ_l : Cartesian → Cartesian := fun x => φ₀ (T x)
  let B_l : Cartesian → Cartesian →L[ℝ] Cartesian := affinePullbackDerivative T 0 B₀
  have hBL_eq : (fun x => B_l x - B₀ x) =
      fun x => (B₀ (transverseScaleFun l x)).comp (transverseScaleCLM l) - B₀ x := by
    funext x
    ext v
    simp only [sub_apply, B_l, affinePullbackDerivative, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, hT0]
    rfl
  have hφ_l_Mem : MemLp φ_l 2 volume := by
    have hBase : MemLp (φ₀ ∘ affineChart T 0) 2
        (ENNReal.ofReal (l ^ 2) • (volume : Measure Cartesian)) :=
      hφ₀Mem.comp_measurePreserving (measurePreserving_transverseScale hlpos)
    have hEq1 : φ_l = φ₀ ∘ affineChart T 0 := by funext x; simp [φ_l, hT0]
    rw [hEq1]
    exact memLp_of_smul_measure hlpos hBase
  have hB_l_Mem : MemLp B_l 2 volume := by
    have hBase : MemLp (B₀ ∘ affineChart T 0) 2
        (ENNReal.ofReal (l ^ 2) • (volume : Measure Cartesian)) :=
      hB₀Mem.comp_measurePreserving (measurePreserving_transverseScale hlpos)
    have hB0T : MemLp (fun x => B₀ (affineChart T 0 x)) 2 volume :=
      memLp_of_smul_measure hlpos hBase
    exact ((ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).flip
      (T : Cartesian →L[ℝ] Cartesian)).comp_memLp' hB0T
  have hWeak_l : WeakDerivative volume Ω_l φ_l B_l := by
    have hPull := weakDerivative_affinePullback T 0 (measurePreserving_transverseScale hlpos)
      (isOpen_graphTube hh.continuous).measurableSet hWeakTube
    have hVol := weakDerivative_smul_volume (sq_pos_of_pos hlpos) hPull
    refine weakDerivative_congr hVol ?_ ?_
    · filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hx
      have hxG : affineChart T 0 x ∈ graphTube h := hx
      simp only [Function.comp_def, φ_l, hφ₀Eq]
      rw [hT0, indicator_of_mem (by rwa [hT0] at hxG)]
    · filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hx
      have hxG : T x ∈ graphTube h := by rwa [← hT0]
      simp only [B_l, hB₀Eq, affinePullbackDerivative, hT0, indicator_of_mem hxG]
  have hC_sub : {x : Cartesian | x 2 ∈ Icc a b ∧ ‖transverseVec x‖ ≤ h (x 2)} ⊆ Ω_l := by
    intro x ⟨_, hxNorm⟩
    change affineChart T 0 x ∈ graphTube h
    rw [hT0]
    change ‖transverseVec (T x)‖ < h ((T x) 2)
    have hTz : (T x) 2 = x 2 := rfl
    have hTtr : transverseVec (T x) = l • transverseVec x := by
      ext i; fin_cases i <;> simp [transverseVec, T, transverseScaleEquiv_apply, transverseScaleFun]
    rw [hTz, hTtr, norm_smul, Real.norm_of_nonneg hlpos.le]
    calc
      l * ‖transverseVec x‖ ≤ l * h (x 2) := mul_le_mul_of_nonneg_left hxNorm hlpos.le
      _ < 1 * h (x 2) := mul_lt_mul_of_pos_right hl2 (hPos (x 2))
      _ = h (x 2) := one_mul _
  exact ⟨T, Ω_l, φ_l, B_l, hΩ_open, fun _ => rfl, fun _ => rfl,
    fun x v => by simp [B_l, affinePullbackDerivative],
    hBL_eq, hφ_l_Mem, hB_l_Mem, hWeak_l, hC_sub⟩

private theorem eLpNorm_triangle_half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Cartesian} {B₀ B_l G : Cartesian → E}
    (hB₀Mem : MemLp B₀ 2 μ) (hB_l_Mem : MemLp B_l 2 μ) (hGMeas : AEStronglyMeasurable G μ)
    {η : ℝ} (hηpos : 0 < η)
    (hBL_err : eLpNorm (fun x => B_l x - B₀ x) 2 μ < ENNReal.ofReal (η / 2))
    (hE5 : eLpNorm (fun x => B_l x - G x) 2 μ ≤ ENNReal.ofReal (η / 2)) :
    eLpNorm (fun x => B₀ x - G x) 2 μ ≤ ENNReal.ofReal η := by
  have hE3 : eLpNorm (fun x => B₀ x - G x) 2 μ ≤
      eLpNorm (fun x => B₀ x - B_l x) 2 μ + eLpNorm (fun x => B_l x - G x) 2 μ := by
    have hEq : (fun x => B₀ x - G x) = (fun x => B₀ x - B_l x) + (fun x => B_l x - G x) :=
      funext fun _ => (sub_add_sub_cancel _ _ _).symm
    rw [hEq]
    exact eLpNorm_add_le (hB₀Mem.aestronglyMeasurable.sub hB_l_Mem.aestronglyMeasurable)
      (hB_l_Mem.aestronglyMeasurable.sub hGMeas) (by norm_num)
  have hE4 : eLpNorm (fun x => B₀ x - B_l x) 2 μ ≤ ENNReal.ofReal (η / 2) := by
    have hEqNeg : (fun x => B₀ x - B_l x) = -(fun x => B_l x - B₀ x) :=
      funext fun _ => (neg_sub _ _).symm
    rw [hEqNeg, eLpNorm_neg]
    exact hBL_err.le
  calc
    _ ≤ eLpNorm (fun x => B₀ x - B_l x) 2 μ + eLpNorm (fun x => B_l x - G x) 2 μ := hE3
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hE4 hE5
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (half_pos hηpos).le (half_pos hηpos).le]
        congr 1; ring

private theorem memLp_indicator_of_restrict {E : Type*} [NormedAddCommGroup E]
    {s : Set Cartesian} (hs : MeasurableSet s) {f : Cartesian → E}
    (hf : MemLp f 2 (volume.restrict s)) :
    MemLp (s.indicator f) 2 (volume : Measure Cartesian) := by
  refine ⟨(aestronglyMeasurable_indicator_iff hs).2 hf.1, ?_⟩
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (f := f) (p := 2) (μ := volume) hs]
  exact hf.2

private theorem exists_tubeTest_approx_core {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hPos : ∀ z, 0 < h z) {a b M₀ : ℝ} {K : Set ℝ} (hK : IsCompact K) (hKBand : K ⊆ Ioo a b)
    (hMa : max (|a|) (|b|) + 1 = M₀)
    {φ φ₀ : Cartesian → Cartesian} {B B₀ : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hφ₀Eq : φ₀ = (graphTube h).indicator φ)
    (hB₀Eq : B₀ = (graphTube h).indicator B)
    (hφ₀Mem : MemLp φ₀ 2 (volume : Measure Cartesian))
    (hB₀Mem : MemLp B₀ 2 (volume : Measure Cartesian))
    (hWeakTube : WeakDerivative volume (graphTube h) φ B)
    (hφ₀Zero : ∀ x : Cartesian, x 2 ∉ K → φ₀ x = 0)
    (hB₀Zero : ∀ x : Cartesian, x 2 ∉ K → B₀ x = 0)
    {η : ℝ} (hηpos : 0 < η) :
    ∃ (ψ : Cartesian → Cartesian) (G : Cartesian → Cartesian →L[ℝ] Cartesian),
      IsTubeTest ψ ∧ (∀ x ∈ graphTube h, fderiv ℝ ψ x = G x) ∧
      (∀ x : Cartesian, x 2 ∉ Icc (-M₀) M₀ → G x = 0) ∧
      MemLp G 2 (volume.restrict (rampSlab h (Icc (-M₀) M₀))) ∧
      eLpNorm (fun x => B₀ x - G x) 2 volume ≤ ENNReal.ofReal η := by
  have hB₀_scale_tendsto := tendsto_eLpNorm_affinePullback_transverseScale hB₀Mem
  have hHalf1 : ∀ᶠ l : ℝ in 𝓝 1, (1 / 2 : ℝ) < l := Ioi_mem_nhds (by norm_num)
  have hHalf : ∀ᶠ l : ℝ in 𝓝[<] 1, (1 / 2 : ℝ) ≤ l ∧ l < 1 :=
    eventually_nhdsWithin_iff.2 (hHalf1.mono fun l hl hlLt => ⟨hl.le, hlLt⟩)
  have hLComb := hHalf.and (hB₀_scale_tendsto.eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hηpos))))
  obtain ⟨l, ⟨hl1, hl2⟩, hBL_err₀⟩ := hLComb.exists
  obtain ⟨T, Ω_l, φ_l, B_l, hΩ_open, hTz, hφ_l_eq, hB_l_eq, hBL_eq,
      hφ_l_Mem, hB_l_Mem, hWeak_l, hC_sub⟩ :=
    exists_scaled_weak_setup hh hPos hφ₀Eq hB₀Eq hφ₀Mem hB₀Mem hWeakTube hl1 hl2
  have hBL_err : eLpNorm (fun x => B_l x - B₀ x) 2 volume < ENNReal.ofReal (η / 2) :=
    Eq.subst (motive := fun f => eLpNorm f 2 volume < ENNReal.ofReal (η / 2))
      hBL_eq.symm hBL_err₀
  have hC_cpct : IsCompact {x : Cartesian | x 2 ∈ Icc a b ∧ ‖transverseVec x‖ ≤ h (x 2)} :=
    isCompact_closedRampSlab hh.continuous a b
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := hC_cpct.exists_thickening_subset_open hΩ_open hC_sub
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := hK.exists_thickening_subset_open isOpen_Ioo hKBand
  let r₀ : ℝ := min (min r₁ r₂) 1 / 2
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  obtain ⟨rn, bn, _, hrn_le, _, hrOut, hn⟩ :=
    exists_small_mollifier_approx hB_l_Mem hr₀_pos (half_pos hηpos)
  have hr₀_le_r1 : r₀ ≤ r₁ / 2 := div_le_div_of_nonneg_right
    ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  have hr₀_le_r2 : r₀ ≤ r₂ / 2 := div_le_div_of_nonneg_right
    ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
  have hr₀_le_half : r₀ ≤ 1 / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  obtain ⟨ψ, G, hψTest, hGradEq, hGSuppU, hGMem, hGMeas, hE5⟩ := tubeTest_mollify_properties
    hh hK hKBand hMa hTz hφ_l_eq
    hB_l_eq hφ₀Zero hB₀Zero hφ_l_Mem hB_l_Mem hWeak_l hr₁_sub hr₂_sub hr₁_pos hr₀_pos
    hr₀_le_r1 hr₀_le_r2 hr₀_le_half hrn_le hrOut hn
  exact ⟨ψ, G, hψTest, hGradEq, hGSuppU, hGMem,
    eLpNorm_triangle_half hB₀Mem hB_l_Mem hGMeas hηpos hBL_err hE5⟩

/-- A velocity-gradient pair `(A, p)` that pairs to zero against every `IsTubeTest`
field has vanishing weak traction on every end-supported slab test. -/
theorem endSupportedWeakTraction_of_isTubeTest_zero {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hPos : ∀ z, 0 < h z) {a b : ℝ} {p : Cartesian → ℝ}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hpLoc : ∀ c d : ℝ, MemLp p 2 (volume.restrict (rampSlab h (Icc c d))))
    (hALoc : ∀ c d : ℝ, MemLp A 2 (volume.restrict (rampSlab h (Icc c d))))
    (hTest : ∀ φ : Cartesian → Cartesian, IsTubeTest φ →
      (∫ x in graphTube h, frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ φ x)) = 0) :
    EndSupportedWeakTraction (rampSlab h (Icc a b)) a b p A := by
  intro φ B hDeriv hφ hB hEnds
  obtain ⟨K, hK, hKBand, hZero⟩ := hEnds
  let M₀ : ℝ := max (|a|) (|b|) + 1
  have hM₀_a : -M₀ ≤ a := by
    dsimp only [M₀]
    linarith only [neg_le_abs a, le_abs_self a, le_max_left (|a|) (|b|)]
  have hM₀_b : b ≤ M₀ := by
    dsimp only [M₀]
    linarith only [le_abs_self b, le_max_right (|a|) (|b|)]
  let U : Set Cartesian := rampSlab h (Icc (-M₀) M₀)
  let S : Cartesian → Cartesian →L[ℝ] Cartesian := fun x => stress 1 (p x) (A x)
  have hSMem : MemLp S 2 (volume.restrict U) := by
    let strainLM : (Cartesian →L[ℝ] Cartesian) →ₗ[ℝ] (Cartesian →L[ℝ] Cartesian) :=
      { toFun := strain
        map_add' := fun X Y => by ext v i; simp [strain]; ring
        map_smul' := fun c X => by ext v i; simp [strain]; ring }
    have hStrainMem : MemLp (fun x => strain (A x)) 2 (volume.restrict U) :=
      strainLM.toContinuousLinearMap.comp_memLp' (hALoc (-M₀) M₀)
    have hPressMem : MemLp (fun x => p x • ContinuousLinearMap.id ℝ Cartesian) 2 (volume.restrict U) :=
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ Cartesian)).comp_memLp'
        (hpLoc (-M₀) M₀)
    have hEq : S = fun x => (2 : ℝ) • strain (A x) - p x • ContinuousLinearMap.id ℝ Cartesian := by
      ext x v i; simp [S, stress, add_apply, smul_apply]; ring
    rw [hEq]
    exact (hStrainMem.const_smul (2 : ℝ)).sub hPressMem
  have hφTube : MemLp φ 2 (volume.restrict (graphTube h)) :=
    memLp_graphTube_of_endSupport hh.continuous hKBand (fun x hx => (hZero x hx).1) hφ
  have hBTube : MemLp B 2 (volume.restrict (graphTube h)) :=
    memLp_graphTube_of_endSupport hh.continuous hKBand (fun x hx => (hZero x hx).2) hB
  have hWeakTube : WeakDerivative volume (graphTube h) φ B :=
    weakDerivative_graphTube_of_endSupport hh.continuous hK hKBand hZero hDeriv
  let B₀ : Cartesian → Cartesian →L[ℝ] Cartesian := (graphTube h).indicator B
  have hBMemU : MemLp B 2 (volume.restrict U) :=
    hBTube.mono_measure (Measure.restrict_mono_set volume (fun _ hx => hx.2))
  have hSlabTarget : (∫ x in rampSlab h (Icc a b), frobeniusPairing (S x) (B x)) =
      ∫ x in U, frobeniusPairing (S x) (B x) := by
    rw [← integral_graphTube_eq_rampSlab_of_endSupport hh.continuous hKBand
      (fun x hx => by simp [(hZero x hx).2, frobeniusPairing]),
      integral_graphTube_eq_rampSlab_of_endSupport hh.continuous
      (hKBand.trans (Ioo_subset_Ioo hM₀_a hM₀_b))
      (fun x hx => by simp [(hZero x hx).2, frobeniusPairing])]
  rw [hSlabTarget]
  have hφ₀Mem : MemLp ((graphTube h).indicator φ) 2 (volume : Measure Cartesian) :=
    memLp_indicator_of_restrict (isOpen_graphTube hh.continuous).measurableSet hφTube
  have hB₀Mem : MemLp B₀ 2 (volume : Measure Cartesian) :=
    memLp_indicator_of_restrict (isOpen_graphTube hh.continuous).measurableSet hBTube
  have hφ₀Zero (x : Cartesian) (hx : x 2 ∉ K) : (graphTube h).indicator φ x = 0 := by
    by_cases hxG : x ∈ graphTube h
    · rw [indicator_of_mem hxG]; exact (hZero x hx).1
    · rw [indicator_of_notMem hxG]
  have hB₀Zero (x : Cartesian) (hx : x 2 ∉ K) : B₀ x = 0 := by
    dsimp only [B₀]
    by_cases hxG : x ∈ graphTube h
    · rw [indicator_of_mem hxG]; exact (hZero x hx).2
    · rw [indicator_of_notMem hxG]
  have hTargetZero : ∀ δ : ℝ, 0 < δ → |∫ x in U, frobeniusPairing (S x) (B x)| ≤ δ := by
    intro δ hδ
    let C0 : ℝ := 3 * (eLpNorm S 2 (volume.restrict U)).toReal + 1
    have hC0pos : 0 < C0 := by dsimp only [C0]; positivity
    let η : ℝ := δ / C0
    have hηpos : 0 < η := div_pos hδ hC0pos
    obtain ⟨ψ, G, hψTest, hGradEq, hGSuppU, hGMem, hErr⟩ :=
      exists_tubeTest_approx_core (M₀ := M₀) (φ₀ := (graphTube h).indicator φ) (B₀ := B₀)
        hh hPos hK hKBand rfl rfl rfl hφ₀Mem hB₀Mem hWeakTube hφ₀Zero hB₀Zero hηpos
    have hGZeroInt : (∫ x in U, frobeniusPairing (S x) (G x)) = 0 := by
      have hOnTube : (∫ x in U, frobeniusPairing (S x) (G x)) =
          ∫ x in graphTube h, frobeniusPairing (S x) (G x) := by
        symm
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (isOpen_graphTube hh.continuous).measurableSet
          (fun _ hx => hx.2) fun x ⟨hxG, hxU⟩ => ?_
        have hxOut : x 2 ∉ Icc (-M₀) M₀ := fun hz => hxU ⟨hz, hxG⟩
        simp [hGSuppU x hxOut, frobeniusPairing]
      rw [hOnTube]
      calc
        (∫ x in graphTube h, frobeniusPairing (S x) (G x)) =
            ∫ x in graphTube h, frobeniusPairing (S x) (fderiv ℝ ψ x) := by
          refine setIntegral_congr_fun (isOpen_graphTube hh.continuous).measurableSet fun x hx => ?_
          rw [hGradEq x hx]
        _ = 0 := hTest ψ hψTest
    have hSG_int : Integrable (fun x => frobeniusPairing (S x) (G x)) (volume.restrict U) :=
      integrable_frobeniusPairing hSMem hGMem
    have hSB_int : Integrable (fun x => frobeniusPairing (S x) (B x)) (volume.restrict U) :=
      integrable_frobeniusPairing hSMem hBMemU
    have hDiffInt : (∫ x in U, frobeniusPairing (S x) (B x)) =
        ∫ x in U, frobeniusPairing (S x) (B x - G x) := by
      have hPt (x : Cartesian) :
          frobeniusPairing (S x) (B x - G x) =
            frobeniusPairing (S x) (B x) - frobeniusPairing (S x) (G x) := by
        unfold frobeniusPairing
        simp only [sub_apply, inner_sub_right, Finset.sum_sub_distrib]
      simp_rw [hPt]
      rw [integral_sub hSB_int hSG_int, hGZeroInt, sub_zero]
    rw [hDiffInt]
    have hNormErr : (eLpNorm (fun x => B x - G x) 2 (volume.restrict U)).toReal ≤ η := by
      have hB0_eq : ∀ᵐ x ∂(volume.restrict U), B x - G x = (B₀ x - G x) := by
        filter_upwards [ae_restrict_mem (measurableSet_rampSlab hh.continuous.measurable measurableSet_Icc)]
          with x hx
        have hxG : x ∈ graphTube h := hx.2
        have hBx : B₀ x = B x := indicator_of_mem hxG B
        rw [hBx]
      have hSum : eLpNorm (fun x => B x - G x) 2 (volume.restrict U) ≤ ENNReal.ofReal η := by
        calc
          _ = eLpNorm (fun x => B₀ x - G x) 2 (volume.restrict U) := eLpNorm_congr_ae hB0_eq
          _ ≤ eLpNorm (fun x => B₀ x - G x) 2 volume :=
              eLpNorm_mono_measure _ Measure.restrict_le_self
          _ ≤ ENNReal.ofReal η := hErr
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hSum).trans_eq
        (ENNReal.toReal_ofReal hηpos.le)
    calc
      |∫ x in U, frobeniusPairing (S x) (B x - G x)|
        ≤ 3 * (eLpNorm S 2 (volume.restrict U)).toReal *
            (eLpNorm (fun x => B x - G x) 2 (volume.restrict U)).toReal :=
          integral_frobeniusPairing_abs_le hSMem (hBMemU.sub hGMem)
      _ ≤ 3 * (eLpNorm S 2 (volume.restrict U)).toReal * η :=
          mul_le_mul_of_nonneg_left hNormErr (by positivity)
      _ ≤ C0 * η := by
          refine mul_le_mul_of_nonneg_right ?_ hηpos.le
          dsimp only [C0]; linarith only
      _ = δ := by dsimp only [η]; exact mul_div_cancel₀ δ hC0pos.ne'
  exact abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun δ hδ => by
    rw [zero_add]; exact hTargetZero δ hδ) (abs_nonneg _))

end

end DropFormation.Manuscript.AppC.Lemma03WindowBridge
