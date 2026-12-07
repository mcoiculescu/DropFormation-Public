import DropFormation.Manuscript.AppB.Lemma01Statement
import DropFormation.Manuscript.AppC.Lemma03
import DropFormation.Manuscript.AppC.Lemma06BoundaryHolder
import DropFormation.Manuscript.AppC.Lemma06Cutoff
import DropFormation.Manuscript.AppC.Lemma06DecayRate
import DropFormation.Manuscript.AppC.Lemma06MovingFrame
import DropFormation.Manuscript.AppC.Lemma06PatchTransfer
import DropFormation.Manuscript.AppC.Lemma06SliceStatement
import DropFormation.Manuscript.AppC.Lemma06WindowDivergence
import DropFormation.Manuscript.AppC.Lemma06WindowWeak

/-!
# Higher regularity for the slice remainder and mean difference velocity (Lemma C.6)

This file establishes the single-slice quantitative `C^{m,σ}` estimate (`\eqref{win:lin:rem}`,
`AppC.Lemma06SliceStatement.statement`) by combining:
1. the quarter-window strain energy decay (`Lemma06WindowWeak.quarterWindow_strainEnergy_le`),
2. the translation-dilation transfer onto local unit slabs (`Lemma06PatchTransfer`),
3. the local Stokes elliptic estimate `hB1` (`AppB.Lemma01Statement.statement`), and
4. the closed-patch chain-rule, section-mean, and product/difference estimates
   (`Lemma06BoundaryHolder`).
-/

namespace DropFormation.Manuscript.AppC.Lemma06HigherRegularity

open MeasureTheory Set
open scoped InnerProductSpace Topology

open AppA.Lemma01Dilation
open AppA.Lemma05Statement
open AppB.Lemma01OrthogonalAction
open AppB.Lemma01PolarAverage
open AppB.Lemma01Statement
open AppB.ScreenedPressureSlab
open AppC.Prop01GraphChange
open AppC.WindowSetting
open AppF.Lemma03Statement
open AppF.Lemma03WindowEnergyForm
open Lemma02Dilation
open Lemma02RampCancellation
open Lemma02Stress
open Lemma06BoundaryHolder
open Lemma06Cutoff
open Lemma06DecayRate
open Lemma06MovingFrame
open Lemma06PatchTransfer
open Lemma06SliceStatement
open Lemma06Statement
open Lemma06WindowDivergence
open Lemma06WindowWeak
open S02.Prop01Balance

noncomputable section

private theorem continuousOn_closedPatchJets_value_local
    {U : Set Cartesian} {f : Cartesian → Cartesian} {k : ℕ}
    (J : ClosedPatchJets U f k) : ContinuousOn J.value (closure U) := by
  let eval0 : SpatialJet Cartesian Cartesian 0 →L[ℝ] Cartesian :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Cartesian) Cartesian Fin.elim0
  exact eval0.continuous.comp_continuousOn (J.continuous 0 (Nat.zero_le k))

private theorem integral_ball_transverse_smul
    {r : ℝ} (hr : 0 < r) (f : Transverse → ℝ) :
    (∫ y in Metric.ball (0 : Transverse) r, f y) =
      r ^ 2 * ∫ w in Metric.ball (0 : Transverse) 1, f (r • w) := by
  have hInd (w : Transverse) :
      (Metric.ball (0 : Transverse) r).indicator f (r • w) =
        (Metric.ball (0 : Transverse) 1).indicator (fun z => f (r • z)) w := by
    by_cases hw : w ∈ Metric.ball (0 : Transverse) 1
    · have hMem : r • w ∈ Metric.ball (0 : Transverse) r := by
        rw [Metric.mem_ball, dist_zero_right] at hw ⊢
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        exact (mul_lt_mul_of_pos_left hw hr).trans_eq (mul_one r)
      simp only [indicator_of_mem hMem, indicator_of_mem hw]
    · have hNot : r • w ∉ Metric.ball (0 : Transverse) r := by
        intro hMem
        apply hw
        rw [Metric.mem_ball, dist_zero_right] at hMem ⊢
        rw [norm_smul, Real.norm_of_nonneg hr.le] at hMem
        exact lt_of_mul_lt_mul_left (hMem.trans_eq (mul_one r).symm) hr.le
      simp only [indicator_of_notMem hNot, indicator_of_notMem hw]
  have hComp : (∫ w : Transverse, (Metric.ball (0 : Transverse) 1).indicator (fun z => f (r • z)) w) =
      (r ^ 2)⁻¹ * ∫ y : Transverse, (Metric.ball (0 : Transverse) r).indicator f y := by
    simp_rw [← hInd]
    have hM := Measure.integral_comp_smul_of_nonneg volume
      ((Metric.ball (0 : Transverse) r).indicator f) r (hR := hr.le)
    rw [finrank_euclideanSpace_fin] at hM
    exact hM
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball, hComp]
  field_simp [hr.ne']

private theorem sectionMean_eq_unit_ball {g : ℝ → ℝ} {v : Cartesian → Cartesian} {z : ℝ}
    (hg : 0 < g z) :
    sectionMean g v z =
      Real.pi⁻¹ * ∫ w in Metric.ball (0 : Transverse) 1, (v (sectionPoint (g z • w) z)) 2 := by
  unfold sectionMean
  rw [integral_ball_transverse_smul hg, div_eq_mul_inv, mul_inv]
  field_simp [hg.ne']

private theorem sectionPoint_sub (v w : Transverse) (z : ℝ) :
    sectionPoint v z - sectionPoint w z = sectionPoint (v - w) 0 := by
  ext i
  fin_cases i <;> simp [sectionPoint]

private theorem norm_sectionPoint_zero (v : Transverse) :
    ‖sectionPoint v 0‖ = ‖v‖ := by
  have hEq : ‖sectionPoint v 0‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp [sectionPoint, Fin.sum_univ_three, Fin.sum_univ_two]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hEq

private theorem continuous_sectionPoint :
    Continuous (fun p : Transverse × ℝ => sectionPoint p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_fst
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_fst
  · exact continuous_snd

private theorem mem_graphTube_iff {g : ℝ → ℝ} (x : Cartesian) :
    x ∈ graphTube g ↔ ‖!₂[x 0, x 1]‖ < g (x 2) := Iff.rfl

private theorem sectionPoint_closure_graphTube {g : ℝ → ℝ} {z : ℝ} (hg : 0 < g z)
    {w : Transverse} (hw : w ∈ Metric.closedBall (0 : Transverse) 1) :
    sectionPoint (g z • w) z ∈ closure (graphTube g) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min (1 / 2 : ℝ) (ε / (2 * (g z + 1)))
  have hδPos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδLt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let x := sectionPoint ((1 - δ) • (g z • w)) z
  refine ⟨x, ?_, ?_⟩
  · rw [mem_graphTube_iff]
    have hwNorm : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hTrans : !₂[x 0, x 1] = (1 - δ) • (g z • w) := by
      ext i; fin_cases i <;> simp [x, sectionPoint]
    have hx2 : x 2 = z := by simp [x, sectionPoint]
    rw [hTrans, hx2, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hδLt1.le),
      Real.norm_of_nonneg hg.le]
    have h1 : (1 - δ) * (g z * ‖w‖) ≤ (1 - δ) * g z :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hg.le hwNorm) (sub_nonneg.mpr hδLt1.le)
    have h2 : (1 - δ) * g z < 1 * g z :=
      mul_lt_mul_of_pos_right (by linarith only [hδPos]) hg
    linarith only [h1, h2]
  · have hwNorm : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    rw [dist_eq_norm, sectionPoint_sub, norm_sectionPoint_zero]
    have hDiff : g z • w - (1 - δ) • (g z • w) = δ • (g z • w) := by module
    rw [hDiff, norm_smul, norm_smul, Real.norm_of_nonneg hδPos.le, Real.norm_of_nonneg hg.le]
    have hBd : δ * (g z * ‖w‖) ≤ (ε / (2 * (g z + 1))) * g z :=
      mul_le_mul (min_le_right _ _) (mul_le_of_le_one_right hg.le hwNorm)
        (by positivity) (by positivity)
    have hStrict : (ε / (2 * (g z + 1))) * g z < ε := by
      have hMul : g z < 2 * (g z + 1) := by linarith only [hg]
      calc
        (ε / (2 * (g z + 1))) * g z = ε * (g z / (2 * (g z + 1))) := by ring
        _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr hMul) hε
        _ = ε := mul_one ε
    exact hBd.trans_lt hStrict

private theorem sectionMean_fixedForce_zero
    {b : ℝ → ℝ} {Tscaled M : ℝ} {uSharp : Cartesian → Cartesian}
    {ASharp : Cartesian → Cartesian →L[ℝ] Cartesian} {pSharp : Cartesian → ℝ}
    (hM : 20 < M) (hbCont : Continuous b)
    (hbPos : ∀ z ∈ Icc (-1 / 2 : ℝ) (1 / 2), 0 < b z)
    (hFix : IsFixedForceSolution (b 0) Tscaled (localizedRadius M b) uSharp ASharp pSharp)
    (huSharpCont : ContinuousOn uSharp (closure (graphTube (localizedRadius M b)))) :
    sectionMean b uSharp 0 = 0 := by
  let bSharp := localizedRadius M b
  have hEqB : ∀ z ∈ Icc (-1 / 2 : ℝ) (1 / 2), bSharp z = b z := fun z hz =>
    localizedRadius_eq_inner (by linarith only [hM]) b
      ((abs_le.mpr ⟨by linarith only [hz.1], hz.2⟩).trans (by linarith only [hM]))
  have hBSharp0 : bSharp 0 = b 0 :=
    hEqB 0 ⟨by norm_num, by norm_num⟩
  let K : Set (ℝ × Transverse) := Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Metric.closedBall (0 : Transverse) 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall (0 : Transverse) 1)
  let φ : ℝ × Transverse → Cartesian := fun p => sectionPoint (b p.1 • p.2) p.1
  have hφCont : Continuous φ :=
    continuous_sectionPoint.comp
      (((hbCont.comp continuous_fst).smul continuous_snd).prodMk continuous_fst)
  have hφMaps : MapsTo φ K (closure (graphTube bSharp)) := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    change sectionPoint (b z • w) z ∈ closure (graphTube bSharp)
    rw [← hEqB z hz]
    exact sectionPoint_closure_graphTube (by rw [hEqB z hz]; exact hbPos z hz) hw
  let g : ℝ → Transverse → ℝ := fun z w => (uSharp (φ (z, w))) 2
  have hgCont : ContinuousOn (fun p : ℝ × Transverse => g p.1 p.2) K :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp_continuousOn
      (huSharpCont.comp hφCont.continuousOn hφMaps)
  obtain ⟨Cu, hCu⟩ := hK.exists_bound_of_continuousOn hgCont
  let Cu0 : ℝ := max Cu 0
  have hMeanCont : ContinuousOn (sectionMean bSharp uSharp) (Ioo (-1 / 2 : ℝ) (1 / 2)) := by
    intro z₀ hz₀
    let μ : Measure Transverse := volume.restrict (Metric.ball (0 : Transverse) 1)
    have hBallFin : volume (Metric.ball (0 : Transverse) 1) < ⊤ :=
      Metric.isBounded_ball.measure_lt_top
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hBallFin.ne
    have hNhdIoo : Ioo (-1 / 2 : ℝ) (1 / 2) ∈ 𝓝 z₀ := isOpen_Ioo.mem_nhds hz₀
    have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (g z) μ := by
      filter_upwards [hNhdIoo] with z hz
      have hzIcc : z ∈ Icc (-1 / 2 : ℝ) (1 / 2) := Ioo_subset_Icc_self hz
      have hContSlice : ContinuousOn (g z) (Metric.ball (0 : Transverse) 1) := by
        intro w hw
        have hMaps : MapsTo (fun w' : Transverse => (z, w')) (Metric.ball (0 : Transverse) 1) K :=
          fun w' hw' => ⟨hzIcc, Metric.ball_subset_closedBall hw'⟩
        exact (hgCont.comp (continuous_const.prodMk continuous_id).continuousOn hMaps) w hw
      exact hContSlice.aestronglyMeasurable measurableSet_ball
    have hBound : ∀ᶠ z in 𝓝 z₀, ∀ᵐ w ∂μ, ‖g z w‖ ≤ Cu0 := by
      filter_upwards [hNhdIoo] with z hz
      have hzIcc : z ∈ Icc (-1 / 2 : ℝ) (1 / 2) := Ioo_subset_Icc_self hz
      refine (ae_restrict_mem measurableSet_ball).mono fun w hw => ?_
      exact (hCu (z, w) ⟨hzIcc, Metric.ball_subset_closedBall hw⟩).trans (le_max_left _ _)
    have hBoundInt : Integrable (fun _ : Transverse => Cu0) μ := integrable_const Cu0
    have hContPt : ∀ᵐ w ∂μ, ContinuousAt (fun z => g z w) z₀ := by
      refine (ae_restrict_mem measurableSet_ball).mono fun w hw => ?_
      have hwCB : w ∈ Metric.closedBall (0 : Transverse) 1 := Metric.ball_subset_closedBall hw
      have hCWithin : ContinuousWithinAt (fun z => g z w) (Ioo (-1 / 2 : ℝ) (1 / 2)) z₀ := by
        have hMaps : MapsTo (fun z : ℝ => (z, w)) (Ioo (-1 / 2 : ℝ) (1 / 2)) K :=
          fun z hz => ⟨Ioo_subset_Icc_self hz, hwCB⟩
        exact (hgCont.comp (continuous_id.prodMk continuous_const).continuousOn hMaps) z₀ hz₀
      exact hCWithin.continuousAt hNhdIoo
    have hIntCont : ContinuousAt (fun z => ∫ w in Metric.ball (0 : Transverse) 1, g z w) z₀ :=
      continuousAt_of_dominated hF_meas hBound hBoundInt hContPt
    have hSmulCont : ContinuousAt
        (fun z => Real.pi⁻¹ * ∫ w in Metric.ball (0 : Transverse) 1, g z w) z₀ :=
      continuousAt_const.mul hIntCont
    have hEv : (fun z => Real.pi⁻¹ * ∫ w in Metric.ball (0 : Transverse) 1, g z w) =ᶠ[𝓝 z₀]
        sectionMean bSharp uSharp := by
      filter_upwards [hNhdIoo] with z hz
      have hzIcc : z ∈ Icc (-1 / 2 : ℝ) (1 / 2) := Ioo_subset_Icc_self hz
      have hPosZ : 0 < bSharp z := by rw [hEqB z hzIcc]; exact hbPos z hzIcc
      rw [sectionMean_eq_unit_ball hPosZ]
      simp only [g, φ, hEqB z hzIcc]
    exact (hSmulCont.congr hEv).continuousWithinAt
  obtain ⟨m, hmCont, hm0, hmAe⟩ := hFix.toIsCapillarySolution.centralMean
  have hEqOn : Set.EqOn (sectionMean bSharp uSharp) m (Ioo (-1 / 2 : ℝ) (1 / 2)) := by
    have hAeRest : sectionMean bSharp uSharp =ᵐ[volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))] m :=
      ae_restrict_of_ae hmAe
    intro z hz
    by_contra hne
    obtain ⟨V₁, V₂, hV₁, hV₂, hzV₁, hzV₂, hDisj⟩ := t2_separation hne
    have hO₁ : IsOpen (Ioo (-1 / 2 : ℝ) (1 / 2) ∩ (sectionMean bSharp uSharp) ⁻¹' V₁) :=
      hMeanCont.isOpen_inter_preimage isOpen_Ioo hV₁
    have hO₂ : IsOpen (Ioo (-1 / 2 : ℝ) (1 / 2) ∩ m ⁻¹' V₂) :=
      hmCont.continuousOn.isOpen_inter_preimage isOpen_Ioo hV₂
    let W := (Ioo (-1 / 2 : ℝ) (1 / 2) ∩ (sectionMean bSharp uSharp) ⁻¹' V₁) ∩
      (Ioo (-1 / 2 : ℝ) (1 / 2) ∩ m ⁻¹' V₂)
    have hWOpen : IsOpen W := hO₁.inter hO₂
    have hWPos : 0 < volume W := hWOpen.measure_pos volume ⟨z, ⟨⟨hz, hzV₁⟩, ⟨hz, hzV₂⟩⟩⟩
    have hWNull : (volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))) W = 0 := by
      refine measure_mono_null (fun w hw => ?_) (ae_iff.mp hAeRest)
      intro hEq
      have h1 : sectionMean bSharp uSharp w ∈ V₁ := hw.1.2
      have h2 : m w ∈ V₂ := hw.2.2
      rw [hEq] at h1
      exact hDisj.le_bot ⟨h1, h2⟩
    rw [Measure.restrict_apply hWOpen.measurableSet,
      inter_eq_left.mpr (fun _ hw => hw.1.1)] at hWNull
    exact hWPos.ne' hWNull
  have hSharp0 : sectionMean bSharp uSharp 0 = 0 := by
    rw [hEqOn (by norm_num : (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2)), hm0]
  simpa only [sectionMean, hBSharp0] using hSharp0

private theorem sectionMean_diff_zero
    {b : ℝ → ℝ} {M : ℝ} {u uSharp : Cartesian → Cartesian}
    (hM : 20 < M) (hb0 : 0 < b 0)
    (huCont : ContinuousOn u (closure (graphTube b)))
    (huSharpCont : ContinuousOn uSharp (closure (graphTube (localizedRadius M b)))) :
    sectionMean b (fun x => u x - uSharp x) 0 =
      sectionMean b u 0 - sectionMean b uSharp 0 := by
  let bSharp := localizedRadius M b
  have hbSharp0 : bSharp 0 = b 0 :=
    localizedRadius_eq_inner (by linarith only [hM]) b (by simp [abs_zero]; linarith only [hM])
  have hMap (g : ℝ → ℝ) (hg0 : g 0 = b 0) :
      MapsTo (fun y : Transverse => sectionPoint y 0)
        (Metric.closedBall (0 : Transverse) (b 0)) (closure (graphTube g)) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    rw [← hg0] at hy
    have hBallPos : 0 < g 0 := by rw [hg0]; exact hb0
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (1 / 2 : ℝ) (ε / (2 * (b 0 + 1)))
    have hδPos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hδLt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    refine ⟨sectionPoint ((1 - δ) • y) 0, ?_, ?_⟩
    · rw [mem_graphTube_iff]
      have hTr : !₂[(sectionPoint ((1 - δ) • y) 0) 0, (sectionPoint ((1 - δ) • y) 0) 1] =
          (1 - δ) • y := by ext i; fin_cases i <;> simp [sectionPoint]
      have h2 : (sectionPoint ((1 - δ) • y) 0) 2 = 0 := by simp [sectionPoint]
      rw [hTr, h2, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hδLt1.le)]
      have h1 : (1 - δ) * ‖y‖ ≤ (1 - δ) * g 0 :=
        mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hδLt1.le)
      have h2' : (1 - δ) * g 0 < 1 * g 0 :=
        mul_lt_mul_of_pos_right (by linarith only [hδPos]) hBallPos
      linarith only [h1, h2']
    · rw [dist_eq_norm, sectionPoint_sub, norm_sectionPoint_zero]
      have hDiff : y - (1 - δ) • y = δ • y := by module
      rw [hDiff, norm_smul, Real.norm_of_nonneg hδPos.le]
      rw [hg0] at hy
      have hBd : δ * ‖y‖ ≤ (ε / (2 * (b 0 + 1))) * b 0 :=
        mul_le_mul (min_le_right _ _) hy (norm_nonneg _) (by positivity)
      have hStrict : (ε / (2 * (b 0 + 1))) * b 0 < ε := by
        calc
          (ε / (2 * (b 0 + 1))) * b 0 = ε * (b 0 / (2 * (b 0 + 1))) := by ring
          _ < ε * 1 := mul_lt_mul_of_pos_left
              ((div_lt_one (by positivity)).mpr (by linarith only [hb0])) hε
          _ = ε := mul_one ε
      exact hBd.trans_lt hStrict
  have hContSec : Continuous (fun y : Transverse => sectionPoint y 0) :=
    continuous_sectionPoint.comp (continuous_id.prodMk continuous_const)
  have hIntU : IntegrableOn (fun y : Transverse => (u (sectionPoint y 0)) 2)
      (Metric.ball (0 : Transverse) (b 0)) := by
    have hComp : IsCompact (Metric.closedBall (0 : Transverse) (b 0)) :=
      isCompact_closedBall 0 (b 0)
    have hContOn : ContinuousOn (fun y : Transverse => (u (sectionPoint y 0)) 2)
        (Metric.closedBall (0 : Transverse) (b 0)) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp_continuousOn
        (huCont.comp hContSec.continuousOn (hMap b rfl))
    exact (hContOn.integrableOn_compact hComp).mono_set Metric.ball_subset_closedBall
  have hIntUSharp : IntegrableOn (fun y : Transverse => (uSharp (sectionPoint y 0)) 2)
      (Metric.ball (0 : Transverse) (b 0)) := by
    have hComp : IsCompact (Metric.closedBall (0 : Transverse) (b 0)) :=
      isCompact_closedBall 0 (b 0)
    have hContOn : ContinuousOn (fun y : Transverse => (uSharp (sectionPoint y 0)) 2)
        (Metric.closedBall (0 : Transverse) (b 0)) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp_continuousOn
        (huSharpCont.comp hContSec.continuousOn (hMap bSharp hbSharp0))
    exact (hContOn.integrableOn_compact hComp).mono_set Metric.ball_subset_closedBall
  unfold sectionMean
  have hSubInt : (∫ y in Metric.ball (0 : Transverse) (b 0),
      (u (sectionPoint y 0) - uSharp (sectionPoint y 0)) 2) =
      (∫ y in Metric.ball (0 : Transverse) (b 0), (u (sectionPoint y 0)) 2) -
        ∫ y in Metric.ball (0 : Transverse) (b 0), (uSharp (sectionPoint y 0)) 2 := by
    simp only [PiLp.sub_apply]
    exact integral_sub hIntU hIntUSharp
  rw [hSubInt, sub_div]

private theorem rpow_ge_one_eighth {x σ : ℝ} (h18 : 1 / 8 < x) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    (1 : ℝ) ≤ 8 * x ^ σ := by
  by_cases hx1 : x ≤ 1
  · have hLow : (1 / 8 : ℝ) ^ (1 : ℝ) ≤ (1 / 8 : ℝ) ^ σ :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hσ1
    have hMon : (1 / 8 : ℝ) ^ σ ≤ x ^ σ :=
      Real.rpow_le_rpow (by norm_num) h18.le hσ0
    rw [Real.rpow_one] at hLow
    linarith only [hLow, hMon]
  · have hOne : 1 ≤ x ^ σ := Real.one_le_rpow (lt_of_not_ge hx1).le hσ0
    linarith only [hOne]

private theorem two_rpow_le_two {σ : ℝ} (_hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    (2 : ℝ) ^ σ ≤ 2 :=
  (Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ1).trans_eq (Real.rpow_one 2)

/-- Transfers local `C^{m,σ}` patch bounds at every center `c₀ ∈ [-ρ_I, ρ_I]` with scale `R₀ = b c₀`
into a global `HolderNormLe (Icc (-ρ_I) ρ_I) m σ Q f`. -/
private theorem holderNormLe_of_local_patches
    {b f : ℝ → ℝ} {ρ_I : ℝ} {m : ℕ} {σ Q₀ Q₁ QH : ℝ}
    (hρI : 0 < ρ_I) (hm1 : 1 ≤ m) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (_hQ₀ : 0 ≤ Q₀) (_hQ₁ : 0 ≤ Q₁) (hQH : 0 ≤ QH)
    (hb : ∀ z ∈ Icc (-ρ_I) ρ_I, b z ∈ Icc (1 / 2 : ℝ) 2)
    (hf0 : ∀ z ∈ Icc (-ρ_I) ρ_I, |f z| ≤ Q₀)
    (hPatch : ∀ c₀ ∈ Icc (-ρ_I) ρ_I,
      ∃ g : ℝ → ℝ,
        (∀ t ∈ Ioo (-3 / 8 : ℝ) (3 / 8), g t = f (c₀ + b c₀ * t)) ∧
        ContDiffOn ℝ m g (Ioo (-3 / 8 : ℝ) (3 / 8)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ t ∈ Icc (-1 / 4 : ℝ) (1 / 4), |iteratedDeriv j g t| ≤ Q₁) ∧
        (∀ t₁ ∈ Icc (-1 / 4 : ℝ) (1 / 4), ∀ t₂ ∈ Icc (-1 / 4 : ℝ) (1 / 4),
          |iteratedDeriv m g t₁ - iteratedDeriv m g t₂| ≤ QH * |t₁ - t₂| ^ σ)) :
    HolderNormLe (Icc (-ρ_I) ρ_I) m σ
      (max Q₀ (max ((2 : ℝ) ^ m * Q₁) (max ((2 : ℝ) ^ (m + 1) * QH) (16 * (2 : ℝ) ^ m * Q₁))))
      f := by
  let I : Set ℝ := Icc (-ρ_I) ρ_I
  let Q : ℝ := max Q₀ (max ((2 : ℝ) ^ m * Q₁)
    (max ((2 : ℝ) ^ (m + 1) * QH) (16 * (2 : ℝ) ^ m * Q₁)))
  have hContAt : ∀ c₀ ∈ I, ContDiffAt ℝ m f c₀ := by
    intro c₀ hc₀
    obtain ⟨g, hgf, hgCont, _, _⟩ := hPatch c₀ hc₀
    let R₀ := b c₀
    have hR₀Pos : 0 < R₀ := by linarith only [(hb c₀ hc₀).1]
    let ψ : ℝ → ℝ := fun z => (z - c₀) / R₀
    have hψAt : ContDiffAt ℝ m ψ c₀ :=
      ((contDiffAt_id.sub contDiffAt_const).div_const R₀)
    have hZeroMem : ψ c₀ ∈ Ioo (-3 / 8 : ℝ) (3 / 8) := by
      simp only [ψ, sub_self, zero_div]
      exact ⟨by norm_num, by norm_num⟩
    have hgAt0 : ContDiffAt ℝ m g (ψ c₀) :=
      hgCont.contDiffAt (isOpen_Ioo.mem_nhds hZeroMem)
    have hCompAt : ContDiffAt ℝ m (fun z => g (ψ z)) c₀ := hgAt0.comp c₀ hψAt
    have hEv : (fun z => g (ψ z)) =ᶠ[𝓝 c₀] f := by
      have hPre : ψ ⁻¹' Ioo (-3 / 8 : ℝ) (3 / 8) ∈ 𝓝 c₀ :=
        hψAt.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hZeroMem)
      filter_upwards [hPre] with z hz
      rw [hgf (ψ z) hz]
      have hEq : c₀ + R₀ * ψ z = z := by
        dsimp only [ψ]
        rw [mul_div_cancel₀ _ hR₀Pos.ne']
        ring
      rw [hEq]
    exact hCompAt.congr_of_eventuallyEq hEv.symm
  have hContOn : ContDiffOn ℝ m f I := fun z hz => (hContAt z hz).contDiffWithinAt
  have hU : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith only [hρI])
  have hDerivAt (c₀ : ℝ) (hc₀ : c₀ ∈ I) (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
      |iteratedDeriv j f c₀| ≤ (2 : ℝ) ^ m * Q₁ := by
    obtain ⟨g, hgf, _, hgDeriv, _⟩ := hPatch c₀ hc₀
    let R₀ := b c₀
    have hR₀Bounds := hb c₀ hc₀
    have hR₀Pos : 0 < R₀ := by linarith only [hR₀Bounds.1]
    have hEv : g =ᶠ[𝓝 (0 : ℝ)] fun t => f (c₀ + R₀ * t) := by
      filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-3 / 8 : ℝ) (3 / 8))]
        with t ht
      exact hgf t ht
    have hEqD := hEv.iteratedDeriv_eq j
    have hfJ : ContDiffAt ℝ j f (c₀ + R₀ * 0) := by
      rw [mul_zero, add_zero]
      exact (hContAt c₀ hc₀).of_le (by exact_mod_cast hjm)
    rw [iteratedDeriv_comp_affine_at hfJ, mul_zero, add_zero, smul_eq_mul] at hEqD
    have hVal : iteratedDeriv j f c₀ = (R₀⁻¹) ^ j * iteratedDeriv j g 0 := by
      rw [hEqD, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero j hR₀Pos.ne'), one_mul]
    rw [hVal, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hR₀Pos)]
    have hRinv : R₀⁻¹ ≤ 2 := by
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hR₀Bounds.1
    have hPow : (R₀⁻¹) ^ j ≤ (2 : ℝ) ^ m :=
      (pow_le_pow_left₀ (inv_nonneg.mpr hR₀Pos.le) hRinv j).trans
        (pow_le_pow_right₀ (by norm_num) hjm)
    have hG0 : |iteratedDeriv j g 0| ≤ Q₁ := hgDeriv j hj1 hjm 0 ⟨by norm_num, by norm_num⟩
    exact mul_le_mul hPow hG0 (abs_nonneg _) (by positivity)
  refine ⟨hContOn, ?_, ?_⟩
  · intro j hj z hz
    rw [iteratedDerivWithin_eq_iteratedDeriv hU ((hContAt z hz).of_le (by exact_mod_cast hj)) hz]
    cases j with
    | zero =>
      simpa only [iteratedDeriv_zero] using (hf0 z hz).trans (le_max_left _ _)
    | succ k =>
      exact (hDerivAt z hz (k + 1) (Nat.succ_pos k) hj).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  · intro z₁ hz₁ z₂ hz₂
    rw [iteratedDerivWithin_eq_iteratedDeriv hU (hContAt z₁ hz₁) hz₁,
      iteratedDerivWithin_eq_iteratedDeriv hU (hContAt z₂ hz₂) hz₂]
    by_cases hNear : |z₁ - z₂| ≤ 1 / 8
    · obtain ⟨g, hgf, _, _, hgHol⟩ := hPatch z₁ hz₁
      let R₀ := b z₁
      have hR₀Bounds := hb z₁ hz₁
      have hR₀Pos : 0 < R₀ := by linarith only [hR₀Bounds.1]
      let t₂ : ℝ := (z₂ - z₁) / R₀
      have ht₂Abs : |t₂| ≤ 1 / 4 := by
        dsimp only [t₂]
        rw [abs_div, abs_of_pos hR₀Pos, div_le_iff₀ hR₀Pos, abs_sub_comm z₂ z₁]
        nlinarith [hNear, hR₀Bounds.1]
      have ht₂Icc : t₂ ∈ Icc (-1 / 4 : ℝ) (1 / 4) :=
        ⟨by linarith only [(abs_le.mp ht₂Abs).1], (abs_le.mp ht₂Abs).2⟩
      have ht₂Ioo : t₂ ∈ Ioo (-3 / 8 : ℝ) (3 / 8) :=
        ⟨by linarith only [ht₂Icc.1], by linarith only [ht₂Icc.2]⟩
      have hEv0 : g =ᶠ[𝓝 (0 : ℝ)] fun t => f (z₁ + R₀ * t) := by
        filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-3 / 8 : ℝ) (3 / 8))]
          with t ht
        exact hgf t ht
      have hEv2 : g =ᶠ[𝓝 t₂] fun t => f (z₁ + R₀ * t) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht₂Ioo] with t ht
        exact hgf t ht
      have hZ₂Eq : z₁ + R₀ * t₂ = z₂ := by
        dsimp only [t₂]
        rw [mul_div_cancel₀ _ hR₀Pos.ne']
        ring
      have hEq0 := hEv0.iteratedDeriv_eq m
      have hEq2 := hEv2.iteratedDeriv_eq m
      have hAt0 : ContDiffAt ℝ m f (z₁ + R₀ * 0) := by
        simpa only [mul_zero, add_zero] using hContAt z₁ hz₁
      have hAt2 : ContDiffAt ℝ m f (z₁ + R₀ * t₂) := by
        simpa only [hZ₂Eq] using hContAt z₂ hz₂
      rw [iteratedDeriv_comp_affine_at hAt0, mul_zero, add_zero, smul_eq_mul] at hEq0
      rw [iteratedDeriv_comp_affine_at hAt2, hZ₂Eq, smul_eq_mul] at hEq2
      have hDiffEq : iteratedDeriv m f z₁ - iteratedDeriv m f z₂ =
          (R₀⁻¹) ^ m * (iteratedDeriv m g 0 - iteratedDeriv m g t₂) := by
        rw [hEq0, hEq2, ← mul_sub, inv_pow, ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero m hR₀Pos.ne'), one_mul]
      rw [hDiffEq, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hR₀Pos)]
      have hRinv : R₀⁻¹ ≤ 2 := by
        simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hR₀Bounds.1
      have hPow : (R₀⁻¹) ^ m ≤ (2 : ℝ) ^ m :=
        pow_le_pow_left₀ (inv_nonneg.mpr hR₀Pos.le) hRinv m
      have hMod := hgHol 0 ⟨by norm_num, by norm_num⟩ t₂ ht₂Icc
      have ht₂Dist : |0 - t₂| = R₀⁻¹ * |z₁ - z₂| := by
        dsimp only [t₂]
        rw [zero_sub, abs_neg, abs_div, abs_of_pos hR₀Pos, abs_sub_comm z₂ z₁, div_eq_inv_mul]
      rw [ht₂Dist, Real.mul_rpow (inv_nonneg.mpr hR₀Pos.le) (abs_nonneg _)] at hMod
      have hRinvSig : (R₀⁻¹) ^ σ ≤ 2 :=
        (Real.rpow_le_rpow (inv_nonneg.mpr hR₀Pos.le) hRinv hσ0.le).trans
          (two_rpow_le_two hσ0.le hσ1)
      have hQLe : (2 : ℝ) ^ (m + 1) * QH ≤ Q :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      calc
        (R₀⁻¹) ^ m * |iteratedDeriv m g 0 - iteratedDeriv m g t₂|
          ≤ (2 : ℝ) ^ m * (QH * ((R₀⁻¹) ^ σ * |z₁ - z₂| ^ σ)) :=
              mul_le_mul hPow hMod (abs_nonneg _) (by positivity)
        _ ≤ (2 : ℝ) ^ m * (QH * (2 * |z₁ - z₂| ^ σ)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hRinvSig (Real.rpow_nonneg (abs_nonneg _) _)) hQH)
                (by positivity)
        _ = (2 : ℝ) ^ (m + 1) * QH * |z₁ - z₂| ^ σ := by rw [pow_succ']; ring
        _ ≤ Q * |z₁ - z₂| ^ σ :=
              mul_le_mul_of_nonneg_right hQLe (Real.rpow_nonneg (abs_nonneg _) _)
    · have hFar : 1 / 8 < |z₁ - z₂| := lt_of_not_ge hNear
      have h1 := hDerivAt z₁ hz₁ m hm1 le_rfl
      have h2 := hDerivAt z₂ hz₂ m hm1 le_rfl
      have hRpow := rpow_ge_one_eighth hFar hσ0.le hσ1
      have hQLe : 16 * (2 : ℝ) ^ m * Q₁ ≤ Q :=
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      calc
        |iteratedDeriv m f z₁ - iteratedDeriv m f z₂|
          ≤ |iteratedDeriv m f z₁| + |iteratedDeriv m f z₂| := abs_sub _ _
        _ ≤ (2 : ℝ) ^ m * Q₁ + (2 : ℝ) ^ m * Q₁ := add_le_add h1 h2
        _ = (2 * (2 : ℝ) ^ m * Q₁) * 1 := by ring
        _ ≤ (2 * (2 : ℝ) ^ m * Q₁) * (8 * |z₁ - z₂| ^ σ) :=
              mul_le_mul_of_nonneg_left hRpow (by positivity)
        _ = (16 * (2 : ℝ) ^ m * Q₁) * |z₁ - z₂| ^ σ := by ring
        _ ≤ Q * |z₁ - z₂| ^ σ :=
              mul_le_mul_of_nonneg_right hQLe (Real.rpow_nonneg (abs_nonneg _) _)

private theorem wall_values_zero_order
    {m : ℕ} {σ BW : ℝ} {h₀ : ℝ → ℝ} {Wr W₀ : Cartesian → Cartesian}
    {M_W : ℕ → ℝ} {H_W : ℝ}
    (hm4 : 4 ≤ m) (hBW0 : 0 ≤ BW)
    (hh₀0 : h₀ 0 = 1) (hh₀Cont : ∀ z ∈ Ioo (-1 / 2 : ℝ) (1 / 2), ContinuousAt h₀ z)
    (J_W : ClosedPatchJets (unitSlab h₀ (1 / 2)) Wr m)
    (hJB : J_W.HolderBound σ M_W H_W) (hMW1 : M_W 1 ≤ BW)
    (hJW_eq : Set.EqOn J_W.value W₀ (closure (unitSlab h₀ (1 / 2))))
    (hW₀Cont : ContinuousOn W₀ (closure (unitSlab h₀ (1 / 2))))
    (hRotPi : W₀ (rotateCartesian Real.pi 0) = rotateCartesian Real.pi (W₀ 0)) :
    |(W₀ (meridianPoint 1 0)) 0| ≤ BW ∧
      ∀ w ∈ Metric.ball (0 : Transverse) 1,
        ‖W₀ (meridianPoint 1 0) - W₀ (sectionPoint w 0)‖ ≤ 2 * BW := by
  let U := unitSlab h₀ (1 / 2)
  have hUOpen : IsOpen U := isOpen_unitSlab fun z hz => hh₀Cont z ⟨by linarith only [hz.1], hz.2⟩
  have hGradBd : ∀ y ∈ U, ‖fderiv ℝ W₀ y‖ ≤ BW := by
    intro y hy
    have hEqNhd : W₀ =ᶠ[𝓝 y] Wr := by
      filter_upwards [hUOpen.mem_nhds hy] with z hz
      rw [← hJW_eq (subset_closure hz), J_W.value_eq hz]
    have hFDerivEq : iteratedFDeriv ℝ 1 W₀ y = J_W.jet 1 y := by
      rw [← iteratedFDerivWithin_eq_iteratedFDeriv hUOpen.uniqueDiffOn
          (((J_W.contDiffOn.contDiffAt (hUOpen.mem_nhds hy)).congr_of_eventuallyEq hEqNhd).of_le
            (by exact_mod_cast (by omega : 1 ≤ m))) hy]
      rw [iteratedFDerivWithin_congr (fun z hz => by rw [← hJW_eq (subset_closure hz), J_W.value_eq hz])
        hy]
      exact (J_W.agree 1 (by omega) hy).symm
    refine ContinuousLinearMap.opNorm_le_bound _ hBW0 fun v => ?_
    have h1 : fderiv ℝ W₀ y v = (J_W.jet 1 y) (fun _ : Fin 1 => v) := by
      rw [← hFDerivEq, iteratedFDeriv_one_apply]
    rw [h1]
    calc
      ‖(J_W.jet 1 y) (fun _ : Fin 1 => v)‖
        ≤ ‖J_W.jet 1 y‖ * ∏ _ : Fin 1, ‖v‖ := (J_W.jet 1 y).le_opNorm _
      _ = ‖J_W.jet 1 y‖ * ‖v‖ := by simp
      _ ≤ BW * ‖v‖ := mul_le_mul_of_nonneg_right
          ((hJB.jet_le 1 (by omega) y (subset_closure hy)).trans hMW1) (norm_nonneg _)
  have hSegMVT : ∀ (w : Transverse), ‖w‖ < 1 →
      ‖W₀ (meridianPoint 1 0) - W₀ (sectionPoint w 0)‖ ≤
        BW * ‖sectionPoint (!₂[1, 0] - w) 0‖ := by
    intro w hw
    let e₁ : Transverse := !₂[1, 0]
    let p : ℝ → Cartesian := fun s => sectionPoint ((1 - s) • w + s • e₁) 0
    have he₁Norm : ‖e₁‖ = 1 := by
      have hSq : ‖e₁‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [e₁, Fin.sum_univ_two]
      exact (sq_eq_one_iff.mp hSq).resolve_right (by linarith only [norm_nonneg e₁])
    have hpInU (s : ℝ) (hs0 : -(1 - ‖w‖) / 4 < s) (hs1 : s < 1) : p s ∈ U := by
      change |(p s) 2| < 1 / 2 ∧ ‖transversePart (p s)‖ < h₀ ((p s) 2)
      have hp2 : (p s) 2 = 0 := by simp [p, sectionPoint]
      have hpTr : transversePart (p s) = (1 - s) • w + s • e₁ := by
        ext i; fin_cases i <;> simp [p, transversePart, sectionPoint]
      refine ⟨by rw [hp2, abs_zero]; norm_num, ?_⟩
      rw [hpTr, hp2, hh₀0]
      by_cases hsNonneg : 0 ≤ s
      · calc
          ‖(1 - s) • w + s • e₁‖ ≤ ‖(1 - s) • w‖ + ‖s • e₁‖ := norm_add_le _ _
          _ = (1 - s) * ‖w‖ + s * 1 := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs1.le),
                Real.norm_of_nonneg hsNonneg, he₁Norm]
          _ < (1 - s) * 1 + s * 1 := by
              linarith only [mul_lt_mul_of_pos_left hw (sub_pos.mpr hs1)]
          _ = 1 := by ring
      · have hsNeg : s < 0 := lt_of_not_ge hsNonneg
        have hEqW : (1 - s) • w + s • e₁ = w + s • (e₁ - w) := by module
        rw [hEqW]
        have hDiffNorm : ‖e₁ - w‖ ≤ 2 := by
          calc
            ‖e₁ - w‖ ≤ ‖e₁‖ + ‖w‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := by linarith only [he₁Norm, hw]
            _ = 2 := by norm_num
        calc
          ‖w + s • (e₁ - w)‖ ≤ ‖w‖ + ‖s • (e₁ - w)‖ := norm_add_le _ _
          _ = ‖w‖ + (-s) * ‖e₁ - w‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_neg hsNeg]
          _ ≤ ‖w‖ + (-s) * 2 := add_le_add_right
              (mul_le_mul_of_nonneg_left hDiffNorm (neg_nonneg.mpr hsNeg.le)) _
          _ < ‖w‖ + ((1 - ‖w‖) / 4) * 2 := by linarith only [hs0]
          _ < 1 := by linarith only [hw]
    have hpCont : Continuous p := by
      refine continuous_sectionPoint.comp (((continuous_const.sub continuous_id).smul
        continuous_const |>.add (continuous_id.smul continuous_const)).prodMk continuous_const)
    have hpMaps : MapsTo p (Icc 0 1) (closure U) := by
      intro s hs
      by_cases hs1 : s < 1
      · exact subset_closure (hpInU s (by linarith only [hs.1, hw]) hs1)
      · have hsEq1 : s = 1 := le_antisymm hs.2 (le_of_not_gt hs1)
        subst hsEq1
        have hLim : Filter.Tendsto p (𝓝[<] (1 : ℝ)) (𝓝 (p 1)) :=
          hpCont.continuousAt.continuousWithinAt
        have hMem : ∀ᶠ r in 𝓝[<] (1 : ℝ), p r ∈ closure U := by
          filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
          exact subset_closure (hpInU r (by linarith only [hr.1, hw]) hr.2)
        exact isClosed_closure.mem_of_tendsto hLim hMem
    have hpDeriv (s : ℝ) : HasDerivAt p (sectionPoint (e₁ - w) 0) s := by
      have hLin : p = fun t => sectionPoint w 0 + t • sectionPoint (e₁ - w) 0 := by
        ext t i
        fin_cases i <;> simp [p, sectionPoint] <;> ring
      rw [hLin]
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const _).const_add (sectionPoint w 0)
    have hBoundR (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
        ‖W₀ (p r) - W₀ (p 0)‖ ≤ (BW * ‖sectionPoint (e₁ - w) 0‖) * |r - 0| := by
      have hDiffOn : ∀ s ∈ Icc (0 : ℝ) r, DifferentiableAt ℝ (W₀ ∘ p) s := by
        intro s hs
        have hsU : p s ∈ U := hpInU s (by linarith only [hs.1, hw]) (hs.2.trans_lt hr.2)
        have hEqNhd : W₀ =ᶠ[𝓝 (p s)] Wr := by
          filter_upwards [hUOpen.mem_nhds hsU] with z hz
          rw [← hJW_eq (subset_closure hz), J_W.value_eq hz]
        have hDiffW : DifferentiableAt ℝ W₀ (p s) :=
          ((J_W.contDiffOn.contDiffAt (hUOpen.mem_nhds hsU)).congr_of_eventuallyEq
            hEqNhd).differentiableAt (by exact_mod_cast (by omega : m ≠ 0))
        exact hDiffW.comp s (hpDeriv s).differentiableAt
      have hDerivBd : ∀ s ∈ Icc (0 : ℝ) r, ‖deriv (W₀ ∘ p) s‖ ≤ BW * ‖sectionPoint (e₁ - w) 0‖ := by
        intro s hs
        have hsU : p s ∈ U := hpInU s (by linarith only [hs.1, hw]) (hs.2.trans_lt hr.2)
        have hEqNhd : W₀ =ᶠ[𝓝 (p s)] Wr := by
          filter_upwards [hUOpen.mem_nhds hsU] with z hz
          rw [← hJW_eq (subset_closure hz), J_W.value_eq hz]
        have hDiffW : DifferentiableAt ℝ W₀ (p s) :=
          ((J_W.contDiffOn.contDiffAt (hUOpen.mem_nhds hsU)).congr_of_eventuallyEq
            hEqNhd).differentiableAt (by exact_mod_cast (by omega : m ≠ 0))
        have hD : deriv (W₀ ∘ p) s = fderiv ℝ W₀ (p s) (sectionPoint (e₁ - w) 0) :=
          (hDiffW.hasFDerivAt.comp_hasDerivAt s (hpDeriv s)).deriv
        rw [hD]
        exact ((fderiv ℝ W₀ (p s)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hGradBd (p s) hsU) (norm_nonneg _))
      exact Convex.norm_image_sub_le_of_norm_deriv_le hDiffOn hDerivBd (convex_Icc 0 r)
        ⟨le_rfl, hr.1.le⟩ ⟨hr.1.le, le_rfl⟩
    have hCompCont : ContinuousOn (fun s => ‖W₀ (p s) - W₀ (p 0)‖) (Icc 0 1) :=
      ((hW₀Cont.comp hpCont.continuousOn hpMaps).sub continuousOn_const).norm
    have hLim : Filter.Tendsto (fun r => ‖W₀ (p r) - W₀ (p 0)‖) (𝓝[<] (1 : ℝ))
        (𝓝 ‖W₀ (p 1) - W₀ (p 0)‖) :=
      (hCompCont 1 ⟨zero_le_one, le_rfl⟩).mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)))
    have hEvLe : ∀ᶠ r in 𝓝[<] (1 : ℝ), ‖W₀ (p r) - W₀ (p 0)‖ ≤ BW * ‖sectionPoint (e₁ - w) 0‖ := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
      have hrLe := hBoundR r hr
      rw [sub_zero, abs_of_pos hr.1] at hrLe
      exact hrLe.trans (mul_le_of_le_one_right (by positivity) hr.2.le)
    have hFinal := le_of_tendsto hLim hEvLe
    have hp1 : p 1 = meridianPoint 1 0 := by
      ext i; fin_cases i <;> simp [p, e₁, sectionPoint, meridianPoint]
    have hp0 : p 0 = sectionPoint w 0 := by
      ext i; fin_cases i <;> simp [p, sectionPoint]
    rwa [hp1, hp0] at hFinal
  constructor
  · have hW00 : (W₀ 0) 0 = 0 := by
      have h0 : rotateCartesian Real.pi (0 : Cartesian) = 0 := by
        ext i; fin_cases i <;> simp [rotateCartesian]
      rw [h0] at hRotPi
      have hCoord := congrArg (fun v : Cartesian => v 0) hRotPi
      simp only [rotateCartesian, Real.cos_pi, Real.sin_pi, PiLp.toLp_apply,
        Matrix.cons_val_zero, neg_one_mul, zero_mul, sub_zero] at hCoord
      linarith only [hCoord]
    have hSeg0 := hSegMVT 0 (by simp)
    have hSp0 : sectionPoint (0 : Transverse) 0 = 0 := by
      ext i; fin_cases i <;> simp [sectionPoint]
    have hSp1 : ‖sectionPoint (!₂[1, 0] - (0 : Transverse)) 0‖ = 1 := by
      rw [sub_zero, norm_sectionPoint_zero]
      have hSq : ‖(!₂[1, 0] : Transverse)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [Fin.sum_univ_two]
      exact (sq_eq_one_iff.mp hSq).resolve_right (by linarith only [norm_nonneg (!₂[1, 0] : Transverse)])
    rw [hSp0, hSp1, mul_one] at hSeg0
    calc
      |(W₀ (meridianPoint 1 0)) 0|
        = |(W₀ (meridianPoint 1 0) - W₀ 0) 0| := by simp [hW00]
      _ ≤ ‖W₀ (meridianPoint 1 0) - W₀ 0‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (W₀ (meridianPoint 1 0) - W₀ 0) (0 : Fin 3)
      _ ≤ BW := hSeg0
  · intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hSegW := hSegMVT w hw
    have hNorm : ‖sectionPoint (!₂[1, 0] - w) 0‖ ≤ 2 := by
      rw [norm_sectionPoint_zero]
      have he₁ : ‖(!₂[1, 0] : Transverse)‖ = 1 := by
        have hSq : ‖(!₂[1, 0] : Transverse)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq]; simp [Fin.sum_univ_two]
        exact (sq_eq_one_iff.mp hSq).resolve_right
          (by linarith only [norm_nonneg (!₂[1, 0] : Transverse)])
      calc
        ‖(!₂[1, 0] : Transverse) - w‖ ≤ ‖(!₂[1, 0] : Transverse)‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by linarith only [he₁, hw]
        _ = 2 := by norm_num
    exact hSegW.trans (by nlinarith [mul_le_mul_of_nonneg_left hNorm hBW0])

/-- Bundled per-patch elliptic data on `unitSlab h₀ (1 / 2)` for a fixed slice window. -/
private structure PatchData (b : ℝ → ℝ) (d : Cartesian → Cartesian)
    (m : ℕ) (σ Lb₀ E₅ c₀ : ℝ) (hR₀ : 0 < b c₀) : Type where
  Wr : Cartesian → Cartesian
  BW : ℝ
  J_W : ClosedPatchJets (unitSlab (fun z => b (c₀ + b c₀ * z) / b c₀) (1 / 2)) Wr m
  M_W : ℕ → ℝ
  H_W : ℝ
  hJB : J_W.HolderBound σ M_W H_W
  hSum : ∑ i ∈ Finset.Ico 1 (m + 1), M_W i + H_W ≤ BW
  hBW_le : BW ≤ E₅
  hJWEq : Set.EqOn J_W.value (fun y => d (dilation (!₂[0, 0, c₀] : Cartesian) (b c₀) hR₀.ne' y))
    (closure (unitSlab (fun z => b (c₀ + b c₀ * z) / b c₀) (1 / 2)))
  hW₀Cont : ContinuousOn (fun y => d (dilation (!₂[0, 0, c₀] : Cartesian) (b c₀) hR₀.ne' y))
    (closure (unitSlab (fun z => b (c₀ + b c₀ * z) / b c₀) (1 / 2)))
  hh₀Smooth : ContDiffOn ℝ (m + 1) (fun z => b (c₀ + b c₀ * z) / b c₀) (Ioo (-3 / 2 : ℝ) (3 / 2))
  hh₀JetBd : ∀ z ∈ Icc (-1 : ℝ) 1, ∀ j ≤ m + 1,
    |iteratedDeriv j (fun t => b (c₀ + b c₀ * t) / b c₀) z| ≤ (2 : ℝ) ^ (m + 1) * Lb₀
  hh₀Pos : ∀ z ∈ Ioo (-1 / 2 : ℝ) (1 / 2), 0 < b (c₀ + b c₀ * z) / b c₀
  hh₀0 : b (c₀ + b c₀ * 0) / b c₀ = 1
  hRotPi : d (dilation (!₂[0, 0, c₀] : Cartesian) (b c₀) hR₀.ne' (rotateCartesian Real.pi 0)) =
    rotateCartesian Real.pi (d (dilation (!₂[0, 0, c₀] : Cartesian) (b c₀) hR₀.ne' 0))

private theorem patch_elliptic_data
    {L : ℝ} [Fact (0 < L)] {S : Slice L} {Z ρ c ε K KE M : ℝ}
    {m : ℕ} {σ Lb₀ C_E C_B1 θ E₅ : ℝ}
    {ASharp : Cartesian → Cartesian →L[ℝ] Cartesian} {pSharp : Cartesian → ℝ}
    (hm4 : 4 ≤ m) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hCB10 : 0 ≤ C_B1)
    (hM : 20 < M) (hεSmall : ε ≤ 1 / 20) (ρ_I : ℝ) (hρIBd : ρ_I ≤ M / 4 - 5)
    (hBCont : Continuous (radiusFrame (liftCircle L S.h) Z ρ))
    (hbDiff : Differentiable ℝ (radiusFrame (liftCircle L S.h) Z ρ))
    (hDeriv1 : ∀ z : ℝ, |z| ≤ M →
      |iteratedDeriv 1 (radiusFrame (liftCircle L S.h) Z ρ) z| ≤ ε ^ 1)
    (hElliptic : ∀ (h : ℝ → ℝ) (Jh : ClosedPatchJets (Ioo (-1) 1) h (max 2 m)),
      (∀ z ∈ Ioo (-1) 1, 9 / 10 ≤ h z ∧ h z ≤ 11 / 10) →
        HolderBudget Jh σ (((m : ℝ) + 5) * (2 : ℝ) ^ (m + 1) * Lb₀) →
          ∀ (W : Cartesian → Cartesian) (G : Cartesian → Tensor) (p : Cartesian → ℝ)
            (F : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (q : Cartesian → ℝ)
            (g : Cartesian → Cartesian) (BF BΦ Bq Bg : ℝ),
            SlabWeakSolution h W G p F Φ q g →
              ForceBound (unitSlab h 1) σ F BF (m - 1) →
                HolderData (unitSlab h 1) Φ (m - 1) σ BΦ →
                  HolderData (unitSlab h 1) q (m - 1) σ Bq →
                    HolderData lateralParameters (polarTraction h g) (m - 1) σ Bg →
                      ∃ Wr pr BW Bp,
                        Wr =ᵐ[volume.restrict (unitSlab h (1 / 2))] W ∧
                          pr =ᵐ[volume.restrict (unitSlab h (1 / 2))] p ∧
                            GradientHolderData (unitSlab h (1 / 2)) Wr m σ BW ∧
                              HolderData (unitSlab h (1 / 2)) pr (m - 1) σ Bp ∧
                                BW + Bp ≤ C_B1 * ((l2Norm (unitSlab h 1) fun x => strain (G x)) +
                                  BF + BΦ + Bq + Bg))
    (hWeak : AppA.Lemma03LocalMollify.WeakDerivative volume
      (rampSlab (radiusFrame (liftCircle L S.h) Z ρ) (Ioo (-(M / 4)) (M / 4)))
      (fun x => windowVelocity S.v Z ρ c x - fixedForceVelocity
        (radiusFrame (liftCircle L S.h) Z ρ 0) (S.tension / ρ)
        (localizedRadius M (radiusFrame (liftCircle L S.h) Z ρ)) x)
      (fun x => windowGradient S Z ρ x - ASharp x))
    (hdL2 : MemLp (fun x => windowVelocity S.v Z ρ c x - fixedForceVelocity
        (radiusFrame (liftCircle L S.h) Z ρ 0) (S.tension / ρ)
        (localizedRadius M (radiusFrame (liftCircle L S.h) Z ρ)) x) 2
      (volume.restrict (rampSlab (radiusFrame (liftCircle L S.h) Z ρ) (Ioo (-(M / 4)) (M / 4)))))
    (hDL2 : MemLp (fun x => windowGradient S Z ρ x - ASharp x) 2
      (volume.restrict (rampSlab (radiusFrame (liftCircle L S.h) Z ρ) (Ioo (-(M / 4)) (M / 4)))))
    (hqL2 : MemLp (fun x => windowPressure S Z ρ x - pSharp x) 2
      (volume.restrict (rampSlab (radiusFrame (liftCircle L S.h) Z ρ) (Ioo (-(M / 4)) (M / 4)))))
    (hdRot : ∀ φ : ℝ, ∀ᵐ x ∂volume.restrict (rampSlab (radiusFrame (liftCircle L S.h) Z ρ)
        (Ioo (-(M / 4)) (M / 4))),
      (fun x => windowVelocity S.v Z ρ c x - fixedForceVelocity
        (radiusFrame (liftCircle L S.h) Z ρ 0) (S.tension / ρ)
        (localizedRadius M (radiusFrame (liftCircle L S.h) Z ρ)) x) (rotateCartesian φ x) =
        rotateCartesian φ ((fun x => windowVelocity S.v Z ρ c x - fixedForceVelocity
        (radiusFrame (liftCircle L S.h) Z ρ 0) (S.tension / ρ)
        (localizedRadius M (radiusFrame (liftCircle L S.h) Z ρ)) x) x))
    (hdSwirl : ∀ᵐ x ∂volume.restrict (rampSlab (radiusFrame (liftCircle L S.h) Z ρ)
        (Ioo (-(M / 4)) (M / 4))),
      -x.ofLp 1 * ((fun x => windowVelocity S.v Z ρ c x - fixedForceVelocity
        (radiusFrame (liftCircle L S.h) Z ρ 0) (S.tension / ρ)
        (localizedRadius M (radiusFrame (liftCircle L S.h) Z ρ)) x) x).ofLp 0 +
      x.ofLp 0 * ((fun x => windowVelocity S.v Z ρ c x - fixedForceVelocity
        (radiusFrame (liftCircle L S.h) Z ρ 0) (S.tension / ρ)
        (localizedRadius M (radiusFrame (liftCircle L S.h) Z ρ)) x) x).ofLp 1 = 0)
    (hDiv : ∀ᵐ x ∂volume.restrict (rampSlab (radiusFrame (liftCircle L S.h) Z ρ)
        (Ioo (-(M / 4)) (M / 4))),
      divergenceOf ((fun x => windowGradient S Z ρ x - ASharp x) x) = 0)
    (hqRot : ∀ θA : Real.Angle,
      (fun x => (fun x => windowPressure S Z ρ x - pSharp x) ((rotation θA) x)) =ᵐ[
        volume.restrict (rampSlab (radiusFrame (liftCircle L S.h) Z ρ) (Ioo (-(M / 4)) (M / 4)))]
      (fun x => windowPressure S Z ρ x - pSharp x))
    (hEndWeak : Lemma02TubeDecay.EndSupportedWeakTraction
      (rampSlab (radiusFrame (liftCircle L S.h) Z ρ) (Ioo (-(M / 4)) (M / 4)))
      (-(M / 4)) (M / 4)
      (fun x => windowPressure S Z ρ x - pSharp x)
      (fun x => windowGradient S Z ρ x - ASharp x))
    (hStrainInt : IntegrableOn (fun x => strainDensity (windowGradient S Z ρ x - ASharp x))
      (rampSlab (radiusFrame (liftCircle L S.h) Z ρ) (Ioo (-(M / 4)) (M / 4))))
    (hStrainBd : Real.sqrt (∫ x in rampSlab (radiusFrame (liftCircle L S.h) Z ρ)
        (Ioo (-(M / 4)) (M / 4)), strainDensity (windowGradient S Z ρ x - ASharp x)) ≤
      C_E * (1 + K) * (1 + KE) * M ^ ((5 : ℝ) / 2) *
        Real.exp (-((1 / 48) * Real.log (1 / θ)) * M) * ε)
    (hE₅Eq : E₅ = C_B1 * Real.sqrt 2 * C_E * (1 + K) * (1 + KE) * M ^ ((5 : ℝ) / 2) *
      Real.exp (-((1 / 48) * Real.log (1 / θ)) * M) * ε)
    (hdContΩ : ContinuousOn (fun x => windowVelocity S.v Z ρ c x - fixedForceVelocity
      (radiusFrame (liftCircle L S.h) Z ρ 0) (S.tension / ρ)
      (localizedRadius M (radiusFrame (liftCircle L S.h) Z ρ)) x)
      (closure (rampSlab (radiusFrame (liftCircle L S.h) Z ρ) (Ioo (-(M / 4)) (M / 4)))))
    (hbPatchData : ∀ c₀ ∈ Icc (-ρ_I) ρ_I, ∀ R₀ ∈ Icc (1 / 2 : ℝ) 2,
      let h₀ : ℝ → ℝ := fun z => radiusFrame (liftCircle L S.h) Z ρ (c₀ + R₀ * z) / R₀
      ContDiffOn ℝ (↑m + 1) h₀ (Ioo (-3 / 2 : ℝ) (3 / 2)) ∧
        (∀ z ∈ Icc (-1 : ℝ) 1, ∀ j ≤ m + 1, |iteratedDeriv j h₀ z| ≤ (2 : ℝ) ^ (m + 1) * Lb₀) ∧
          ∃ Jh : ClosedPatchJets (Ioo (-1 : ℝ) 1) h₀ m,
            HolderBudget Jh σ (((m : ℝ) + 5) * (2 : ℝ) ^ (m + 1) * Lb₀))
    {c₀ : ℝ} (hc₀ : c₀ ∈ Icc (-ρ_I) ρ_I)
    (hR₀Bounds : radiusFrame (liftCircle L S.h) Z ρ c₀ ∈ Icc (1 / 2 : ℝ) 2)
    (hR₀Pos : 0 < radiusFrame (liftCircle L S.h) Z ρ c₀) :
    Nonempty (PatchData (radiusFrame (liftCircle L S.h) Z ρ)
      (fun x => windowVelocity S.v Z ρ c x - fixedForceVelocity
        (radiusFrame (liftCircle L S.h) Z ρ 0) (S.tension / ρ)
        (localizedRadius M (radiusFrame (liftCircle L S.h) Z ρ)) x)
      m σ Lb₀ E₅ c₀ hR₀Pos) := by
  let b := radiusFrame (liftCircle L S.h) Z ρ
  let u := windowVelocity S.v Z ρ c
  let bSharp := localizedRadius M b
  let uSharp := fixedForceVelocity (b 0) (S.tension / ρ) bSharp
  let d := fun x => u x - uSharp x
  let Ω := rampSlab b (Ioo (-(M / 4)) (M / 4))
  let R₀ := b c₀
  let h₀ : ℝ → ℝ := fun z => b (c₀ + R₀ * z) / R₀
  let c_vec : Cartesian := !₂[0, 0, c₀]
  let F := dilation c_vec R₀ hR₀Pos.ne'
  let W₀ : Cartesian → Cartesian := fun y => d (F y)
  let G₀ : Cartesian → Tensor := fun y => R₀ • (windowGradient S Z ρ (F y) - ASharp (F y))
  let p₀ : Cartesian → ℝ := fun y => R₀ * (windowPressure S Z ρ (F y) - pSharp (F y))
  obtain ⟨hh₀Smooth, hh₀JetBd, ⟨Jh, hJhBud⟩⟩ := hbPatchData c₀ hc₀ R₀ hR₀Bounds
  have hc₀Abs : |c₀| ≤ M / 4 - 5 := (abs_le.mpr hc₀).trans hρIBd
  have hh₀Band : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h₀ z ∧ h₀ z ≤ 11 / 10 := by
    intro z hz
    have hzAbs : |z| < 1 := abs_lt.mpr hz
    have hEndAbs : |c₀ + R₀ * z| ≤ M := by
      calc
        |c₀ + R₀ * z| ≤ |c₀| + |R₀ * z| := abs_add_le _ _
        _ ≤ (M / 4 - 5) + 2 * 1 := by
            rw [abs_mul, abs_of_pos hR₀Pos]
            nlinarith [hc₀Abs, hR₀Bounds.2, hzAbs]
        _ ≤ M := by linarith only [hM]
    have hc₀Win : |c₀| ≤ M := hc₀Abs.trans (by linarith only [hM])
    have hSlope : ∀ w ∈ Icc (-M) M, ‖deriv b w‖ ≤ ε := fun w hw => by
      rw [Real.norm_eq_abs, ← iteratedDeriv_one]
      simpa using hDeriv1 w (abs_le.mpr hw)
    have hMVT := Convex.norm_image_sub_le_of_norm_deriv_le (fun w _ => hbDiff w) hSlope
      (convex_Icc (-M) M) (abs_le.mp hc₀Win) (abs_le.mp hEndAbs)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_mul, abs_of_pos hR₀Pos] at hMVT
    have hNear1 : |h₀ z - 1| ≤ 1 / 20 := by
      have hDiffEq : h₀ z - 1 = (b (c₀ + R₀ * z) - b c₀) / R₀ := by
        dsimp only [h₀]
        rw [sub_div, div_self hR₀Pos.ne']
      rw [hDiffEq, abs_div, abs_of_pos hR₀Pos, div_le_iff₀ hR₀Pos]
      have hMulR : R₀ * |z| ≤ R₀ * 1 :=
        mul_le_mul_of_nonneg_left hzAbs.le (le_of_lt (show 0 < R₀ from hR₀Pos))
      calc
        |b (c₀ + R₀ * z) - b c₀| ≤ ε * (R₀ * |z|) := hMVT
        _ ≤ (1 / 20) * (R₀ * 1) := mul_le_mul hεSmall hMulR (by positivity) (by norm_num)
        _ = (1 / 20) * R₀ := by ring
    have hN := abs_le.mp hNear1
    exact ⟨by linarith only [hN.1], by linarith only [hN.2]⟩
  have hh₀ContAll : ∀ z ∈ Ioo (-1 : ℝ) 1, ContinuousAt h₀ z := fun z hz =>
    (hh₀Smooth.continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds ⟨by linarith only [hz.1], by linarith only [hz.2]⟩))
  have hU₁Open : IsOpen (unitSlab h₀ 1) := isOpen_unitSlab hh₀ContAll
  have hU₀Open : IsOpen (unitSlab h₀ (1 / 2)) :=
    isOpen_unitSlab fun z hz => hh₀ContAll z ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  have hU₀Meas : MeasurableSet (unitSlab h₀ (1 / 2)) := hU₀Open.measurableSet
  have hU₁Meas : MeasurableSet (unitSlab h₀ 1) := hU₁Open.measurableSet
  have hΩOpen : IsOpen Ω := by
    have hAxi : Continuous (fun x : Cartesian => x 2) :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
    have hTrans : Continuous transversePart :=
      continuous_fst.comp (continuous_periodicProjection 1)
    exact (isOpen_Ioo.preimage hAxi).inter (isOpen_lt hTrans.norm (hBCont.comp hAxi))
  have hΩMeas : MeasurableSet Ω := hΩOpen.measurableSet
  have hSlabWeak := slabWeakSolution_patch_of_quarterWindow hBCont hR₀Pos hR₀Bounds.2 hc₀Abs
    hh₀ContAll hWeak hdL2 hDL2 hqL2 hdRot hdSwirl hDiv hqRot hEndWeak
  have hmEqMax : max 2 m = m := max_eq_right (by omega)
  have hJhCast : ∃ Jh' : ClosedPatchJets (Ioo (-1 : ℝ) 1) h₀ (max 2 m),
      HolderBudget Jh' σ (((m : ℝ) + 5) * (2 : ℝ) ^ (m + 1) * Lb₀) := by
    rw [hmEqMax]
    exact ⟨Jh, hJhBud⟩
  obtain ⟨Jh', hJh'Bud⟩ := hJhCast
  have hLatOpen : IsOpen lateralParameters :=
    isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).abs continuous_const
  have hLatZero : HolderData lateralParameters (polarTraction h₀ (0 : Cartesian → Cartesian))
      (m - 1) σ 0 := by
    have hEq0 : polarTraction h₀ (0 : Cartesian → Cartesian) = 0 := by
      funext w
      simp [polarTraction, polarPullback]
    rw [hEq0]
    exact holderData_zero hLatOpen (m - 1) σ
  obtain ⟨Wr, _pr, BW, Bp, hWrAe, _hprAe, hWrGrad, _hprHolder, hBWpBd⟩ :=
    hElliptic h₀ Jh' hh₀Band hJh'Bud
      W₀ G₀ p₀ 0 0 0 0 0 0 0 0 hSlabWeak
      (forceBound_zero hU₁Open σ (m - 1))
      (holderData_zero hU₁Open (m - 1) σ)
      (holderData_zero hU₁Open (m - 1) σ)
      hLatZero
  have hSubU₁ : unitSlab h₀ 1 ⊆ normalizedDomain c_vec R₀ hR₀Pos.ne' Ω := by
    intro y hy
    change |y 2| < 1 ∧ ‖transversePart y‖ < h₀ (y 2) at hy
    have hF_coord : (F y) 0 = R₀ * y 0 ∧ (F y) 1 = R₀ * y 1 ∧ (F y) 2 = c₀ + R₀ * y 2 := by
      refine ⟨?_, ?_, ?_⟩ <;>
      · simp [F, dilation_apply, c_vec]
        try ring
    have hF_trans : ‖transversePart (F y)‖ = R₀ * ‖transversePart y‖ := by
      have hEq : transversePart (F y) = R₀ • transversePart y := by
        ext i; fin_cases i
        · exact hF_coord.1
        · exact hF_coord.2.1
      rw [hEq, norm_smul, Real.norm_of_nonneg hR₀Pos.le]
    have hy2 : -(M / 4) < (F y) 2 ∧ (F y) 2 < M / 4 := by
      rw [hF_coord.2.2]
      have hyAbs := abs_lt.mp hy.1
      have hcAbs := abs_le.mp hc₀Abs
      have hMul : |R₀ * y 2| < 2 := by
        rw [abs_mul, abs_of_pos hR₀Pos]
        nlinarith [hyAbs, hR₀Bounds.2, abs_nonneg (y 2)]
      have hMul2 := abs_lt.mp hMul
      constructor <;> linarith [hcAbs.1, hcAbs.2, hMul2.1, hMul2.2]
    have hyTr : ‖!₂[(F y) 0, (F y) 1]‖ < b ((F y) 2) := by
      change ‖transversePart (F y)‖ < b ((F y) 2)
      rw [hF_trans, hF_coord.2.2]
      exact (lt_div_iff₀' hR₀Pos).mp hy.2
    exact ⟨hy2, hyTr⟩
  have hSubU₀ : unitSlab h₀ (1 / 2) ⊆ unitSlab h₀ 1 := fun _ hy =>
    ⟨lt_trans hy.1 (by norm_num), hy.2⟩
  have hL2Bd := l2Norm_strain_dilation_le hR₀Pos hR₀Bounds.1 hU₁Meas hΩMeas hSubU₁ hStrainInt
  have hBW_le : BW ≤ E₅ := by
    have hBp0 : 0 ≤ Bp := by
      obtain ⟨_J_p, M_p, H_p, hJB_p, hSum_p⟩ := _hprHolder
      have hM0 : 0 ≤ ∑ i ∈ Finset.range ((m - 1) + 1), M_p i :=
        Finset.sum_nonneg fun i hi =>
          hJB_p.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      linarith only [hM0, hJB_p.H_nonneg, hSum_p]
    calc
      BW ≤ BW + Bp := le_add_of_nonneg_right hBp0
      _ ≤ C_B1 * (l2Norm (unitSlab h₀ 1) (fun y => strain (G₀ y)) + 0 + 0 + 0 + 0) := hBWpBd
      _ = C_B1 * l2Norm (unitSlab h₀ 1) (fun y => strain (G₀ y)) := by ring
      _ ≤ C_B1 * (Real.sqrt 2 * Real.sqrt (∫ x in Ω, strainDensity (windowGradient S Z ρ x - ASharp x))) :=
          mul_le_mul_of_nonneg_left hL2Bd hCB10
      _ ≤ C_B1 * (Real.sqrt 2 * (C_E * (1 + K) * (1 + KE) * M ^ ((5 : ℝ) / 2) *
            Real.exp (-((1 / 48) * Real.log (1 / θ)) * M) * ε)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hStrainBd (Real.sqrt_nonneg 2)) hCB10
      _ = E₅ := by linarith only [hE₅Eq]
  obtain ⟨J_W, M_W, H_W, hJB, hSum⟩ := hWrGrad
  have hMapsCl : MapsTo F (closure (unitSlab h₀ (1 / 2))) (closure Ω) := by
    have hSubIm : F '' unitSlab h₀ (1 / 2) ⊆ Ω := by
      rintro x ⟨y, hy, rfl⟩
      exact hSubU₁ (hSubU₀ hy)
    intro x hx
    have hxIm : F x ∈ closure (F '' unitSlab h₀ (1 / 2)) := by
      rw [← F.image_closure]
      exact ⟨x, hx, rfl⟩
    exact closure_mono hSubIm hxIm
  have hW₀Cont : ContinuousOn W₀ (closure (unitSlab h₀ (1 / 2))) :=
    hdContΩ.comp F.continuous.continuousOn hMapsCl
  have hJWAe : J_W.value =ᵐ[volume.restrict (unitSlab h₀ (1 / 2))] W₀ := by
    have hEqWr : Set.EqOn J_W.value Wr (unitSlab h₀ (1 / 2)) := fun y hy => J_W.value_eq hy
    filter_upwards [ae_restrict_mem hU₀Meas, hWrAe] with y hy hyEq
    rw [hEqWr hy, hyEq]
  have hJWEq : Set.EqOn J_W.value W₀ (closure (unitSlab h₀ (1 / 2))) :=
    eqOn_closure_of_ae_eq_open hU₀Open (continuousOn_closedPatchJets_value_local J_W)
      hW₀Cont hJWAe
  have hRotPi : W₀ (rotateCartesian Real.pi 0) = rotateCartesian Real.pi (W₀ 0) := by
    have hU₀Inv : ∀ y ∈ unitSlab h₀ (1 / 2), rotateCartesian Real.pi y ∈ unitSlab h₀ (1 / 2) := by
      intro y hy
      have h1 : (rotateCartesian Real.pi y) 2 = y 2 := by simp [rotateCartesian]
      have h2 : ‖transversePart (rotateCartesian Real.pi y)‖ = ‖transversePart y‖ := by
        have hEq : transversePart (rotateCartesian Real.pi y) = -transversePart y := by
          ext i; fin_cases i <;> simp [transversePart, rotateCartesian]
        rw [hEq, norm_neg]
      exact ⟨by rw [h1]; exact hy.1, by rw [h1, h2]; exact hy.2⟩
    have hContRot : ContinuousOn (fun y => W₀ (rotateCartesian Real.pi y))
        (closure (unitSlab h₀ (1 / 2))) := by
      have hContRc : Continuous (rotateCartesian Real.pi) :=
        (rotation (Real.pi : Real.Angle)).continuous
      have hMaps : MapsTo (rotateCartesian Real.pi) (closure (unitSlab h₀ (1 / 2)))
          (closure (unitSlab h₀ (1 / 2))) := by
        intro y hy
        exact closure_mono (by rintro _ ⟨x, hx, rfl⟩; exact hU₀Inv x hx)
          (image_closure_subset_closure_image hContRc ⟨y, hy, rfl⟩)
      exact hW₀Cont.comp hContRc.continuousOn hMaps
    have hContRotOut : ContinuousOn (fun y => rotateCartesian Real.pi (W₀ y))
        (closure (unitSlab h₀ (1 / 2))) :=
      (rotation (Real.pi : Real.Angle)).continuous.continuousOn.comp hW₀Cont (mapsTo_univ _ _)
    have hAeRot : (fun y => W₀ (rotateCartesian Real.pi y)) =ᵐ[
        volume.restrict (unitSlab h₀ (1 / 2))]
        fun y => rotateCartesian Real.pi (W₀ y) := by
      have hQMP : Measure.QuasiMeasurePreserving F
          (volume.restrict (normalizedDomain c_vec R₀ hR₀Pos.ne' Ω)) (volume.restrict Ω) :=
        dilation_quasiMeasurePreserving c_vec hR₀Pos hΩMeas
      have hEv := ae_restrict_of_ae_restrict_of_subset (hSubU₀.trans hSubU₁)
        (hQMP.ae_eq_comp (hdRot Real.pi))
      filter_upwards [hEv] with y hy
      have hFRot : F (rotateCartesian Real.pi y) = rotateCartesian Real.pi (F y) := by
        ext i; fin_cases i <;> simp [F, dilation_apply, c_vec, rotateCartesian]
      change d (F (rotateCartesian Real.pi y)) = rotateCartesian Real.pi (d (F y))
      rw [hFRot]
      exact hy
    have h0Mem : (0 : Cartesian) ∈ closure (unitSlab h₀ (1 / 2)) := by
      refine subset_closure ?_
      change |(0 : Cartesian) 2| < 1 / 2 ∧ ‖transversePart (0 : Cartesian)‖ < h₀ 0
      have hh₀0' : h₀ 0 = 1 := by
        dsimp only [h₀]
        rw [mul_zero, add_zero, div_self hR₀Pos.ne']
      rw [hh₀0']
      have h0Tr : transversePart (0 : Cartesian) = 0 := by
        ext i; fin_cases i <;> rfl
      rw [h0Tr, norm_zero]
      simp
    exact eqOn_closure_of_ae_eq_open hU₀Open hContRot hContRotOut hAeRot h0Mem
  refine ⟨⟨Wr, BW, J_W, M_W, H_W, hJB, hSum, hBW_le, hJWEq, hW₀Cont, hh₀Smooth, hh₀JetBd,
    ?_, ?_, hRotPi⟩⟩
  · intro z hz
    linarith only [(hh₀Band z ⟨by linarith only [hz.1], by linarith only [hz.2]⟩).1]
  · rw [mul_zero, add_zero, div_self hR₀Pos.ne']

private theorem meanDiff_holder
    {b : ℝ → ℝ} {d : Cartesian → Cartesian} {ρ_I : ℝ} {m : ℕ}
    {σ Lb₀ M E₅ E₇ D_coeff H_coeff C_md : ℝ}
    (hm4 : 4 ≤ m) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hρI : 0 < ρ_I) (hρIBd : ρ_I ≤ M / 4 - 5)
    (hLb₀ : 0 ≤ Lb₀) (hE₅0 : 0 ≤ E₅) (hE₇0 : 0 ≤ E₇) (hE₅LeE₇ : E₅ ≤ E₇) (hME₅ : M * E₅ = E₇)
    (hDpos : 1 ≤ D_coeff) (hDH : D_coeff ≤ H_coeff)
    (hDdef : D_coeff = patchDerivCoeff m (1 + (2 : ℝ) ^ (m + 1) * Lb₀))
    (hHdef : H_coeff = patchHolCoeff m (1 + (2 : ℝ) ^ (m + 1) * Lb₀))
    (hCmdDef : C_md = 16 * (2 : ℝ) ^ (m + 1) * H_coeff)
    (hbPosAll : ∀ z : ℝ, 0 < b z)
    (hbBandI : ∀ z ∈ Icc (-ρ_I) ρ_I, b z ∈ Icc (1 / 2 : ℝ) 2)
    (hMeanDiff0 : sectionMean b d 0 = 0)
    (hPatches : ∀ c₀ ∈ Icc (-ρ_I) ρ_I, ∀ hR₀Pos : 0 < b c₀,
      Nonempty (PatchData b d m σ Lb₀ E₅ c₀ hR₀Pos)) :
    (∀ z ∈ Icc (-ρ_I) ρ_I, |sectionMean b d z| ≤ (2 : ℝ) ^ m * D_coeff * E₇) ∧
      HolderNormLe (Icc (-ρ_I) ρ_I) m σ (C_md * E₇) (sectionMean b d) := by
  let m_d := sectionMean b d
  have hD0 : 0 ≤ D_coeff := by linarith only [hDpos]
  have hH0 : 0 ≤ H_coeff := by linarith only [hDpos, hDH]
  have hMdPatch : ∀ c₀ ∈ Icc (-ρ_I) ρ_I,
      ∃ g : ℝ → ℝ,
        (∀ t ∈ Ioo (-3 / 8 : ℝ) (3 / 8), g t = m_d (c₀ + b c₀ * t)) ∧
        ContDiffOn ℝ m g (Ioo (-3 / 8 : ℝ) (3 / 8)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ t ∈ Icc (-1 / 4 : ℝ) (1 / 4),
          |iteratedDeriv j g t| ≤ D_coeff * E₅) ∧
        (∀ t₁ ∈ Icc (-1 / 4 : ℝ) (1 / 4), ∀ t₂ ∈ Icc (-1 / 4 : ℝ) (1 / 4),
          |iteratedDeriv m g t₁ - iteratedDeriv m g t₂| ≤ (H_coeff * E₅) * |t₁ - t₂| ^ σ) := by
    intro c₀ hc₀
    have hR₀Bounds := hbBandI c₀ hc₀
    have hR₀Pos : 0 < b c₀ := by linarith only [hR₀Bounds.1]
    obtain ⟨pd⟩ := hPatches c₀ hc₀ hR₀Pos
    let R₀ := b c₀
    let h₀ : ℝ → ℝ := fun z => b (c₀ + R₀ * z) / R₀
    let F := dilation (!₂[0, 0, c₀] : Cartesian) R₀ hR₀Pos.ne'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hFMean := sectionMean_patch_bounds pd.J_W hσ0.le hσ1 pd.hJB pd.hh₀Smooth pd.hh₀Pos
      (by positivity : 0 ≤ (2 : ℝ) ^ (k + 1 + 1) * Lb₀) pd.hh₀JetBd
    let FMean : ℝ → ℝ := fun t =>
      Real.pi⁻¹ * ∫ w in Metric.ball (0 : Transverse) 1,
        (pd.J_W.value (sectionPoint (h₀ t • w) t)) 2
    have hEqMd (t : ℝ) (ht : t ∈ Ioo (-3 / 8 : ℝ) (3 / 8)) : FMean t = m_d (c₀ + R₀ * t) := by
      have ht12 : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2) :=
        ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
      have hzPos : 0 < b (c₀ + R₀ * t) := hbPosAll (c₀ + R₀ * t)
      change _ = sectionMean b d (c₀ + R₀ * t)
      rw [sectionMean_eq_unit_ball hzPos]
      dsimp only [FMean]
      congr 1
      refine setIntegral_congr_fun measurableSet_ball fun w hw => ?_
      rw [Metric.mem_ball, dist_zero_right] at hw
      have hInU : sectionPoint (h₀ t • w) t ∈ unitSlab h₀ (1 / 2) := by
        change |(sectionPoint (h₀ t • w) t) 2| < 1 / 2 ∧
          ‖transversePart (sectionPoint (h₀ t • w) t)‖ < h₀ ((sectionPoint (h₀ t • w) t) 2)
        have hTr : transversePart (sectionPoint (h₀ t • w) t) = h₀ t • w := by
          ext i; fin_cases i <;> simp [transversePart, sectionPoint]
        have h2 : (sectionPoint (h₀ t • w) t) 2 = t := by simp [sectionPoint]
        have hh₀tPos : 0 < h₀ t := pd.hh₀Pos t ht12
        rw [hTr, h2, norm_smul, Real.norm_of_nonneg hh₀tPos.le]
        exact ⟨abs_lt.mpr ⟨by linarith only [ht12.1], ht12.2⟩,
          (mul_lt_mul_of_pos_left hw hh₀tPos).trans_eq (mul_one _)⟩
      rw [pd.hJWEq (subset_closure hInU)]
      have hFSec : F (sectionPoint (h₀ t • w) t) =
          sectionPoint (b (c₀ + R₀ * t) • w) (c₀ + R₀ * t) := by
        ext i; fin_cases i
        · simp [F, dilation_apply, sectionPoint, h₀]; rw [← mul_assoc, mul_div_cancel₀ _ hR₀Pos.ne']
        · simp [F, dilation_apply, sectionPoint, h₀]; rw [← mul_assoc, mul_div_cancel₀ _ hR₀Pos.ne']
        · simp [F, dilation_apply, sectionPoint]; ring
      change (d (F (sectionPoint (h₀ t • w) t))) 2 = _
      rw [hFSec]
    have hSumIco : ∑ i ∈ Finset.Ico 1 (k + 1 + 1), pd.M_W i ≤ pd.BW :=
      pd.hSum.trans' (le_add_of_nonneg_right pd.hJB.H_nonneg)
    have hHolIco : pd.H_W + ∑ i ∈ Finset.Ico 1 (k + 1 + 1), pd.M_W i ≤ pd.BW := by
      linarith only [pd.hSum]
    refine ⟨FMean, hEqMd, hFMean.1, ?_, ?_⟩
    · intro j hj1 hjm t ht
      exact (hFMean.2.1 j hj1 hjm t ht).trans (by
        rw [← hDdef]
        exact mul_le_mul_of_nonneg_left (hSumIco.trans pd.hBW_le) hD0)
    · intro t₁ ht₁ t₂ ht₂
      exact (hFMean.2.2 t₁ ht₁ t₂ ht₂).trans (by
        rw [← hHdef]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hHolIco.trans pd.hBW_le) hH0)
          (Real.rpow_nonneg (abs_nonneg _) _))
  have hMd0 : ∀ z ∈ Icc (-ρ_I) ρ_I, |m_d z| ≤ (2 : ℝ) ^ m * D_coeff * E₇ := by
    have hMdDiff : ∀ c₀ ∈ Icc (-ρ_I) ρ_I, DifferentiableAt ℝ m_d c₀ ∧
        |deriv m_d c₀| ≤ 2 * D_coeff * E₅ := by
      intro c₀ hc₀
      obtain ⟨g, hgm, hgCont, hgDeriv, _⟩ := hMdPatch c₀ hc₀
      let R₀ := b c₀
      have hR₀Bounds := hbBandI c₀ hc₀
      have hR₀Pos : 0 < R₀ := by linarith only [hR₀Bounds.1]
      let ψ : ℝ → ℝ := fun z => (z - c₀) / R₀
      have hZeroMem : ψ c₀ ∈ Ioo (-3 / 8 : ℝ) (3 / 8) := by
        simp only [ψ, sub_self, zero_div]
        exact ⟨by norm_num, by norm_num⟩
      have hContF : ContDiffAt ℝ m g (ψ c₀) :=
        hgCont.contDiffAt (isOpen_Ioo.mem_nhds hZeroMem)
      have hEv : (fun z => g (ψ z)) =ᶠ[𝓝 c₀] m_d := by
        filter_upwards [(continuousAt_id.sub continuousAt_const |>.div_const R₀).preimage_mem_nhds
          (isOpen_Ioo.mem_nhds hZeroMem)] with z hz
        rw [hgm (ψ z) hz]
        dsimp only [ψ]; rw [mul_div_cancel₀ _ hR₀Pos.ne', add_sub_cancel]
      have hContAtMd : ContDiffAt ℝ 1 m_d c₀ :=
        ((hContF.of_le (by exact_mod_cast (by omega : 1 ≤ m))).comp c₀
          ((contDiffAt_id.sub contDiffAt_const).div_const R₀)).congr_of_eventuallyEq hEv.symm
      have hEv0 : g =ᶠ[𝓝 (0 : ℝ)] fun t => m_d (c₀ + R₀ * t) := by
        filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-3 / 8 : ℝ) (3 / 8))]
          with t ht
        exact hgm t ht
      have hEq1 := hEv0.iteratedDeriv_eq 1
      rw [iteratedDeriv_comp_affine_at (by simpa using hContAtMd), mul_zero, add_zero, smul_eq_mul,
        iteratedDeriv_one, iteratedDeriv_one] at hEq1
      have hG1 : |iteratedDeriv 1 g 0| ≤ D_coeff * E₅ :=
        hgDeriv 1 le_rfl (by omega) 0 ⟨by norm_num, by norm_num⟩
      have hDerivEq : deriv m_d c₀ = R₀⁻¹ * deriv g 0 := by
        rw [hEq1]; field_simp [hR₀Pos.ne']
      refine ⟨hContAtMd.differentiableAt one_ne_zero, ?_⟩
      rw [hDerivEq, abs_mul, abs_of_pos (inv_pos.mpr hR₀Pos), ← iteratedDeriv_one,
        mul_assoc (2 : ℝ) D_coeff E₅]
      have hRinv : R₀⁻¹ ≤ 2 := by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hR₀Bounds.1
      exact mul_le_mul hRinv hG1 (abs_nonneg _) (by positivity)
    intro z hz
    have h0Mem : (0 : ℝ) ∈ Icc (-ρ_I) ρ_I := ⟨neg_nonpos.mpr hρI.le, hρI.le⟩
    have hMVT := Convex.norm_image_sub_le_of_norm_deriv_le (fun w hw => (hMdDiff w hw).1)
      (fun w hw => by rw [Real.norm_eq_abs]; exact (hMdDiff w hw).2)
      (convex_Icc (-ρ_I) ρ_I) h0Mem hz
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show m_d 0 = 0 from hMeanDiff0, sub_zero, sub_zero]
      at hMVT
    have hzAbs : |z| ≤ M := (abs_le.mpr hz).trans (by linarith only [hρI, hρIBd])
    have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ m)
    calc
      |m_d z| ≤ (2 * D_coeff * E₅) * |z| := hMVT
      _ ≤ (2 * D_coeff * E₅) * M := mul_le_mul_of_nonneg_left hzAbs (mul_nonneg (mul_nonneg (by norm_num) hD0) hE₅0)
      _ = 2 * D_coeff * E₇ := by rw [← hME₅]; ring
      _ ≤ (2 : ℝ) ^ m * D_coeff * E₇ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2m hD0) hE₇0
  have hMdHolderBase := holderNormLe_of_local_patches (m := m) hρI (by omega) hσ0 hσ1
    (mul_nonneg (mul_nonneg (by positivity) hD0) hE₇0) (mul_nonneg hD0 hE₅0) (mul_nonneg hH0 hE₅0)
    hbBandI hMd0 hMdPatch
  have hMdCLe : max ((2 : ℝ) ^ m * D_coeff * E₇) (max ((2 : ℝ) ^ m * (D_coeff * E₅))
      (max ((2 : ℝ) ^ (m + 1) * (H_coeff * E₅)) (16 * (2 : ℝ) ^ m * (D_coeff * E₅)))) ≤
      C_md * E₇ := by
    have h1 : (2 : ℝ) ^ m * D_coeff * E₇ ≤ C_md * E₇ := by
      have hPow : (2 : ℝ) ^ m ≤ 16 * (2 : ℝ) ^ (m + 1) := by
        rw [pow_succ']; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
      rw [hCmdDef]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hPow hDH hD0 (by positivity)) hE₇0
    have h2 : (2 : ℝ) ^ m * (D_coeff * E₅) ≤ C_md * E₇ := by
      calc
        (2 : ℝ) ^ m * (D_coeff * E₅) ≤ (2 : ℝ) ^ m * (D_coeff * E₇) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE₅LeE₇ hD0) (by positivity)
        _ = (2 : ℝ) ^ m * D_coeff * E₇ := by ring
        _ ≤ C_md * E₇ := h1
    have h3 : (2 : ℝ) ^ (m + 1) * (H_coeff * E₅) ≤ C_md * E₇ := by
      have hPow : (2 : ℝ) ^ (m + 1) ≤ 16 * (2 : ℝ) ^ (m + 1) := by
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1) by positivity]
      calc
        (2 : ℝ) ^ (m + 1) * (H_coeff * E₅) ≤ (2 : ℝ) ^ (m + 1) * (H_coeff * E₇) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE₅LeE₇ hH0) (by positivity)
        _ ≤ (16 * (2 : ℝ) ^ (m + 1)) * (H_coeff * E₇) :=
            mul_le_mul_of_nonneg_right hPow (mul_nonneg hH0 hE₇0)
        _ = C_md * E₇ := by rw [hCmdDef]; ring
    have h4 : 16 * (2 : ℝ) ^ m * (D_coeff * E₅) ≤ C_md * E₇ := by
      have hPow : 16 * (2 : ℝ) ^ m ≤ 16 * (2 : ℝ) ^ (m + 1) := by
        rw [pow_succ']; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
      calc
        16 * (2 : ℝ) ^ m * (D_coeff * E₅) ≤ 16 * (2 : ℝ) ^ m * (D_coeff * E₇) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE₅LeE₇ hD0) (by positivity)
        _ ≤ (16 * (2 : ℝ) ^ (m + 1)) * (H_coeff * E₇) :=
            mul_le_mul hPow (mul_le_mul_of_nonneg_right hDH hE₇0)
              (mul_nonneg hD0 hE₇0) (by positivity)
        _ = C_md * E₇ := by rw [hCmdDef]; ring
    exact max_le h1 (max_le h2 (max_le h3 h4))
  exact ⟨hMd0, holderNormLe_mono hMdCLe hMdHolderBase⟩

private theorem wallValues_holder
    {b : ℝ → ℝ} {d : Cartesian → Cartesian} {ρ_I : ℝ} {m : ℕ}
    {σ Lb₀ E₅ E₇ D_coeff H_coeff C_md : ℝ}
    (hm4 : 4 ≤ m) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hρI : 0 < ρ_I)
    (hLb₀ : 0 ≤ Lb₀) (hE₅0 : 0 ≤ E₅) (hE₇0 : 0 ≤ E₇) (hE₅LeE₇ : E₅ ≤ E₇)
    (hDpos : 1 ≤ D_coeff) (hDH : D_coeff ≤ H_coeff)
    (hDdef : D_coeff = patchDerivCoeff m (1 + (2 : ℝ) ^ (m + 1) * Lb₀))
    (hHdef : H_coeff = patchHolCoeff m (1 + (2 : ℝ) ^ (m + 1) * Lb₀))
    (hCmdDef : C_md = 16 * (2 : ℝ) ^ (m + 1) * H_coeff)
    (hbBandI : ∀ z ∈ Icc (-ρ_I) ρ_I, b z ∈ Icc (1 / 2 : ℝ) 2)
    (hMd0 : ∀ z ∈ Icc (-ρ_I) ρ_I, |sectionMean b d z| ≤ (2 : ℝ) ^ m * D_coeff * E₇)
    (hPatches : ∀ c₀ ∈ Icc (-ρ_I) ρ_I, ∀ hR₀Pos : 0 < b c₀,
      Nonempty (PatchData b d m σ Lb₀ E₅ c₀ hR₀Pos)) :
    HolderNormLe (Icc (-ρ_I) ρ_I) m σ (C_md * E₇) (fun z => (d (meridianPoint (b z) z)) 0) ∧
      HolderNormLe (Icc (-ρ_I) ρ_I) m σ (C_md * E₇) (fun z => (d (meridianPoint (b z) z)) 2) := by
  let dWall : ℝ → Cartesian := fun z => d (meridianPoint (b z) z)
  let Bγ := 1 + (2 : ℝ) ^ (m + 1) * Lb₀
  have hBγ1 : 1 ≤ Bγ := by dsimp [Bγ]; linarith [show 0 ≤ (2 : ℝ) ^ (m + 1) * Lb₀ by positivity]
  have hD0 : 0 ≤ D_coeff := by linarith only [hDpos]
  have hH0 : 0 ≤ H_coeff := by linarith only [hDpos, hDH]
  have hdWallPatch : ∀ c₀ ∈ Icc (-ρ_I) ρ_I,
      ∃ g : ℝ → Cartesian,
        (∀ t ∈ Ioo (-3 / 8 : ℝ) (3 / 8), g t = dWall (c₀ + b c₀ * t)) ∧
        ContDiffOn ℝ m g (Ioo (-3 / 8 : ℝ) (3 / 8)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ t ∈ Icc (-1 / 4 : ℝ) (1 / 4),
          ‖iteratedDeriv j g t‖ ≤ D_coeff * E₅) ∧
        (∀ t₁ ∈ Icc (-1 / 4 : ℝ) (1 / 4), ∀ t₂ ∈ Icc (-1 / 4 : ℝ) (1 / 4),
          ‖iteratedDeriv m g t₁ - iteratedDeriv m g t₂‖ ≤ (H_coeff * E₅) * |t₁ - t₂| ^ σ) := by
    intro c₀ hc₀
    have hR₀Bounds := hbBandI c₀ hc₀
    have hR₀Pos : 0 < b c₀ := by linarith only [hR₀Bounds.1]
    obtain ⟨pd⟩ := hPatches c₀ hc₀ hR₀Pos
    let R₀ := b c₀
    let h₀ : ℝ → ℝ := fun z => b (c₀ + R₀ * z) / R₀
    let F := dilation (!₂[0, 0, c₀] : Cartesian) R₀ hR₀Pos.ne'
    let γ : ℝ → ℝ → Cartesian := fun r t => meridianPoint (r * h₀ t) t
    have hγIn : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (-3 / 8 : ℝ) (3 / 8),
        γ r t ∈ unitSlab h₀ (1 / 2) := by
      intro r hr t ht
      have ht12 : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2) :=
        ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
      change |(γ r t) 2| < 1 / 2 ∧ ‖transversePart (γ r t)‖ < h₀ ((γ r t) 2)
      have hTr : transversePart (γ r t) = (r * h₀ t) • !₂[1, 0] := by
        ext i; fin_cases i <;> simp [γ, transversePart, meridianPoint]
      have h2 : (γ r t) 2 = t := by simp [γ, meridianPoint]
      have he₁ : ‖(!₂[1, 0] : Transverse)‖ = 1 := by
        have hSq : ‖(!₂[1, 0] : Transverse)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq]; simp [Fin.sum_univ_two]
        exact (sq_eq_one_iff.mp hSq).resolve_right
          (by linarith only [norm_nonneg (!₂[1, 0] : Transverse)])
      have hh₀tPos : 0 < h₀ t := pd.hh₀Pos t ht12
      rw [hTr, h2, norm_smul, Real.norm_of_nonneg (mul_nonneg hr.1.le hh₀tPos.le), he₁, mul_one]
      exact ⟨abs_lt.mpr ⟨by linarith only [ht12.1], ht12.2⟩, by nlinarith [hr.2, hh₀tPos]⟩
    have hγEnd : ∀ t ∈ Ioo (-3 / 8 : ℝ) (3 / 8), γ 1 t ∈ closure (unitSlab h₀ (1 / 2)) := by
      intro t ht
      have ht12 : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2) :=
        ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
      have hh₀tPos : 0 < h₀ t := pd.hh₀Pos t ht12
      rw [Metric.mem_closure_iff]
      intro ε hε
      let r := max (1 / 2 : ℝ) (1 - ε / (2 * (h₀ t + 1)))
      have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hr1 : r < 1 := max_lt (by norm_num) (by
        have : 0 < ε / (2 * (h₀ t + 1)) := div_pos hε (by linarith only [hh₀tPos])
        linarith only [this])
      refine ⟨γ r t, hγIn r ⟨hr0, hr1⟩ t ht, ?_⟩
      rw [dist_eq_norm]
      have hDiff : γ 1 t - γ r t = ((1 - r) * h₀ t) • !₂[1, 0, 0] := by
        ext i; fin_cases i <;> (simp [γ, meridianPoint]; try ring)
      have he₁ : ‖(!₂[1, 0, 0] : Cartesian)‖ = 1 := by
        have hSq : ‖(!₂[1, 0, 0] : Cartesian)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq]; simp [Fin.sum_univ_three]
        exact (sq_eq_one_iff.mp hSq).resolve_right
          (by linarith only [norm_nonneg (!₂[1, 0, 0] : Cartesian)])
      rw [hDiff, norm_smul, Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hr1.le)
        hh₀tPos.le), he₁, mul_one]
      have h1mr : 1 - r ≤ ε / (2 * (h₀ t + 1)) := by
        have : 1 - ε / (2 * (h₀ t + 1)) ≤ r := le_max_right _ _
        linarith only [this]
      have hBd : (1 - r) * h₀ t ≤ (ε / (2 * (h₀ t + 1))) * h₀ t :=
        mul_le_mul_of_nonneg_right h1mr hh₀tPos.le
      have hStrict : (ε / (2 * (h₀ t + 1))) * h₀ t < ε := by
        calc
          (ε / (2 * (h₀ t + 1))) * h₀ t = ε * (h₀ t / (2 * (h₀ t + 1))) := by ring
          _ < ε * 1 := mul_lt_mul_of_pos_left
              ((div_lt_one (by linarith only [hh₀tPos])).mpr (by linarith only [hh₀tPos])) hε
          _ = ε := mul_one ε
      exact hBd.trans_lt hStrict
    have hh₀Sub : Ioo (-3 / 8 : ℝ) (3 / 8) ⊆ Ioo (-3 / 2 : ℝ) (3 / 2) := fun _ ht =>
      ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    have hh₀SmoothSub : ContDiffOn ℝ (m + 1) h₀ (Ioo (-3 / 8 : ℝ) (3 / 8)) :=
      pd.hh₀Smooth.mono hh₀Sub
    have hγCont : ContinuousOn (fun p : ℝ × ℝ => γ p.1 p.2)
        (Ioc (0 : ℝ) 1 ×ˢ Ioo (-3 / 8 : ℝ) (3 / 8)) := by
      have hEq : (fun p : ℝ × ℝ => γ p.1 p.2) =
          fun p => (p.1 * h₀ p.2) • !₂[1, 0, 0] + p.2 • !₂[0, 0, 1] := by
        ext p i; fin_cases i <;> simp [γ, meridianPoint]
      rw [hEq]
      refine ((continuous_fst.continuousOn.mul
        (hh₀SmoothSub.continuousOn.comp continuous_snd.continuousOn fun _ hp => hp.2)).smul
          continuousOn_const).add (continuous_snd.continuousOn.smul continuousOn_const)
    have hγSmoothR : ∀ r ∈ Ioo (0 : ℝ) 1, ContDiffOn ℝ 1 (γ r) (Ioo (-3 / 8 : ℝ) (3 / 8)) := by
      intro r _
      have hEq : γ r = fun t => (r * h₀ t) • !₂[1, 0, 0] + t • !₂[0, 0, 1] := by
        ext t i; fin_cases i <;> simp [γ, meridianPoint]
      rw [hEq]
      exact (((contDiffOn_const.mul (hh₀SmoothSub.of_le (by simp))).smul
        contDiffOn_const).add (contDiffOn_id.smul contDiffOn_const))
    have hγSmooth1 : ContDiffOn ℝ (m + 1) (γ 1) (Ioo (-3 / 8 : ℝ) (3 / 8)) := by
      have hEq : γ 1 = fun t => (h₀ t) • !₂[1, 0, 0] + t • !₂[0, 0, 1] := by
        ext t i; fin_cases i <;> simp [γ, meridianPoint]
      rw [hEq]
      exact ((hh₀SmoothSub.smul contDiffOn_const).add (contDiffOn_id.smul contDiffOn_const))
    have hγDeriv : ContinuousOn (fun p : ℝ × ℝ => deriv (γ p.1) p.2)
        (Ioc (0 : ℝ) 1 ×ˢ Ioo (-3 / 8 : ℝ) (3 / 8)) := by
      have hDerivEq : ∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ Ioo (-3 / 8 : ℝ) (3 / 8),
          deriv (γ p.1) p.2 = (p.1 * deriv h₀ p.2) • !₂[1, 0, 0] + !₂[0, 0, 1] := by
        intro ⟨r, t⟩ ⟨_, ht⟩
        have hh₀At : DifferentiableAt ℝ h₀ t :=
          (hh₀SmoothSub.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
        have hHasD : HasDerivAt (γ r) ((r * deriv h₀ t) • !₂[1, 0, 0] + !₂[0, 0, 1]) t := by
          have hEq : γ r = fun s => (r * h₀ s) • !₂[1, 0, 0] + s • !₂[0, 0, 1] := by
            ext s i; fin_cases i <;> simp [γ, meridianPoint]
          rw [hEq]
          exact (((hh₀At.hasDerivAt.const_mul r).smul_const (!₂[1, 0, 0] : Cartesian)).add
            (by simpa only [one_smul] using (hasDerivAt_id' t).smul_const (!₂[0, 0, 1] : Cartesian)))
        exact hHasD.deriv
      have hDerivHCont : ContinuousOn (deriv h₀) (Ioo (-3 / 8 : ℝ) (3 / 8)) := by
        intro t ht
        exact (contDiffAt_deriv (n := 0) ((hh₀SmoothSub.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le
          (by exact_mod_cast (by omega : 1 ≤ m + 1)))).continuousAt.continuousWithinAt
      have hContForm : ContinuousOn
          (fun p : ℝ × ℝ => (p.1 * deriv h₀ p.2) • (!₂[1, 0, 0] : Cartesian) + !₂[0, 0, 1])
          (Ioc (0 : ℝ) 1 ×ˢ Ioo (-3 / 8 : ℝ) (3 / 8)) :=
        ((continuous_fst.continuousOn.mul
          (hDerivHCont.comp continuous_snd.continuousOn fun _ hp => hp.2)).smul
            continuousOn_const).add continuousOn_const
      exact hContForm.congr (fun p hp => hDerivEq p hp)
    have hBγBd : ∀ j : ℕ, 1 ≤ j → j ≤ m + 1 → ∀ t ∈ Icc (-1 / 4 : ℝ) (1 / 4),
        ‖iteratedDeriv j (γ 1) t‖ ≤ Bγ := by
      intro j hj1 hjm t ht
      have htIoo : t ∈ Ioo (-3 / 8 : ℝ) (3 / 8) :=
        ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
      have htIcc1 : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
      have hh₀At : ContDiffAt ℝ (m + 1) h₀ t := hh₀SmoothSub.contDiffAt (isOpen_Ioo.mem_nhds htIoo)
      have hEqNhd : γ 1 =ᶠ[𝓝 t] fun s => h₀ s • !₂[1, 0, 0] + s • !₂[0, 0, 1] := by
        filter_upwards with s
        ext i; fin_cases i <;> simp [γ, meridianPoint]
      have he₁ : ‖(!₂[1, 0, 0] : Cartesian)‖ = 1 := by
        have hSq : ‖(!₂[1, 0, 0] : Cartesian)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq]; simp [Fin.sum_univ_three]
        exact (sq_eq_one_iff.mp hSq).resolve_right
          (by linarith only [norm_nonneg (!₂[1, 0, 0] : Cartesian)])
      have he₃ : ‖(!₂[0, 0, 1] : Cartesian)‖ = 1 := by
        have hSq : ‖(!₂[0, 0, 1] : Cartesian)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq]; simp [Fin.sum_univ_three]
        exact (sq_eq_one_iff.mp hSq).resolve_right
          (by linarith only [norm_nonneg (!₂[0, 0, 1] : Cartesian)])
      have hH0SmulAt : ContDiffAt ℝ j (fun s => h₀ s • (!₂[1, 0, 0] : Cartesian)) t :=
        (hh₀At.of_le (by exact_mod_cast hjm)).smul contDiffAt_const
      have hIdSmulAt : ContDiffAt ℝ j (fun s : ℝ => s • (!₂[0, 0, 1] : Cartesian)) t :=
        contDiffAt_id.smul contDiffAt_const
      rw [hEqNhd.iteratedDeriv_eq j,
        show (fun s => h₀ s • (!₂[1, 0, 0] : Cartesian) + s • (!₂[0, 0, 1] : Cartesian)) =
          (fun s => h₀ s • (!₂[1, 0, 0] : Cartesian)) + (fun s => s • (!₂[0, 0, 1] : Cartesian))
          from rfl,
        iteratedDeriv_add hH0SmulAt hIdSmulAt]
      have hD1 : iteratedDeriv j (fun s => h₀ s • (!₂[1, 0, 0] : Cartesian)) t =
          iteratedDeriv j h₀ t • !₂[1, 0, 0] := by
        let L : ℝ →L[ℝ] Cartesian := (ContinuousLinearMap.id ℝ ℝ).smulRight (!₂[1, 0, 0] : Cartesian)
        have hL : (fun s => h₀ s • (!₂[1, 0, 0] : Cartesian)) = fun s => L (h₀ s) := by
          ext s; simp [L]
        rw [hL]
        have hCLM : ∀ n : ℕ, ∀ f : ℝ → ℝ, ContDiffAt ℝ n f t →
            iteratedDeriv n (fun s => L (f s)) t = L (iteratedDeriv n f t) := by
          intro n
          induction n with
          | zero => intro f _; simp
          | succ n ih =>
              intro f hf
              have hNhd : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 1 f s :=
                (hf.of_le (by simp)).eventually (by simp)
              have hEqD : deriv (fun s => L (f s)) =ᶠ[𝓝 t] fun s => L (deriv f s) := by
                filter_upwards [hNhd] with s hs
                exact (L.hasFDerivAt.comp_hasDerivAt s (hs.differentiableAt (by simp)).hasDerivAt).deriv
              rw [iteratedDeriv_succ', hEqD.iteratedDeriv_eq n, ih (deriv f) (contDiffAt_deriv hf),
                iteratedDeriv_succ']
        rw [hCLM j h₀ (hh₀At.of_le (by exact_mod_cast hjm))]
        simp [L]
      have hD2Norm : ‖iteratedDeriv j (fun s : ℝ => s • (!₂[0, 0, 1] : Cartesian)) t‖ ≤ 1 := by
        cases j with
        | zero => omega
        | succ j' =>
            cases j' with
            | zero =>
                have hHas : HasDerivAt (fun s : ℝ => s • (!₂[0, 0, 1] : Cartesian))
                    (!₂[0, 0, 1] : Cartesian) t := by
                  simpa only [one_smul] using
                    (hasDerivAt_id' t).smul_const (!₂[0, 0, 1] : Cartesian)
                rw [iteratedDeriv_one, hHas.deriv, he₃]
            | succ j'' =>
                have hEqId : deriv (fun s : ℝ => s • (!₂[0, 0, 1] : Cartesian)) =
                    fun _ => (!₂[0, 0, 1] : Cartesian) := by
                  funext s
                  have hHas : HasDerivAt (fun s' : ℝ => s' • (!₂[0, 0, 1] : Cartesian))
                      (!₂[0, 0, 1] : Cartesian) s := by
                    simpa only [one_smul] using
                      (hasDerivAt_id' s).smul_const (!₂[0, 0, 1] : Cartesian)
                  exact hHas.deriv
                rw [iteratedDeriv_succ', hEqId]
                have hZero : iteratedDeriv (j'' + 1) (fun _ : ℝ => (!₂[0, 0, 1] : Cartesian)) t = 0 := by
                  rw [iteratedDeriv_succ', deriv_const']
                  change iteratedDeriv j'' (0 : ℝ → Cartesian) t = 0
                  rw [iteratedDeriv_const_zero]
                rw [hZero, norm_zero]
                norm_num
      rw [hD1]
      have hH0Norm : ‖iteratedDeriv j h₀ t • (!₂[1, 0, 0] : Cartesian)‖ ≤ (2 : ℝ) ^ (m + 1) * Lb₀ := by
        rw [norm_smul, Real.norm_eq_abs, he₁, mul_one]
        exact pd.hh₀JetBd t htIcc1 j hjm
      exact (norm_add_le _ _).trans (by dsimp [Bγ]; linarith only [hH0Norm, hD2Norm])
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hCurve := patchCurve_deriv_bounds pd.J_W (by norm_num : (-3 / 8 : ℝ) < 3 / 8)
      (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4)
      (fun _ ht => ⟨by linarith only [ht.1], by linarith only [ht.2]⟩)
      (by norm_num) hσ0.le hσ1 pd.hJB hγIn hγEnd hγCont hγSmoothR hγSmooth1 hγDeriv hBγ1 hBγBd
    let gVec : ℝ → Cartesian := fun t => pd.J_W.value (γ 1 t)
    have hEqDWall (t : ℝ) (ht : t ∈ Ioo (-3 / 8 : ℝ) (3 / 8)) : gVec t = dWall (c₀ + R₀ * t) := by
      dsimp only [gVec]
      rw [pd.hJWEq (hγEnd t ht)]
      have hFMer : F (γ 1 t) = meridianPoint (b (c₀ + R₀ * t)) (c₀ + R₀ * t) := by
        ext i; fin_cases i
        · simp [F, dilation_apply, γ, meridianPoint, h₀]; rw [mul_div_cancel₀ _ hR₀Pos.ne']
        · simp [F, dilation_apply, γ, meridianPoint]
        · simp [F, dilation_apply, γ, meridianPoint]; ring
      change d (F (γ 1 t)) = d (meridianPoint (b (c₀ + R₀ * t)) (c₀ + R₀ * t))
      rw [hFMer]
    have hSumIco : ∑ i ∈ Finset.Ico 1 (k + 1 + 1), pd.M_W i ≤ pd.BW :=
      pd.hSum.trans' (le_add_of_nonneg_right pd.hJB.H_nonneg)
    have hHolIco : pd.H_W + ∑ i ∈ Finset.Ico 1 (k + 1 + 1), pd.M_W i ≤ pd.BW := by
      linarith only [pd.hSum]
    refine ⟨gVec, hEqDWall, hCurve.1, ?_, ?_⟩
    · intro j hj1 hjm t ht
      exact (hCurve.2.1 j hj1 hjm t ht).trans (by
        rw [← hDdef]
        exact mul_le_mul_of_nonneg_left (hSumIco.trans pd.hBW_le) hD0)
    · intro t₁ ht₁ t₂ ht₂
      exact (hCurve.2.2 t₁ ht₁ t₂ ht₂).trans (by
        rw [← hHdef]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hHolIco.trans pd.hBW_le) hH0)
          (Real.rpow_nonneg (abs_nonneg _) _))
  have hdZeroBounds : ∀ z ∈ Icc (-ρ_I) ρ_I,
      |(dWall z) 0| ≤ E₇ ∧ |(dWall z) 2| ≤ ((2 : ℝ) ^ m * D_coeff + 2) * E₇ := by
    intro z hz
    have hR₀Bounds := hbBandI z hz
    have hR₀Pos : 0 < b z := by linarith only [hR₀Bounds.1]
    obtain ⟨pd⟩ := hPatches z hz hR₀Pos
    let R₀ := b z
    let h₀ : ℝ → ℝ := fun t => b (z + R₀ * t) / R₀
    let F := dilation (!₂[0, 0, z] : Cartesian) R₀ hR₀Pos.ne'
    let W₀ : Cartesian → Cartesian := fun y => d (F y)
    have hBW0 : 0 ≤ pd.BW := by
      have hM : 0 ≤ ∑ i ∈ Finset.Ico 1 (m + 1), pd.M_W i :=
        Finset.sum_nonneg fun i hi => pd.hJB.M_nonneg i (by rw [Finset.mem_Ico] at hi; omega)
      linarith only [hM, pd.hJB.H_nonneg, pd.hSum]
    have hMW1 : pd.M_W 1 ≤ pd.BW := by
      have hMem : (1 : ℕ) ∈ Finset.Ico 1 (m + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      have hSing := Finset.single_le_sum (f := pd.M_W)
        (fun i hi => pd.hJB.M_nonneg i (by rw [Finset.mem_Ico] at hi; omega)) hMem
      linarith only [hSing, pd.hJB.H_nonneg, pd.hSum]
    have hWall := wall_values_zero_order hm4 hBW0 pd.hh₀0
      (fun t ht => (pd.hh₀Smooth.continuousOn.continuousAt
        (isOpen_Ioo.mem_nhds ⟨by linarith only [ht.1], by linarith only [ht.2]⟩)))
      pd.J_W pd.hJB hMW1 pd.hJWEq pd.hW₀Cont pd.hRotPi
    have hFMer : F (meridianPoint 1 0) = meridianPoint (b z) z := by
      ext i; fin_cases i <;> simp [F, dilation_apply, meridianPoint, R₀]
    have hdWallEq : dWall z = W₀ (meridianPoint 1 0) := by
      change d (meridianPoint (b z) z) = d (F (meridianPoint 1 0))
      rw [hFMer]
    have hdrBd : |(dWall z) 0| ≤ E₇ := by
      rw [hdWallEq]
      exact hWall.1.trans (pd.hBW_le.trans hE₅LeE₇)
    have hdzDiff : |(dWall z) 2 - sectionMean b d z| ≤ 2 * pd.BW := by
      have hMdForm : sectionMean b d z = Real.pi⁻¹ * ∫ w in Metric.ball (0 : Transverse) 1,
          (W₀ (sectionPoint w 0)) 2 := by
        rw [sectionMean_eq_unit_ball hR₀Pos]
        congr 1
        refine setIntegral_congr_fun measurableSet_ball fun w _ => ?_
        have hFSec : F (sectionPoint w 0) = sectionPoint (R₀ • w) z := by
          ext i; fin_cases i
          · simp [F, dilation_apply, sectionPoint]
          · simp [F, dilation_apply, sectionPoint]
          · simp [F, dilation_apply, sectionPoint]
        change (d (sectionPoint (R₀ • w) z)) 2 = (d (F (sectionPoint w 0))) 2
        rw [hFSec]
      have hVolBall : volume.real (Metric.ball (0 : Transverse) 1) = Real.pi := by
        rw [Measure.real_def, EuclideanSpace.volume_ball (Fin 2) (0 : Transverse) 1]
        simp only [Fintype.card_fin, Nat.cast_ofNat, ENNReal.ofReal_one, one_pow, one_mul]
        rw [show (2 : ℝ) / 2 + 1 = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 1,
          Nat.factorial_one, Nat.cast_one, div_one, Real.sq_sqrt Real.pi_pos.le,
          ENNReal.toReal_ofReal Real.pi_pos.le]
      have hConstInt : (∫ _ in Metric.ball (0 : Transverse) 1, (dWall z) 2) =
          Real.pi * (dWall z) 2 := by
        rw [setIntegral_const, hVolBall, smul_eq_mul]
      have hSubEq : (dWall z) 2 - sectionMean b d z =
          Real.pi⁻¹ * ∫ w in Metric.ball (0 : Transverse) 1,
            ((dWall z) 2 - (W₀ (sectionPoint w 0)) 2) := by
        have hInt1 : IntegrableOn (fun _ : Transverse => (dWall z) 2)
            (Metric.ball (0 : Transverse) 1) :=
          integrableOn_const (hs := Metric.isBounded_ball.measure_lt_top.ne)
        have hInt2 : IntegrableOn (fun w : Transverse => (W₀ (sectionPoint w 0)) 2)
            (Metric.ball (0 : Transverse) 1) := by
          have hMaps : MapsTo (fun w : Transverse => sectionPoint w 0)
              (Metric.closedBall (0 : Transverse) 1) (closure (unitSlab h₀ (1 / 2))) := by
            intro w hw
            rw [Metric.mem_closedBall, dist_zero_right] at hw
            have hMem : sectionPoint ((1 : ℝ) • w) 0 ∈ closure (unitSlab h₀ (1 / 2)) := by
              rw [Metric.mem_closure_iff]
              intro ε hε
              let δ := min (1 / 2 : ℝ) (ε / 2)
              have hδ0 : 0 < δ := lt_min (by norm_num) (half_pos hε)
              have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
              refine ⟨sectionPoint ((1 - δ) • w) 0, ?_, ?_⟩
              · change |(sectionPoint ((1 - δ) • w) 0) 2| < 1 / 2 ∧
                  ‖transversePart (sectionPoint ((1 - δ) • w) 0)‖ < h₀ _
                have h2 : (sectionPoint ((1 - δ) • w) 0) 2 = 0 := by simp [sectionPoint]
                have hTr : transversePart (sectionPoint ((1 - δ) • w) 0) = (1 - δ) • w := by
                  ext i; fin_cases i <;> simp [transversePart, sectionPoint]
                have hh₀0' : h₀ 0 = 1 := pd.hh₀0
                rw [h2, hh₀0', hTr, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hδ1.le)]
                exact ⟨by norm_num, by nlinarith [hw, hδ0]⟩
              · rw [dist_eq_norm, sectionPoint_sub, norm_sectionPoint_zero]
                have hDiff : (1 : ℝ) • w - (1 - δ) • w = δ • w := by module
                rw [hDiff, norm_smul, Real.norm_of_nonneg hδ0.le]
                have : δ * ‖w‖ ≤ (ε / 2) * 1 := mul_le_mul (min_le_right _ _) hw
                  (norm_nonneg _) (by positivity)
                linarith only [this, hε]
            simpa only [one_smul] using hMem
          have hContW2 : ContinuousOn (fun w : Transverse => (W₀ (sectionPoint w 0)) 2)
              (Metric.closedBall (0 : Transverse) 1) :=
            (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp_continuousOn
              (pd.hW₀Cont.comp (continuous_sectionPoint.comp
                (continuous_id.prodMk continuous_const)).continuousOn hMaps)
          exact (hContW2.integrableOn_compact (isCompact_closedBall (0 : Transverse) 1)).mono_set
            Metric.ball_subset_closedBall
        rw [integral_sub hInt1 hInt2, hConstInt, hMdForm]
        field_simp [Real.pi_pos.ne']
      rw [hSubEq, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
      have hPtNorm : ∀ w ∈ Metric.ball (0 : Transverse) 1,
          ‖(dWall z) 2 - (W₀ (sectionPoint w 0)) 2‖ ≤ 2 * pd.BW := by
        intro w hw
        rw [Real.norm_eq_abs, hdWallEq]
        calc
          |(W₀ (meridianPoint 1 0)) 2 - (W₀ (sectionPoint w 0)) 2|
            = |(W₀ (meridianPoint 1 0) - W₀ (sectionPoint w 0)) 2| := by simp
          _ ≤ ‖W₀ (meridianPoint 1 0) - W₀ (sectionPoint w 0)‖ := by
              simpa [Real.norm_eq_abs] using
                PiLp.norm_apply_le (W₀ (meridianPoint 1 0) - W₀ (sectionPoint w 0)) (2 : Fin 3)
          _ ≤ 2 * pd.BW := hWall.2 w hw
      have hIntNorm := norm_setIntegral_le_of_norm_le_const
        ((Metric.isBounded_ball (x := (0 : Transverse)) (r := 1)).measure_lt_top (μ := volume))
        hPtNorm
      rw [Real.norm_eq_abs, hVolBall] at hIntNorm
      calc
        Real.pi⁻¹ * |∫ w in Metric.ball (0 : Transverse) 1,
            ((dWall z) 2 - (W₀ (sectionPoint w 0)) 2)|
          ≤ Real.pi⁻¹ * (2 * pd.BW * Real.pi) :=
              mul_le_mul_of_nonneg_left hIntNorm (inv_nonneg.mpr Real.pi_pos.le)
        _ = 2 * pd.BW := by field_simp [Real.pi_pos.ne']
    refine ⟨hdrBd, ?_⟩
    calc
      |(dWall z) 2| ≤ |(dWall z) 2 - sectionMean b d z| + |sectionMean b d z| := by
          simpa only [sub_add_cancel] using abs_add_le ((dWall z) 2 - sectionMean b d z)
            (sectionMean b d z)
      _ ≤ 2 * pd.BW + (2 : ℝ) ^ m * D_coeff * E₇ := add_le_add hdzDiff (hMd0 z hz)
      _ ≤ 2 * E₇ + (2 : ℝ) ^ m * D_coeff * E₇ :=
          add_le_add (mul_le_mul_of_nonneg_left (pd.hBW_le.trans hE₅LeE₇)
            (by norm_num : (0 : ℝ) ≤ 2)) le_rfl
      _ = ((2 : ℝ) ^ m * D_coeff + 2) * E₇ := by ring
  have hdProjHolder (idx : Fin 3) (Q₀ : ℝ) (hQ₀ : 0 ≤ Q₀)
      (hBd0 : ∀ z ∈ Icc (-ρ_I) ρ_I, |(dWall z) idx| ≤ Q₀)
      (hQ₀Le : Q₀ ≤ C_md * E₇) :
      HolderNormLe (Icc (-ρ_I) ρ_I) m σ (C_md * E₇) (fun z => (dWall z) idx) := by
    let proj : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) idx
    have hProjNorm : ‖proj‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa [proj, Real.norm_eq_abs] using PiLp.norm_apply_le v idx
    have hClm : ∀ (n : ℕ) (t : ℝ) (f : ℝ → Cartesian), ContDiffAt ℝ n f t →
        iteratedDeriv n (fun s => proj (f s)) t = proj (iteratedDeriv n f t) := by
      intro n t
      induction n with
      | zero => intro f _; simp
      | succ n ih =>
          intro f hf
          have hNhd : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 1 f s :=
            (hf.of_le (by simp)).eventually (by simp)
          have hEqD : deriv (fun s => proj (f s)) =ᶠ[𝓝 t] fun s => proj (deriv f s) := by
            filter_upwards [hNhd] with s hs
            exact (proj.hasFDerivAt.comp_hasDerivAt s (hs.differentiableAt (by simp)).hasDerivAt).deriv
          rw [iteratedDeriv_succ', hEqD.iteratedDeriv_eq n, ih (deriv f) (contDiffAt_deriv hf),
            iteratedDeriv_succ']
    have hBase := holderNormLe_of_local_patches (m := m) hρI (by omega) hσ0 hσ1 hQ₀
      (mul_nonneg hD0 hE₅0) (mul_nonneg hH0 hE₅0) hbBandI hBd0
      (fun c₀ hc₀ => by
        obtain ⟨gVec, hgEq, hgCont, hgDeriv, hgHol⟩ := hdWallPatch c₀ hc₀
        refine ⟨fun t => proj (gVec t), fun t ht => by simp [proj, hgEq t ht],
          proj.contDiff.comp_contDiffOn hgCont, ?_, ?_⟩
        · intro j hj1 hjm t ht
          have htIoo : t ∈ Ioo (-3 / 8 : ℝ) (3 / 8) :=
            ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
          have hAt : ContDiffAt ℝ j gVec t :=
            (hgCont.contDiffAt (isOpen_Ioo.mem_nhds htIoo)).of_le (by exact_mod_cast hjm)
          rw [hClm j t gVec hAt, ← Real.norm_eq_abs]
          exact (proj.le_opNorm _).trans
            ((mul_le_of_le_one_left (norm_nonneg _) hProjNorm).trans (hgDeriv j hj1 hjm t ht))
        · intro t₁ ht₁ t₂ ht₂
          have ht₁Ioo : t₁ ∈ Ioo (-3 / 8 : ℝ) (3 / 8) :=
            ⟨by linarith only [ht₁.1], by linarith only [ht₁.2]⟩
          have ht₂Ioo : t₂ ∈ Ioo (-3 / 8 : ℝ) (3 / 8) :=
            ⟨by linarith only [ht₂.1], by linarith only [ht₂.2]⟩
          have hAt1 := hgCont.contDiffAt (isOpen_Ioo.mem_nhds ht₁Ioo)
          have hAt2 := hgCont.contDiffAt (isOpen_Ioo.mem_nhds ht₂Ioo)
          rw [hClm m t₁ gVec hAt1, hClm m t₂ gVec hAt2, ← map_sub, ← Real.norm_eq_abs]
          exact (proj.le_opNorm _).trans
            ((mul_le_of_le_one_left (norm_nonneg _) hProjNorm).trans (hgHol t₁ ht₁ t₂ ht₂)))
    have hCLe : max Q₀ (max ((2 : ℝ) ^ m * (D_coeff * E₅))
        (max ((2 : ℝ) ^ (m + 1) * (H_coeff * E₅)) (16 * (2 : ℝ) ^ m * (D_coeff * E₅)))) ≤
        C_md * E₇ := by
      have h2 : (2 : ℝ) ^ m * (D_coeff * E₅) ≤ C_md * E₇ := by
        have hPow : (2 : ℝ) ^ m ≤ 16 * (2 : ℝ) ^ (m + 1) := by
          rw [pow_succ']; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
        calc
          (2 : ℝ) ^ m * (D_coeff * E₅) ≤ (2 : ℝ) ^ m * (D_coeff * E₇) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE₅LeE₇ hD0) (by positivity)
          _ ≤ (16 * (2 : ℝ) ^ (m + 1)) * (H_coeff * E₇) :=
              mul_le_mul hPow (mul_le_mul_of_nonneg_right hDH hE₇0) (mul_nonneg hD0 hE₇0)
                (by positivity)
          _ = C_md * E₇ := by rw [hCmdDef]; ring
      have h3 : (2 : ℝ) ^ (m + 1) * (H_coeff * E₅) ≤ C_md * E₇ := by
        have hPow : (2 : ℝ) ^ (m + 1) ≤ 16 * (2 : ℝ) ^ (m + 1) := by
          linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1) by positivity]
        calc
          (2 : ℝ) ^ (m + 1) * (H_coeff * E₅) ≤ (2 : ℝ) ^ (m + 1) * (H_coeff * E₇) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE₅LeE₇ hH0) (by positivity)
          _ ≤ (16 * (2 : ℝ) ^ (m + 1)) * (H_coeff * E₇) :=
              mul_le_mul_of_nonneg_right hPow (mul_nonneg hH0 hE₇0)
          _ = C_md * E₇ := by rw [hCmdDef]; ring
      have h4 : 16 * (2 : ℝ) ^ m * (D_coeff * E₅) ≤ C_md * E₇ := by
        have hPow : 16 * (2 : ℝ) ^ m ≤ 16 * (2 : ℝ) ^ (m + 1) := by
          rw [pow_succ']; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
        calc
          16 * (2 : ℝ) ^ m * (D_coeff * E₅) ≤ 16 * (2 : ℝ) ^ m * (D_coeff * E₇) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE₅LeE₇ hD0) (by positivity)
          _ ≤ (16 * (2 : ℝ) ^ (m + 1)) * (H_coeff * E₇) :=
              mul_le_mul hPow (mul_le_mul_of_nonneg_right hDH hE₇0) (mul_nonneg hD0 hE₇0)
                (by positivity)
          _ = C_md * E₇ := by rw [hCmdDef]; ring
      exact max_le hQ₀Le (max_le h2 (max_le h3 h4))
    exact holderNormLe_mono hCLe hBase
  refine ⟨?_, ?_⟩
  · exact hdProjHolder 0 E₇ hE₇0 (fun z hz => (hdZeroBounds z hz).1) (by
      have h1 : (1 : ℝ) ≤ C_md := by
        rw [hCmdDef]
        have hPow : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
        have hH1 : 1 ≤ H_coeff := hDpos.trans hDH
        nlinarith
      exact le_mul_of_one_le_left hE₇0 h1)
  · exact hdProjHolder 2 (((2 : ℝ) ^ m * D_coeff + 2) * E₇)
      (mul_nonneg (by positivity) hE₇0) (fun z hz => (hdZeroBounds z hz).2) (by
      have hCoeff : (2 : ℝ) ^ m * D_coeff + 2 ≤ C_md := by
        rw [hCmdDef]
        have hPow2 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := pow_succ' 2 m
        have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
          simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ m)
        nlinarith [hDpos, hDH, h2m]
      exact mul_le_mul_of_nonneg_right hCoeff hE₇0)

/-- Single-slice higher-regularity theorem (Lemma C.6, `\eqref{win:lin:rem}`) parameterized
by Appendix B.1 and Appendix C.3. -/
theorem slice_rem_of_weak (hB1 : AppB.Lemma01Statement.statement)
    (hC3 : AppC.Lemma03Statement.statement) :
    AppC.Lemma06SliceStatement.statement := by
  obtain ⟨θ, ⟨hθ0, hθ1⟩, C_E, hCE0, δ_E, hδE0, hQuarter⟩ := quarterWindow_strainEnergy_le hB1 hC3
  refine ⟨θ, hθ0, hθ1, min δ_E 1, lt_min hδE0 one_pos, ?_⟩
  intro m σ Lb hm4 hm9 hσ0
  by_cases hσ1 : σ < 1
  · let Lb₀ : ℝ := max Lb 0
    have hLb₀ : 0 ≤ Lb₀ := le_max_right Lb 0
    let K_h : ℝ := ((m : ℝ) + 5) * (2 : ℝ) ^ (m + 1) * Lb₀
    obtain ⟨C_B1, hCB10, hElliptic⟩ := hB1 m σ K_h (by omega) hσ0 hσ1
    let Bγ : ℝ := 1 + (2 : ℝ) ^ (m + 1) * Lb₀
    have hBγ1 : 1 ≤ Bγ := by dsimp [Bγ]; linarith [show 0 ≤ (2 : ℝ) ^ (m + 1) * Lb₀ by positivity]
    let H_coeff : ℝ := patchHolCoeff m Bγ
    let D_coeff : ℝ := patchDerivCoeff m Bγ
    have hDpos : 1 ≤ D_coeff := patchDerivCoeff_pos hBγ1 m
    have hDH : D_coeff ≤ H_coeff := patchDerivCoeff_le_patchHolCoeff hBγ1 m
    have hH0 : 0 ≤ H_coeff := by linarith only [hDpos, hDH]
    let C₀ : ℝ := C_B1 * Real.sqrt 2 * C_E
    let C_md : ℝ := 16 * (2 : ℝ) ^ (m + 1) * H_coeff
    let C : ℝ := (1 + (2 : ℝ) ^ (m + 2) * Lb₀) * C_md * C₀
    refine ⟨C, by dsimp only [C, C_md, C₀]; positivity, ?_⟩
    intro L hL S Z ρ c α ε K KE M hSw hM hεM hσα ρ_I hρI hρIBd
    have : Fact (0 < L) := ⟨hL⟩
    have hK0 : 0 ≤ K := (abs_nonneg _).trans hSw.tension_bound
    have hKE0 : 0 ≤ KE := hSw.energy_nonneg
    have hε0 : 0 < ε := hSw.scale_pos
    have hρ0 : 0 < ρ := hSw.scale_radius_pos
    have hMε : M * ε ≤ δ_E := by
      rw [mul_comm]; exact hεM.trans (min_le_left _ _)
    have hMε1 : M * ε ≤ 1 := by
      rw [mul_comm]; exact hεM.trans (min_le_right _ _)
    have hεSmall : ε ≤ 1 / 20 := by
      have hMul : 20 * ε ≤ M * ε := mul_le_mul_of_nonneg_right hM.le hε0.le
      linarith only [hMul, hMε1]
    let b := radiusFrame (liftCircle L S.h) Z ρ
    let u := windowVelocity S.v Z ρ c
    let Tscaled := S.tension / ρ
    let A := windowGradient S Z ρ
    let p := windowPressure S Z ρ
    let bSharp := localizedRadius M b
    let uSharp := fixedForceVelocity (b 0) Tscaled bSharp
    let d := fun x => u x - uSharp x
    let Ω := rampSlab b (Ioo (-(M / 4)) (M / 4))
    obtain ⟨ASharp, pSharp, hFix, huSharpCont, hWeak, hdL2, hDL2, hqL2, hdRot, hdSwirl, hDiv,
      hqRot, hEndWeak, hStrainInt, hStrainBd⟩ :=
      hQuarter S Z ρ c α ε K KE M hρ0 hε0 hKE0 hK0 hM hMε hSw.radius_band hSw.derivatives
        hSw.tension_bound hSw.strain
    obtain ⟨hbCont4, hbPosAll, _, huContCl, _, _, _, _, _, _, _⟩ :=
      window_fields_regularity S (Z := Z) (ρ := ρ) (c := c) hρ0
    have hBCont : Continuous b := hbCont4.continuous
    have hbDiff : Differentiable ℝ b := hbCont4.differentiable (by simp)
    have hIccSub : Icc (-ρ_I) ρ_I ⊆ Icc (-M) M := fun z hz =>
      ⟨by linarith only [hz.1, hρIBd, hM], by linarith only [hz.2, hρIBd, hM]⟩
    have hbBandI : ∀ z ∈ Icc (-ρ_I) ρ_I, b z ∈ Icc (1 / 2 : ℝ) 2 := fun z hz =>
      hSw.radius_band z (abs_le.mpr (hIccSub hz))
    have hσ1Le : σ ≤ 1 := (hσα.trans hSw.alpha_lt_one.le)
    dsimp only
    intro hbHolder
    obtain ⟨_, hbDerivHolder, hbPatchData⟩ :=
      holderNormLe_interior_and_patch hρI hσ0.le hσ1Le hbHolder
    have hb0Pos : 0 < b 0 := hbPosAll 0
    have hMeanDiff0 : sectionMean b d 0 = 0 := by
      have hMdSplit : sectionMean b d 0 = sectionMean b u 0 - sectionMean b uSharp 0 :=
        sectionMean_diff_zero hM hb0Pos huContCl.continuousOn huSharpCont
      have hMuSharp0 : sectionMean b uSharp 0 = 0 :=
        sectionMean_fixedForce_zero hM hBCont (fun z _ => hbPosAll z) hFix huSharpCont
      rw [hMdSplit, hSw.mean_zero, hMuSharp0, sub_zero]
    let E₅ : ℝ := C₀ * (1 + K) * (1 + KE) * M ^ ((5 : ℝ) / 2) *
      Real.exp (-((1 / 48) * Real.log (1 / θ)) * M) * ε
    let E₇ : ℝ := C₀ * (1 + K) * (1 + KE) * M ^ ((7 : ℝ) / 2) *
      Real.exp (-((1 / 48) * Real.log (1 / θ)) * M) * ε
    have hM1 : 1 ≤ M := by linarith only [hM]
    have hM57 : M ^ ((5 : ℝ) / 2) ≤ M ^ ((7 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    have hM5Mul : M * M ^ ((5 : ℝ) / 2) = M ^ ((7 : ℝ) / 2) := by
      rw [show ((7 : ℝ) / 2) = 1 + (5 : ℝ) / 2 by norm_num, Real.rpow_add (by linarith only [hM]),
        Real.rpow_one]
    have hE₅0 : 0 ≤ E₅ := by positivity
    have hE₇0 : 0 ≤ E₇ := by positivity
    have hE₅LeE₇ : E₅ ≤ E₇ := by
      dsimp only [E₅, E₇]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM57 (by positivity)) (Real.exp_pos _).le) hε0.le
    have hME₅ : M * E₅ = E₇ := by
      dsimp only [E₅, E₇]; rw [← hM5Mul]; ring
    have hΩSubB : Ω ⊆ graphTube b := fun _ hx => hx.2
    have hΩSubBSharp : Ω ⊆ graphTube bSharp := fun x hx => by
      change ‖!₂[x 0, x 1]‖ < bSharp (x 2)
      have hxAbs : |x 2| ≤ M / 2 := (abs_lt.mpr hx.1).le.trans (by linarith only [hM])
      dsimp [bSharp]
      rw [localizedRadius_eq_inner (by linarith only [hM]) b hxAbs]
      exact hx.2
    have hdContΩ : ContinuousOn d (closure Ω) :=
      (huContCl.continuousOn.mono (closure_mono hΩSubB)).sub
        (huSharpCont.mono (closure_mono hΩSubBSharp))
    have hStrainBd' : Real.sqrt (∫ x in Ω, strainDensity (A x - ASharp x)) ≤
        C_E * (1 + K) * (1 + KE) * M ^ ((5 : ℝ) / 2) *
          Real.exp (-((1 / 48) * Real.log (1 / θ)) * M) * ε := by
      simpa only [localizationDecayRate] using hStrainBd
    have hE₅Eq : E₅ = C_B1 * Real.sqrt 2 * C_E * (1 + K) * (1 + KE) * M ^ ((5 : ℝ) / 2) *
        Real.exp (-((1 / 48) * Real.log (1 / θ)) * M) * ε := by
      dsimp only [E₅, C₀]
    have hPatches : ∀ c₀ ∈ Icc (-ρ_I) ρ_I, ∀ hR₀Pos : 0 < b c₀,
        Nonempty (PatchData b d m σ Lb₀ E₅ c₀ hR₀Pos) := by
      intro c₀ hc₀ hR₀Pos
      exact patch_elliptic_data (K := K) (KE := KE) hm4 hσ0 hσ1 hCB10 hM hεSmall ρ_I hρIBd
        hBCont hbDiff (fun z hz => hSw.derivatives z hz 1 le_rfl (by norm_num)) hElliptic
        hWeak hdL2 hDL2 hqL2 hdRot hdSwirl hDiv hqRot hEndWeak hStrainInt hStrainBd' hE₅Eq
        hdContΩ hbPatchData hc₀ (hbBandI c₀ hc₀) hR₀Pos
    obtain ⟨hMd0, hMdHolder⟩ := meanDiff_holder hm4 hσ0 hσ1Le hρI hρIBd hLb₀ hE₅0 hE₇0 hE₅LeE₇
      hME₅ hDpos hDH rfl rfl rfl hbPosAll hbBandI hMeanDiff0 hPatches
    obtain ⟨hdrHolder, hdzHolder⟩ := wallValues_holder hm4 hσ0 hσ1Le hρI hLb₀ hE₅0 hE₇0 hE₅LeE₇
      hDpos hDH rfl rfl rfl hbBandI hMd0 hPatches
    have hProdHolder := holderNormLe_mul (by linarith only [hρI] : -ρ_I < ρ_I) hσ0.le hσ1Le
      hbDerivHolder hdzHolder
    rw [max_eq_left hLb₀, max_eq_left (by positivity : 0 ≤ C_md * E₇)] at hProdHolder
    have hRemHolder := holderNormLe_sub (uniqueDiffOn_Icc (by linarith only [hρI]))
      hdrHolder hProdHolder
    have hRemEq : (fun z => (d (meridianPoint (b z) z)) 0 -
        deriv b z * (d (meridianPoint (b z) z)) 2) = sliceRemainder b Tscaled u M := rfl
    have hQEq : C_md * E₇ + (2 : ℝ) ^ (m + 2) * Lb₀ * (C_md * E₇) =
        C * (1 + K) * (1 + KE) * M ^ ((7 : ℝ) / 2) *
          Real.exp (-((1 / 48) * Real.log (1 / θ)) * M) * ε := by
      dsimp only [C, E₇]; ring
    rw [hRemEq, hQEq] at hRemHolder
    have hMdQ : C_md * E₇ ≤ C * (1 + K) * (1 + KE) * M ^ ((7 : ℝ) / 2) *
        Real.exp (-((1 / 48) * Real.log (1 / θ)) * M) * ε := by
      rw [← hQEq]; exact le_add_of_nonneg_right (by positivity)
    exact ⟨hRemHolder, holderNormLe_mono hMdQ hMdHolder⟩
  · refine ⟨0, le_rfl, ?_⟩
    intro L hL S Z ρ c α ε K KE M hSw _ _ hσα
    have : Fact (0 < L) := ⟨hL⟩
    exact absurd (hσα.trans_lt hSw.alpha_lt_one) hσ1

/-- Theorem statement of Lemma C.6 on a single slice (using Appendix B.1 as input and discharging
Appendix C.3 by `AppC.Lemma03.result`). -/
theorem slice_rem_of_inputs (hB1 : AppB.Lemma01Statement.statement) :
    AppC.Lemma06SliceStatement.statement :=
  slice_rem_of_weak hB1 AppC.Lemma03.result

end

end DropFormation.Manuscript.AppC.Lemma06HigherRegularity
