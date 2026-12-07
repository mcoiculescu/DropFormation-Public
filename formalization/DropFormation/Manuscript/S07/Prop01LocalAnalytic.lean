/-
Copyright (c) 2026 DropFormation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact
import DropFormation.Definitions.LittleHolderComplete
import DropFormation.Definitions.TubeGeometryLemmas
import DropFormation.Manuscript.S07.Lemma02ClassicalWeak
import DropFormation.Manuscript.S07.Lemma03Statement
import DropFormation.Manuscript.S07.Prop01AffineGraphEquation
import DropFormation.Manuscript.S07.Prop01AnalyticFixedPoint
import DropFormation.Manuscript.S07.Prop01AnalyticRestartPath
import DropFormation.Manuscript.S07.Prop01AnalyticSmoothing
import DropFormation.Manuscript.S07.Prop01AxialTranslation
import DropFormation.Manuscript.S07.Prop01Contraction
import DropFormation.Manuscript.S07.Prop01ContinuationCompact
import DropFormation.Manuscript.S07.Prop01ContinuationMaximal
import DropFormation.Manuscript.S07.Prop01ContinuationRestart
import DropFormation.Manuscript.S07.Prop01ContinuationUniqueness
import DropFormation.Manuscript.S07.Prop01LinearOperators
import DropFormation.Manuscript.S07.Prop01LittleHolderAffineRestart
import DropFormation.Manuscript.S07.Prop01PathAnalytic
import DropFormation.Manuscript.S07.Prop01SmoothingOnWindows
import DropFormation.Manuscript.S07.Prop01Statement

/-!
# Clauses 1--4 of Proposition 7.1 (`hier:lwp`)

Parameterizes local well-posedness, unique maximal positive continuation, local analytic
dependence on initial data, compact uniform lifetimes, and positive-time joint smoothness
over a Stokes graph velocity operator `G : LittleHolder L 3 ν → LittleHolder L 2 ν`
satisfying `RepresentsStokesGraphVelocity` and `AnalyticAt` on positive profiles, together with
`S07.Lemma03Statement.statement` (`evo:cmr`).
-/

namespace DropFormation.Manuscript.S07.Prop01LocalAnalytic

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology
open DropFormation.Manuscript.S07.Prop01AxialDerivative
open DropFormation.Manuscript.S07.Prop01AxialTranslation
open DropFormation.Manuscript.S07.Prop01PathAnalytic
open DropFormation.Manuscript.S07.Prop01LinearOperators
open DropFormation.Manuscript.S07.Prop01Contraction
open DropFormation.Manuscript.S07.Prop01AnalyticFixedPoint
open DropFormation.Manuscript.S07.Prop01ContinuationUniqueness
open DropFormation.Manuscript.S07.Prop01ContinuationCompact
open DropFormation.Manuscript.S07.Prop01ContinuationMaximal
open DropFormation.Manuscript.S07.Prop01AnalyticSmoothing
open DropFormation.Manuscript.S07.Prop01AnalyticRestartPath
open DropFormation.Manuscript.S07.Prop01LittleHolderAffineRestart
open DropFormation.Manuscript.S07.Prop01AffineGraphEquation
open DropFormation.Manuscript.S07.Prop01SmoothingOnWindows
open DropFormation.Manuscript.S07.Prop01Statement

noncomputable section

/-! ## Section 1: Uniform ball analyticity and Fréchet bounds for `postCompNear` -/

private def localLiftSeriesTerm {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {n : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => E₁) E₂) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => C(K, E₁)) C(K, E₂) :=
  MultilinearMap.mkContinuous
    { toFun := fun m =>
        ⟨fun t => p (fun i => m i t),
          p.cont.comp (continuous_pi fun i => (m i).continuous)⟩
      map_update_add' := fun m i u v => by
        ext t
        classical
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        have hfun : (fun j => Function.update m i (u + v) j t) =
            Function.update (fun j => m j t) i (u t + v t) := by
          ext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        rw [hfun, p.map_update_add]
        simp only [Function.update_apply]
        congr 1
        · apply congrArg p
          ext j
          by_cases hj : j = i <;> simp [hj]
        · apply congrArg p
          ext j
          by_cases hj : j = i <;> simp [hj]
      map_update_smul' := fun m i c u => by
        ext t
        classical
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply]
        have hfun : (fun j => Function.update m i (c • u) j t) =
            Function.update (fun j => m j t) i (c • u t) := by
          ext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        rw [hfun, p.map_update_smul]
        congr 2
        ext j
        by_cases hj : j = i <;> simp [hj] }
    ‖p‖
    (fun m => by
      refine (ContinuousMap.norm_le _
        (mul_nonneg (norm_nonneg p) (Finset.prod_nonneg fun i _ => norm_nonneg (m i)))).2
        fun t => ?_
      change ‖p (fun i => m i t)‖ ≤ ‖p‖ * ∏ i, ‖m i‖
      exact (p.le_opNorm (fun i => m i t)).trans
        (mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod (fun i _ => norm_nonneg (m i t))
            (fun i _ => ContinuousMap.norm_coe_le_norm (m i) t))
          (norm_nonneg p)))

private theorem norm_localLiftSeriesTerm_le {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {n : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => E₁) E₂) :
    ‖localLiftSeriesTerm (K := K) p‖ ≤ ‖p‖ :=
  MultilinearMap.mkContinuous_norm_le _ (norm_nonneg p) _

private def localLiftSeries {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (p : FormalMultilinearSeries ℝ E₁ E₂) :
    FormalMultilinearSeries ℝ C(K, E₁) C(K, E₂) :=
  fun n => localLiftSeriesTerm (K := K) (p n)

private theorem hasFPowerSeriesOnBall_postCompNear_of_ball
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    {F : E₁ → E₂} {x₀ : E₁} {p : FormalMultilinearSeries ℝ E₁ E₂} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall F p x₀ r) {r₀ : ℝ≥0} (hr₀_pos : 0 < r₀)
    (hr₀_lt : (r₀ : ℝ≥0∞) < r) :
    HasFPowerSeriesOnBall (postCompNear (K := K) F)
      (localLiftSeries (K := K) p) (ContinuousMap.const K x₀) (r₀ : ℝ≥0∞) := by
  have hr₀_le_rad : (r₀ : ℝ≥0∞) ≤ (localLiftSeries (K := K) p).radius := by
    refine FormalMultilinearSeries.le_radius_of_summable_nnnorm _ ?_
    have hp_sum : Summable (fun n => ‖p n‖₊ * r₀ ^ n) :=
      p.summable_nnnorm_mul_pow (hr₀_lt.trans_le hp.r_le)
    have hp_sumR : Summable (fun n => ‖p n‖ * (r₀ : ℝ) ^ n) := by
      simpa using NNReal.summable_coe.mpr hp_sum
    have hsumR : Summable (fun n => ‖localLiftSeries (K := K) p n‖ * (r₀ : ℝ) ^ n) :=
      hp_sumR.of_nonneg_of_le (fun _ => by positivity) fun n =>
        mul_le_mul_of_nonneg_right (norm_localLiftSeriesTerm_le (K := K) (p n)) (by positivity)
    exact NNReal.summable_coe.mp (by simpa using hsumR)
  refine ⟨hr₀_le_rad, ENNReal.coe_pos.mpr hr₀_pos, ?_⟩
  intro y hy
  have hy_norm : ‖y‖ < (r₀ : ℝ) := by
    rw [Metric.mem_eball, edist_zero_right] at hy
    have h1 : enorm y < ENNReal.ofReal (r₀ : ℝ) := by
      simpa [ENNReal.ofReal_coe_nnreal] using hy
    exact (ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mp (by rwa [ofReal_norm])
  have hy_ball : ∀ t : K, y t ∈ Metric.eball (0 : E₁) r := fun t => by
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_of_le_of_lt ?_ hr₀_lt
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal
      ((ContinuousMap.norm_coe_le_norm y t).trans hy_norm.le)).trans_eq
      ENNReal.ofReal_coe_nnreal
  have hcont_y : Continuous (fun t : K => F (x₀ + y t)) := by
    refine hp.continuousOn.comp_continuous (continuous_const.add y.continuous) fun t => ?_
    rw [Metric.mem_eball]
    simpa [edist_eq_enorm_sub] using hy_ball t
  have hsum : Summable (fun n => localLiftSeries (K := K) p n (fun _ => y)) := by
    refine Summable.of_norm_bounded (g := fun n => ‖p n‖ * ‖y‖ ^ n) ?_ fun n => ?_
    · have hsum_nn := p.summable_nnnorm_mul_pow (hr₀_lt.trans_le hp.r_le)
      have h1 : Summable (fun n => ‖p n‖ * (r₀ : ℝ) ^ n) := by
        simpa using (NNReal.summable_coe.mpr hsum_nn)
      exact h1.of_nonneg_of_le (fun _ => by positivity) fun n =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy_norm.le n) (norm_nonneg _)
    · exact ((localLiftSeries (K := K) p n).le_opNorm (fun _ => y)).trans (by
        simp only [Finset.prod_const, Finset.card_fin]
        exact mul_le_mul_of_nonneg_right (norm_localLiftSeriesTerm_le (K := K) (p n)) (by positivity))
  have hhasSum := hsum.hasSum
  have heq : (∑' n, localLiftSeries (K := K) p n (fun _ => y)) =
      postCompNear (K := K) F (ContinuousMap.const K x₀ + y) := by
    ext t
    have hpost : postCompNear (K := K) F (ContinuousMap.const K x₀ + y) t = F (x₀ + y t) := by
      unfold postCompNear
      simp [hcont_y]
    rw [hpost]
    have heval := ((ContinuousMap.evalCLM ℝ t).hasSum hhasSum).tsum_eq
    have hpt := (hp.hasSum (hy_ball t)).tsum_eq
    change (ContinuousMap.evalCLM ℝ t) (∑' n, localLiftSeries (K := K) p n (fun _ => y)) =
      F (x₀ + y t)
    rw [← heval, ← hpt]
    rfl
  rw [← heq]
  exact hhasSum

private theorem postCompNear_eq_on_ball
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    {F : E₁ → E₂} {x₀ : E₁} {p : FormalMultilinearSeries ℝ E₁ E₂} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall F p x₀ r) {r₀ : ℝ≥0} (hr₀_lt : (r₀ : ℝ≥0∞) < r)
    {v : C(K, E₁)} (hv : v ∈ Metric.ball (ContinuousMap.const K x₀) (r₀ : ℝ)) :
    (∀ t : K, postCompNear (K := K) F v t = F (v t)) ∧
      Continuous (fun t : K => F (v t)) := by
  have hv_ball : ∀ t : K, v t ∈ Metric.eball x₀ r := fun t => by
    rw [Metric.mem_eball, edist_eq_enorm_sub, ← ofReal_norm]
    refine lt_of_le_of_lt ?_ hr₀_lt
    exact (ENNReal.ofReal_le_ofReal
      ((ContinuousMap.norm_coe_le_norm (v - ContinuousMap.const K x₀) t).trans
        (by simpa only [Metric.mem_ball, dist_eq_norm] using hv :
          ‖v - ContinuousMap.const K x₀‖ < (r₀ : ℝ)).le)).trans_eq ENNReal.ofReal_coe_nnreal
  have hcont : Continuous (fun t : K => F (v t)) :=
    hp.continuousOn.comp_continuous v.continuous hv_ball
  refine ⟨fun t => ?_, hcont⟩
  unfold postCompNear
  simp [hcont]

private theorem analyticAt_postCompNear_of_ball
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    {F : E₁ → E₂} {x₀ : E₁} {p : FormalMultilinearSeries ℝ E₁ E₂} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall F p x₀ r) {r₀ : ℝ≥0} (hr₀_pos : 0 < r₀)
    (hr₀_lt : (r₀ : ℝ≥0∞) < r)
    {v : C(K, E₁)} (hv : v ∈ Metric.ball (ContinuousMap.const K x₀) (r₀ : ℝ)) :
    AnalyticAt ℝ (postCompNear (K := K) F) v := by
  have hpC := hasFPowerSeriesOnBall_postCompNear_of_ball (K := K) hp hr₀_pos hr₀_lt
  have hvEball : v ∈ Metric.eball (ContinuousMap.const K x₀) (r₀ : ℝ≥0∞) := by
    rw [Metric.mem_eball, edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hr₀_pos)).mpr (Metric.mem_ball.mp hv)
  exact hpC.analyticOnNhd v hvEball

private theorem fderiv_postCompNear_apply
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    {F : E₁ → E₂} {x₀ : E₁} {p : FormalMultilinearSeries ℝ E₁ E₂} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall F p x₀ r) {r₀ : ℝ≥0} (hr₀_pos : 0 < r₀)
    (hr₀_lt : (r₀ : ℝ≥0∞) < r)
    {v : C(K, E₁)} (hv : v ∈ Metric.ball (ContinuousMap.const K x₀) (r₀ : ℝ))
    (w : C(K, E₁)) (t : K) :
    ((fderiv ℝ (postCompNear (K := K) F) v) w) t = (fderiv ℝ F (v t)) (w t) := by
  have hAnV : AnalyticAt ℝ (postCompNear (K := K) F) v :=
    analyticAt_postCompNear_of_ball hp hr₀_pos hr₀_lt hv
  let ev₂ : C(K, E₂) →L[ℝ] E₂ := ContinuousMap.evalCLM ℝ t
  let ev₁ : C(K, E₁) →L[ℝ] E₁ := ContinuousMap.evalCLM ℝ t
  have hL : HasFDerivAt (fun u => ev₂ (postCompNear (K := K) F u))
      (ev₂.comp (fderiv ℝ (postCompNear (K := K) F) v)) v :=
    ev₂.hasFDerivAt.comp v hAnV.differentiableAt.hasFDerivAt
  have hvtEball : v t ∈ Metric.eball x₀ r := by
    rw [Metric.mem_eball, edist_eq_enorm_sub, ← ofReal_norm]
    refine lt_of_le_of_lt ?_ hr₀_lt
    exact (ENNReal.ofReal_le_ofReal
      ((ContinuousMap.norm_coe_le_norm (v - ContinuousMap.const K x₀) t).trans
        (by simpa only [Metric.mem_ball, dist_eq_norm] using hv :
          ‖v - ContinuousMap.const K x₀‖ < (r₀ : ℝ)).le)).trans_eq ENNReal.ofReal_coe_nnreal
  have hAnVt : AnalyticAt ℝ F (v t) := hp.analyticOnNhd (v t) hvtEball
  have hR : HasFDerivAt (fun u => F (ev₁ u)) ((fderiv ℝ F (v t)).comp ev₁) v :=
    hAnVt.differentiableAt.hasFDerivAt.comp v ev₁.hasFDerivAt
  have hEq : (fun u => ev₂ (postCompNear (K := K) F u)) =ᶠ[𝓝 v] (fun u => F (ev₁ u)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hv] with u hu
    exact (postCompNear_eq_on_ball hp hr₀_lt hu).1 t
  have hSame := hL.unique (hR.congr_of_eventuallyEq hEq)
  exact congrArg (fun L => L w) hSame

private theorem norm_fderiv_postCompNear_sub_le
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    {F : E₁ → E₂} {x₀ : E₁} {p : FormalMultilinearSeries ℝ E₁ E₂} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall F p x₀ r) {r₀ : ℝ≥0} (hr₀_pos : 0 < r₀)
    (hr₀_lt : (r₀ : ℝ≥0∞) < r) {r₁ ε : ℝ} (hr₁ : r₁ < (r₀ : ℝ)) (hε : 0 ≤ ε)
    (hDer : ∀ y ∈ Metric.closedBall x₀ r₁, ‖fderiv ℝ F y - fderiv ℝ F x₀‖ ≤ ε)
    {v : C(K, E₁)} (hv : v ∈ Metric.closedBall (ContinuousMap.const K x₀) r₁) :
    ‖fderiv ℝ (postCompNear (K := K) F) v - postCompCLM (K := K) (fderiv ℝ F x₀)‖ ≤ ε := by
  have hvBall : v ∈ Metric.ball (ContinuousMap.const K x₀) (r₀ : ℝ) :=
    (Metric.mem_closedBall.mp hv).trans_lt hr₁
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun w => ?_
  refine (ContinuousMap.norm_le _ (mul_nonneg hε (norm_nonneg w))).2 fun t => ?_
  change ‖((fderiv ℝ (postCompNear (K := K) F) v) w) t - (fderiv ℝ F x₀) (w t)‖ ≤ ε * ‖w‖
  rw [fderiv_postCompNear_apply hp hr₀_pos hr₀_lt hvBall w t]
  change ‖(fderiv ℝ F (v t) - fderiv ℝ F x₀) (w t)‖ ≤ ε * ‖w‖
  have hvt : v t ∈ Metric.closedBall x₀ r₁ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (ContinuousMap.norm_coe_le_norm (v - ContinuousMap.const K x₀) t).trans
      (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hv)
  calc
    ‖(fderiv ℝ F (v t) - fderiv ℝ F x₀) (w t)‖
      ≤ ‖fderiv ℝ F (v t) - fderiv ℝ F x₀‖ * ‖w t‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ε * ‖w‖ :=
        mul_le_mul (hDer (v t) hvt) (ContinuousMap.norm_coe_le_norm w t) (norm_nonneg _) hε

private theorem norm_postCompCLM_le
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (L : E₁ →L[ℝ] E₂) :
    ‖postCompCLM (K := K) L‖ ≤ ‖L‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg L) _

private theorem norm_compLeftContinuous_le
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (L : E₁ →L[ℝ] E₂) :
    ‖L.compLeftContinuous ℝ K‖ ≤ ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun v => ?_
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg L) (norm_nonneg v))).2 fun t => ?_
  change ‖L (v t)‖ ≤ ‖L‖ * ‖v‖
  exact (L.le_opNorm (v t)).trans
    (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm v t) (norm_nonneg L))

theorem exists_pos_lowerBound_ball {L : ℝ} [Fact (0 < L)] {k : ℕ} {α : ℝ}
    (h₀ : LittleHolder L k α) (hh₀ : ∀ z : AddCircle L, 0 < h₀ z) :
    ∃ δ > 0, ∃ c > 0, ∀ g : LittleHolder L k α, ‖g - h₀‖ < δ → ∀ z : AddCircle L, c ≤ g z := by
  classical
  have hL : 0 < L := Fact.out
  have hCont : Continuous (liftCircle L h₀) := h₀.val.property.1.continuous
  obtain ⟨z₀, _, hz₀Min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hL.le) hCont.continuousOn
  let m : ℝ := liftCircle L h₀ z₀
  have hmPos : 0 < m := hh₀ (z₀ : AddCircle L)
  refine ⟨m / 2, half_pos hmPos, m / 2, half_pos hmPos, fun g hg z => ?_⟩
  refine Quotient.inductionOn z fun x => ?_
  let r : ℝ := x - (⌊x / L⌋ : ℤ) * L
  have hrMem : r ∈ Set.Icc 0 L := by
    have hDiv : (⌊x / L⌋ : ℝ) ≤ x / L ∧ x / L < (⌊x / L⌋ : ℝ) + 1 :=
      ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
    constructor
    · have := (mul_le_mul_iff_left₀ hL).mpr hDiv.1
      rw [div_mul_cancel₀ x hL.ne'] at this
      dsimp only [r]; linarith
    · have := (mul_lt_mul_iff_left₀ hL).mpr hDiv.2
      rw [div_mul_cancel₀ x hL.ne'] at this
      dsimp only [r]; linarith
  have hEq : (r : AddCircle L) = (x : AddCircle L) := by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨⌊x / L⌋, ?_⟩
    dsimp only [r, zsmul_eq_mul]
    ring
  have hmLe : m ≤ h₀ (x : AddCircle L) := by
    rw [← hEq]
    exact hz₀Min hrMem
  have hDiff : |g (x : AddCircle L) - h₀ (x : AddCircle L)| ≤ ‖g - h₀‖ := by
    have hlip := lipschitzWith_holderProfile_eval (L := L) (k := k) (α := α) (x : AddCircle L)
    have hdist := hlip.dist_le_mul (g - h₀).val 0
    have hsub : (g - h₀) (x : AddCircle L) = g (x : AddCircle L) - h₀ (x : AddCircle L) := by
      have heq := (evalLiftCLM L k α x).map_sub g h₀
      simpa only [evalLiftCLM_apply, liftCircle] using heq
    rw [Real.dist_eq, dist_zero_right, NNReal.coe_one, one_mul] at hdist
    have hval0 : (0 : HolderProfile L k α) (x : AddCircle L) = 0 := rfl
    rwa [hval0, sub_zero, show ((g - h₀).val : AddCircle L → ℝ) (x : AddCircle L) =
      (g - h₀) (x : AddCircle L) from rfl, hsub] at hdist
  have hAbs := (abs_lt.mp (hDiff.trans_lt hg)).1
  linarith

private def restrictPathCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) :
    C(Set.Icc (0 : ℝ) b, E) →L[ℝ] C(Set.Icc (0 : ℝ) a, E) :=
  LinearMap.mkContinuous
    { toFun := fun v =>
        ⟨fun t => v ⟨t.1, Set.Icc_subset_Icc_right hab t.2⟩,
          v.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
    1
    (fun v => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg v)).2 fun t => ?_
      exact ContinuousMap.norm_coe_le_norm v ⟨t.1, Set.Icc_subset_Icc_right hab t.2⟩)

@[simp]
private theorem restrictPathCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) (v : C(Set.Icc (0 : ℝ) b, E)) (t : Set.Icc (0 : ℝ) a) :
    restrictPathCLM hab v t = v ⟨t.1, Set.Icc_subset_Icc_right hab t.2⟩ :=
  rfl

private theorem norm_restrictPathCLM_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) (v : C(Set.Icc (0 : ℝ) b, E)) :
    ‖restrictPathCLM hab v‖ ≤ ‖v‖ := by
  have h := (restrictPathCLM (E := E) hab).le_opNorm v
  have hOp : ‖restrictPathCLM (E := E) hab‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc
    ‖restrictPathCLM hab v‖ ≤ ‖restrictPathCLM (E := E) hab‖ * ‖v‖ := h
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hOp (norm_nonneg v)
    _ = ‖v‖ := one_mul _

/-! ## Section 2: Uniqueness and axial translation equivariance for `ClassicalStokes` -/

theorem classicalStokes_kinematicVelocity_eq {L η γ ν : ℝ} [Fact (0 < L)]
    (hη : 0 < η) (g : LittleHolder L 3 ν) (hg : ∀ z : AddCircle L, 0 < g z)
    {u₁ u₂ : Velocity L} {p₁ p₂ : Pressure L}
    (h1 : ClassicalStokes η γ (fun z => g z) u₁ p₁)
    (h2 : ClassicalStokes η γ (fun z => g z) u₂ p₂) (z : ℝ) :
    kinematicVelocity (fun z => g z) u₁ z = kinematicVelocity (fun z => g z) u₂ z := by
  have hgCD : ContDiff ℝ 2 (liftCircle L (fun z => g z)) :=
    g.val.property.1.of_le (by norm_num)
  have hSame := Lemma02ClassicalWeak.sameStokesFields_of_classicalStokes_eq hgCD hg hη h1 h2
  exact kinematicVelocity_eq_of_sameStokesFields hg hSame z

private def axialShiftVec (s : ℝ) : Cartesian :=
  s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

@[simp]
private theorem axialShiftVec_apply (s : ℝ) (i : Fin 3) :
    axialShiftVec s i = if i = 2 then s else 0 := by
  dsimp only [axialShiftVec]
  fin_cases i <;> simp

private theorem periodicProjection_add_axialShiftVec (L : ℝ) (x : Cartesian) (s : ℝ) :
    periodicProjection L (x + axialShiftVec s) =
      ((periodicProjection L x).1, (periodicProjection L x).2 + (s : AddCircle L)) := by
  apply Prod.ext
  · apply PiLp.ext; intro i
    fin_cases i <;> simp [periodicProjection]
  · simp [periodicProjection]

private theorem periodicProjection_add_int_mul_period (L : ℝ) (x : Cartesian) (k : ℤ) :
    periodicProjection L (x + axialShiftVec ((k : ℝ) * L)) = periodicProjection L x := by
  rw [periodicProjection_add_axialShiftVec]
  ext1
  · rfl
  · have hZero : (((k : ℝ) * L : ℝ) : AddCircle L) = 0 := by
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
      exact ⟨k, by simp [zsmul_eq_mul]⟩
    simp [hZero]

private def periodicShiftHomeo (L : ℝ) (s : ℝ) : PeriodicSpace L ≃ₜ PeriodicSpace L where
  toFun q := (q.1, q.2 + (s : AddCircle L))
  invFun q := (q.1, q.2 + (-s : AddCircle L))
  left_inv q := by simp [add_assoc]
  right_inv q := by simp [add_assoc]
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add continuous_const)
  continuous_invFun := continuous_fst.prodMk (continuous_snd.add continuous_const)

private theorem periodicShiftHomeo_tube {L : ℝ} (s : ℝ) (h : AddCircle L → ℝ) :
    periodicShiftHomeo L s ⁻¹' tube h = tube (axialTranslate s h) := by
  ext q
  simp [periodicShiftHomeo, tube, axialTranslate]

private theorem periodicShiftHomeo_closure_tube {L : ℝ} (s : ℝ) (h : AddCircle L → ℝ) :
    periodicShiftHomeo L s ⁻¹' closure (tube h) = closure (tube (axialTranslate s h)) := by
  rw [(periodicShiftHomeo L s).preimage_closure, periodicShiftHomeo_tube]

private theorem periodicShiftHomeo_surface {L : ℝ} (s : ℝ) (h : AddCircle L → ℝ) :
    periodicShiftHomeo L s ⁻¹' surface h = surface (axialTranslate s h) := by
  unfold surface
  rw [(periodicShiftHomeo L s).preimage_frontier, periodicShiftHomeo_tube]

private theorem mem_liftedTube_axialTranslate {L : ℝ} (s : ℝ) (h : AddCircle L → ℝ)
    (x : Cartesian) :
    x ∈ liftedTube (axialTranslate s h) ↔ x + axialShiftVec s ∈ liftedTube h := by
  change periodicProjection L x ∈ tube (axialTranslate s h) ↔
    periodicProjection L (x + axialShiftVec s) ∈ tube h
  rw [periodicProjection_add_axialShiftVec, ← periodicShiftHomeo_tube s h]
  rfl

private theorem mem_liftedClosedTube_axialTranslate {L : ℝ} (s : ℝ) (h : AddCircle L → ℝ)
    (x : Cartesian) :
    x ∈ liftedClosedTube (axialTranslate s h) ↔ x + axialShiftVec s ∈ liftedClosedTube h := by
  change periodicProjection L x ∈ closure (tube (axialTranslate s h)) ↔
    periodicProjection L (x + axialShiftVec s) ∈ closure (tube h)
  rw [periodicProjection_add_axialShiftVec, ← periodicShiftHomeo_closure_tube s h]
  rfl

private theorem mem_liftedSurface_axialTranslate {L : ℝ} (s : ℝ) (h : AddCircle L → ℝ)
    (x : Cartesian) :
    x ∈ liftedSurface (axialTranslate s h) ↔ x + axialShiftVec s ∈ liftedSurface h := by
  change periodicProjection L x ∈ surface (axialTranslate s h) ↔
    periodicProjection L (x + axialShiftVec s) ∈ surface h
  rw [periodicProjection_add_axialShiftVec, ← periodicShiftHomeo_surface s h]
  rfl

private theorem fderivWithin_comp_addRight {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Cartesian → F} {s' s : Set Cartesian} {v₀ x : Cartesian}
    (hs : s' = (fun y => y + v₀) ⁻¹' s)
    (hU : UniqueDiffWithinAt ℝ s' x)
    (hf : DifferentiableWithinAt ℝ f s (x + v₀)) :
    fderivWithin ℝ (fun y => f (y + v₀)) s' x = fderivWithin ℝ f s (x + v₀) := by
  have hId : HasFDerivWithinAt (fun y : Cartesian => y + v₀)
      (ContinuousLinearMap.id ℝ Cartesian) s' x :=
    ((hasFDerivAt_id x).add_const v₀).hasFDerivWithinAt
  have hMap : MapsTo (fun y : Cartesian => y + v₀) s' s := by
    subst hs; exact fun _ hy => hy
  have hComp : HasFDerivWithinAt (f ∘ fun y : Cartesian => y + v₀)
      ((fderivWithin ℝ f s (x + v₀)).comp (ContinuousLinearMap.id ℝ Cartesian)) s' x :=
    hf.hasFDerivWithinAt.comp x hId hMap
  rw [ContinuousLinearMap.comp_id] at hComp
  exact hComp.fderivWithin hU

private theorem gradientWithin_comp_addRight
    {f : Cartesian → ℝ} {s' s : Set Cartesian} {v₀ x : Cartesian}
    (hs : s' = (fun y => y + v₀) ⁻¹' s)
    (hU : UniqueDiffWithinAt ℝ s' x)
    (hf : DifferentiableWithinAt ℝ f s (x + v₀)) :
    gradientWithin (fun y => f (y + v₀)) s' x = gradientWithin f s (x + v₀) := by
  simp only [gradientWithin, fderivWithin_comp_addRight hs hU hf]

private theorem iteratedFDerivWithin_two_comp_addRight {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Cartesian → F} {s' s : Set Cartesian} {v₀ x : Cartesian}
    (hs' : IsOpen s') (hs : IsOpen s) (hx' : x ∈ s') (hx : x + v₀ ∈ s)
    (hPre : s' = (fun y => y + v₀) ⁻¹' s)
    (hf : ContDiffOn ℝ 2 f s) :
    iteratedFDerivWithin ℝ 2 (fun y => f (y + v₀)) s' x =
      iteratedFDerivWithin ℝ 2 f s (x + v₀) := by
  have hCD_x : ContDiffAt ℝ 2 f (x + v₀) := (hf (x + v₀) hx).contDiffAt (hs.mem_nhds hx)
  have hComp : ContDiffAt ℝ 2 (fun y => f (y + v₀)) x :=
    hCD_x.comp x (contDiffAt_id.add contDiffAt_const)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs'.uniqueDiffOn hComp hx',
    iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn hCD_x hx]
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) (x + v₀) :=
    (hCD_x.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hFdEq : fderiv ℝ (fun y => f (y + v₀)) =ᶠ[𝓝 x] fun y => fderiv ℝ f (y + v₀) := by
    filter_upwards [hs'.mem_nhds hx'] with y hy'
    have hy : y + v₀ ∈ s := by rw [hPre] at hy'; exact hy'
    have hDiffY : DifferentiableAt ℝ f (y + v₀) :=
      ((hf (y + v₀) hy).contDiffAt (hs.mem_nhds hy)).differentiableAt (by positivity)
    have hD : HasFDerivAt (f ∘ fun z : Cartesian => z + v₀)
        ((fderiv ℝ f (y + v₀)).comp (ContinuousLinearMap.id ℝ Cartesian)) y :=
      hDiffY.hasFDerivAt.comp y ((hasFDerivAt_id y).add_const v₀)
    rw [ContinuousLinearMap.comp_id] at hD
    exact hD.fderiv
  have h2Eq : fderiv ℝ (fderiv ℝ (fun y => f (y + v₀))) x = fderiv ℝ (fderiv ℝ f) (x + v₀) := by
    have hL : HasFDerivAt (fun y : Cartesian => fderiv ℝ f (y + v₀))
        ((fderiv ℝ (fderiv ℝ f) (x + v₀)).comp (ContinuousLinearMap.id ℝ Cartesian)) x :=
      hf2.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const v₀)
    rw [ContinuousLinearMap.comp_id] at hL
    exact (hL.congr_of_eventuallyEq hFdEq).fderiv
  ext m
  simp only [iteratedFDeriv_two_apply, h2Eq]

private theorem laplacianWithin_comp_addRight {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Cartesian → F} {s' s : Set Cartesian} {v₀ x : Cartesian}
    (hs' : IsOpen s') (hs : IsOpen s) (hx' : x ∈ s') (hx : x + v₀ ∈ s)
    (hPre : s' = (fun y => y + v₀) ⁻¹' s)
    (hf : ContDiffOn ℝ 2 f s) :
    InnerProductSpace.laplacianWithin (fun y => f (y + v₀)) s' x =
      InnerProductSpace.laplacianWithin f s (x + v₀) := by
  let b := stdOrthonormalBasis ℝ Cartesian
  rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis
      _ hs'.uniqueDiffOn hx' b,
    InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis
      _ hs.uniqueDiffOn hx b]
  simp only [iteratedFDerivWithin_two_comp_addRight hs' hs hx' hx hPre hf]

private theorem integral_fundamentalTube_axialTranslate {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh : Continuous h) {u : Velocity L}
    (hu : ContinuousOn (liftField L u) (liftedClosedTube h)) (c : ℝ) :
    (∫ x in fundamentalTube (axialTranslate c h),
        liftField L (fun q : PeriodicSpace L => u (q.1, q.2 + (c : AddCircle L))) x 2) =
      ∫ x in fundamentalTube h, liftField L u x 2 := by
  classical
  have hL : 0 < L := Fact.out
  let F : Cartesian → ℝ := fun y => if y ∈ liftedTube h then liftField L u y 2 else 0
  have hF_per (k : ℤ) (y : Cartesian) : F (y + axialShiftVec ((k : ℝ) * L)) = F y := by
    have hProj := periodicProjection_add_int_mul_period L y k
    have hMem : (y + axialShiftVec ((k : ℝ) * L) ∈ liftedTube h) ↔ (y ∈ liftedTube h) := by
      change periodicProjection L (y + axialShiftVec ((k : ℝ) * L)) ∈ tube h ↔
        periodicProjection L y ∈ tube h
      rw [hProj]
    have hVal : liftField L u (y + axialShiftVec ((k : ℝ) * L)) 2 = liftField L u y 2 := by
      change u (periodicProjection L (y + axialShiftVec ((k : ℝ) * L))) 2 =
        u (periodicProjection L y) 2
      rw [hProj]
    simp only [F, hMem, hVal]
  have hMeasIco (a b : ℝ) :
      MeasurableSet {y : Cartesian | y 2 ∈ Ico a b} :=
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).measurable
  have hInt0 : IntegrableOn F {y : Cartesian | y 2 ∈ Ico 0 L} := by
    have hTube : IntegrableOn (fun y => liftField L u y 2) (fundamentalTube h) :=
      axialIntegrable_of_continuous hh hu
    have hEqInd : {y : Cartesian | y 2 ∈ Ico 0 L}.indicator F =
        (fundamentalTube h).indicator (fun y => liftField L u y 2) := by
      ext y
      by_cases hy2 : y 2 ∈ Ico 0 L <;> by_cases hyT : y ∈ liftedTube h
      · simp only [indicator_apply, fundamentalTube, mem_inter_iff, mem_ofPred_eq, hy2, hyT,
          and_self, ↓reduceIte, F]
      · simp only [indicator_apply, fundamentalTube, mem_inter_iff, mem_ofPred_eq, hy2, hyT,
          false_and, ↓reduceIte, F]
      · simp only [indicator_apply, fundamentalTube, mem_inter_iff, mem_ofPred_eq, hy2, hyT,
          and_false, ↓reduceIte]
      · simp only [indicator_apply, fundamentalTube, mem_inter_iff, mem_ofPred_eq, hy2, hyT,
          and_self, ↓reduceIte]
    have hIndInt : Integrable ((fundamentalTube h).indicator (fun y => liftField L u y 2)) :=
      (integrable_indicator_iff (measurableSet_fundamentalTube hh)).mpr hTube
    rw [← hEqInd] at hIndInt
    exact (integrable_indicator_iff (hMeasIco 0 L)).mp hIndInt
  have hFund0 : (∫ x in fundamentalTube h, liftField L u x 2) =
      ∫ y in {y : Cartesian | y 2 ∈ Ico 0 L}, F y := by
    rw [← integral_indicator (measurableSet_fundamentalTube hh),
      ← integral_indicator (hMeasIco 0 L)]
    congr 1
    ext y
    by_cases hy2 : y 2 ∈ Ico 0 L <;> by_cases hyT : y ∈ liftedTube h
    · simp only [indicator_apply, fundamentalTube, mem_inter_iff, mem_ofPred_eq, hy2, hyT,
        and_self, ↓reduceIte, F]
    · simp only [indicator_apply, fundamentalTube, mem_inter_iff, mem_ofPred_eq, hy2, hyT,
        false_and, ↓reduceIte, F]
    · simp only [indicator_apply, fundamentalTube, mem_inter_iff, mem_ofPred_eq, hy2, hyT,
        and_false, ↓reduceIte]
    · simp only [indicator_apply, fundamentalTube, mem_inter_iff, mem_ofPred_eq, hy2, hyT,
        and_self, ↓reduceIte]
  have hShiftInt :
      (∫ x in fundamentalTube (axialTranslate c h),
          liftField L (fun q : PeriodicSpace L => u (q.1, q.2 + (c : AddCircle L))) x 2) =
        ∫ y in {y : Cartesian | y 2 ∈ Ico c (c + L)}, F y := by
    let e : Cartesian ≃ₜ Cartesian := Homeomorph.addRight (axialShiftVec c)
    have hMP : MeasurePreserving e volume volume :=
      measurePreserving_add_right volume (axialShiftVec c)
    have hPre : e ⁻¹' {y : Cartesian | y 2 ∈ Ico c (c + L)} = {x : Cartesian | x 2 ∈ Ico 0 L} := by
      ext x
      simp only [e, mem_preimage, Homeomorph.coe_addRight, mem_ofPred_eq, PiLp.add_apply,
        axialShiftVec_apply, ↓reduceIte, mem_Ico]
      constructor <;> intro hx <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hLHS :
        (∫ x in fundamentalTube (axialTranslate c h),
            liftField L (fun q : PeriodicSpace L => u (q.1, q.2 + (c : AddCircle L))) x 2) =
          ∫ x in {x : Cartesian | x 2 ∈ Ico 0 L}, F (e x) := by
      have hContHc : Continuous (axialTranslate c h) := hh.comp (continuous_id.add continuous_const)
      rw [← integral_indicator (measurableSet_fundamentalTube hContHc),
        ← integral_indicator (hMeasIco 0 L)]
      congr 1
      ext x
      by_cases hx2 : x 2 ∈ Ico 0 L
      · by_cases hxT : x ∈ liftedTube (axialTranslate c h)
        · have hxTe : e x ∈ liftedTube h := (mem_liftedTube_axialTranslate c h x).mp hxT
          simp only [indicator_apply, fundamentalTube, mem_inter_iff, mem_ofPred_eq, hxT, hx2,
            hxTe, and_self, ↓reduceIte, F]
          have hP : periodicProjection L (e x) =
              ((periodicProjection L x).1, (periodicProjection L x).2 + (c : AddCircle L)) :=
            periodicProjection_add_axialShiftVec L x c
          change (u ((periodicProjection L x).1, (periodicProjection L x).2 + (c : AddCircle L))) 2 =
            (u (periodicProjection L (e x))) 2
          rw [hP]
        · have hxTe : e x ∉ liftedTube h :=
            fun h' => hxT ((mem_liftedTube_axialTranslate c h x).mpr h')
          simp only [indicator_apply, fundamentalTube, mem_inter_iff, mem_ofPred_eq, hxT, hx2,
            hxTe, false_and, ↓reduceIte, F]
      · simp only [indicator_apply, fundamentalTube, mem_inter_iff, mem_ofPred_eq, hx2,
          and_false, ↓reduceIte]
    rw [hLHS, ← hPre]
    exact hMP.setIntegral_preimage_emb e.measurableEmbedding F {y : Cartesian | y 2 ∈ Ico c (c + L)}
  rw [hShiftInt, hFund0]
  let n : ℤ := ⌊c / L⌋
  let t : ℝ := c - (n : ℝ) * L
  have htMem : t ∈ Ico 0 L := by
    have hDiv : (n : ℝ) ≤ c / L ∧ c / L < (n : ℝ) + 1 :=
      ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
    constructor
    · have := (mul_le_mul_iff_left₀ hL).mpr hDiv.1
      rw [div_mul_cancel₀ c hL.ne'] at this
      dsimp only [t]; linarith
    · have := (mul_lt_mul_iff_left₀ hL).mpr hDiv.2
      rw [div_mul_cancel₀ c hL.ne'] at this
      dsimp only [t]; linarith
  have hcLe : c ≤ ((n + 1 : ℤ) : ℝ) * L := by
    push_cast; linarith [htMem.2]
  have hcPlus : ((n + 1 : ℤ) : ℝ) * L ≤ c + L := by
    push_cast; linarith [htMem.1]
  let S₁ : Set Cartesian := {y : Cartesian | y 2 ∈ Ico c (((n + 1 : ℤ) : ℝ) * L)}
  let S₂ : Set Cartesian := {y : Cartesian | y 2 ∈ Ico (((n + 1 : ℤ) : ℝ) * L) (c + L)}
  let T₁ : Set Cartesian := {y : Cartesian | y 2 ∈ Ico t L}
  let T₂ : Set Cartesian := {y : Cartesian | y 2 ∈ Ico 0 t}
  have hSUnion : S₁ ∪ S₂ = {y : Cartesian | y 2 ∈ Ico c (c + L)} := by
    ext y
    simp only [S₁, S₂, mem_union, mem_ofPred_eq, mem_Ico]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans_le hcPlus⟩
      · exact ⟨hcLe.trans h1, h2⟩
    · intro ⟨h1, h2⟩
      by_cases hy : y 2 < ((n + 1 : ℤ) : ℝ) * L
      · exact Or.inl ⟨h1, hy⟩
      · exact Or.inr ⟨not_lt.mp hy, h2⟩
  have hTUnion : T₂ ∪ T₁ = {y : Cartesian | y 2 ∈ Ico 0 L} := by
    ext y
    simp only [T₁, T₂, mem_union, mem_ofPred_eq, mem_Ico]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans htMem.2⟩
      · exact ⟨htMem.1.trans h1, h2⟩
    · intro ⟨h1, h2⟩
      by_cases hy : y 2 < t
      · exact Or.inl ⟨h1, hy⟩
      · exact Or.inr ⟨not_lt.mp hy, h2⟩
  have hSDisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun y h1 h2 =>
    not_lt_of_ge h2.1 h1.2
  have hTDisj : Disjoint T₂ T₁ := Set.disjoint_left.mpr fun y h1 h2 =>
    not_lt_of_ge h2.1 h1.2
  let e₁ : Cartesian ≃ₜ Cartesian := Homeomorph.addRight (axialShiftVec ((n : ℝ) * L))
  let e₂ : Cartesian ≃ₜ Cartesian := Homeomorph.addRight (axialShiftVec (((n + 1 : ℤ) : ℝ) * L))
  have hMP₁ : MeasurePreserving e₁ volume volume :=
    measurePreserving_add_right volume (axialShiftVec ((n : ℝ) * L))
  have hMP₂ : MeasurePreserving e₂ volume volume :=
    measurePreserving_add_right volume (axialShiftVec (((n + 1 : ℤ) : ℝ) * L))
  have hPre₁ : e₁ ⁻¹' S₁ = T₁ := by
    ext y
    simp only [e₁, S₁, T₁, mem_preimage, Homeomorph.coe_addRight, mem_ofPred_eq,
      PiLp.add_apply, axialShiftVec_apply, ↓reduceIte, mem_Ico]
    push_cast
    constructor <;> intro hy <;> constructor <;> dsimp only [t] at * <;> linarith
  have hPre₂ : e₂ ⁻¹' S₂ = T₂ := by
    ext y
    simp only [e₂, S₂, T₂, mem_preimage, Homeomorph.coe_addRight, mem_ofPred_eq,
      PiLp.add_apply, axialShiftVec_apply, ↓reduceIte, mem_Ico]
    push_cast
    constructor <;> intro hy <;> constructor <;> dsimp only [t] at * <;> linarith
  have hIntT₁ : IntegrableOn F T₁ :=
    hInt0.mono_set (by rw [← hTUnion]; exact subset_union_right)
  have hIntT₂ : IntegrableOn F T₂ :=
    hInt0.mono_set (by rw [← hTUnion]; exact subset_union_left)
  have hEq₁ : (∫ y in T₁, F y) = ∫ y in S₁, F y := by
    have h := hMP₁.setIntegral_preimage_emb e₁.measurableEmbedding F S₁
    rw [hPre₁] at h
    simpa only [e₁, Homeomorph.coe_addRight, hF_per n] using h
  have hEq₂ : (∫ y in T₂, F y) = ∫ y in S₂, F y := by
    have h := hMP₂.setIntegral_preimage_emb e₂.measurableEmbedding F S₂
    rw [hPre₂] at h
    simpa only [e₂, Homeomorph.coe_addRight, hF_per (n + 1)] using h
  have hIntS₁ : IntegrableOn F S₁ := by
    refine (hMP₁.integrableOn_comp_preimage e₁.measurableEmbedding (s := S₁) (f := F)).mp ?_
    rw [hPre₁]
    simpa only [e₁, Homeomorph.coe_addRight, Function.comp_def, hF_per n] using hIntT₁
  have hIntS₂ : IntegrableOn F S₂ := by
    refine (hMP₂.integrableOn_comp_preimage e₂.measurableEmbedding (s := S₂) (f := F)).mp ?_
    rw [hPre₂]
    simpa only [e₂, Homeomorph.coe_addRight, Function.comp_def, hF_per (n + 1)] using hIntT₂
  rw [← hSUnion, setIntegral_union hSDisj (hMeasIco _ _) hIntS₁ hIntS₂,
    ← hTUnion, setIntegral_union hTDisj (hMeasIco _ _) hIntT₂ hIntT₁,
    hEq₁, hEq₂, add_comm]

theorem classicalStokes_axialTranslate {L η γ : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ 2 (liftCircle L h)) (hp : ∀ z : AddCircle L, 0 < h z)
    {u : Velocity L} {p : Pressure L}
    (hs : ClassicalStokes η γ h u p) (s : ℝ) :
    ClassicalStokes η γ (axialTranslate s h)
      (fun q : PeriodicSpace L => u (q.1, q.2 + (s : AddCircle L)))
      (fun q : PeriodicSpace L => p (q.1, q.2 + (s : AddCircle L))) := by
  let u_s : Velocity L := fun q => u (q.1, q.2 + (s : AddCircle L))
  let p_s : Pressure L := fun q => p (q.1, q.2 + (s : AddCircle L))
  let shift (x : Cartesian) : Cartesian := x + axialShiftVec s
  have hShiftCont : Continuous shift := continuous_id.add continuous_const
  have hShiftCD : ContDiff ℝ ⊤ shift := contDiff_id.add contDiff_const
  have huEq : liftField L u_s = fun x => liftField L u (shift x) := by
    funext x
    change u ((periodicProjection L x).1, (periodicProjection L x).2 + (s : AddCircle L)) =
      u (periodicProjection L (x + axialShiftVec s))
    rw [periodicProjection_add_axialShiftVec]
  have hpEq : liftField L p_s = fun x => liftField L p (shift x) := by
    funext x
    change p ((periodicProjection L x).1, (periodicProjection L x).2 + (s : AddCircle L)) =
      p (periodicProjection L (x + axialShiftVec s))
    rw [periodicProjection_add_axialShiftVec]
  have hContH : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  have hContHs : Continuous (axialTranslate s h) :=
    hContH.comp (continuous_id.add continuous_const)
  have hPreT : liftedTube (axialTranslate s h) = shift ⁻¹' liftedTube h := by
    ext x; exact mem_liftedTube_axialTranslate s h x
  have hPreCl : liftedClosedTube (axialTranslate s h) = shift ⁻¹' liftedClosedTube h := by
    ext x; exact mem_liftedClosedTube_axialTranslate s h x
  have hPreSurf : liftedSurface (axialTranslate s h) = shift ⁻¹' liftedSurface h := by
    ext x; exact mem_liftedSurface_axialTranslate s h x
  have hMapT : MapsTo shift (liftedTube (axialTranslate s h)) (liftedTube h) := by
    intro x hx; rwa [hPreT] at hx
  have hMapCl : MapsTo shift (liftedClosedTube (axialTranslate s h)) (liftedClosedTube h) := by
    intro x hx; rwa [hPreCl] at hx
  have hOpenT : IsOpen (liftedTube h) := isOpen_liftedTube hContH
  have hOpenTs : IsOpen (liftedTube (axialTranslate s h)) := isOpen_liftedTube hContHs
  have hDiffHs : Differentiable ℝ (liftCircle L (axialTranslate s h)) :=
    (contDiff_axialTranslate s hh).differentiable (by positivity)
  have hUniqueCl : UniqueDiffOn ℝ (liftedClosedTube (axialTranslate s h)) :=
    uniqueDiffOn_liftedClosedTube hContHs (fun z => hp _) hDiffHs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [huEq]
    exact hs.velocityInterior.comp (hShiftCD.contDiffOn.of_le le_top) hMapT
  · rw [huEq]
    exact hs.velocityClosure.comp (hShiftCD.contDiffOn.of_le le_top) hMapCl
  · rw [hpEq]
    exact hs.pressureInterior.comp (hShiftCD.contDiffOn.of_le le_top) hMapT
  · rw [hpEq]
    exact hs.pressureClosure.comp hShiftCont.continuousOn hMapCl
  · intro q hq θ
    have hq' : (q.1, q.2 + (s : AddCircle L)) ∈ closure (tube h) := by
      change q ∈ periodicShiftHomeo L s ⁻¹' closure (tube h)
      rwa [periodicShiftHomeo_closure_tube s h]
    exact hs.axisymmetric _ hq' θ
  · intro q hq
    have hq' : (q.1, q.2 + (s : AddCircle L)) ∈ closure (tube h) := by
      change q ∈ periodicShiftHomeo L s ⁻¹' closure (tube h)
      rwa [periodicShiftHomeo_closure_tube s h]
    exact hs.swirlFree _ hq'
  · intro x hx
    have hx' : shift x ∈ liftedTube h := hMapT hx
    have hLap : InnerProductSpace.laplacianWithin (liftField L u_s)
        (liftedTube (axialTranslate s h)) x =
        InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) (shift x) := by
      rw [huEq]
      exact laplacianWithin_comp_addRight hOpenTs hOpenT hx hx' hPreT hs.velocityInterior
    have hGrad : gradientWithin (liftField L p_s) (liftedTube (axialTranslate s h)) x =
        gradientWithin (liftField L p) (liftedTube h) (shift x) := by
      rw [hpEq]
      refine gradientWithin_comp_addRight hPreT (hOpenTs.uniqueDiffWithinAt hx) ?_
      exact (hs.pressureInterior.differentiableOn one_ne_zero) (shift x) hx'
    rw [hLap, hGrad]
    exact hs.momentum (shift x) hx'
  · intro x hx
    have hx' : shift x ∈ liftedTube h := hMapT hx
    have hFd : fderivWithin ℝ (liftField L u_s) (liftedTube (axialTranslate s h)) x =
        fderivWithin ℝ (liftField L u) (liftedTube h) (shift x) := by
      rw [huEq]
      refine fderivWithin_comp_addRight hPreT (hOpenTs.uniqueDiffWithinAt hx) ?_
      exact (hs.velocityInterior.differentiableOn (by positivity)) (shift x) hx'
    rw [hFd]
    exact hs.incompressible (shift x) hx'
  · intro x hx
    have hx' : shift x ∈ liftedSurface h := (mem_liftedSurface_axialTranslate s h x).mp hx
    have hxCl' : shift x ∈ liftedClosedTube h := by
      change periodicProjection L (shift x) ∈ closure (tube h)
      exact frontier_subset_closure hx'
    have hxCl : x ∈ liftedClosedTube (axialTranslate s h) := by
      rwa [mem_liftedClosedTube_axialTranslate]
    have hFd : fderivWithin ℝ (liftField L u_s) (liftedClosedTube (axialTranslate s h)) x =
        fderivWithin ℝ (liftField L u) (liftedClosedTube h) (shift x) := by
      rw [huEq]
      refine fderivWithin_comp_addRight hPreCl (hUniqueCl x hxCl) ?_
      exact (hs.velocityClosure.differentiableOn one_ne_zero) (shift x) hxCl'
    have hLiftEq : liftCircle L (axialTranslate s h) = fun z => liftCircle L h (z + s) :=
      funext (liftCircle_axialTranslate s h)
    have hShift2 : (shift x) 2 = x 2 + s := by simp [shift, PiLp.add_apply]
    have hDer1 : deriv (liftCircle L (axialTranslate s h)) (x 2) =
        deriv (liftCircle L h) ((shift x) 2) := by
      rw [hLiftEq, deriv_comp_add_const, hShift2]
    have hDer2 : deriv (deriv (liftCircle L (axialTranslate s h))) (x 2) =
        deriv (deriv (liftCircle L h)) ((shift x) 2) := by
      have hFun : deriv (liftCircle L (axialTranslate s h)) =
          fun z => deriv (liftCircle L h) (z + s) := by
        ext z; rw [hLiftEq, deriv_comp_add_const]
      rw [hFun, deriv_comp_add_const, hShift2]
    have hNorm : outwardNormal (axialTranslate s h) (periodicProjection L x).1 (x 2) =
        outwardNormal h (periodicProjection L (shift x)).1 ((shift x) 2) := by
      unfold outwardNormal
      have hTrans : (periodicProjection L (shift x)).1 = (periodicProjection L x).1 := by
        rw [periodicProjection_add_axialShiftVec]
      have hVal : liftCircle L (axialTranslate s h) (x 2) = liftCircle L h ((shift x) 2) := by
        rw [liftCircle_axialTranslate, hShift2]
      rw [hTrans, hVal, hDer1]
    have hCurv : curvature (axialTranslate s h) (x 2) = curvature h ((shift x) 2) := by
      unfold curvature
      have hVal : liftCircle L (axialTranslate s h) (x 2) = liftCircle L h ((shift x) 2) := by
        rw [liftCircle_axialTranslate, hShift2]
      rw [hVal, hDer1, hDer2]
    have hpVal : liftField L p_s x = liftField L p (shift x) := by rw [hpEq]
    dsimp only
    rw [hpVal, hFd, hNorm, hCurv]
    exact hs.traction (shift x) hx'
  · rw [integral_fundamentalTube_axialTranslate hContH hs.velocityClosure.continuousOn s]
    exact hs.axialNormalization

theorem liftCircle_graphVelocity_axialTranslate {L η γ ν : ℝ} [Fact (0 < L)]
    (hη : 0 < η) {G : LittleHolder L 3 ν → LittleHolder L 2 ν}
    (hG : Lemma03Statement.RepresentsStokesGraphVelocity η γ ν G)
    {g : LittleHolder L 3 ν} (hg : ∀ z : AddCircle L, 0 < g z)
    {u : Velocity L} {p : Pressure L} (hs : ClassicalStokes η γ (fun z => g z) u p)
    (s z : ℝ) :
    liftCircle L (G (translateLittleHolder s g)) z =
      kinematicVelocity (fun x => g x) u (z + s) := by
  have hgPos : ∀ x : AddCircle L, 0 < (translateLittleHolder s g) x := fun x => hg _
  obtain ⟨u', p', hcs', hkin'⟩ := hG (translateLittleHolder s g) hgPos
  have hs' := classicalStokes_axialTranslate (g.val.property.1.of_le (by norm_num)) hg hs s
  have hSame := classicalStokes_kinematicVelocity_eq hη (translateLittleHolder s g) hgPos hcs' hs' z
  rw [hkin' z, hSame]
  unfold kinematicVelocity
  have hLift : liftCircle L (axialTranslate s fun x => g x) =
      fun x => liftCircle L (fun x => g x) (x + s) :=
    funext (liftCircle_axialTranslate s fun x => g x)
  have hDer : deriv (liftCircle L (axialTranslate s fun x => g x)) z =
      deriv (liftCircle L fun x => g x) (z + s) := by
    rw [hLift, deriv_comp_add_const]
  change radialVelocity (fun q => u (q.1, q.2 + (s : AddCircle L)))
        (WithLp.toLp 2 ![liftCircle L (axialTranslate s fun x => g x) z, 0], (z : AddCircle L)) -
      deriv (liftCircle L (axialTranslate s fun x => g x)) z *
        axialVelocity (fun q => u (q.1, q.2 + (s : AddCircle L)))
          (WithLp.toLp 2 ![liftCircle L (axialTranslate s fun x => g x) z, 0], (z : AddCircle L)) =
    radialVelocity u
        (WithLp.toLp 2 ![liftCircle L (fun x => g x) (z + s), 0], ((z + s : ℝ) : AddCircle L)) -
      deriv (liftCircle L fun x => g x) (z + s) *
        axialVelocity u
          (WithLp.toLp 2 ![liftCircle L (fun x => g x) (z + s), 0], ((z + s : ℝ) : AddCircle L))
  rw [liftCircle_axialTranslate, hDer]
  simp only [radialVelocity, axialVelocity, AddCircle.coe_add]

theorem isPositiveStokesEvolution_axialTranslate {L η γ α T : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} {h : ℝ → AddCircle L → ℝ}
    (he : IsPositiveStokesEvolution η γ α T h₀ h) (s : ℝ) :
    IsPositiveStokesEvolution η γ α T (axialTranslate s h₀) (fun t => axialTranslate s (h t)) := by
  rcases he with ⟨hInit, hPos, hReg, u, p, hStokes, hKin⟩
  refine ⟨?_, ?_, ?_, fun t q => u t (q.1, q.2 + (s : AddCircle L)),
      fun t q => p t (q.1, q.2 + (s : AddCircle L)), ?_, ?_⟩
  · ext z; simp [axialTranslate, hInit]
  · intro t ht z; exact hPos t ht (z + (s : AddCircle L))
  · rcases hReg with ⟨v₃, v₂, d₂, hv₃, hv₂, hd₂, hVals, hDer⟩
    let S₃ := translateLittleHolder (L := L) (k := 3) (α := α) s
    let S₂ := translateLittleHolder (L := L) (k := 2) (α := α) s
    refine ⟨fun t => S₃ (v₃ t), fun t => S₂ (v₂ t), fun t => S₂ (d₂ t),
      S₃.continuous.comp_continuousOn hv₃, S₂.continuous.comp_continuousOn hv₂,
      S₂.continuous.comp_continuousOn hd₂, ?_, ?_⟩
    · intro t ht
      constructor
      · ext z; exact congrFun (hVals t ht).1 (z + (s : AddCircle L))
      · ext z; exact congrFun (hVals t ht).2 (z + (s : AddCircle L))
    · intro t ht
      exact (S₂.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt
        t (hDer t ht))
  · intro t ht
    rcases hReg with ⟨v₃, _, _, _, _, _, hVals, _⟩
    have hV3 : ContDiff ℝ 2 (liftCircle L (h t)) := by
      have heq : h t = fun z => v₃ t z := (hVals t ht).1.symm
      rw [heq]
      exact (v₃ t).val.property.1.of_le (by norm_num)
    exact classicalStokes_axialTranslate hV3 (hPos t ht) (hStokes t ht) s
  · intro t ht z
    have hLift : (fun τ => liftCircle L (axialTranslate s (h τ)) z) =
        fun τ => liftCircle L (h τ) (z + s) :=
      funext fun τ => liftCircle_axialTranslate s (h τ) z
    rw [hLift]
    have hK := hKin t ht (z + s)
    refine hK.congr_deriv ?_
    unfold kinematicVelocity
    have hLiftT : liftCircle L (axialTranslate s (h t)) z = liftCircle L (h t) (z + s) :=
      liftCircle_axialTranslate s (h t) z
    have hDerT : deriv (liftCircle L (axialTranslate s (h t))) z =
        deriv (liftCircle L (h t)) (z + s) := by
      have hFun : liftCircle L (axialTranslate s (h t)) =
          fun x => liftCircle L (h t) (x + s) :=
        funext (liftCircle_axialTranslate s (h t))
      rw [hFun, deriv_comp_add_const]
    change radialVelocity (u t)
          (WithLp.toLp 2 ![liftCircle L (h t) (z + s), 0], ((z + s : ℝ) : AddCircle L)) -
        deriv (liftCircle L (h t)) (z + s) *
          axialVelocity (u t)
            (WithLp.toLp 2 ![liftCircle L (h t) (z + s), 0], ((z + s : ℝ) : AddCircle L)) =
      radialVelocity (fun q => u t (q.1, q.2 + (s : AddCircle L)))
          (WithLp.toLp 2 ![liftCircle L (axialTranslate s (h t)) z, 0], (z : AddCircle L)) -
        deriv (liftCircle L (axialTranslate s (h t))) z *
          axialVelocity (fun q => u t (q.1, q.2 + (s : AddCircle L)))
            (WithLp.toLp 2 ![liftCircle L (axialTranslate s (h t)) z, 0], (z : AddCircle L))
    rw [hLiftT, hDerT]
    simp [radialVelocity, axialVelocity]

/-! ## Section 3: Local fixed-point contraction and analytic dependence -/

private def fixedPointMap {L ν : ℝ} [Fact (0 < L)] {hν₀ : 0 < ν} {hν₁ : ν < 1}
    {A : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν}
    (S : LinearSolverData hν₀ hν₁ A 1)
    (G : LittleHolder L 3 ν → LittleHolder L 2 ν)
    {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) :
    (LittleHolder L 3 ν × ℝ × ℝ) × C(Set.Icc (0 : ℝ) T, LittleHolder L 3 ν) →
      C(Set.Icc (0 : ℝ) T, LittleHolder L 3 ν) :=
  fun p =>
    linInit S hT hT1 p.1.1 +
      linForce S hT hT1
        (p.1.2.1 • postCompNear (K := Set.Icc (0 : ℝ) T) G p.2 +
          p.1.2.2 • (axialDerivative (L := L) (k := 2) (α := ν)).compLeftContinuous
            ℝ (Set.Icc (0 : ℝ) T) p.2 -
          A.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) p.2)

private theorem exists_uniform_local_contraction_data
    {L ν : ℝ} [Fact (0 < L)] (hν₀ : 0 < ν) (hν₁ : ν < 1)
    {G : LittleHolder L 3 ν → LittleHolder L 2 ν}
    (hGAn : ∀ h₀ : LittleHolder L 3 ν, (∀ z, 0 < h₀ z) → AnalyticAt ℝ G h₀)
    (x₀ : LittleHolder L 3 ν) (hx₀ : ∀ z, 0 < x₀ z)
    {q₀ : ℝ} (hq₀ : 0 < q₀) (b₀ : ℝ)
    (S : LinearSolverData hν₀ hν₁
      (q₀ • fderiv ℝ G x₀ + b₀ • axialDerivative (L := L) (k := 2) (α := ν)) 1) :
    ∃ (r₁ : ℝ) (δ_y δ_qb T₁ : ℝ),
      0 < r₁ ∧ 0 < δ_y ∧ 0 < δ_qb ∧ 0 < T₁ ∧ T₁ ≤ 1 ∧
      (∀ (v_val : LittleHolder L 3 ν), v_val ∈ Metric.closedBall x₀ r₁ → ∀ z, 0 < v_val z) ∧
      (∀ {T : ℝ} (_hT : 0 ≤ T) (_hT₁ : T ≤ T₁),
        ∀ v ∈ Metric.closedBall (ContinuousMap.const (Set.Icc (0 : ℝ) T) x₀) r₁,
          (∀ t : Set.Icc (0 : ℝ) T, ∀ z, 0 < v t z) ∧
          (∀ t : Set.Icc (0 : ℝ) T, postCompNear (K := Set.Icc (0 : ℝ) T) G v t = G (v t)) ∧
          Continuous (fun t : Set.Icc (0 : ℝ) T => G (v t)) ∧
          AnalyticAt ℝ (postCompNear (K := Set.Icc (0 : ℝ) T) G) v) ∧
      (∀ {T : ℝ} (hT : 0 ≤ T) (_hT₁ : T ≤ T₁) (hT1 : T ≤ 1),
        ∀ (y : LittleHolder L 3 ν) (q b : ℝ),
          y ∈ Metric.closedBall x₀ δ_y → |q - q₀| ≤ δ_qb → |b - b₀| ≤ δ_qb →
          (∀ v ∈ Metric.closedBall (ContinuousMap.const (Set.Icc (0 : ℝ) T) x₀) r₁,
            AnalyticAt ℝ (fixedPointMap S G hT hT1) ((y, q, b), v) ∧
            ‖(fderiv ℝ (fixedPointMap S G hT hT1) ((y, q, b), v)).comp
              (ContinuousLinearMap.inr ℝ (LittleHolder L 3 ν × ℝ × ℝ)
                C(Set.Icc (0 : ℝ) T, LittleHolder L 3 ν))‖ ≤ 1 / 4 ∧
            HasFDerivAt (fun u => fixedPointMap S G hT hT1 ((y, q, b), u))
              (fderiv ℝ (fun u => fixedPointMap S G hT hT1 ((y, q, b), u)) v) v ∧
            ‖fderiv ℝ (fun u => fixedPointMap S G hT hT1 ((y, q, b), u)) v‖ ≤ 1 / 4) ∧
          ‖fixedPointMap S G hT hT1 ((y, q, b), ContinuousMap.const (Set.Icc (0 : ℝ) T) x₀) -
            ContinuousMap.const (Set.Icc (0 : ℝ) T) x₀‖ < (3 / 8) * r₁) := by
  classical
  let D : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν := axialDerivative
  let A : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν := q₀ • fderiv ℝ G x₀ + b₀ • D
  have hSC : 0 < S.C := S.hC
  obtain ⟨p, rG, hpG⟩ := hGAn x₀ hx₀
  have hrG_pos : 0 < rG := hpG.r_pos
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ : ∃ r₀ : ℝ≥0, 0 < r₀ ∧ (r₀ : ℝ≥0∞) < rG := by
    have hrne : (0 : ℝ≥0∞) < min rG 1 := lt_min hrG_pos zero_lt_one
    obtain ⟨a, ha₀, ha₁⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hrne
    exact ⟨a, by exact_mod_cast ha₀, ha₁.trans_le (min_le_left _ _)⟩
  obtain ⟨δ_pos, hδ_pos, c_pos, hc_pos, hBallPos⟩ := exists_pos_lowerBound_ball x₀ hx₀
  have hAnFderiv : AnalyticAt ℝ (fderiv ℝ G) x₀ :=
    (hpG.analyticOnNhd.fderiv x₀ (Metric.mem_eball_self hrG_pos))
  have hContFderiv : ContinuousAt (fderiv ℝ G) x₀ := hAnFderiv.continuousAt
  let ε_der : ℝ := 1 / (24 * q₀ * S.C)
  have hε_der : 0 < ε_der := by positivity
  obtain ⟨δ_der, hδ_der, hDerBound⟩ :=
    Metric.continuousAt_iff.mp hContFderiv ε_der hε_der
  let r₁ : ℝ := min ((r₀ : ℝ) / 2) (min (δ_pos / 2) (δ_der / 2))
  have hr₁_pos : 0 < r₁ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hr₁_lt_r₀ : r₁ < (r₀ : ℝ) :=
    (min_le_left _ _).trans_lt (half_lt_self (by exact_mod_cast hr₀_pos))
  have hr₁_lt_pos : r₁ < δ_pos :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ_pos)
  have hr₁_lt_der : r₁ < δ_der :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ_der)
  let M_G : ℝ := ‖fderiv ℝ G x₀‖ + 1
  have hMG : 0 < M_G := by positivity
  let M_D : ℝ := ‖D‖ + 1
  have hMD : 0 < M_D := by positivity
  let M_Gx : ℝ := ‖G x₀‖ + 1
  have hMGx : 0 < M_Gx := by positivity
  let M_Dx : ℝ := ‖D x₀‖ + 1
  have hMDx : 0 < M_Dx := by positivity
  let δ_y : ℝ := r₁ / (8 * S.C)
  have hδ_y : 0 < δ_y := by positivity
  let δ_qb : ℝ := min (q₀ / 2)
    (min (1 / (12 * S.C * M_G))
      (min (1 / (12 * S.C * M_D))
        (min (r₁ / (16 * S.C * M_Gx)) (r₁ / (16 * S.C * M_Dx)))))
  have hδ_qb : 0 < δ_qb :=
    lt_min (half_pos hq₀)
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  let g₀ : LittleHolder L 2 ν := q₀ • G x₀ + b₀ • D x₀
  obtain ⟨T₁, hT₁_pos, hT₁_le, hSmallT⟩ :=
    norm_linForce_const_lt S one_pos g₀ (show 0 < r₁ / 8 by positivity)
  refine ⟨r₁, δ_y, δ_qb, T₁, hr₁_pos, hδ_y, hδ_qb, hT₁_pos, hT₁_le, ?_, ?_, ?_⟩
  · intro y hy z
    have hyDiff : ‖y - x₀‖ < δ_pos :=
      (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy : ‖y - x₀‖ ≤ r₁).trans_lt
        hr₁_lt_pos
    exact hc_pos.trans_le (hBallPos y hyDiff z)
  · intro T _ _ v hv
    have hvBall : v ∈ Metric.ball (ContinuousMap.const (Set.Icc (0 : ℝ) T) x₀) (r₀ : ℝ) :=
      (Metric.mem_closedBall.mp hv).trans_lt hr₁_lt_r₀
    obtain ⟨hEq, hCont⟩ := postCompNear_eq_on_ball hpG hr₀_lt hvBall
    have hAnG := analyticAt_postCompNear_of_ball hpG hr₀_pos hr₀_lt hvBall
    refine ⟨fun t z => ?_, hEq, hCont, hAnG⟩
    have hvt : ‖v t - x₀‖ < δ_pos :=
      ((ContinuousMap.norm_coe_le_norm (v - ContinuousMap.const (Set.Icc (0 : ℝ) T) x₀) t).trans
        (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hv :
          ‖v - ContinuousMap.const (Set.Icc (0 : ℝ) T) x₀‖ ≤ r₁)).trans_lt hr₁_lt_pos
    exact hc_pos.trans_le (hBallPos (v t) hvt z)
  · intro T hT hT₁ hT1 y q b hy hq hb
    refine ⟨fun v hv => ?_, ?_⟩
    · have hvBall : v ∈ Metric.ball (ContinuousMap.const (Set.Icc (0 : ℝ) T) x₀) (r₀ : ℝ) :=
        (Metric.mem_closedBall.mp hv).trans_lt hr₁_lt_r₀
      have hAnG : AnalyticAt ℝ (postCompNear (K := Set.Icc (0 : ℝ) T) G) v :=
        analyticAt_postCompNear_of_ball hpG hr₀_pos hr₀_lt hvBall
      let p₀ : (LittleHolder L 3 ν × ℝ × ℝ) × C(Set.Icc (0 : ℝ) T, LittleHolder L 3 ν) :=
        ((y, q, b), v)
      have hAnInit : AnalyticAt ℝ (fun p : (LittleHolder L 3 ν × ℝ × ℝ) ×
          C(Set.Icc (0 : ℝ) T, LittleHolder L 3 ν) => linInit S hT hT1 p.1.1) p₀ :=
        ((linInit S hT hT1).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))).analyticAt p₀
      have hAnTerm1 : AnalyticAt ℝ (fun p : (LittleHolder L 3 ν × ℝ × ℝ) ×
          C(Set.Icc (0 : ℝ) T, LittleHolder L 3 ν) =>
            p.1.2.1 • postCompNear (K := Set.Icc (0 : ℝ) T) G p.2) p₀ :=
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ _ _).comp
          (ContinuousLinearMap.fst ℝ _ _))).analyticAt p₀).smul
          (hAnG.comp analyticAt_snd)
      have hAnTerm2 : AnalyticAt ℝ (fun p : (LittleHolder L 3 ν × ℝ × ℝ) ×
          C(Set.Icc (0 : ℝ) T, LittleHolder L 3 ν) =>
            p.1.2.2 • D.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) p.2) p₀ :=
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ _ _).comp
          (ContinuousLinearMap.fst ℝ _ _))).analyticAt p₀).smul
          (((D.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T)).comp
            (ContinuousLinearMap.snd ℝ _ _)).analyticAt p₀)
      have hAnTerm3 : AnalyticAt ℝ (fun p : (LittleHolder L 3 ν × ℝ × ℝ) ×
          C(Set.Icc (0 : ℝ) T, LittleHolder L 3 ν) =>
            A.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) p.2) p₀ :=
        ((A.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T)).comp
          (ContinuousLinearMap.snd ℝ _ _)).analyticAt p₀
      have hAnPhi : AnalyticAt ℝ (fixedPointMap S G hT hT1) p₀ :=
        hAnInit.add (((linForce S hT hT1).analyticAt _).comp
          ((hAnTerm1.add hAnTerm2).sub hAnTerm3))
      let f_u : C(Set.Icc (0 : ℝ) T, LittleHolder L 3 ν) →
          C(Set.Icc (0 : ℝ) T, LittleHolder L 3 ν) :=
        fun u => fixedPointMap S G hT hT1 ((y, q, b), u)
      let inr_clm := ContinuousLinearMap.inr ℝ (LittleHolder L 3 ν × ℝ × ℝ)
        C(Set.Icc (0 : ℝ) T, LittleHolder L 3 ν)
      have hSliceEq : (fderiv ℝ (fixedPointMap S G hT hT1) p₀).comp inr_clm = fderiv ℝ f_u v := by
        have hPath : HasFDerivAt (fun u => ((y, q, b), u)) inr_clm v :=
          (hasFDerivAt_const (y, q, b) v).prodMk (hasFDerivAt_id v)
        exact ((hAnPhi.differentiableAt.hasFDerivAt.comp v hPath).fderiv).symm
      let Dv : C(Set.Icc (0 : ℝ) T, LittleHolder L 3 ν) →L[ℝ]
          C(Set.Icc (0 : ℝ) T, LittleHolder L 3 ν) :=
        (linForce S hT hT1).comp
          (q • fderiv ℝ (postCompNear (K := Set.Icc (0 : ℝ) T) G) v +
            b • D.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) -
            A.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T))
      have hf_uDeriv : HasFDerivAt f_u Dv v := by
        have hD1 := (hAnG.differentiableAt.hasFDerivAt.const_smul q)
        have hD2 := ((D.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T)).hasFDerivAt (x := v)).const_smul b
        have hD3 := (A.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T)).hasFDerivAt (x := v)
        exact ((linForce S hT hT1).hasFDerivAt.comp v ((hD1.add hD2).sub hD3)).const_add
          (linInit S hT hT1 y)
      have hf_uEq : fderiv ℝ f_u v = Dv := hf_uDeriv.fderiv
      have hNormDv : ‖Dv‖ ≤ 1 / 4 := by
        have hA_eq : A.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) =
            q₀ • postCompCLM (K := Set.Icc (0 : ℝ) T) (fderiv ℝ G x₀) +
              b₀ • D.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) := by
          ext w t
          change (q₀ • fderiv ℝ G x₀ + b₀ • D) (w t) =
            q₀ • (fderiv ℝ G x₀) (w t) + b₀ • D (w t)
          rfl
        have hInnerEq :
            q • fderiv ℝ (postCompNear (K := Set.Icc (0 : ℝ) T) G) v +
              b • D.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) -
              A.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) =
            q • (fderiv ℝ (postCompNear (K := Set.Icc (0 : ℝ) T) G) v -
              postCompCLM (K := Set.Icc (0 : ℝ) T) (fderiv ℝ G x₀)) +
            (q - q₀) • postCompCLM (K := Set.Icc (0 : ℝ) T) (fderiv ℝ G x₀) +
            (b - b₀) • D.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) := by
          rw [hA_eq]
          ext1 w
          simp only [add_apply, sub_apply, smul_apply]
          module
        have hDerClose : ∀ z ∈ Metric.closedBall x₀ r₁,
            ‖fderiv ℝ G z - fderiv ℝ G x₀‖ ≤ ε_der := fun z hz => by
          simpa only [dist_eq_norm] using
            (hDerBound ((Metric.mem_closedBall.mp hz).trans_lt hr₁_lt_der)).le
        have hTerm1Der := norm_fderiv_postCompNear_sub_le hpG hr₀_pos hr₀_lt hr₁_lt_r₀
          hε_der.le hDerClose hv
        have hqLe : |q| ≤ 2 * q₀ := by
          have hq1 : |q - q₀| ≤ q₀ / 2 := hq.trans (min_le_left _ _)
          have hq2 := (abs_sub_le_iff.mp hq1).1
          have hq3 := (abs_sub_le_iff.mp hq1).2
          rw [abs_le]
          constructor <;> linarith
        have hqDiff : |q - q₀| ≤ 1 / (12 * S.C * M_G) :=
          hq.trans ((min_le_right _ _).trans (min_le_left _ _))
        have hbDiff : |b - b₀| ≤ 1 / (12 * S.C * M_D) :=
          hb.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        let M₁ := fderiv ℝ (postCompNear (K := Set.Icc (0 : ℝ) T) G) v -
          postCompCLM (K := Set.Icc (0 : ℝ) T) (fderiv ℝ G x₀)
        let M₂ := postCompCLM (K := Set.Icc (0 : ℝ) T) (fderiv ℝ G x₀)
        let M₃ := D.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T)
        have h1 : ‖q • M₁‖ ≤ 1 / (12 * S.C) := by
          calc
            ‖q • M₁‖ ≤ |q| * ‖M₁‖ :=
              (ContinuousLinearMap.opNorm_smul_le q M₁).trans_eq (by rw [Real.norm_eq_abs])
            _ ≤ (2 * q₀) * ε_der := mul_le_mul hqLe hTerm1Der (norm_nonneg M₁) (by positivity)
            _ = 1 / (12 * S.C) := by
              dsimp only [ε_der]; field_simp [hq₀.ne', hSC.ne']; norm_num
        have h2 : ‖(q - q₀) • M₂‖ ≤ 1 / (12 * S.C) := by
          calc
            ‖(q - q₀) • M₂‖ ≤ |q - q₀| * ‖M₂‖ :=
              (ContinuousLinearMap.opNorm_smul_le (q - q₀) M₂).trans_eq (by rw [Real.norm_eq_abs])
            _ ≤ (1 / (12 * S.C * M_G)) * M_G :=
              mul_le_mul hqDiff
                ((norm_postCompCLM_le (K := Set.Icc (0 : ℝ) T) (fderiv ℝ G x₀)).trans
                  (by dsimp only [M_G]; linarith))
                (norm_nonneg M₂) (by positivity)
            _ = 1 / (12 * S.C) := by field_simp [hSC.ne', hMG.ne']
        have h3 : ‖(b - b₀) • M₃‖ ≤ 1 / (12 * S.C) := by
          calc
            ‖(b - b₀) • M₃‖ ≤ |b - b₀| * ‖M₃‖ :=
              (ContinuousLinearMap.opNorm_smul_le (b - b₀) M₃).trans_eq (by rw [Real.norm_eq_abs])
            _ ≤ (1 / (12 * S.C * M_D)) * M_D :=
              mul_le_mul hbDiff
                ((norm_compLeftContinuous_le D).trans (by dsimp only [M_D]; linarith))
                (norm_nonneg M₃) (by positivity)
            _ = 1 / (12 * S.C) := by field_simp [hSC.ne', hMD.ne']
        have hIn : ‖q • fderiv ℝ (postCompNear (K := Set.Icc (0 : ℝ) T) G) v +
            b • D.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) -
            A.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T)‖ ≤ 1 / (4 * S.C) := by
          rw [hInnerEq]
          calc
            ‖q • M₁ + (q - q₀) • M₂ + (b - b₀) • M₃‖
              ≤ ‖q • M₁‖ + ‖(q - q₀) • M₂‖ + ‖(b - b₀) • M₃‖ :=
              (ContinuousLinearMap.opNorm_add_le _ _).trans
                (add_le_add (ContinuousLinearMap.opNorm_add_le _ _) le_rfl)
            _ ≤ 1 / (12 * S.C) + 1 / (12 * S.C) + 1 / (12 * S.C) := by gcongr
            _ = 1 / (4 * S.C) := by ring
        calc
          ‖Dv‖ ≤ ‖linForce S hT hT1‖ *
              ‖q • fderiv ℝ (postCompNear (K := Set.Icc (0 : ℝ) T) G) v +
                b • D.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) -
                A.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ S.C * (1 / (4 * S.C)) :=
            mul_le_mul (norm_linForce_le S hT hT1) hIn
              (ContinuousLinearMap.opNorm_nonneg _) hSC.le
          _ = 1 / 4 := by field_simp [hSC.ne']
      refine ⟨hAnPhi, ?_, by rw [hf_uEq]; exact hf_uDeriv, by rw [hf_uEq]; exact hNormDv⟩
      rw [hSliceEq, hf_uEq]
      exact hNormDv
    · let c_x : C(Set.Icc (0 : ℝ) T, LittleHolder L 3 ν) := ContinuousMap.const _ x₀
      have hcMem : c_x ∈ Metric.ball c_x (r₀ : ℝ) := Metric.mem_ball_self (by exact_mod_cast hr₀_pos)
      have hPostC : postCompNear (K := Set.Icc (0 : ℝ) T) G c_x =
          ContinuousMap.const (Set.Icc (0 : ℝ) T) (G x₀) := by
        ext t
        rw [(postCompNear_eq_on_ball hpG hr₀_lt hcMem).1 t]
        rfl
      have hDC : D.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) c_x =
          ContinuousMap.const (Set.Icc (0 : ℝ) T) (D x₀) := by ext t; rfl
      have hAC : A.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) c_x =
          ContinuousMap.const (Set.Icc (0 : ℝ) T) (A x₀) := by ext t; rfl
      have hConstSplit := const_eq_linInit_sub_linForce S hT hT1 x₀
      have hDispEq : fixedPointMap S G hT hT1 ((y, q, b), c_x) - c_x =
          linInit S hT hT1 (y - x₀) +
          linForce S hT hT1 (ContinuousMap.const (Set.Icc (0 : ℝ) T) ((q - q₀) • G x₀)) +
          linForce S hT hT1 (ContinuousMap.const (Set.Icc (0 : ℝ) T) ((b - b₀) • D x₀)) +
          linForce S hT hT1 (ContinuousMap.const (Set.Icc (0 : ℝ) T) g₀) := by
        dsimp only [fixedPointMap, c_x]
        rw [hPostC, hDC, hAC, hConstSplit]
        have hLin1 : linInit S hT hT1 y - linInit S hT hT1 x₀ = linInit S hT hT1 (y - x₀) := by
          rw [map_sub]
        let f₁ := q • ContinuousMap.const (Set.Icc (0 : ℝ) T) (G x₀) +
          b • ContinuousMap.const (Set.Icc (0 : ℝ) T) (D x₀) -
          ContinuousMap.const (Set.Icc (0 : ℝ) T) (A x₀)
        let f₂ := ContinuousMap.const (Set.Icc (0 : ℝ) T) (A x₀)
        have hRHS_f : f₁ + f₂ =
            ContinuousMap.const (Set.Icc (0 : ℝ) T) ((q - q₀) • G x₀) +
            ContinuousMap.const (Set.Icc (0 : ℝ) T) ((b - b₀) • D x₀) +
            ContinuousMap.const (Set.Icc (0 : ℝ) T) g₀ := by
          dsimp only [f₁, f₂]
          rw [sub_add_cancel]
          ext1 t
          simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply,
            ContinuousMap.const_apply, g₀]
          module
        calc
          linInit S hT hT1 y + linForce S hT hT1 f₁ - (linInit S hT hT1 x₀ - linForce S hT hT1 f₂)
            = (linInit S hT hT1 y - linInit S hT hT1 x₀) +
                (linForce S hT hT1 f₁ + linForce S hT hT1 f₂) := by abel
          _ = linInit S hT hT1 (y - x₀) + linForce S hT hT1 (f₁ + f₂) := by
              rw [hLin1, ← map_add]
          _ = linInit S hT hT1 (y - x₀) +
              linForce S hT hT1 (ContinuousMap.const (Set.Icc (0 : ℝ) T) ((q - q₀) • G x₀)) +
              linForce S hT hT1 (ContinuousMap.const (Set.Icc (0 : ℝ) T) ((b - b₀) • D x₀)) +
              linForce S hT hT1 (ContinuousMap.const (Set.Icc (0 : ℝ) T) g₀) := by
              rw [hRHS_f, map_add, map_add]; abel
      have hN1 : ‖linInit S hT hT1 (y - x₀)‖ ≤ r₁ / 8 := by
        calc
          ‖linInit S hT hT1 (y - x₀)‖ ≤ ‖linInit S hT hT1‖ * ‖y - x₀‖ :=
            (linInit S hT hT1).le_opNorm _
          _ ≤ S.C * δ_y :=
            mul_le_mul (norm_linInit_le S hT hT1)
              (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy : ‖y - x₀‖ ≤ δ_y)
              (norm_nonneg _) hSC.le
          _ = r₁ / 8 := by dsimp only [δ_y]; field_simp [hSC.ne']
      have hqB : |q - q₀| ≤ r₁ / (16 * S.C * M_Gx) :=
        hq.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_left _ _))))
      have hbB : |b - b₀| ≤ r₁ / (16 * S.C * M_Dx) :=
        hb.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_right _ _))))
      have hN2 : ‖linForce S hT hT1 (ContinuousMap.const (Set.Icc (0 : ℝ) T) ((q - q₀) • G x₀))‖ ≤
          r₁ / 16 := by
        have hConstNorm : ‖ContinuousMap.const (Set.Icc (0 : ℝ) T) ((q - q₀) • G x₀)‖ ≤
            |q - q₀| * M_Gx := by
          refine (ContinuousMap.norm_le _ (mul_nonneg (abs_nonneg _) hMGx.le)).2 fun _ => ?_
          change ‖(q - q₀) • G x₀‖ ≤ _
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (by dsimp only [M_Gx]; linarith) (abs_nonneg _)
        calc
          ‖linForce S hT hT1 _‖ ≤ ‖linForce S hT hT1‖ * ‖ContinuousMap.const _ ((q - q₀) • G x₀)‖ :=
            (linForce S hT hT1).le_opNorm _
          _ ≤ S.C * (|q - q₀| * M_Gx) :=
            mul_le_mul (norm_linForce_le S hT hT1) hConstNorm (norm_nonneg _) hSC.le
          _ ≤ S.C * ((r₁ / (16 * S.C * M_Gx)) * M_Gx) := by gcongr
          _ = r₁ / 16 := by field_simp [hSC.ne', hMGx.ne']
      have hN3 : ‖linForce S hT hT1 (ContinuousMap.const (Set.Icc (0 : ℝ) T) ((b - b₀) • D x₀))‖ ≤
          r₁ / 16 := by
        have hConstNorm : ‖ContinuousMap.const (Set.Icc (0 : ℝ) T) ((b - b₀) • D x₀)‖ ≤
            |b - b₀| * M_Dx := by
          refine (ContinuousMap.norm_le _ (mul_nonneg (abs_nonneg _) hMDx.le)).2 fun _ => ?_
          change ‖(b - b₀) • D x₀‖ ≤ _
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (by dsimp only [M_Dx]; linarith) (abs_nonneg _)
        calc
          ‖linForce S hT hT1 _‖ ≤ ‖linForce S hT hT1‖ * ‖ContinuousMap.const _ ((b - b₀) • D x₀)‖ :=
            (linForce S hT hT1).le_opNorm _
          _ ≤ S.C * (|b - b₀| * M_Dx) :=
            mul_le_mul (norm_linForce_le S hT hT1) hConstNorm (norm_nonneg _) hSC.le
          _ ≤ S.C * ((r₁ / (16 * S.C * M_Dx)) * M_Dx) := by gcongr
          _ = r₁ / 16 := by field_simp [hSC.ne', hMDx.ne']
      have hN4 : ‖linForce S hT hT1 (ContinuousMap.const (Set.Icc (0 : ℝ) T) g₀)‖ < r₁ / 8 :=
        hSmallT hT hT₁
      rw [hDispEq]
      calc
        ‖linInit S hT hT1 (y - x₀) +
            linForce S hT hT1 (ContinuousMap.const (Set.Icc (0 : ℝ) T) ((q - q₀) • G x₀)) +
            linForce S hT hT1 (ContinuousMap.const (Set.Icc (0 : ℝ) T) ((b - b₀) • D x₀)) +
            linForce S hT hT1 (ContinuousMap.const (Set.Icc (0 : ℝ) T) g₀)‖
          ≤ ‖linInit S hT hT1 (y - x₀)‖ +
              ‖linForce S hT hT1 (ContinuousMap.const (Set.Icc (0 : ℝ) T) ((q - q₀) • G x₀))‖ +
              ‖linForce S hT hT1 (ContinuousMap.const (Set.Icc (0 : ℝ) T) ((b - b₀) • D x₀))‖ +
              ‖linForce S hT hT1 (ContinuousMap.const (Set.Icc (0 : ℝ) T) g₀)‖ := by
            exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
              (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
        _ < r₁ / 8 + r₁ / 16 + r₁ / 16 + r₁ / 8 := by linarith
        _ = (3 / 8) * r₁ := by ring

theorem local_analytic_solution_branch
    {L η γ ν : ℝ} [Fact (0 < L)] (hη : 0 < η) (hγ : 0 < γ) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hL3 : Lemma03Statement.statement)
    {G : LittleHolder L 3 ν → LittleHolder L 2 ν}
    (hG : Lemma03Statement.RepresentsStokesGraphVelocity η γ ν G)
    (hGAn : ∀ h₀ : LittleHolder L 3 ν, (∀ z, 0 < h₀ z) → AnalyticAt ℝ G h₀)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) :
    ∃ (T₀ : ℝ) (hT₀ : 0 < T₀) (U : Set (LittleHolder L 3 ν))
      (S : LittleHolder L 3 ν → C(Icc (0 : ℝ) T₀, LittleHolder L 3 ν))
      (dS : LittleHolder L 3 ν → C(Icc (0 : ℝ) T₀, LittleHolder L 2 ν)),
      IsOpen U ∧ h₀ ∈ U ∧ AnalyticAt ℝ S h₀ ∧ AnalyticAt ℝ dS h₀ ∧
      ∀ g ∈ U, (∀ z, 0 < g z) ∧
        ∃ (T₁ : ℝ) (w : ℝ → AddCircle L → ℝ), T₀ < T₁ ∧
          IsPositiveStokesEvolution η γ ν T₁ (fun z ↦ g z) w ∧
          (∀ t : Icc (0 : ℝ) T₀, (fun z ↦ S g t z) = w t) ∧
          ∀ t : Icc (0 : ℝ) T₀,
            HasDerivWithinAt
              (fun r ↦ lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le
                (IccExtend hT₀.le (S g) r))
              (dS g t) (Icc 0 T₀) (t : ℝ) := by
  let D := axialDerivative (L := L) (k := 2) (α := ν)
  let A := (1 : ℝ) • fderiv ℝ G h₀ + (0 : ℝ) • D
  obtain ⟨Slin, _⟩ : ∃ _S : LinearSolverData hν₀ hν₁ A 1, True :=
    ⟨LinearSolverData.of_lemma03 hη hγ hν₀ hν₁ hL3 hG hh₀ (q₀ := 1) one_pos 0 (Tmax := 1) one_pos,
      trivial⟩
  obtain ⟨r₁, δ_y, δ_qb, T₁, hr₁, hδ_y, hδ_qb, hT₁, hT₁_le, _, hPostEq, hBallData⟩ :=
    exists_uniform_local_contraction_data hν₀ hν₁ hGAn h₀ hh₀ one_pos 0 Slin
  let c₀ : C(Icc (0 : ℝ) T₁, LittleHolder L 3 ν) := ContinuousMap.const _ h₀
  obtain ⟨hBallOp, hDisp⟩ := hBallData hT₁.le le_rfl hT₁_le h₀ 1 0
    (Metric.mem_closedBall_self hδ_y.le) (by simp [hδ_qb.le]) (by simp [hδ_qb.le])
  obtain ⟨v₀, ⟨hv₀Ball, hv₀Fix⟩, _⟩ := existsUnique_path_of_remainder_derivative_bound
    (ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) T₁, LittleHolder L 3 ν))
    (fun u => fixedPointMap Slin G hT₁.le hT₁_le ((h₀, 1, 0), u))
    (fun u => fderiv ℝ (fun u' => fixedPointMap Slin G hT₁.le hT₁_le ((h₀, 1, 0), u')) u)
    0 c₀ (half_pos hr₁).le (show ((1 / 4 : ℝ≥0) : ℝ) < 1 by norm_num)
    (fun v hv =>
      (hBallOp v (Metric.closedBall_subset_closedBall (half_le_self hr₁.le) hv)).2.2.1.hasFDerivWithinAt)
    (fun v hv =>
      (mul_le_mul (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simp)
        (hBallOp v (Metric.closedBall_subset_closedBall (half_le_self hr₁.le) hv)).2.2.2
        (ContinuousLinearMap.opNorm_nonneg _) zero_le_one).trans_eq (one_mul _))
    (by
      have hLe : (3 / 8 : ℝ) * r₁ = (1 - ((1 / 4 : ℝ≥0) : ℝ)) * (r₁ / 2) := by
        norm_num; ring
      simpa only [zero_add, ContinuousLinearMap.id_apply, hLe] using hDisp.le)
  have hv₀Strict : v₀ ∈ Metric.ball c₀ r₁ := by
    rw [Metric.mem_ball]
    exact (Metric.mem_closedBall.mp hv₀Ball).trans_lt (half_lt_self hr₁)
  have hv₀Phi : fixedPointMap Slin G hT₁.le hT₁_le ((h₀, 1, 0), v₀) = v₀ := by
    simpa only [zero_add, ContinuousLinearMap.id_apply] using hv₀Fix.symm
  obtain ⟨hAnΦ, hBound, _, _⟩ :=
    hBallOp v₀ (Metric.ball_subset_closedBall hv₀Strict)
  obtain ⟨V, hV0, hVAn, hVFix, _⟩ :=
    exists_analytic_fixedPoint_near hAnΦ hv₀Phi (hBound.trans_lt (by norm_num))
  let T₀ : ℝ := T₁ / 2
  have hT₀ : 0 < T₀ := half_pos hT₁
  have hT₀T₁ : T₀ ≤ T₁ := half_le_self hT₁.le
  have hT₀_lt : T₀ < T₁ := half_lt_self hT₁
  let liftParam : LittleHolder L 3 ν → LittleHolder L 3 ν × ℝ × ℝ := fun g => (g, 1, 0)
  have hLiftAn : AnalyticAt ℝ liftParam h₀ :=
    analyticAt_id.prod (analyticAt_const.prod analyticAt_const)
  let S_full : LittleHolder L 3 ν → C(Icc (0 : ℝ) T₁, LittleHolder L 3 ν) := V ∘ liftParam
  have hS_fullAn : AnalyticAt ℝ S_full h₀ := hVAn.comp (f := liftParam) hLiftAn
  let S : LittleHolder L 3 ν → C(Icc (0 : ℝ) T₀, LittleHolder L 3 ν) :=
    fun g => restrictPathCLM hT₀T₁ (S_full g)
  have hSAn : AnalyticAt ℝ S h₀ :=
    ((restrictPathCLM (E := LittleHolder L 3 ν) hT₀T₁).analyticAt (S_full h₀)).comp
      (f := S_full) hS_fullAn
  let dS : LittleHolder L 3 ν → C(Icc (0 : ℝ) T₀, LittleHolder L 2 ν) :=
    fun g => postCompNear (K := Icc (0 : ℝ) T₀) G (S g)
  have hS₀Ball : S h₀ ∈ Metric.closedBall (ContinuousMap.const (Icc (0 : ℝ) T₀) h₀) r₁ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hSub : S h₀ - ContinuousMap.const (Icc (0 : ℝ) T₀) h₀ =
        restrictPathCLM hT₀T₁ (v₀ - c₀) := by
      ext t
      change restrictPathCLM hT₀T₁ (V (h₀, 1, 0)) t - h₀ = _
      rw [hV0]
      rfl
    rw [hSub]
    exact (norm_restrictPathCLM_le hT₀T₁ (v₀ - c₀)).trans
      (by simpa only [Metric.mem_closedBall, dist_eq_norm] using
        Metric.ball_subset_closedBall hv₀Strict)
  have hdS_near : AnalyticAt ℝ (postCompNear (K := Icc (0 : ℝ) T₀) G) (S h₀) :=
    (hPostEq hT₀.le hT₀T₁ (S h₀) hS₀Ball).2.2.2
  have hdSAn : AnalyticAt ℝ dS h₀ := hdS_near.comp (f := S) hSAn
  have hNearPos : ∀ᶠ g in 𝓝 h₀, ∀ z, 0 < g z := by
    obtain ⟨δp, hδp, cp, hcp, hBall⟩ := exists_pos_lowerBound_ball h₀ hh₀
    filter_upwards [Metric.ball_mem_nhds h₀ hδp] with g hg z
    exact hcp.trans_le (hBall g (by simpa [Metric.mem_ball, dist_eq_norm] using hg) z)
  have hNearBall : ∀ᶠ g in 𝓝 h₀, S_full g ∈ Metric.closedBall c₀ r₁ := by
    have hTend : Tendsto S_full (𝓝 h₀) (𝓝 v₀) := by
      simpa only [S_full, liftParam, hV0, Function.comp_apply] using hS_fullAn.continuousAt.tendsto
    exact hTend (Metric.closedBall_mem_nhds_of_mem hv₀Strict)
  have hNearFix : ∀ᶠ g in 𝓝 h₀,
      fixedPointMap Slin G hT₁.le hT₁_le (liftParam g, S_full g) = S_full g :=
    hLiftAn.continuousAt.tendsto.eventually hVFix
  obtain ⟨U, hUProp, hUOpen, hh₀U⟩ :=
    eventually_nhds_iff.mp (hNearPos.and (hNearBall.and hNearFix))
  refine ⟨T₀, hT₀, U, S, dS, hUOpen, hh₀U, hSAn, hdSAn, fun g hgU => ?_⟩
  obtain ⟨hgPos, hSgBall, hSgFix⟩ := hUProp g hgU
  obtain ⟨hvPos, hvPostEq, hvCont, _⟩ := hPostEq hT₁.le le_rfl (S_full g) hSgBall
  have hLinEv : Lemma03Statement.IsLinearEvolution hT₁.le hν₀ hν₁ A g
      ((1 : ℝ) • postCompNear (K := Icc (0 : ℝ) T₁) G (S_full g) +
        (0 : ℝ) • D.compLeftContinuous ℝ (Icc (0 : ℝ) T₁) (S_full g) -
        A.compLeftContinuous ℝ (Icc (0 : ℝ) T₁) (S_full g)) (S_full g) :=
    (fixedPoint_iff_isLinearEvolution Slin hT₁.le hT₁_le).mp hSgFix.symm
  have hInit : S_full g ⟨0, left_mem_Icc.mpr hT₁.le⟩ = g := hLinEv.1
  have hDerFull : ∀ t : Icc (0 : ℝ) T₁,
      HasDerivWithinAt
        (fun r => lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le
          (IccExtend hT₁.le (S_full g) r))
        (G (S_full g t)) (Icc 0 T₁) (t : ℝ) := by
    intro t
    have hD := hLinEv.2 t
    have hRhs : A (S_full g t) +
        ((1 : ℝ) • postCompNear (K := Icc (0 : ℝ) T₁) G (S_full g) +
          (0 : ℝ) • D.compLeftContinuous ℝ (Icc (0 : ℝ) T₁) (S_full g) -
          A.compLeftContinuous ℝ (Icc (0 : ℝ) T₁) (S_full g)) t =
        G (S_full g t) := by
      have hEval : ((1 : ℝ) • postCompNear (K := Icc (0 : ℝ) T₁) G (S_full g) +
          (0 : ℝ) • D.compLeftContinuous ℝ (Icc (0 : ℝ) T₁) (S_full g) -
          A.compLeftContinuous ℝ (Icc (0 : ℝ) T₁) (S_full g)) t =
          (1 : ℝ) • postCompNear (K := Icc (0 : ℝ) T₁) G (S_full g) t +
          (0 : ℝ) • (D.compLeftContinuous ℝ (Icc (0 : ℝ) T₁) (S_full g) t) -
          (A.compLeftContinuous ℝ (Icc (0 : ℝ) T₁) (S_full g) t) := rfl
      have hDD : D.compLeftContinuous ℝ (Icc (0 : ℝ) T₁) (S_full g) t = D (S_full g t) := rfl
      have hAA : A.compLeftContinuous ℝ (Icc (0 : ℝ) T₁) (S_full g) t = A (S_full g t) := rfl
      rw [hEval, hDD, hAA, hvPostEq t, one_smul, zero_smul, add_zero]
      abel
    rwa [hRhs] at hD
  let w : ℝ → AddCircle L → ℝ := fun t z => S_full g (projIcc 0 T₁ hT₁.le t) z
  have hwPos : IsPositiveStokesEvolution η γ ν T₁ (fun z => g z) w := by
    have hEv := isPositiveStokesEvolution_of_fixedPoint (hν₀ := hν₀) (hν₁ := hν₁)
      hG hT₁ hvPos hvCont hDerFull
    have hInitFn : (fun z => S_full g ⟨0, left_mem_Icc.mpr hT₁.le⟩ z) = fun z => g z := by
      rw [hInit]
    rwa [hInitFn] at hEv
  refine ⟨hgPos, T₁, w, hT₀_lt, hwPos, fun t => ?_, fun t => ?_⟩
  · have ht1 : (t : ℝ) ∈ Icc 0 T₁ := Icc_subset_Icc_right hT₀T₁ t.2
    have hProj : projIcc 0 T₁ hT₁.le (t : ℝ) = ⟨t.1, ht1⟩ :=
      projIcc_of_mem hT₁.le ht1
    change (fun z => S_full g ⟨t.1, ht1⟩ z) = fun z => S_full g (projIcc 0 T₁ hT₁.le (t : ℝ)) z
    rw [hProj]
  · have ht1 : (t : ℝ) ∈ Icc 0 T₁ := Icc_subset_Icc_right hT₀T₁ t.2
    have hD1 := (hDerFull ⟨t.1, ht1⟩).mono (Icc_subset_Icc_right hT₀T₁)
    have hEqOn : EqOn
        (fun r => lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le
          (IccExtend hT₁.le (S_full g) r))
        (fun r => lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le
          (IccExtend hT₀.le (S g) r))
        (Icc 0 T₀) := by
      intro r hr
      change lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le
          (S_full g (projIcc 0 T₁ hT₁.le r)) =
        lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le
          (S_full g ⟨(projIcc 0 T₀ hT₀.le r).1,
            Icc_subset_Icc_right hT₀T₁ (projIcc 0 T₀ hT₀.le r).2⟩)
      rw [projIcc_of_mem hT₁.le (Icc_subset_Icc_right hT₀T₁ hr),
        projIcc_of_mem hT₀.le hr]
    have hSgBall₀ : S g ∈ Metric.closedBall (ContinuousMap.const (Icc (0 : ℝ) T₀) h₀) r₁ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hSub : S g - ContinuousMap.const (Icc (0 : ℝ) T₀) h₀ =
          restrictPathCLM hT₀T₁ (S_full g - c₀) := by
        ext r; rfl
      rw [hSub]
      exact (norm_restrictPathCLM_le hT₀T₁ _).trans
        (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hSgBall)
    have hDSVal : dS g t = G (S_full g ⟨t.1, ht1⟩) := by
      dsimp only [dS]
      rw [(hPostEq hT₀.le hT₀T₁ (S g) hSgBall₀).2.1 t]
      rfl
    rw [hDSVal]
    exact hD1.congr hEqOn.symm (hEqOn t.2).symm

/-! ## Section 4: Clauses 1--4 of `Prop01Statement.statement` -/

theorem positiveStokesLocalInitialUnique
    {L η γ ν : ℝ} [Fact (0 < L)] (hη : 0 < η) (hγ : 0 < γ) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hL3 : Lemma03Statement.statement)
    {G : LittleHolder L 3 ν → LittleHolder L 2 ν}
    (hG : Lemma03Statement.RepresentsStokesGraphVelocity η γ ν G)
    (hGAn : ∀ h₀ : LittleHolder L 3 ν, (∀ z, 0 < h₀ z) → AnalyticAt ℝ G h₀) :
    PositiveStokesLocalInitialUnique (L := L) η γ ν := by
  intro T S h₀ h g hT hS hh hg
  obtain ⟨v₃h, _, _, _, _, _, hValsH, _⟩ := hh.2.2.1
  let x₀ : LittleHolder L 3 ν := v₃h 0
  have hx₀Eq : (fun z => x₀ z) = h₀ :=
    (hValsH 0 ⟨le_rfl, hT⟩).1.trans hh.1
  have hx₀Pos : ∀ z, 0 < x₀ z := fun z => by
    rw [congrFun hx₀Eq z, ← congrFun hh.1 z]
    exact hh.2.1 0 ⟨le_rfl, hT⟩ z
  let D := axialDerivative (L := L) (k := 2) (α := ν)
  let A := (1 : ℝ) • fderiv ℝ G x₀ + (0 : ℝ) • D
  obtain ⟨Slin, _⟩ : ∃ _S : LinearSolverData hν₀ hν₁ A 1, True :=
    ⟨LinearSolverData.of_lemma03 hη hγ hν₀ hν₁ hL3 hG hx₀Pos (q₀ := 1) one_pos 0
      (Tmax := 1) one_pos, trivial⟩
  obtain ⟨r₁, δ_y, δ_qb, T₁, hr₁, hδ_y, hδ_qb, hT₁, hT₁_le, _, hPostEq, hBallData⟩ :=
    exists_uniform_local_contraction_data hν₀ hν₁ hGAn x₀ hx₀Pos one_pos 0 Slin
  let δ₀ : ℝ := (min T₁ (min T S)) / 2
  have hδ₀ : 0 < δ₀ := half_pos (lt_min hT₁ (lt_min hT hS))
  have hδ₀T : δ₀ < T := (half_lt_self (lt_min hT₁ (lt_min hT hS))).trans_le (min_le_right _ _ |>.trans (min_le_left _ _))
  have hδ₀S : δ₀ < S := (half_lt_self (lt_min hT₁ (lt_min hT hS))).trans_le (min_le_right _ _ |>.trans (min_le_right _ _))
  have hh_cast : IsPositiveStokesEvolution η γ ν T (fun z => x₀ z) h := by
    simpa only [hx₀Eq] using hh
  have hg_cast : IsPositiveStokesEvolution η γ ν S (fun z => x₀ z) g := by
    simpa only [hx₀Eq] using hg
  obtain ⟨vh, hvhEq, hvh0, hvhDer⟩ := fixedPoint_of_isPositiveStokesEvolution (hν₀ := hν₀) (hν₁ := hν₁)
    (fun g hg u₁ p₁ u₂ p₂ h1 h2 => classicalStokes_kinematicVelocity_eq hη g hg h1 h2)
    hG hh_cast hδ₀ hδ₀T
  obtain ⟨vg, hvgEq, hvg0, hvgDer⟩ := fixedPoint_of_isPositiveStokesEvolution (hν₀ := hν₀) (hν₁ := hν₁)
    (fun g hg u₁ p₁ u₂ p₂ h1 h2 => classicalStokes_kinematicVelocity_eq hη g hg h1 h2)
    hG hg_cast hδ₀ hδ₀S
  have hvh_cont : ContinuousAt vh ⟨0, left_mem_Icc.mpr hδ₀.le⟩ := vh.continuous.continuousAt
  have hvg_cont : ContinuousAt vg ⟨0, left_mem_Icc.mpr hδ₀.le⟩ := vg.continuous.continuousAt
  have hNearH : ∀ᶠ t : Icc (0 : ℝ) δ₀ in 𝓝 ⟨0, left_mem_Icc.mpr hδ₀.le⟩, ‖vh t - x₀‖ < r₁ := by
    have hBall0 : vh ⟨0, left_mem_Icc.mpr hδ₀.le⟩ ∈ Metric.ball x₀ r₁ := by
      rw [hvh0]; exact Metric.mem_ball_self hr₁
    exact Filter.Eventually.mono (hvh_cont.tendsto (Metric.isOpen_ball.mem_nhds hBall0)) fun _ ht => by
      simpa only [Metric.mem_ball, dist_eq_norm] using ht
  have hNearG : ∀ᶠ t : Icc (0 : ℝ) δ₀ in 𝓝 ⟨0, left_mem_Icc.mpr hδ₀.le⟩, ‖vg t - x₀‖ < r₁ := by
    have hBall0 : vg ⟨0, left_mem_Icc.mpr hδ₀.le⟩ ∈ Metric.ball x₀ r₁ := by
      rw [hvg0]; exact Metric.mem_ball_self hr₁
    exact Filter.Eventually.mono (hvg_cont.tendsto (Metric.isOpen_ball.mem_nhds hBall0)) fun _ ht => by
      simpa only [Metric.mem_ball, dist_eq_norm] using ht
  obtain ⟨ε₀, hε₀, hSmall⟩ := Metric.eventually_nhds_iff.mp (hNearH.and hNearG)
  let ε : ℝ := min δ₀ (ε₀ / 2)
  have hε : 0 < ε := lt_min hδ₀ (half_pos hε₀)
  have hεδ₀ : ε ≤ δ₀ := min_le_left _ _
  have hεT₁ : ε ≤ T₁ :=
    hεδ₀.trans ((half_le_self (lt_min hT₁ (lt_min hT hS)).le).trans (min_le_left _ _))
  have hε_lt : ε < ε₀ := (min_le_right _ _).trans_lt (half_lt_self hε₀)
  let vh' : C(Icc (0 : ℝ) ε, LittleHolder L 3 ν) := restrictPathCLM hεδ₀ vh
  let vg' : C(Icc (0 : ℝ) ε, LittleHolder L 3 ν) := restrictPathCLM hεδ₀ vg
  have hvh'_ball : vh' ∈ Metric.closedBall (ContinuousMap.const (Icc (0 : ℝ) ε) x₀) r₁ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (ContinuousMap.norm_le _ hr₁.le).2 fun t => ?_
    have hDist : dist (⟨t.1, Icc_subset_Icc_right hεδ₀ t.2⟩ : Icc (0 : ℝ) δ₀)
        ⟨0, left_mem_Icc.mpr hδ₀.le⟩ < ε₀ := by
      change |t.1 - 0| < ε₀
      rw [sub_zero, abs_of_nonneg t.2.1]
      exact t.2.2.trans_lt hε_lt
    exact (hSmall hDist).1.le
  have hvg'_ball : vg' ∈ Metric.closedBall (ContinuousMap.const (Icc (0 : ℝ) ε) x₀) r₁ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (ContinuousMap.norm_le _ hr₁.le).2 fun t => ?_
    have hDist : dist (⟨t.1, Icc_subset_Icc_right hεδ₀ t.2⟩ : Icc (0 : ℝ) δ₀)
        ⟨0, left_mem_Icc.mpr hδ₀.le⟩ < ε₀ := by
      change |t.1 - 0| < ε₀
      rw [sub_zero, abs_of_nonneg t.2.1]
      exact t.2.2.trans_lt hε_lt
    exact (hSmall hDist).2.le
  obtain ⟨hBallOp, hDisp⟩ := hBallData hε.le hεT₁ (hεT₁.trans hT₁_le) x₀ 1 0
    (Metric.mem_closedBall_self hδ_y.le) (by simp [hδ_qb.le]) (by simp [hδ_qb.le])
  obtain ⟨v_u, _, hv_uUniq⟩ := existsUnique_path_of_remainder_derivative_bound
    (ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) ε, LittleHolder L 3 ν))
    (fun u => fixedPointMap Slin G hε.le (hεT₁.trans hT₁_le) ((x₀, 1, 0), u))
    (fun u => fderiv ℝ (fun u' =>
      fixedPointMap Slin G hε.le (hεT₁.trans hT₁_le) ((x₀, 1, 0), u')) u)
    0 (ContinuousMap.const _ x₀) hr₁.le (show ((1 / 4 : ℝ≥0) : ℝ) < 1 by norm_num)
    (fun v hv => (hBallOp v hv).2.2.1.hasFDerivWithinAt)
    (fun v hv =>
      (mul_le_mul (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simp)
        (hBallOp v hv).2.2.2 (ContinuousLinearMap.opNorm_nonneg _) zero_le_one).trans_eq (one_mul _))
    (by
      have hqtr : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
      have hLe : (3 / 8 : ℝ) * r₁ ≤ (1 - ((1 / 4 : ℝ≥0) : ℝ)) * r₁ := by
        rw [hqtr]; linarith [hr₁]
      simpa only [zero_add, ContinuousLinearMap.id_apply] using hDisp.le.trans hLe)
  have mk_fix : ∀ (w : C(Icc (0 : ℝ) δ₀, LittleHolder L 3 ν))
      (hw0 : w ⟨0, left_mem_Icc.mpr hδ₀.le⟩ = x₀)
      (hwDer : ∀ t : Icc (0 : ℝ) δ₀,
        HasDerivWithinAt
          (fun r => lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le
            (IccExtend hδ₀.le w r))
          (G (w t)) (Icc 0 δ₀) (t : ℝ))
      (hwBall : restrictPathCLM hεδ₀ w ∈
        Metric.closedBall (ContinuousMap.const (Icc (0 : ℝ) ε) x₀) r₁),
      fixedPointMap Slin G hε.le (hεT₁.trans hT₁_le)
        ((x₀, 1, 0), restrictPathCLM hεδ₀ w) = restrictPathCLM hεδ₀ w := by
    intro w hw0 hwDer hwBall
    let w' := restrictPathCLM hεδ₀ w
    have hwPost := (hPostEq hε.le hεT₁ w' hwBall).2.1
    have hLin : Lemma03Statement.IsLinearEvolution hε.le hν₀ hν₁ A x₀
        ((1 : ℝ) • postCompNear (K := Icc (0 : ℝ) ε) G w' +
          (0 : ℝ) • D.compLeftContinuous ℝ (Icc (0 : ℝ) ε) w' -
          A.compLeftContinuous ℝ (Icc (0 : ℝ) ε) w') w' := by
      refine ⟨?_, fun t => ?_⟩
      · simpa only [w', restrictPathCLM_apply] using hw0
      · have hDt := (hwDer ⟨t.1, Icc_subset_Icc_right hεδ₀ t.2⟩).mono (Icc_subset_Icc_right hεδ₀)
        have hEqOn : EqOn
            (fun r => lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le (IccExtend hδ₀.le w r))
            (fun r => lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le (IccExtend hε.le w' r))
            (Icc 0 ε) := by
          intro r hr
          change lowerAxialOrder _ _ _ (w (projIcc 0 δ₀ hδ₀.le r)) =
            lowerAxialOrder _ _ _ (w ⟨(projIcc 0 ε hε.le r).1,
              Icc_subset_Icc_right hεδ₀ (projIcc 0 ε hε.le r).2⟩)
          rw [projIcc_of_mem hδ₀.le (Icc_subset_Icc_right hεδ₀ hr), projIcc_of_mem hε.le hr]
        have hD' := hDt.congr hEqOn.symm (hEqOn t.2).symm
        have hRhs : A (w' t) +
            ((1 : ℝ) • postCompNear (K := Icc (0 : ℝ) ε) G w' +
              (0 : ℝ) • D.compLeftContinuous ℝ (Icc (0 : ℝ) ε) w' -
              A.compLeftContinuous ℝ (Icc (0 : ℝ) ε) w') t =
            G (w' t) := by
          have hEval : ((1 : ℝ) • postCompNear (K := Icc (0 : ℝ) ε) G w' +
              (0 : ℝ) • D.compLeftContinuous ℝ (Icc (0 : ℝ) ε) w' -
              A.compLeftContinuous ℝ (Icc (0 : ℝ) ε) w') t =
              (1 : ℝ) • postCompNear (K := Icc (0 : ℝ) ε) G w' t +
              (0 : ℝ) • (D.compLeftContinuous ℝ (Icc (0 : ℝ) ε) w' t) -
              (A.compLeftContinuous ℝ (Icc (0 : ℝ) ε) w' t) := rfl
          have hDD : D.compLeftContinuous ℝ (Icc (0 : ℝ) ε) w' t = D (w' t) := rfl
          have hAA : A.compLeftContinuous ℝ (Icc (0 : ℝ) ε) w' t = A (w' t) := rfl
          rw [hEval, hDD, hAA, hwPost t, one_smul, zero_smul, add_zero]
          abel
        change HasDerivWithinAt _ (G (w' t)) _ _ at hD'
        rwa [hRhs]
    exact ((fixedPoint_iff_isLinearEvolution Slin hε.le (hεT₁.trans hT₁_le)).mpr hLin).symm
  have hvh'_eq : vh' = v_u := hv_uUniq vh'
    ⟨hvh'_ball, by simpa only [zero_add, ContinuousLinearMap.id_apply] using
      (mk_fix vh hvh0 hvhDer hvh'_ball).symm⟩
  have hvg'_eq : vg' = v_u := hv_uUniq vg'
    ⟨hvg'_ball, by simpa only [zero_add, ContinuousLinearMap.id_apply] using
      (mk_fix vg hvg0 hvgDer hvg'_ball).symm⟩
  have hSamePath : vh' = vg' := hvh'_eq.trans hvg'_eq.symm
  refine ⟨ε, hε, fun t ht => ?_⟩
  have htε : t ∈ Icc 0 ε := ⟨ht.1, ht.2.le.trans (min_le_left _ _)⟩
  have htδ₀ : t ∈ Icc 0 δ₀ := Icc_subset_Icc_right hεδ₀ htε
  ext z
  have hPt : vh' ⟨t, htε⟩ z = vg' ⟨t, htε⟩ z := by rw [hSamePath]
  change vh ⟨t, htδ₀⟩ z = vg ⟨t, htδ₀⟩ z at hPt
  rw [← hvhEq ⟨t, htδ₀⟩ z, ← hvgEq ⟨t, htδ₀⟩ z, hPt]

theorem positiveStokesOverlapUnique
    {L η γ ν : ℝ} [Fact (0 < L)] (hη : 0 < η) (hγ : 0 < γ) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hL3 : Lemma03Statement.statement)
    {G : LittleHolder L 3 ν → LittleHolder L 2 ν}
    (hG : Lemma03Statement.RepresentsStokesGraphVelocity η γ ν G)
    (hGAn : ∀ h₀ : LittleHolder L 3 ν, (∀ z, 0 < h₀ z) → AnalyticAt ℝ G h₀) :
    PositiveStokesOverlapUnique (L := L) η γ ν :=
  fun hh hg => eqOn_of_local_initial_unique
    (positiveStokesLocalInitialUnique hη hγ hν₀ hν₁ hL3 hG hGAn) hh hg

theorem exists_unique_maximal_positive_evolution
    {L η γ ν : ℝ} [Fact (0 < L)] (hη : 0 < η) (hγ : 0 < γ) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hL3 : Lemma03Statement.statement)
    {G : LittleHolder L 3 ν → LittleHolder L 2 ν}
    (hG : Lemma03Statement.RepresentsStokesGraphVelocity η γ ν G)
    (hGAn : ∀ h₀ : LittleHolder L 3 ν, (∀ z, 0 < h₀ z) → AnalyticAt ℝ G h₀)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) :
    ∃ (T : WithTop ℝ) (h : ℝ → AddCircle L → ℝ),
      IsUniqueMaximalPositiveEvolution η γ ν T (fun z ↦ h₀ z) h := by
  have hLocal : ∃ T > 0, ∃ h, IsPositiveStokesEvolution η γ ν T (fun z => h₀ z) h := by
    obtain ⟨T₀, hT₀, U, _, _, _, hh₀U, _, _, hSol⟩ :=
      local_analytic_solution_branch hη hγ hν₀ hν₁ hL3 hG hGAn h₀ hh₀
    obtain ⟨_, T₁, w, hT₀T₁, hw, _, _⟩ := hSol h₀ hh₀U
    exact ⟨T₁, hT₀.trans hT₀T₁, w, hw⟩
  rcases exists_maximal_or_global_positiveStokesEvolution
      (positiveStokesOverlapUnique hη hγ hν₀ hν₁ hL3 hG hGAn) hLocal with
    ⟨T, hT, h, he, hMax⟩ | ⟨h, hAll, hUniq⟩
  · refine ⟨(T : WithTop ℝ), h, WithTop.coe_pos.mpr hT, ?_, ?_⟩
    · intro S _ hST
      exact he.restrict (WithTop.coe_le_coe.mp hST)
    · intro S hS g hg
      have hST : S ≤ T := by
        by_contra hNot
        have hTS : T < S := lt_of_not_ge hNot
        exact hMax.2 ⟨S, hTS, g, hg, fun t ht =>
          (hMax.1 S hS g hg) ⟨ht.1, lt_min ht.2 (ht.2.trans hTS)⟩⟩
      refine ⟨WithTop.coe_le_coe.mpr hST, ?_⟩
      intro t ht
      exact (hMax.1 S hS g hg) ⟨ht.1, lt_min (ht.2.trans_le hST) ht.2⟩
  · refine ⟨⊤, h, WithTop.top_pos, fun S hS _ => hAll S hS, ?_⟩
    intro S hS g hg
    exact ⟨le_top, hUniq S hS g hg⟩

theorem clause3_compact_lifetime
    {L η γ ν : ℝ} [Fact (0 < L)] (hη : 0 < η) (hγ : 0 < γ) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hL3 : Lemma03Statement.statement)
    {G : LittleHolder L 3 ν → LittleHolder L 2 ν}
    (hG : Lemma03Statement.RepresentsStokesGraphVelocity η γ ν G)
    (hGAn : ∀ h₀ : LittleHolder L 3 ν, (∀ z, 0 < h₀ z) → AnalyticAt ℝ G h₀)
    (K : Set (LittleHolder L 3 ν)) (hK : IsCompact K) (hKPos : ∀ g ∈ K, ∀ z, 0 < g z) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ g ∈ K,
      ∃ w : ℝ → AddCircle L → ℝ, IsPositiveStokesEvolution η γ ν T₀ (fun z ↦ g z) w := by
  refine exists_uniform_lifetime_of_isCompact hK fun f hf => ?_
  obtain ⟨T₀, hT₀, U, _, _, hUOpen, hfU, _, _, hSol⟩ :=
    local_analytic_solution_branch hη hγ hν₀ hν₁ hL3 hG hGAn f (hKPos f hf)
  refine ⟨U, T₀, hUOpen, hfU, hT₀, fun g hg => ?_⟩
  obtain ⟨_, T₁, w, hT₀T₁, hw, _, _⟩ := hSol g hg.2
  exact ⟨w, hw.restrict hT₀T₁.le⟩

private theorem hasLocalAnalyticRestartPathsOnWindows
    {L η γ ν : ℝ} [Fact (0 < L)] (hη : 0 < η) (hγ : 0 < γ) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hL3 : Lemma03Statement.statement)
    {G : LittleHolder L 3 ν → LittleHolder L 2 ν}
    (hG : Lemma03Statement.RepresentsStokesGraphVelocity η γ ν G)
    (hGAn : ∀ h₀ : LittleHolder L 3 ν, (∀ z, 0 < h₀ z) → AnalyticAt ℝ G h₀)
    {T_fin : ℝ} (_hT_fin : 0 < T_fin) {h₀ : AddCircle L → ℝ} {h : ℝ → AddCircle L → ℝ}
    (he : IsPositiveStokesEvolution η γ ν T_fin h₀ h) :
    HasLocalAnalyticRestartPathsOnWindows (α := ν) h T_fin := by
  intro tStar htStar f ⟨t_w, ht_w, hfEq⟩
  have ht_wIco : t_w ∈ Ico 0 T_fin :=
    ⟨(half_pos htStar.1).le.trans ht_w.1, ht_w.2.trans_lt htStar.2⟩
  have hfPos : ∀ z, 0 < f z := fun z => by
    rw [congrFun hfEq z]
    exact he.2.1 t_w ht_wIco z
  let D := axialDerivative (L := L) (k := 2) (α := ν)
  let A := (1 : ℝ) • fderiv ℝ G f + (0 : ℝ) • D
  obtain ⟨Slin, _⟩ : ∃ _S : LinearSolverData hν₀ hν₁ A 1, True :=
    ⟨LinearSolverData.of_lemma03 hη hγ hν₀ hν₁ hL3 hG hfPos (q₀ := 1) one_pos 0
      (Tmax := 1) one_pos, trivial⟩
  obtain ⟨r₁, δ_y, δ_qb, T₁, hr₁, hδ_y, hδ_qb, hT₁, hT₁_le, _, hPostEq, hBallData⟩ :=
    exists_uniform_local_contraction_data hν₀ hν₁ hGAn f hfPos one_pos 0 Slin
  let T_mid : ℝ := (tStar + T_fin) / 2
  have hSubMid : Icc (tStar / 2) T_mid ⊆ Ico 0 T_fin := fun r hr =>
    ⟨(half_pos htStar.1).le.trans hr.1, hr.2.trans_lt (by dsimp [T_mid]; linarith [htStar.2])⟩
  obtain ⟨v₃, _, _, hv₃, _, _, hVals₃, _⟩ := he.2.2.1
  have hUC := isCompact_Icc.uniformContinuousOn_of_continuous (hv₃.mono hSubMid)
  obtain ⟨δ_t, hδ_t, hUCDist⟩ := Metric.uniformContinuousOn_iff.mp hUC (r₁ / 4) (by positivity)
  let U : Set (LittleHolder L 3 ν) := Metric.ball f (r₁ / 4)
  let ℓ : ℝ := min T₁ (min ((T_fin - tStar) / 2) (δ_t / 2))
  have hℓ : 0 < ℓ := lt_min hT₁ (lt_min (by linarith [htStar.2]) (half_pos hδ_t))
  have hℓT₁ : ℓ ≤ T₁ := min_le_left _ _
  have hℓRoom : ∀ t ∈ Icc (tStar / 2) tStar, t + ℓ < T_fin := fun t ht => by
    have h1 : ℓ ≤ (T_fin - tStar) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [ht.2, htStar.2]
  have hℓδt : ℓ < δ_t := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ_t)
  refine ⟨U, ℓ, Metric.isOpen_ball, Metric.mem_ball_self (by positivity), hℓ, ?_⟩
  intro t htI g hgU hgEq
  have htIco : t ∈ Ico 0 T_fin := ⟨(half_pos htStar.1).le.trans htI.1, htI.2.trans_lt htStar.2⟩
  have hRoom : t + ℓ < T_fin := hℓRoom t htI
  obtain ⟨W, hWCont, hWAff⟩ := exists_continuous_littleHolder_affine_restart_candidate
    ⟨hν₀, hν₁⟩ he.2.2.1 htIco.1 hℓ hRoom
  let Φ : (ℝ × ℝ) × C(Icc (0 : ℝ) ℓ, LittleHolder L 3 ν) →
      C(Icc (0 : ℝ) ℓ, LittleHolder L 3 ν) :=
    fun p => fixedPointMap Slin G hℓ.le (hℓT₁.trans hT₁_le) ((g, p.1), p.2)
  have hW10Half : ‖W (1, 0) - ContinuousMap.const (Icc (0 : ℝ) ℓ) f‖ ≤ r₁ / 2 := by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun τ => ?_
    have hτLift : ∀ z : ℝ, liftCircle L (W (1, 0) τ) z = liftCircle L (h (t + τ)) z := by
      intro z
      simpa only [one_mul, zero_mul, add_zero] using hWAff.self_of_nhds τ z
    have hWτEq : W (1, 0) τ = v₃ (t + τ) := by
      refine littleHolder_ext_lift fun z => ?_
      rw [hτLift z]
      have hMem : t + (τ : ℝ) ∈ Ico 0 T_fin :=
        ⟨add_nonneg htIco.1 τ.2.1, by linarith [τ.2.2, hRoom]⟩
      exact (congrFun (hVals₃ (t + τ) hMem).1 (z : AddCircle L)).symm
    have hgEqv : g = v₃ t := by
      refine littleHolder_ext fun z => ?_
      exact (congrFun hgEq z).trans (congrFun (hVals₃ t htIco).1 z).symm
    have hτMid : t + (τ : ℝ) ∈ Icc (tStar / 2) T_mid :=
      ⟨by linarith [htI.1, τ.2.1],
        by have h1 : ℓ ≤ (T_fin - tStar) / 2 := (min_le_right _ _).trans (min_le_left _ _)
           dsimp [T_mid]; linarith [htI.2, τ.2.2]⟩
    have htMid : t ∈ Icc (tStar / 2) T_mid :=
      ⟨htI.1, htI.2.trans (by dsimp [T_mid]; linarith [htStar.2])⟩
    have hDistT : dist (t + (τ : ℝ)) t < δ_t := by
      change |(t + (τ : ℝ)) - t| < δ_t
      rw [add_sub_cancel_left, abs_of_nonneg τ.2.1]
      exact τ.2.2.trans_lt hℓδt
    have hDiff1 : ‖W (1, 0) τ - g‖ < r₁ / 4 := by
      rw [hWτEq, hgEqv, ← dist_eq_norm]
      exact hUCDist (t + τ) hτMid t htMid hDistT
    have hDiff2 : ‖g - f‖ < r₁ / 4 := by
      simpa only [U, Metric.mem_ball, dist_eq_norm] using hgU
    calc
      ‖W (1, 0) τ - f‖ = ‖(W (1, 0) τ - g) + (g - f)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖W (1, 0) τ - g‖ + ‖g - f‖ := norm_add_le _ _
      _ ≤ r₁ / 4 + r₁ / 4 := add_le_add hDiff1.le hDiff2.le
      _ = r₁ / 2 := by ring
  have hW10Strict : W (1, 0) ∈ Metric.ball (ContinuousMap.const (Icc (0 : ℝ) ℓ) f) r₁ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hW10Half.trans_lt (half_lt_self hr₁)
  have hW10Ball : W (1, 0) ∈ Metric.closedBall (ContinuousMap.const (Icc (0 : ℝ) ℓ) f) r₁ :=
    Metric.ball_subset_closedBall hW10Strict
  obtain ⟨hBallF, _⟩ := hBallData hℓ.le hℓT₁ (hℓT₁.trans hT₁_le) f 1 0
    (Metric.mem_closedBall_self hδ_y.le) (by simp [hδ_qb.le]) (by simp [hδ_qb.le])
  obtain ⟨hAnΦf, hBoundΦf, _, _⟩ := hBallF (W (1, 0)) hW10Ball
  let embed : (ℝ × ℝ) × C(Icc (0 : ℝ) ℓ, LittleHolder L 3 ν) →
      (LittleHolder L 3 ν × ℝ × ℝ) × C(Icc (0 : ℝ) ℓ, LittleHolder L 3 ν) :=
    fun p => ((f, p.1), p.2)
  have hΦEq : Φ = fun p =>
      fixedPointMap Slin G hℓ.le (hℓT₁.trans hT₁_le) (embed p) +
        linInit Slin hℓ.le (hℓT₁.trans hT₁_le) (g - f) := by
    ext p τ
    dsimp only [Φ, fixedPointMap, embed]
    rw [← sub_add_cancel g f, map_add (linInit Slin hℓ.le (hℓT₁.trans hT₁_le))]
    abel
  have hEmbedAn : AnalyticAt ℝ embed ((1, 0), W (1, 0)) :=
    (analyticAt_const.prod analyticAt_fst).prod analyticAt_snd
  have hΦAn : AnalyticAt ℝ Φ ((1, 0), W (1, 0)) := by
    rw [hΦEq]
    exact (hAnΦf.comp (f := embed) hEmbedAn).add analyticAt_const
  have hBoundΦ : ‖(fderiv ℝ Φ ((1, 0), W (1, 0))).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) C(Icc (0 : ℝ) ℓ, LittleHolder L 3 ν))‖ < 1 := by
    have hDEq : (fderiv ℝ Φ ((1, 0), W (1, 0))).comp
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ) C(Icc (0 : ℝ) ℓ, LittleHolder L 3 ν)) =
        (fderiv ℝ (fixedPointMap Slin G hℓ.le (hℓT₁.trans hT₁_le))
          ((f, 1, 0), W (1, 0))).comp
          (ContinuousLinearMap.inr ℝ (LittleHolder L 3 ν × ℝ × ℝ)
            C(Icc (0 : ℝ) ℓ, LittleHolder L 3 ν)) := by
      let inr₁ := ContinuousLinearMap.inr ℝ (ℝ × ℝ) C(Icc (0 : ℝ) ℓ, LittleHolder L 3 ν)
      let inr₂ := ContinuousLinearMap.inr ℝ (LittleHolder L 3 ν × ℝ × ℝ)
        C(Icc (0 : ℝ) ℓ, LittleHolder L 3 ν)
      have hPath₁ : HasFDerivAt (fun u => ((1, 0), u)) inr₁ (W (1, 0)) :=
        (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (W (1, 0))).prodMk (hasFDerivAt_id (W (1, 0)))
      have hPath₂ : HasFDerivAt (fun u => ((f, 1, 0), u)) inr₂ (W (1, 0)) :=
        (hasFDerivAt_const (f, (1 : ℝ), (0 : ℝ)) (W (1, 0))).prodMk (hasFDerivAt_id (W (1, 0)))
      have hS1 : (fderiv ℝ Φ ((1, 0), W (1, 0))).comp inr₁ =
          fderiv ℝ (fun u => Φ ((1, 0), u)) (W (1, 0)) :=
        ((hΦAn.differentiableAt.hasFDerivAt.comp (W (1, 0)) hPath₁).fderiv).symm
      have hS2 : (fderiv ℝ (fixedPointMap Slin G hℓ.le (hℓT₁.trans hT₁_le))
          ((f, 1, 0), W (1, 0))).comp inr₂ =
          fderiv ℝ (fun u => fixedPointMap Slin G hℓ.le (hℓT₁.trans hT₁_le)
            ((f, 1, 0), u)) (W (1, 0)) :=
        ((hAnΦf.differentiableAt.hasFDerivAt.comp (W (1, 0)) hPath₂).fderiv).symm
      have hFunDiff : (fun u => Φ ((1, 0), u)) =
          fun u => fixedPointMap Slin G hℓ.le (hℓT₁.trans hT₁_le) ((f, 1, 0), u) +
            linInit Slin hℓ.le (hℓT₁.trans hT₁_le) (g - f) := by
        ext u τ; exact congrFun (congrArg DFunLike.coe (congrFun hΦEq ((1, 0), u))) τ
      rw [hS1, hS2, hFunDiff, fderiv_add_const]
    rw [hDEq]
    exact hBoundΦf.trans_lt (by norm_num)
  have hNearOpen : ∀ᶠ qb : ℝ × ℝ in 𝓝 (1, 0),
      0 < qb.1 ∧ t + qb.1 * ℓ < T_fin ∧
      W qb ∈ Metric.ball (ContinuousMap.const (Icc (0 : ℝ) ℓ) f) r₁ := by
    have hq1 : ∀ᶠ qb : ℝ × ℝ in 𝓝 (1, 0), 0 < qb.1 :=
      continuous_fst.continuousAt.tendsto (isOpen_Ioi.mem_nhds (by simp : ((1 : ℝ), (0 : ℝ)).1 ∈ Ioi 0))
    have hFit : ∀ᶠ qb : ℝ × ℝ in 𝓝 (1, 0), t + qb.1 * ℓ < T_fin := by
      have hCont : Continuous (fun qb : ℝ × ℝ => t + qb.1 * ℓ) :=
        continuous_const.add (continuous_fst.mul continuous_const)
      exact hCont.continuousAt.tendsto
        (isOpen_Iio.mem_nhds (by simpa only [Set.mem_Iio, one_mul] using hRoom))
    have hWBall : ∀ᶠ qb : ℝ × ℝ in 𝓝 (1, 0),
        W qb ∈ Metric.ball (ContinuousMap.const (Icc (0 : ℝ) ℓ) f) r₁ :=
      hWCont.continuousAt.tendsto (Metric.isOpen_ball.mem_nhds hW10Strict)
    exact hq1.and (hFit.and hWBall)
  have hFixed : ∀ᶠ qb : ℝ × ℝ in 𝓝 (1, 0), Φ (qb, W qb) = W qb := by
    have he' := he
    obtain ⟨_, _, _, u, p, hStokes, hKin⟩ := he'
    filter_upwards [hNearOpen, hWAff] with qb ⟨hqb1, hqbFit, hqbBall⟩ hqbAff
    have hBallMem : W qb ∈ Metric.closedBall (ContinuousMap.const (Icc (0 : ℝ) ℓ) f) r₁ :=
      Metric.ball_subset_closedBall hqbBall
    obtain ⟨hvPos, hvPostEq, hvCont, _⟩ := hPostEq hℓ.le hℓT₁ (W qb) hBallMem
    let v₃_qb : ℝ → LittleHolder L 3 ν := fun s => W qb (projIcc 0 ℓ hℓ.le s)
    have hv₃_cont : ContinuousOn v₃_qb (Icc 0 ℓ) :=
      ((W qb).continuous.comp continuous_projIcc).continuousOn
    have hv₃_vals : ∀ s ∈ Icc 0 ℓ, (fun z => v₃_qb s z) = affineGraph h t qb.1 qb.2 s := by
      intro s hs
      ext z
      refine Quotient.inductionOn z fun x => ?_
      change liftCircle L (W qb (projIcc 0 ℓ hℓ.le s)) x = affineGraph h t qb.1 qb.2 s (x : AddCircle L)
      rw [projIcc_of_mem hℓ.le hs, hqbAff ⟨s, hs⟩ x]
      rfl
    have hGc : ContinuousOn (fun s => G (v₃_qb s)) (Icc 0 ℓ) := by
      have hEqOn : EqOn (fun s => G (v₃_qb s))
          (fun s => G (W qb (projIcc 0 ℓ hℓ.le s))) (Icc 0 ℓ) := fun _ _ => rfl
      exact (hvCont.comp continuous_projIcc).continuousOn.congr hEqOn
    have hTrace : ∀ s ∈ Ioo 0 ℓ, ∀ z : ℝ,
        liftCircle L (G (v₃_qb s)) z =
          kinematicVelocity (h (t + qb.1 * s)) (u (t + qb.1 * s)) (z + qb.2 * s) := by
      intro s hs z
      have hsIcc : s ∈ Icc 0 ℓ := Ioo_subset_Icc_self hs
      have hτIco : t + qb.1 * s ∈ Ico 0 T_fin :=
        ⟨add_nonneg htIco.1 (mul_nonneg hqb1.le hs.1.le),
          by linarith [mul_lt_mul_of_pos_left hs.2 hqb1, hqbFit]⟩
      have hv_eq : v₃_qb s = translateLittleHolder (qb.2 * s) (v₃ (t + qb.1 * s)) := by
        refine littleHolder_ext_lift fun x => ?_
        have hx1 := hqbAff ⟨s, hsIcc⟩ x
        dsimp only at hx1
        have hx2 := congrFun (hVals₃ (t + qb.1 * s) hτIco).1 ((x + qb.2 * s : ℝ) : AddCircle L)
        change liftCircle L (fun w => W qb (projIcc 0 ℓ hℓ.le s) w) x =
          liftCircle L (fun w => v₃ (t + qb.1 * s) w) (x + qb.2 * s)
        rw [projIcc_of_mem hℓ.le hsIcc, hx1]
        change h (t + qb.1 * s) ((x + qb.2 * s : ℝ) : AddCircle L) =
          v₃ (t + qb.1 * s) ((x + qb.2 * s : ℝ) : AddCircle L)
        exact hx2.symm
      rw [hv_eq]
      have hτPos : ∀ x : AddCircle L, 0 < v₃ (t + qb.1 * s) x := fun x => by
        rw [congrFun (hVals₃ (t + qb.1 * s) hτIco).1 x]
        exact he.2.1 (t + qb.1 * s) hτIco x
      have hStokes' : ClassicalStokes η γ (fun x => v₃ (t + qb.1 * s) x)
          (u (t + qb.1 * s)) (p (t + qb.1 * s)) := by
        simpa only [congrFun (hVals₃ (t + qb.1 * s) hτIco).1] using hStokes (t + qb.1 * s) hτIco
      have hKinVel := liftCircle_graphVelocity_axialTranslate hη hG hτPos hStokes' (qb.2 * s) z
      simpa only [(hVals₃ (t + qb.1 * s) hτIco).1] using hKinVel
    have hAffDer := (hasGraphTimeRegularity_affine_of_trace he.2.2.1 hKin htIco.1 hqb1 hqbFit
      ⟨hν₀, hν₁⟩ hv₃_cont hv₃_vals G hGc hTrace).2
    have hInit : W qb ⟨0, left_mem_Icc.mpr hℓ.le⟩ = g := by
      refine littleHolder_ext_lift fun z => ?_
      have h0 := hqbAff ⟨0, left_mem_Icc.mpr hℓ.le⟩ z
      dsimp only at h0
      simp only [mul_zero, add_zero] at h0
      change liftCircle L (fun w => W qb ⟨0, left_mem_Icc.mpr hℓ.le⟩ w) z =
        liftCircle L (fun w => g w) z
      rw [h0]
      change h t (z : AddCircle L) = g (z : AddCircle L)
      exact (congrFun hgEq (z : AddCircle L)).symm
    have hLin : Lemma03Statement.IsLinearEvolution hℓ.le hν₀ hν₁ A g
        (qb.1 • postCompNear (K := Icc (0 : ℝ) ℓ) G (W qb) +
          qb.2 • D.compLeftContinuous ℝ (Icc (0 : ℝ) ℓ) (W qb) -
          A.compLeftContinuous ℝ (Icc (0 : ℝ) ℓ) (W qb)) (W qb) := by
      refine ⟨hInit, fun τ => ?_⟩
      have hD := hAffDer (τ : ℝ) τ.2
      have hEqOn : EqOn
          (fun r => lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le (v₃_qb r))
          (fun r => lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le
            (IccExtend hℓ.le (W qb) r))
          (Icc 0 ℓ) := fun _ _ => rfl
      have hD' := hD.congr hEqOn (hEqOn τ.2)
      have hDerivEq : qb.1 • G (v₃_qb τ) + qb.2 • D (v₃_qb τ) =
          A (W qb τ) +
            (qb.1 • postCompNear (K := Icc (0 : ℝ) ℓ) G (W qb) +
              qb.2 • D.compLeftContinuous ℝ (Icc (0 : ℝ) ℓ) (W qb) -
              A.compLeftContinuous ℝ (Icc (0 : ℝ) ℓ) (W qb)) τ := by
        change qb.1 • G (W qb (projIcc 0 ℓ hℓ.le τ)) +
            qb.2 • D (W qb (projIcc 0 ℓ hℓ.le τ)) =
          A (W qb τ) + (qb.1 • postCompNear (K := Icc (0 : ℝ) ℓ) G (W qb) τ +
            qb.2 • D (W qb τ) - A (W qb τ))
        rw [projIcc_of_mem hℓ.le τ.2, hvPostEq τ]
        abel
      rwa [hDerivEq] at hD'
    exact ((fixedPoint_iff_isLinearEvolution Slin hℓ.le (hℓT₁.trans hT₁_le)).mpr hLin).symm
  refine hasAnalyticRestartPath_of_fixedPoint_graph hΦAn hBoundΦ hWCont.continuousAt hFixed ?_
  filter_upwards [hWAff] with qb hqb τ _ z
  exact hqb τ z

theorem smooth_positive_time_of_maximal
    {L η γ ν : ℝ} [Fact (0 < L)] (hη : 0 < η) (hγ : 0 < γ) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hL3 : Lemma03Statement.statement)
    {G : LittleHolder L 3 ν → LittleHolder L 2 ν}
    (hG : Lemma03Statement.RepresentsStokesGraphVelocity η γ ν G)
    (hGAn : ∀ h₀ : LittleHolder L 3 ν, (∀ z, 0 < h₀ z) → AnalyticAt ℝ G h₀)
    {T : WithTop ℝ} {h₀ : AddCircle L → ℝ} {h : ℝ → AddCircle L → ℝ}
    (hMax : IsUniqueMaximalPositiveEvolution η γ ν T h₀ h) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun tz : ℝ × ℝ ↦ liftCircle L (h tz.1) tz.2)
      {tz : ℝ × ℝ | 0 < tz.1 ∧ (tz.1 : WithTop ℝ) < T} := by
  refine fun tz htz => ContDiffAt.contDiffWithinAt ?_
  have hAt : ∃ (T_fin : ℝ) (hT : 0 < T_fin), (T_fin : WithTop ℝ) ≤ T ∧ tz.1 ∈ Ioo 0 T_fin := by
    cases T with
    | top =>
      exact ⟨tz.1 + 1, by linarith [htz.1], le_top, ⟨htz.1, by linarith⟩⟩
    | coe T_val =>
      have hLt : tz.1 < T_val := WithTop.coe_lt_coe.mp htz.2
      exact ⟨T_val, htz.1.trans hLt, le_rfl, ⟨htz.1, hLt⟩⟩
  obtain ⟨T_fin, hT_fin, hLeT, htzIoo⟩ := hAt
  have he := hMax.2.1 T_fin hT_fin hLeT
  have hAn := analyticOnNhd_graph_of_restart_paths_on_windows he.2.2.1
    (hasLocalAnalyticRestartPathsOnWindows hη hγ hν₀ hν₁ hL3 hG hGAn hT_fin he)
  exact (hAn tz ⟨htzIoo, mem_univ _⟩).contDiffAt

theorem clauses1to4
    {L η γ ν : ℝ} [Fact (0 < L)] (hη : 0 < η) (hγ : 0 < γ) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hL3 : Lemma03Statement.statement)
    (G : LittleHolder L 3 ν → LittleHolder L 2 ν)
    (hG : Lemma03Statement.RepresentsStokesGraphVelocity η γ ν G)
    (hGAn : ∀ h₀ : LittleHolder L 3 ν, (∀ z, 0 < h₀ z) → AnalyticAt ℝ G h₀) :
    (∀ (h₀ : LittleHolder L 3 ν), (∀ z, 0 < h₀ z) →
      ∃ (T : WithTop ℝ) (h : ℝ → AddCircle L → ℝ),
        IsUniqueMaximalPositiveEvolution η γ ν T (fun z ↦ h₀ z) h ∧
        ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun tz : ℝ × ℝ ↦ liftCircle L (h tz.1) tz.2)
          {tz : ℝ × ℝ | 0 < tz.1 ∧ (tz.1 : WithTop ℝ) < T}) ∧
    (∀ (h₀ : LittleHolder L 3 ν), (∀ z, 0 < h₀ z) →
      ∃ (T₀ : ℝ) (hT₀ : 0 < T₀) (U : Set (LittleHolder L 3 ν))
        (S : LittleHolder L 3 ν → C(Icc (0 : ℝ) T₀, LittleHolder L 3 ν))
        (dS : LittleHolder L 3 ν → C(Icc (0 : ℝ) T₀, LittleHolder L 2 ν)),
        IsOpen U ∧ h₀ ∈ U ∧ AnalyticAt ℝ S h₀ ∧ AnalyticAt ℝ dS h₀ ∧
        ∀ g ∈ U, (∀ z, 0 < g z) ∧
          ∃ (T₁ : ℝ) (w : ℝ → AddCircle L → ℝ), T₀ < T₁ ∧
            IsPositiveStokesEvolution η γ ν T₁ (fun z ↦ g z) w ∧
            (∀ t : Icc (0 : ℝ) T₀, (fun z ↦ S g t z) = w t) ∧
            ∀ t : Icc (0 : ℝ) T₀,
              HasDerivWithinAt
                (fun r ↦ lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le
                  (IccExtend hT₀.le (S g) r))
                (dS g t) (Icc 0 T₀) (t : ℝ)) ∧
    (∀ (K : Set (LittleHolder L 3 ν)), IsCompact K → (∀ g ∈ K, ∀ z, 0 < g z) →
      ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ g ∈ K,
        ∃ w : ℝ → AddCircle L → ℝ, IsPositiveStokesEvolution η γ ν T₀ (fun z ↦ g z) w) := by
  refine ⟨fun h₀ hh₀ => ?_,
    fun h₀ hh₀ => local_analytic_solution_branch hη hγ hν₀ hν₁ hL3 hG hGAn h₀ hh₀,
    fun K hK hKPos => clause3_compact_lifetime hη hγ hν₀ hν₁ hL3 hG hGAn K hK hKPos⟩
  obtain ⟨T, h, hMax⟩ := exists_unique_maximal_positive_evolution hη hγ hν₀ hν₁ hL3 hG hGAn h₀ hh₀
  exact ⟨T, h, hMax, smooth_positive_time_of_maximal hη hγ hν₀ hν₁ hL3 hG hGAn hMax⟩

end

end DropFormation.Manuscript.S07.Prop01LocalAnalytic
