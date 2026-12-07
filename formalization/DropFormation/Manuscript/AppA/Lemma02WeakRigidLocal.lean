import DropFormation.Manuscript.AppA.Lemma02Korn
import DropFormation.Manuscript.AppA.Lemma03MollifierConvergence
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Local constancy of functions with zero weak derivative in Lemma A.2
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma02WeakRigidLocal

open Lemma03LocalMollify Lemma03MollifierConvergence

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A weakly constant field on an open set is almost everywhere constant on an
interior ball. Mollification tests the weak identity on the larger ball. -/
theorem exists_ae_eq_const_ball_of_weakDerivative_zero
    {Ω : Set Cartesian} (hΩ : IsOpen Ω) {u : Cartesian → F}
    (hu : MemLp u 2 (volume.restrict Ω))
    (huD : WeakDerivative volume Ω u 0) {x : Cartesian} {r : ℝ} (hr : 0 < r)
    (hball : ball x (2 * r) ⊆ Ω) :
    ∃ b : F, u =ᵐ[volume.restrict (ball x r)] fun _ => b := by
  classical
  let U := Ω.indicator u
  have hU : MemLp U 2 volume :=
    (memLp_indicator_iff_restrict hΩ.measurableSet).2 hu
  have hUuΩ : U =ᵐ[volume.restrict Ω] u := indicator_ae_eq_restrict hΩ.measurableSet
  have hUD : WeakDerivative volume Ω U 0 := by
    intro e ψ hψ hc hs
    rw [integral_congr_ae (hUuΩ.mono fun x hx =>
      congrArg (fun b => fderiv ℝ ψ x e • b) hx)]
    exact huD e ψ hψ hc hs
  let a (n : ℕ) := r * (1 / ((n : ℝ) + 1))
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have har (n : ℕ) : a n ≤ r := by
    dsimp [a]
    have h : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      simp
    exact mul_le_of_le_one_right hr.le h
  let b (n : ℕ) : ContDiffBump (0 : Cartesian) :=
    ⟨a n / 2, a n, half_pos (ha n), half_lt_self (ha n)⟩
  let K (n : ℕ) := (b n).normed volume
  let v (n : ℕ) := mollify volume (K n) U
  have hv (n : ℕ) : ContDiff ℝ ∞ (v n) :=
    contDiff_mollify volume (b n).contDiff_normed (b n).hasCompactSupport_normed
      (hU.locallyIntegrable (by norm_num))
  have hDz (n : ℕ) (y : Cartesian) (hy : y ∈ ball x r) : fderiv ℝ (v n) y = 0 := by
    have hsub : closedBall y (a n) ⊆ Ω := by
      intro z hz
      apply hball
      have hy' := mem_ball.mp hy
      have hz' := (mem_closedBall.mp hz).trans (har n)
      exact mem_ball.mpr ((dist_triangle z y x).trans_lt (by linarith))
    ext e
    rw [show fderiv ℝ (v n) y e = mollify volume (K n) (fun _ => (0 : F)) y from
      fderiv_mollify_apply volume (b n).contDiff_normed (b n).hasCompactSupport_normed
        (hU.locallyIntegrable (by norm_num)) (le_of_eq (b n).tsupport_normed_eq) hsub
        (hUD e)]
    simp [mollify]
  have hConst (n : ℕ) (y : Cartesian) (hy : y ∈ ball x r) : v n y = v n x :=
    isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball x r).isPreconnected
      ((hv n).differentiable (by simp)).differentiableOn (hDz n) hy (mem_ball_self hr)
  have ht : Tendsto a atTop (𝓝 0) := by
    simpa only [a, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
  have hSmall : Tendsto (fun n => Function.support (K n)) atTop (𝓝 (0 : Cartesian)).smallSets := by
    apply tendsto_smallSets_iff.2
    intro s hs
    obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.mp hs
    filter_upwards [ht.eventually (Iio_mem_nhds hδ)] with n hn
    rw [show Function.support (K n) = ball 0 (a n) from (b n).support_normed_eq]
    exact (ball_subset_ball (mem_Iio.mp hn).le).trans hδs
  have hL2 : Tendsto (fun n => eLpNorm (v n - U) 2 volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_mollify_sub volume hU (fun n => (b n).continuous_normed)
      (fun n => (b n).hasCompactSupport_normed) (fun n => (b n).nonneg_normed)
      (fun n => (b n).integral_normed) hSmall
  have hμ : (volume : Measure Cartesian).restrict (ball x r) ≠ 0 :=
    mt Measure.restrict_eq_zero.mp (measure_ball_pos volume x hr).ne'
  let : NeBot (ae ((volume : Measure Cartesian).restrict (ball x r))) := ae_neBot.2 hμ
  obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    (fun n => (hv n).continuous.aestronglyMeasurable) hU.aestronglyMeasurable hL2).exists_seq_tendsto_ae
  have hφr := ae_mono (Measure.restrict_le_self (s := ball x r)) hφ
  obtain ⟨y, hy, hyLim⟩ := ((ae_restrict_mem measurableSet_ball).and hφr).exists
  refine ⟨U y, ?_⟩
  have hsub : ball x r ⊆ Ω := (ball_subset_ball (by linarith)).trans hball
  have hUu : U =ᵐ[volume.restrict (ball x r)] u :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hUuΩ
  filter_upwards [hUu, ae_restrict_mem measurableSet_ball, hφr] with z hzU hz hzLim
  have heq : (fun n => v (φ n) z) = fun n => v (φ n) y :=
    funext fun n => (hConst (φ n) z hz).trans (hConst (φ n) y hy).symm
  change Tendsto (fun n => v (φ n) z) atTop (𝓝 (U z)) at hzLim
  rw [heq] at hzLim
  exact hzU.symm.trans (tendsto_nhds_unique hzLim hyLim)

end DropFormation.Manuscript.AppA.Lemma02WeakRigidLocal
