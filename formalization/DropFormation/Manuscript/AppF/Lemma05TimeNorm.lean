import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Time differentiation in the supremum norm

Continuity of the derivative in the supremum norm bounds the pointwise
derivative of every residual uniformly. The mean value estimate then
gives differentiation of the entire function on the original time interval.
-/

namespace DropFormation.Manuscript.AppF.Lemma05TimeNorm

open Filter Set
open scoped Topology

/-- Pointwise time differentiation with a derivative continuous in the
supremum norm is time differentiation in that norm, up to the endpoints. -/
theorem hasDerivWithinAt_continuousMap {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {S : Set ℝ} (hS : Convex ℝ S) {F G : ℝ → C(X, ℝ)} (hG : ContinuousOn G S)
    {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    (hD : ∀ t ∈ S, ∀ x : X, HasDerivWithinAt (fun u => F u x) (G t x) S t) :
    HasDerivWithinAt F (G t₀) S t₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hHalf := half_pos hε
  obtain ⟨r, hr, hNear⟩ := Metric.continuousWithinAt_iff.mp (hG t₀ ht₀) (ε / 2) hHalf
  let U := S ∩ Metric.ball t₀ r
  have hU : Convex ℝ U := hS.inter (convex_ball t₀ r)
  have hAt : t₀ ∈ U := ⟨ht₀, Metric.mem_ball_self hr⟩
  have hBall : Metric.ball t₀ r ∈ 𝓝[S \ {t₀}] t₀ :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t₀ hr)
  filter_upwards [self_mem_nhdsWithin, hBall] with t ht htBall
  change t ∈ S ∧ t ∉ ({t₀} : Set ℝ) at ht
  have htNe : t - t₀ ≠ 0 := sub_ne_zero.mpr (fun h => ht.2 (mem_singleton_iff.mpr h))
  apply lt_of_le_of_lt ((ContinuousMap.dist_le hHalf.le).mpr ?_) (half_lt_self hε)
  intro x
  let R (u : ℝ) := F u x - u * G t₀ x
  have hR (u : ℝ) (hu : u ∈ U) : HasDerivWithinAt R (G u x - G t₀ x) U u := by
    have hLine : HasDerivWithinAt (fun v => v * G t₀ x) (G t₀ x) U u := by
      simpa only [id_eq, one_mul] using (hasDerivWithinAt_id u U).mul_const (G t₀ x)
    exact ((hD u hu.1 x).mono inter_subset_left).sub hLine
  have hBound (u : ℝ) (hu : u ∈ U) : ‖G u x - G t₀ x‖ ≤ ε / 2 := by
    have h := (ContinuousMap.dist_le hHalf.le).mp (hNear hu.1 hu.2).le x
    simpa only [dist_eq_norm] using h
  have hMv := hU.norm_image_sub_le_of_norm_hasDerivWithin_le hR hBound hAt ⟨ht.1, htBall⟩
  have hSlope : slope F t₀ t x = (F t x - F t₀ x) / (t - t₀) := by
    simp only [slope_def_module, ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul,
      div_eq_inv_mul]
  have hResidual : (F t x - F t₀ x) / (t - t₀) - G t₀ x = (R t - R t₀) / (t - t₀) := by
    dsimp [R]
    field_simp [htNe]
    ring
  rw [hSlope, Real.dist_eq, hResidual, abs_div]
  apply (div_le_iff₀ (abs_pos.mpr htNe)).mpr
  simpa only [Real.norm_eq_abs] using hMv

end DropFormation.Manuscript.AppF.Lemma05TimeNorm
