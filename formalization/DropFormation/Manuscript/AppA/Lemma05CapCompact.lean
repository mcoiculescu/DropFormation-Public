import DropFormation.Manuscript.AppA.Lemma02ChartL2Inverse
import DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactDilationCylinder
import DropFormation.Manuscript.AppA.Lemma05NormalWeakShear
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.Compact

/-!
# Compactness of the weak H¹ value on a cap

Inward dilations give compact approximations on the reference cap with
operator norm error controlled by the first weak derivative. Pulling
back through the chart transfers compactness to the sheared cap.
-/

namespace DropFormation.Manuscript.AppA.Lemma05CapCompact

open MeasureTheory Set
open scoped ContDiff ENNReal Topology
open Lemma01Piola (jacobian)
open Lemma02ChartJets Lemma02ChartL2Inverse
open Lemma02FixedDomainCompactDilationCylinder (isCompactOperator_convex_valueProjection)
open Lemma02WeakH1Closed
open Lemma05NormalShear

noncomputable section

private theorem exists_bound_of_isCompact {K : Set Cartesian} (hK : IsCompact K)
    {g : Cartesian → ℝ} (hg : Continuous g) :
    ∃ B ≥ 0, ∀ x ∈ K, g x ≤ B := by
  obtain ⟨b, hb⟩ := hK.bddAbove_image hg.continuousOn
  exact ⟨max 0 b, le_max_left _ _, fun x hx =>
    (hb (mem_image_of_mem g hx)).trans (le_max_right _ _)⟩

private theorem continuous_jacobian {F : Cartesian ≃ₜ Cartesian} (hF : ContDiff ℝ 1 F) :
    Continuous (jacobian F) :=
  (ContinuousLinearMap.continuous_det.comp (hF.continuous_fderiv one_ne_zero)).abs

set_option maxHeartbeats 700000 in
/-- Compactness of the value projection is invariant under a (C^1)
chart and inverse on a bounded reference patch. The chart bounds follow
from the compact closure of the reference patch. -/
theorem isCompactOperator_chart_velocityProjection (F : Cartesian ≃ₜ Cartesian)
    (hF : ContDiff ℝ 1 F) (hI : ContDiff ℝ 1 F.symm) {Ω U : Set Cartesian}
    (hΩ : IsOpen Ω) (hU : IsOpen U) (hPre : F ⁻¹' Ω = U) (hBound : Bornology.IsBounded U)
    (hCompact : IsCompactOperator (velocityProjection U)) :
    IsCompactOperator (velocityProjection Ω) := by
  have hInvPre : F.symm ⁻¹' U = Ω := by
    ext x
    rw [← hPre]
    change F (F.symm x) ∈ Ω ↔ x ∈ Ω
    rw [F.apply_symm_apply]
  have hΩsub : Ω ⊆ F '' closure U := by
    intro x hx
    refine ⟨F.symm x, subset_closure ?_, F.apply_symm_apply x⟩
    rw [← hPre]
    change F (F.symm x) ∈ Ω
    rwa [F.apply_symm_apply]
  have hKU := hBound.isCompact_closure
  have hKΩ := hKU.image F.continuous
  obtain ⟨C, _, hC⟩ := exists_bound_of_isCompact hKΩ (continuous_jacobian hI)
  obtain ⟨D, _, hD⟩ := exists_bound_of_isCompact hKU (continuous_jacobian hF)
  obtain ⟨B, hB, hDiff⟩ := exists_bound_of_isCompact hKU
    (hF.continuous_fderiv one_ne_zero).norm
  have hC' : ∀ x ∈ Ω, jacobian F.symm x ≤ C := fun x hx => hC x (hΩsub hx)
  have hD' : ∀ x ∈ U, jacobian F x ≤ D := fun x hx => hD x (subset_closure hx)
  have hDiff' : ∀ x ∈ U, ‖fderiv ℝ F x‖ ≤ B := fun x hx => hDiff x (subset_closure hx)
  let E := chartPullbackBetweenJets F hF hI hΩ hPre hC' hB hDiff'
  let Q := chartPullbackBetweenLp (E := Cartesian) F hI hΩ.measurableSet hPre hC'
  let R := chartPullbackBetweenLp (E := Cartesian) F.symm hF hU.measurableSet hInvPre hD'
  have hComm (j : VelocityJets Ω) : velocityProjection U (E j) = Q (velocityProjection Ω j) :=
    Lp.ext ((coeFn_chartPullbackBetweenJets_value F hF hI hΩ hPre hC' hB hDiff' j).trans
      (coeFn_chartPullbackBetweenLp F hI hΩ.measurableSet hPre hC' (velocityProjection Ω j)).symm)
  have hFactor : velocityProjection Ω = (R.comp (velocityProjection U)).comp E := by
    apply ContinuousLinearMap.ext
    intro j
    change velocityProjection Ω j = R (velocityProjection U (E j))
    rw [hComm]
    exact (chartPullbackBetweenLp_symm_apply F hF hI hΩ.measurableSet hU.measurableSet
      hPre hInvPre hC' hD' (velocityProjection Ω j)).symm
  rw [hFactor]
  exact (hCompact.clm_comp R).comp_clm E

/-- Compactness on an arbitrary bounded open nonempty convex cap. -/
theorem isCompactOperator_convex_cap_velocityProjection {Ω : Set Cartesian}
    (hΩ : IsOpen Ω) (hBound : Bornology.IsBounded Ω) (hConv : Convex ℝ Ω)
    (hne : Ω.Nonempty) :
    IsCompactOperator (velocityProjection Ω) := by
  obtain ⟨c, hc⟩ := hne
  let F : Cartesian ≃ₜ Cartesian := Homeomorph.addRight c
  let U := F ⁻¹' Ω
  have hU : IsOpen U := hΩ.preimage F.continuous
  have hUB : Bornology.IsBounded U :=
    ((hBound.isCompact_closure.image F.symm.continuous).isBounded).subset fun x hx =>
      ⟨F x, subset_closure hx, F.symm_apply_apply x⟩
  have hUC : Convex ℝ U :=
    Convex.affine_preimage (AffineEquiv.vaddConst ℝ c).toAffineMap hConv
  have hU0 : (0 : Cartesian) ∈ U := by
    change (0 : Cartesian) + c ∈ Ω
    simpa only [zero_add] using hc
  have hF : ContDiff ℝ 1 F := by
    change ContDiff ℝ 1 (fun x : Cartesian => x + c)
    exact contDiff_id.add contDiff_const
  have hI : ContDiff ℝ 1 F.symm := by
    change ContDiff ℝ 1 (fun x : Cartesian => x + -c)
    exact contDiff_id.add contDiff_const
  apply isCompactOperator_chart_velocityProjection F hF hI hΩ hU rfl hUB
  exact isCompactOperator_convex_valueProjection hU hUB hUC hU0

/-- The physical cap obtained from the reference convex cap by the graph
shear has a compact weak H¹ value projection. -/
theorem isCompactOperator_sheared_convex_cap_velocityProjection {U : Set Cartesian}
    (hU : IsOpen U) (hBound : Bornology.IsBounded U) (hConv : Convex ℝ U)
    (hne : U.Nonempty) {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a) :
    IsCompactOperator (velocityProjection (shear a '' U)) := by
  let F := shearHomeomorph ha
  have hF : ContDiff ℝ 1 F := contDiff_shear (ha.of_le (by simp))
  have hI : ContDiff ℝ 1 F.symm := contDiff_unshear (ha.of_le (by simp))
  have hΩ : IsOpen (F '' U) := F.isOpenMap _ hU
  have hPre : F ⁻¹' (F '' U) = U := preimage_image_eq U F.injective
  exact isCompactOperator_chart_velocityProjection F hF hI hΩ hU hPre hBound
    (isCompactOperator_convex_cap_velocityProjection hU hBound hConv hne)

end

end DropFormation.Manuscript.AppA.Lemma05CapCompact
