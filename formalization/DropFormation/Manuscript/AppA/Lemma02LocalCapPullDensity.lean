import DropFormation.Manuscript.AppA.Lemma01MeanZeroInverse
import DropFormation.Manuscript.AppA.Lemma02LocalChartJacobian
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Scalar Jacobian pullback on a local cap chart

The pullback on scalar `L²` classes uses only the chart on the reference
cap. The change of variables formula preserves the integral, and an upper
bound on the absolute Jacobian gives the uniform operator bound.
The norm calculation follows the whole-space chart argument in
`Lemma01PiolaDensity`.
-/

open Bornology Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace DropFormation.Manuscript.AppA.Lemma02LocalCapPullDensity

open Lemma01MeanZeroInverse (meanZeroL2 mem_meanZeroL2_iff)
open Lemma02LocalChartJacobian (localJacobian)

variable {F : Cartesian → Cartesian} {U : Set Cartesian}

/-- The source density in the local Piola formula. -/
noncomputable def localPullDensity (F : Cartesian → Cartesian) (q : Cartesian → ℝ)
    (x : Cartesian) : ℝ :=
  localJacobian F x * q (F x)

private theorem chart_hasFDerivWithinAt (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) :
    ∀ x ∈ U, HasFDerivWithinAt F (fderiv ℝ F x) U x := by
  intro x hx
  exact ((hF.differentiableOn one_ne_zero x hx).differentiableAt
    (hU.mem_nhds hx)).hasFDerivAt.hasFDerivWithinAt

private theorem localJacobian_aemeasurable (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) :
    AEMeasurable (localJacobian F) (volume.restrict U) := by
  have hD := hF.continuousOn_fderiv_of_isOpen hU le_rfl
  exact (Lemma01Piola.contDiff_det_cartesian.continuous.comp_continuousOn hD).abs.aemeasurable
    hU.measurableSet

private theorem localJacobian_nonneg (F : Cartesian → Cartesian) (x : Cartesian) :
    0 ≤ localJacobian F x := abs_nonneg _

/-- The change of variables uses only the restriction to the reference cap. -/
theorem integral_localPullDensity (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hInj : InjOn F U) (q : Cartesian → ℝ) :
    (∫ x in U, localPullDensity F q x) = ∫ y in F '' U, q y := by
  simpa only [localPullDensity, localJacobian, smul_eq_mul] using
    (integral_image_eq_integral_abs_det_fderiv_smul volume hU.measurableSet
      (chart_hasFDerivWithinAt hU hF) hInj q).symm

private theorem map_localJacobian_density (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hInj : InjOn F U) :
    ((volume.restrict U).withDensity fun x => ENNReal.ofReal (localJacobian F x)).map F =
      volume.restrict (F '' U) :=
  map_withDensity_abs_det_fderiv_eq_addHaar volume hU.measurableSet.nullMeasurableSet
    (chart_hasFDerivWithinAt hU hF) hInj

/-- Null sets in the target can affect the pullback only where its Jacobian factor vanishes. -/
theorem localPullDensity_congr_ae (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hInj : InjOn F U) {q r : Cartesian → ℝ} (hqr : q =ᵐ[volume.restrict (F '' U)] r) :
    localPullDensity F q =ᵐ[volume.restrict U] localPullDensity F r := by
  let ν := (volume : Measure Cartesian).restrict U
  let d := fun x => ENNReal.ofReal (localJacobian F x)
  have hd : AEMeasurable d ν := (localJacobian_aemeasurable hU hF).ennreal_ofReal
  have hFν : AEMeasurable F (ν.withDensity d) :=
    (hF.continuousOn.aemeasurable hU.measurableSet).mono_ac (withDensity_absolutelyContinuous ν d)
  have hqr' : q =ᵐ[(ν.withDensity d).map F] r := by
    change q =ᵐ[((volume.restrict U).withDensity
      fun x => ENNReal.ofReal (localJacobian F x)).map F] r
    rw [map_localJacobian_density hU hF hInj]
    exact hqr
  have hAE := (ae_withDensity_iff' hd).1 (ae_of_ae_map hFν hqr')
  filter_upwards [hAE] with x hx
  by_cases hJ : localJacobian F x = 0
  · simp only [localPullDensity, hJ, zero_mul]
  · have hd₀ : d x ≠ 0 := (ENNReal.ofReal_pos.mpr
      (lt_of_le_of_ne (localJacobian_nonneg F x) (Ne.symm hJ))).ne'
    simp only [localPullDensity, hx hd₀]

private theorem localPullDensity_sq_bound (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hInj : InjOn F U) {M : ℝ} (hUpper : ∀ x ∈ U, localJacobian F x ≤ M)
    (q : Lp ℝ 2 (volume.restrict (F '' U))) :
    MemLp (localPullDensity F q) 2 (volume.restrict U) ∧
    (∫ x in U, (localPullDensity F q x) ^ 2) ≤ M * ∫ y in F '' U, (q y) ^ 2 := by
  let Q := fun y : Cartesian => (q y) ^ 2
  let W := localPullDensity F Q
  have hq := Lp.memLp q
  have hQ : IntegrableOn Q (F '' U) := by
    simpa only [Q, IntegrableOn, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).1 hq
  have hW : IntegrableOn W U := by
    have hW' : IntegrableOn (fun x => |(fderiv ℝ F x).det| * Q (F x)) U volume := by
      simpa only [smul_eq_mul] using
        (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hU.measurableSet
          (chart_hasFDerivWithinAt hU hF) hInj Q).1 hQ
    exact hW'
  have hP : AEMeasurable (localPullDensity F q) (volume.restrict U) :=
    (localJacobian_aemeasurable hU hF).mul
      ((Lp.stronglyMeasurable q).measurable.comp_aemeasurable
        (hF.continuousOn.aemeasurable hU.measurableSet))
  have hBound : ∀ᵐ x ∂volume.restrict U, (localPullDensity F q x) ^ 2 ≤ M * W x := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    have hW₀ : 0 ≤ W x := mul_nonneg (localJacobian_nonneg F x) (sq_nonneg _)
    calc
      _ = localJacobian F x * W x := by simp only [localPullDensity, W, Q, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hUpper x hx) hW₀
  have hMajor : IntegrableOn (fun x => M * W x) U := hW.const_mul M
  have hP₂ : IntegrableOn (fun x => (localPullDensity F q x) ^ 2) U := by
    refine hMajor.mono' (hP.pow_const 2).aestronglyMeasurable (hBound.mono fun x hx => ?_)
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (localPullDensity F q x))]
  refine ⟨(memLp_two_iff_integrable_sq_norm hP.aestronglyMeasurable).2 ?_, ?_⟩
  · simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using hP₂
  · calc
      _ ≤ ∫ x in U, M * W x := integral_mono_ae hP₂ hMajor hBound
      _ = _ := by
        rw [integral_const_mul]
        exact congrArg (M * ·) (integral_localPullDensity hU hF hInj Q)

private theorem normLp_sq_integral {μ : Measure Cartesian} (q : Lp ℝ 2 μ) :
    ‖q‖ ^ 2 = ∫ x : Cartesian, (q x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change ⟪q x, q x⟫_ℝ = (q x) ^ 2
  rw [Real.inner_apply, pow_two]

private theorem norm_localPullDensity_toLp_le (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hInj : InjOn F U) {M : ℝ} (hM : 0 ≤ M) (hUpper : ∀ x ∈ U, localJacobian F x ≤ M)
    (q : Lp ℝ 2 (volume.restrict (F '' U))) :
    ‖(localPullDensity_sq_bound hU hF hInj hUpper q).1.toLp (localPullDensity F q)‖ ≤
      Real.sqrt M * ‖q‖ := by
  have h := localPullDensity_sq_bound hU hF hInj hUpper q
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg M) (norm_nonneg q))).1
  rw [mul_pow, Real.sq_sqrt hM, normLp_sq_integral, normLp_sq_integral]
  exact (integral_congr_ae (h.1.coeFn_toLp.mono fun _ hx => congrArg (· ^ 2) hx)).trans_le h.2

/-- The bounded scalar pullback between the physical and reference cap. -/
noncomputable def localPullDensityLp (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hInj : InjOn F U) {M : ℝ} (hM : 0 ≤ M) (hUpper : ∀ x ∈ U, localJacobian F x ≤ M) :
    Lp ℝ 2 (volume.restrict (F '' U)) →L[ℝ] Lp ℝ 2 (volume.restrict U) := by
  let bound := localPullDensity_sq_bound hU hF hInj hUpper
  let A : Lp ℝ 2 (volume.restrict (F '' U)) →ₗ[ℝ] Lp ℝ 2 (volume.restrict U) := {
    toFun q := (bound q).1.toLp (localPullDensity F q)
    map_add' q r := by
      have h := localPullDensity_congr_ae hU hF hInj (Lp.coeFn_add q r)
      have hAdd : localPullDensity F (⇑(q + r : Lp ℝ 2 (volume.restrict (F '' U))))
          =ᵐ[volume.restrict U] localPullDensity F q + localPullDensity F r := by
        filter_upwards [h] with x hx
        change localPullDensity F (⇑(q + r)) x = localJacobian F x * (q (F x) + r (F x)) at hx
        change localPullDensity F (⇑(q + r)) x =
          localJacobian F x * q (F x) + localJacobian F x * r (F x)
        exact hx.trans (mul_add _ _ _)
      exact (MemLp.toLp_congr (bound (q + r)).1 ((bound q).1.add (bound r).1) hAdd).trans
        (MemLp.toLp_add (bound q).1 (bound r).1)
    map_smul' c q := by
      have h := localPullDensity_congr_ae hU hF hInj (Lp.coeFn_smul c q)
      have hSmul : localPullDensity F (⇑(c • q : Lp ℝ 2 (volume.restrict (F '' U))))
          =ᵐ[volume.restrict U] c • localPullDensity F q := by
        filter_upwards [h] with x hx
        change localPullDensity F (⇑(c • q)) x = localJacobian F x * (c * q (F x)) at hx
        change localPullDensity F (⇑(c • q)) x = c * (localJacobian F x * q (F x))
        exact hx.trans (mul_left_comm _ _ _)
      exact (MemLp.toLp_congr (bound (c • q)).1 ((bound q).1.const_smul c) hSmul).trans
        (MemLp.toLp_const_smul c (bound q).1) }
  exact A.mkContinuous (Real.sqrt M) (norm_localPullDensity_toLp_le hU hF hInj hM hUpper)

theorem norm_localPullDensityLp_le (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hInj : InjOn F U) {M : ℝ} (hM : 0 ≤ M) (hUpper : ∀ x ∈ U, localJacobian F x ≤ M)
    (q : Lp ℝ 2 (volume.restrict (F '' U))) :
    ‖localPullDensityLp hU hF hInj hM hUpper q‖ ≤ Real.sqrt M * ‖q‖ :=
  norm_localPullDensity_toLp_le hU hF hInj hM hUpper q

theorem localPullDensityLp_coeFn (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hInj : InjOn F U) {M : ℝ} (hM : 0 ≤ M) (hUpper : ∀ x ∈ U, localJacobian F x ≤ M)
    (q : Lp ℝ 2 (volume.restrict (F '' U))) :
    ⇑(localPullDensityLp hU hF hInj hM hUpper q) =ᵐ[volume.restrict U] localPullDensity F q :=
  (localPullDensity_sq_bound hU hF hInj hUpper q).1.coeFn_toLp

theorem integral_localPullDensityLp (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hInj : InjOn F U) {M : ℝ} (hM : 0 ≤ M) (hUpper : ∀ x ∈ U, localJacobian F x ≤ M)
    (q : Lp ℝ 2 (volume.restrict (F '' U))) :
    (∫ x in U, localPullDensityLp hU hF hInj hM hUpper q x) = ∫ y in F '' U, q y :=
  (integral_congr_ae (localPullDensityLp_coeFn hU hF hInj hM hUpper q)).trans
    (integral_localPullDensity hU hF hInj q)

/-- Equality of local scalar pullbacks implies equality on the physical cap. -/
theorem injective_localPullDensityLp (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hInj : InjOn F U) {M : ℝ} (hM : 0 ≤ M) (hUpper : ∀ x ∈ U, localJacobian F x ≤ M) :
    Function.Injective (localPullDensityLp hU hF hInj hM hUpper) := by
  intro q r h
  have hq := localPullDensityLp_coeFn hU hF hInj hM hUpper q
  rw [h] at hq
  have hqr := hq.symm.trans (localPullDensityLp_coeFn hU hF hInj hM hUpper r)
  let ν := (volume : Measure Cartesian).restrict U
  let d := fun x => ENNReal.ofReal (localJacobian F x)
  have hd : AEMeasurable d ν := (localJacobian_aemeasurable hU hF).ennreal_ofReal
  have hFν : AEMeasurable F (ν.withDensity d) :=
    (hF.continuousOn.aemeasurable hU.measurableSet).mono_ac (withDensity_absolutelyContinuous ν d)
  have hEq : ∀ᵐ x ∂ν.withDensity d, q (F x) = r (F x) := by
    apply (ae_withDensity_iff' hd).2
    filter_upwards [hqr] with x hx
    intro hx₀
    have hJ : localJacobian F x ≠ 0 := fun hj => hx₀ (by simp only [d, hj, ENNReal.ofReal_zero])
    exact mul_left_cancel₀ hJ hx
  have hMap : ∀ᵐ y ∂((ν.withDensity d).map F), q y = r y :=
    (ae_map_iff hFν (measurableSet_eq_fun (Lp.stronglyMeasurable q).measurable
      (Lp.stronglyMeasurable r).measurable)).2 hEq
  change ∀ᵐ x ∂ν.withDensity d, q (F x) = r (F x) at hEq
  rw [show ((ν.withDensity d).map F) = volume.restrict (F '' U) from
    map_localJacobian_density hU hF hInj] at hMap
  exact Lp.ext hMap

/-- The same bounded pullback preserves the mean-zero constraint. -/
noncomputable def localMeanZeroPullDensityLp (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hInj : InjOn F U) (hUb : IsBounded U) (hVb : IsBounded (F '' U))
    {M : ℝ} (hM : 0 ≤ M) (hUpper : ∀ x ∈ U, localJacobian F x ≤ M) :
    meanZeroL2 (F '' U) hVb →L[ℝ] meanZeroL2 U hUb :=
  ((localPullDensityLp hU hF hInj hM hUpper).comp (meanZeroL2 (F '' U) hVb).subtypeL).codRestrict
    (meanZeroL2 U hUb) fun q =>
      (mem_meanZeroL2_iff hUb _).2 ((integral_localPullDensityLp hU hF hInj hM hUpper q).trans
        ((mem_meanZeroL2_iff hVb _).1 q.property))

theorem norm_localMeanZeroPullDensityLp_le (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hInj : InjOn F U) (hUb : IsBounded U) (hVb : IsBounded (F '' U))
    {M : ℝ} (hM : 0 ≤ M) (hUpper : ∀ x ∈ U, localJacobian F x ≤ M) :
    ‖localMeanZeroPullDensityLp hU hF hInj hUb hVb hM hUpper‖ ≤ Real.sqrt M :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg M) fun q =>
    norm_localPullDensityLp_le hU hF hInj hM hUpper q

end DropFormation.Manuscript.AppA.Lemma02LocalCapPullDensity
