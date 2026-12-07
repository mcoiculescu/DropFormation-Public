import DropFormation.Manuscript.AppA.Lemma01Piola
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Piola transport of the scalar source

The Jacobian factor transports the scalar density on the cut tube. The
change of variables preserves its integral and bounds its $L^2$ norm,
so the same transformation acts on the completed mean-zero source space.
-/

namespace DropFormation.Manuscript.AppA.Lemma01PiolaDensity

open Function InnerProductSpace MeasureTheory Set
open DropFormation.Manuscript.AppA.Lemma01Piola
open scoped InnerProductSpace

noncomputable section

/-- The differentiable chart pulls back almost-everywhere statements
between the corresponding restricted Lebesgue measures. -/
theorem quasiMeasurePreserving_chart (F : Cartesian ≃ₜ Cartesian)
    (hF : ContDiff ℝ 1 F) (hI : ContDiff ℝ 1 F.symm)
    {U : Set Cartesian} (hU : MeasurableSet U) :
    Measure.QuasiMeasurePreserving F (volume.restrict U) (volume.restrict (F '' U)) := by
  let μ : Measure Cartesian := volume.restrict U
  let d := fun x : Cartesian ↦ ENNReal.ofReal (jacobian F x)
  have hMap : (μ.withDensity d).map F = volume.restrict (F '' U) :=
    map_withDensity_abs_det_fderiv_eq_addHaar volume hU.nullMeasurableSet
      (fun x _ ↦ (hF.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
      F.injective.injOn
  have hJ : Continuous (jacobian F) :=
    (ContinuousLinearMap.continuous_det.comp (hF.continuous_fderiv one_ne_zero)).abs
  have hd : AEMeasurable d μ := (hJ.measurable.ennreal_ofReal).aemeasurable
  have hd₀ : ∀ᵐ x ∂μ, d x ≠ 0 :=
    ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (jacobian_pos F hF hI x)).ne'
  refine ⟨F.continuous.measurable, ?_⟩
  rw [← hMap]
  exact (withDensity_absolutelyContinuous' hd hd₀).map F.continuous.measurable

private theorem pullDensity_sq_bound (F : Cartesian ≃ₜ Cartesian)
    (hF : ContDiff ℝ 1 F) {U : Set Cartesian} (hU : MeasurableSet U)
    {M : ℝ} (hUpper : ∀ x ∈ U, jacobian F x ≤ M)
    (q : Lp ℝ 2 (volume.restrict (F '' U))) :
    MemLp (pullDensity F q) 2 (volume.restrict U) ∧
    (∫ x in U, (pullDensity F q x) ^ 2) ≤ M * ∫ y in F '' U, (q y) ^ 2 := by
  let Q := fun y : Cartesian ↦ (q y) ^ 2
  let W := fun x : Cartesian ↦ jacobian F x * Q (F x)
  have hq := Lp.memLp q
  have hQ : IntegrableOn Q (F '' U) := by
    simpa only [Q, IntegrableOn, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).1 hq
  have hW : IntegrableOn W U := by
    exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hU
      (fun x _ ↦ (hF.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
      F.injective.injOn Q).1 hQ
  have hP : Measurable (pullDensity F q) :=
    ((ContinuousLinearMap.continuous_det.comp (hF.continuous_fderiv one_ne_zero)).abs.measurable).mul
      ((Lp.stronglyMeasurable q).measurable.comp F.continuous.measurable)
  have hBound : ∀ᵐ x ∂volume.restrict U, (pullDensity F q x) ^ 2 ≤ M * W x := by
    filter_upwards [ae_restrict_mem hU] with x hx
    have hW₀ : 0 ≤ W x := mul_nonneg (abs_nonneg _) (sq_nonneg _)
    calc
      _ = jacobian F x * W x := by simp only [pullDensity, W, Q, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hUpper x hx) hW₀
  have hMajor : IntegrableOn (fun x ↦ M * W x) U := hW.const_mul M
  have hP₂ : IntegrableOn (fun x ↦ (pullDensity F q x) ^ 2) U := by
    refine hMajor.mono' (hP.pow_const 2).aestronglyMeasurable (hBound.mono fun x hx ↦ ?_)
    change ‖pullDensity F q x ^ 2‖ ≤ M * W x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (pullDensity F q x))]
    exact hx
  refine ⟨(memLp_two_iff_integrable_sq_norm hP.aestronglyMeasurable).2 ?_, ?_⟩
  · simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using hP₂
  · calc
      _ ≤ ∫ x in U, M * W x := integral_mono_ae hP₂ hMajor hBound
      _ = _ := by rw [integral_const_mul]; congr 1; exact integral_pullDensity F hF hU Q

private theorem normLp_sq_integral {μ : Measure Cartesian} (q : Lp ℝ 2 μ) :
    ‖q‖ ^ 2 = ∫ x : Cartesian, (q x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  change ⟪q x, q x⟫_ℝ = (q x) ^ 2
  rw [Real.inner_apply, pow_two]

private theorem norm_pullDensity_toLp_le (F : Cartesian ≃ₜ Cartesian)
    (hF : ContDiff ℝ 1 F) {U : Set Cartesian} (hU : MeasurableSet U) {M : ℝ} (hM : 0 ≤ M)
    (hUpper : ∀ x ∈ U, jacobian F x ≤ M) (q : Lp ℝ 2 (volume.restrict (F '' U))) :
    ‖(pullDensity_sq_bound F hF hU hUpper q).1.toLp (pullDensity F q)‖ ≤ Real.sqrt M * ‖q‖ := by
  have h := pullDensity_sq_bound F hF hU hUpper q
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  rw [mul_pow, Real.sq_sqrt hM, normLp_sq_integral, normLp_sq_integral]
  exact (integral_congr_ae (h.1.coeFn_toLp.mono fun x hx ↦ congrArg (· ^ 2) hx)).trans_le h.2

/-- Bounded linear Piola pullback of the actual scalar $L^2$ classes. -/
def pullDensityLp (F : Cartesian ≃ₜ Cartesian)
    (hF : ContDiff ℝ 1 F) (hI : ContDiff ℝ 1 F.symm)
    {U : Set Cartesian} (hU : MeasurableSet U) {M : ℝ} (hM : 0 ≤ M)
    (hUpper : ∀ x ∈ U, jacobian F x ≤ M) :
    Lp ℝ 2 (volume.restrict (F '' U)) →L[ℝ] Lp ℝ 2 (volume.restrict U) := by
  let bound := pullDensity_sq_bound F hF hU hUpper
  let hQmp := quasiMeasurePreserving_chart F hF hI hU
  let A : Lp ℝ 2 (volume.restrict (F '' U)) →ₗ[ℝ] Lp ℝ 2 (volume.restrict U) := {
    toFun q := (bound q).1.toLp (pullDensity F q)
    map_add' q r := by
      have h := hQmp.ae_eq_comp (Lp.coeFn_add q r)
      have hAdd : pullDensity F (⇑(q + r : Lp ℝ 2 (volume.restrict (F '' U))))
          =ᵐ[volume.restrict U] pullDensity F q + pullDensity F r := by
        filter_upwards [h] with x hx
        change (q + r : Lp ℝ 2 (volume.restrict (F '' U))) (F x) = q (F x) + r (F x) at hx
        simp only [pullDensity, Pi.add_apply, hx, mul_add]
      exact (MemLp.toLp_congr (bound (q + r)).1 ((bound q).1.add (bound r).1) hAdd).trans
        (MemLp.toLp_add (bound q).1 (bound r).1)
    map_smul' c q := by
      have h := hQmp.ae_eq_comp (Lp.coeFn_smul c q)
      have hSmul : pullDensity F (⇑(c • q : Lp ℝ 2 (volume.restrict (F '' U))))
          =ᵐ[volume.restrict U] c • pullDensity F q := by
        filter_upwards [h] with x hx
        change (c • q : Lp ℝ 2 (volume.restrict (F '' U))) (F x) = c * q (F x) at hx
        simp only [pullDensity, Pi.smul_apply, smul_eq_mul]
        rw [hx]
        ring
      exact (MemLp.toLp_congr (bound (c • q)).1 ((bound q).1.const_smul c) hSmul).trans
        (MemLp.toLp_const_smul c (bound q).1) }
  exact A.mkContinuous (Real.sqrt M) (norm_pullDensity_toLp_le F hF hU hM hUpper)

theorem norm_pullDensityLp_le (F : Cartesian ≃ₜ Cartesian)
    (hF : ContDiff ℝ 1 F) (hI : ContDiff ℝ 1 F.symm)
    {U : Set Cartesian} (hU : MeasurableSet U) {M : ℝ} (hM : 0 ≤ M)
    (hUpper : ∀ x ∈ U, jacobian F x ≤ M) (q : Lp ℝ 2 (volume.restrict (F '' U))) :
    ‖pullDensityLp F hF hI hU hM hUpper q‖ ≤ Real.sqrt M * ‖q‖ :=
  norm_pullDensity_toLp_le F hF hU hM hUpper q

theorem pullDensityLp_coeFn (F : Cartesian ≃ₜ Cartesian)
    (hF : ContDiff ℝ 1 F) (hI : ContDiff ℝ 1 F.symm)
    {U : Set Cartesian} (hU : MeasurableSet U) {M : ℝ} (hM : 0 ≤ M)
    (hUpper : ∀ x ∈ U, jacobian F x ≤ M) (q : Lp ℝ 2 (volume.restrict (F '' U))) :
    ⇑(pullDensityLp F hF hI hU hM hUpper q) =ᵐ[volume.restrict U] pullDensity F q :=
  (pullDensity_sq_bound F hF hU hUpper q).1.coeFn_toLp

theorem integral_pullDensityLp (F : Cartesian ≃ₜ Cartesian)
    (hF : ContDiff ℝ 1 F) (hI : ContDiff ℝ 1 F.symm)
    {U : Set Cartesian} (hU : MeasurableSet U) {M : ℝ} (hM : 0 ≤ M)
    (hUpper : ∀ x ∈ U, jacobian F x ≤ M) (q : Lp ℝ 2 (volume.restrict (F '' U))) :
    (∫ x in U, pullDensityLp F hF hI hU hM hUpper q x) = ∫ y in F '' U, q y :=
  (integral_congr_ae (pullDensityLp_coeFn F hF hI hU hM hUpper q)).trans
    (integral_pullDensity F hF hU q)

end

end DropFormation.Manuscript.AppA.Lemma01PiolaDensity
