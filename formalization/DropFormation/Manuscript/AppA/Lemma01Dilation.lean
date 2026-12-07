import DropFormation.Manuscript.AppA.Lemma01Piola
import DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Scaling the Cartesian divergence problem

The chart (y \mapsto c + \rho y) takes the unit-ball normalization back
to physical coordinates. Multiplying the transported field by (\rho)
preserves the Cartesian derivative at corresponding points.
-/

namespace DropFormation.Manuscript.AppA.Lemma01Dilation

open ContinuousLinearMap Function MeasureTheory Set
open DropFormation.Manuscript.AppA.Lemma01Piola
open DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Translation and dilation back to the original coordinates. -/
def dilation (c : Cartesian) (ρ : ℝ) (hρ : ρ ≠ 0) : Cartesian ≃ₜ Cartesian :=
  (Homeomorph.smulOfNeZero ρ hρ).trans (Homeomorph.addRight c)

@[simp] theorem dilation_apply (c : Cartesian) (ρ : ℝ) (hρ : ρ ≠ 0) (y : Cartesian) :
    dilation c ρ hρ y = ρ • y + c := rfl

@[simp] theorem dilation_symm_apply (c : Cartesian) (ρ : ℝ) (hρ : ρ ≠ 0) (x : Cartesian) :
    (dilation c ρ hρ).symm x = ρ⁻¹ • (x - c) := by
  change ρ⁻¹ • (x + -c) = _
  rw [sub_eq_add_neg]

/-- The physical domain in unit-ball coordinates. -/
def normalizedDomain (c : Cartesian) (ρ : ℝ) (hρ : ρ ≠ 0) (U : Set Cartesian) : Set Cartesian :=
  dilation c ρ hρ ⁻¹' U

theorem dilation_image_normalizedDomain (c : Cartesian) (ρ : ℝ) (hρ : ρ ≠ 0)
    (U : Set Cartesian) :
    dilation c ρ hρ '' normalizedDomain c ρ hρ U = U := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    refine ⟨(dilation c ρ hρ).symm x, ?_, (dilation c ρ hρ).apply_symm_apply x⟩
    change dilation c ρ hρ ((dilation c ρ hρ).symm x) ∈ U
    rwa [Homeomorph.apply_symm_apply]

theorem contDiff_dilation (c : Cartesian) (ρ : ℝ) (hρ : ρ ≠ 0) :
    ContDiff ℝ 1 (dilation c ρ hρ) := by
  change ContDiff ℝ 1 (fun y : Cartesian ↦ ρ • y + c)
  exact (contDiff_id.const_smul ρ).add contDiff_const

theorem contDiff_dilation_symm (c : Cartesian) (ρ : ℝ) (hρ : ρ ≠ 0) :
    ContDiff ℝ 1 (dilation c ρ hρ).symm := by
  rw [show ((dilation c ρ hρ).symm : Cartesian → Cartesian) =
    (fun x ↦ ρ⁻¹ • (x - c)) from funext (dilation_symm_apply c ρ hρ)]
  exact (contDiff_id.sub contDiff_const).const_smul _

theorem hasFDerivAt_dilation (c : Cartesian) (ρ : ℝ) (hρ : ρ ≠ 0) (y : Cartesian) :
    HasFDerivAt (dilation c ρ hρ) (ρ • ContinuousLinearMap.id ℝ Cartesian) y := by
  change HasFDerivAt (fun z : Cartesian ↦ ρ • z + c) _ y
  exact ((hasFDerivAt_id y).const_smul ρ).add_const c

theorem hasFDerivAt_dilation_symm (c : Cartesian) (ρ : ℝ) (hρ : ρ ≠ 0) (x : Cartesian) :
    HasFDerivAt (dilation c ρ hρ).symm (ρ⁻¹ • ContinuousLinearMap.id ℝ Cartesian) x := by
  rw [show ((dilation c ρ hρ).symm : Cartesian → Cartesian) =
    (fun z ↦ ρ⁻¹ • (z - c)) from funext (dilation_symm_apply c ρ hρ)]
  exact ((hasFDerivAt_id x).sub_const c).const_smul ρ⁻¹

theorem det_fderiv_dilation (c : Cartesian) (ρ : ℝ) (hρ : ρ ≠ 0) (x : Cartesian) :
    (fderiv ℝ (dilation c ρ hρ) x).det = ρ ^ 3 := by
  rw [(hasFDerivAt_dilation c ρ hρ x).fderiv]
  change LinearMap.det (ρ • (LinearMap.id : Cartesian →ₗ[ℝ] Cartesian)) = ρ ^ 3
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]

theorem jacobian_dilation (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ) (x : Cartesian) :
    jacobian (dilation c ρ hρ.ne') x = ρ ^ 3 := by
  rw [jacobian, det_fderiv_dilation, abs_of_pos (pow_pos hρ 3)]

/-- The volume factor for pulling a function back to its physical argument. -/
theorem map_volume_dilation_symm (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ) :
    Measure.map (dilation c ρ hρ.ne').symm (volume : Measure Cartesian) =
      ENNReal.ofReal (ρ ^ 3) • volume := by
  let T : Cartesian → Cartesian := fun x ↦ x - c
  let D : Cartesian → Cartesian := fun y ↦ ρ⁻¹ • y
  have hT : Measurable T := measurable_id.sub measurable_const
  have hD : Measurable D := by
    change Measurable (fun y : Cartesian ↦ ρ⁻¹ • y)
    exact ((show Continuous (fun y : Cartesian ↦ y) from continuous_id).const_smul ρ⁻¹).measurable
  rw [show ((dilation c ρ hρ.ne').symm : Cartesian → Cartesian) = D ∘ T from
    funext (dilation_symm_apply c ρ hρ.ne'), ← Measure.map_map hD hT]
  change Measure.map (ρ⁻¹ • ·) (Measure.map (fun x : Cartesian ↦ x - c) volume) = _
  rw [map_sub_right_eq_self, Measure.map_addHaar_smul (volume : Measure Cartesian) (inv_ne_zero hρ.ne'),
    finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hρ 3)]

theorem integral_comp_dilation_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ) (f : Cartesian → E) :
    (∫ x : Cartesian, f ((dilation c ρ hρ.ne').symm x)) =
      (ρ ^ 3) • ∫ y : Cartesian, f y := by
  simp_rw [dilation_symm_apply]
  rw [integral_sub_right_eq_self (fun x : Cartesian ↦ f (ρ⁻¹ • x)) c,
    Measure.integral_comp_inv_smul_of_nonneg volume f (R := ρ) hρ.le, finrank_euclideanSpace_fin]

theorem integral_comp_dilation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ) (f : Cartesian → E) :
    (∫ y : Cartesian, f (dilation c ρ hρ.ne' y)) =
      (ρ ^ 3)⁻¹ • ∫ x : Cartesian, f x := by
  simp_rw [dilation_apply]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun x : Cartesian ↦ f (x + c)) ρ (hR := hρ.le),
    finrank_euclideanSpace_fin, integral_add_right_eq_self f c]

/-- Transport the normalized field and multiply its values by the radius. -/
def rescaleField (c : Cartesian) (ρ : ℝ) (hρ : ρ ≠ 0) (w : Cartesian → Cartesian)
    (x : Cartesian) : Cartesian :=
  ρ • w ((dilation c ρ hρ).symm x)

theorem contDiff_rescaleField (c : Cartesian) (ρ : ℝ) (hρ : ρ ≠ 0)
    {w : Cartesian → Cartesian} (hw : ContDiff ℝ 1 w) :
    ContDiff ℝ 1 (rescaleField c ρ hρ w) :=
  (hw.comp (contDiff_dilation_symm c ρ hρ)).const_smul ρ

theorem hasFDerivAt_rescaleField (c : Cartesian) (ρ : ℝ) (hρ : ρ ≠ 0)
    {w : Cartesian → Cartesian} {x : Cartesian}
    (hw : DifferentiableAt ℝ w ((dilation c ρ hρ).symm x)) :
    HasFDerivAt (rescaleField c ρ hρ w) (fderiv ℝ w ((dilation c ρ hρ).symm x)) x := by
  have hd := (hw.hasFDerivAt.comp x (hasFDerivAt_dilation_symm c ρ hρ x)).const_smul ρ
  have hcancel : ρ • ((fderiv ℝ w ((dilation c ρ hρ).symm x)).comp
      (ρ⁻¹ • ContinuousLinearMap.id ℝ Cartesian)) = fderiv ℝ w ((dilation c ρ hρ).symm x) := by
    apply ContinuousLinearMap.ext
    intro y
    change ρ • (fderiv ℝ w ((dilation c ρ hρ).symm x)) (ρ⁻¹ • y) =
      (fderiv ℝ w ((dilation c ρ hρ).symm x)) y
    rw [map_smul, smul_smul, mul_inv_cancel₀ hρ, one_smul]
  rw [hcancel] at hd
  exact hd

theorem gradientEntries_rescaleField (c : Cartesian) (ρ : ℝ) (hρ : ρ ≠ 0)
    {w : Cartesian → Cartesian} (hw : Differentiable ℝ w) (x : Cartesian) :
    gradientEntries (rescaleField c ρ hρ w) x =
      gradientEntries w ((dilation c ρ hρ).symm x) := by
  unfold gradientEntries
  rw [(hasFDerivAt_rescaleField c ρ hρ (hw _)).fderiv]

theorem divergenceOf_rescaleField (c : Cartesian) (ρ : ℝ) (hρ : ρ ≠ 0)
    {w : Cartesian → Cartesian} (hw : Differentiable ℝ w) (x : Cartesian) :
    divergenceOf (fderiv ℝ (rescaleField c ρ hρ w) x) =
      divergenceOf (fderiv ℝ w ((dilation c ρ hρ).symm x)) := by
  rw [(hasFDerivAt_rescaleField c ρ hρ (hw _)).fderiv]

theorem tsupport_rescaleField (c : Cartesian) (ρ : ℝ) (hρ : ρ ≠ 0)
    (w : Cartesian → Cartesian) :
    tsupport (rescaleField c ρ hρ w) = (dilation c ρ hρ).symm ⁻¹' tsupport w := by
  have hSupp : Function.support (rescaleField c ρ hρ w) =
      Function.support (w ∘ (dilation c ρ hρ).symm) := by
    ext x
    change ρ • w ((dilation c ρ hρ).symm x) ≠ 0 ↔ w ((dilation c ρ hρ).symm x) ≠ 0
    constructor
    · intro h hZero
      apply h
      rw [hZero, smul_zero]
    · intro h hZero
      apply h
      calc
        _ = ρ⁻¹ • (ρ • w ((dilation c ρ hρ).symm x)) := by
          rw [smul_smul, inv_mul_cancel₀ hρ, one_smul]
        _ = 0 := by rw [hZero, smul_zero]
  calc
    _ = tsupport (w ∘ (dilation c ρ hρ).symm) := congrArg closure hSupp
    _ = _ := tsupport_comp_eq_preimage w _

theorem hasCompactSupport_rescaleField (c : Cartesian) (ρ : ℝ) (hρ : ρ ≠ 0)
    {w : Cartesian → Cartesian} (hwK : HasCompactSupport w) :
    HasCompactSupport (rescaleField c ρ hρ w) :=
  HasCompactSupport.smul_left (f := fun _ : Cartesian ↦ ρ)
    (hwK.comp_homeomorph (dilation c ρ hρ).symm)

theorem tsupport_rescaleField_subset (c : Cartesian) (ρ : ℝ) (hρ : ρ ≠ 0)
    {w : Cartesian → Cartesian} {U : Set Cartesian}
    (hwU : tsupport w ⊆ normalizedDomain c ρ hρ U) :
    tsupport (rescaleField c ρ hρ w) ⊆ U := by
  rw [tsupport_rescaleField]
  intro x hx
  have h := hwU hx
  change dilation c ρ hρ ((dilation c ρ hρ).symm x) ∈ U at h
  rwa [Homeomorph.apply_symm_apply] at h

/-- The physical velocity norm square gains two powers from the field and
three from the volume. -/
theorem integral_norm_rescaleField_sq (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ)
    (w : Cartesian → Cartesian) :
    (∫ x, ‖rescaleField c ρ hρ.ne' w x‖ ^ 2) = ρ ^ 5 * ∫ y, ‖w y‖ ^ 2 := by
  simp only [rescaleField, norm_smul, Real.norm_of_nonneg hρ.le, mul_pow]
  rw [integral_const_mul, integral_comp_dilation_symm c hρ (fun y ↦ ‖w y‖ ^ 2), smul_eq_mul]
  ring

/-- The gradient norm square gains exactly the volume factor. -/
theorem integral_norm_gradientEntries_rescaleField_sq (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ)
    {w : Cartesian → Cartesian} (hw : Differentiable ℝ w) :
    (∫ x, ‖gradientEntries (rescaleField c ρ hρ.ne' w) x‖ ^ 2) =
      ρ ^ 3 * ∫ y, ‖gradientEntries w y‖ ^ 2 := by
  simp_rw [gradientEntries_rescaleField c ρ hρ.ne' hw]
  exact integral_comp_dilation_symm c hρ (fun y : Cartesian ↦ ‖gradientEntries w y‖ ^ 2)

/-- The normalized datum has the inverse volume factor in its norm square. -/
theorem integral_norm_comp_dilation_sq (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ)
    (q : Cartesian → ℝ) :
    (∫ y, ‖q (dilation c ρ hρ.ne' y)‖ ^ 2) = (ρ ^ 3)⁻¹ * ∫ x, ‖q x‖ ^ 2 :=
  integral_comp_dilation c hρ (fun x ↦ ‖q x‖ ^ 2)

/-- Scaling the field by the radius preserves its weak divergence when
the datum is composed with the coordinate chart. -/
theorem weakDivergence_rescaleField (c : Cartesian) {ρ : ℝ} (hρ : 0 < ρ)
    {U : Set Cartesian} (hU : MeasurableSet U) {w : Cartesian → Cartesian}
    {q : Cartesian → ℝ}
    (hw : WeakDivergence (normalizedDomain c ρ hρ.ne' U) w (q ∘ dilation c ρ hρ.ne')) :
    WeakDivergence U (rescaleField c ρ hρ.ne' w) q := by
  let F := dilation c ρ hρ.ne'
  let U' := normalizedDomain c ρ hρ.ne' U
  have hU' : MeasurableSet U' := hU.preimage F.continuous.measurable
  have hw' : WeakDivergence U' (fun y ↦ (ρ ^ 3) • w y) (pullDensity F q) := by
    intro φ hφ hφK hφU
    simp only [real_inner_smul_left, pullDensity, F, jacobian_dilation c hρ, mul_assoc,
      integral_const_mul]
    rw [show (∫ y in U', ⟪w y, gradient φ y⟫_ℝ) =
      -(∫ y in U', q (F y) * φ y) from hw φ hφ hφK hφU, mul_neg]
  have hP := weakDivergence_pushVelocity F (contDiff_dilation c ρ hρ.ne')
    (contDiff_dilation_symm c ρ hρ.ne') hU' (fun y ↦ (ρ ^ 3) • w y) q hw'
  rw [show F '' U' = U from dilation_image_normalizedDomain c ρ hρ.ne' U] at hP
  have hField : pushVelocity F (fun y ↦ (ρ ^ 3) • w y) = rescaleField c ρ hρ.ne' w := by
    funext x
    simp only [pushVelocity, rescaleField, F, jacobian_dilation c hρ,
      (hasFDerivAt_dilation c ρ hρ.ne' _).fderiv, smul_apply, id_apply, smul_smul]
    congr 1
    field_simp
  rwa [hField] at hP

end

end DropFormation.Manuscript.AppA.Lemma01Dilation
