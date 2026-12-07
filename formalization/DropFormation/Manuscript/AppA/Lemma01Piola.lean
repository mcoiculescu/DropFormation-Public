import DropFormation.Definitions.Stokes
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Piola transport in Lemma A.1

The change of variables transports the weak divergence identity and the
zero-integral datum. The transport preserves vanishing together with its
compact support, and the Jacobian and derivative bounds give the (L^2)
estimate. Differentiation gives the companion gradient estimate on smooth
fields. An axial translation adjusts the axial integral without changing
the divergence.
-/

namespace DropFormation.Manuscript.AppA.Lemma01Piola

open ContinuousLinearMap MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

/-- Weak divergence tested against compactly supported (C^1) functions. -/
def WeakDivergence (U : Set Cartesian) (w : Cartesian → Cartesian)
    (q : Cartesian → ℝ) : Prop :=
  ∀ φ : Cartesian → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
    (∫ x in U, ⟪w x, gradient φ x⟫_ℝ) = -(∫ x in U, q x * φ x)

def jacobian (F : Cartesian ≃ₜ Cartesian) (x : Cartesian) : ℝ :=
  |(fderiv ℝ F x).det|

/-- Pullback of a scalar density by the chart. -/
def pullDensity (F : Cartesian ≃ₜ Cartesian) (q : Cartesian → ℝ) (x : Cartesian) : ℝ :=
  jacobian F x * q (F x)

/-- Contravariant Piola pushforward of a vector field. -/
def pushVelocity (F : Cartesian ≃ₜ Cartesian) (w : Cartesian → Cartesian)
    (y : Cartesian) : Cartesian :=
  let x := F.symm y
  (jacobian F x)⁻¹ • fderiv ℝ F x (w x)

@[simp] theorem pushVelocity_apply_image (F : Cartesian ≃ₜ Cartesian)
    (w : Cartesian → Cartesian) (x : Cartesian) :
    pushVelocity F w (F x) = (jacobian F x)⁻¹ • fderiv ℝ F x (w x) := by
  simp only [pushVelocity, Homeomorph.symm_apply_apply]

private theorem chart_derivative (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F)
    (x : Cartesian) : HasFDerivAt F (fderiv ℝ F x) x :=
  (hF.differentiable (by decide) x).hasFDerivAt

private theorem integral_chart (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F)
    {U : Set Cartesian} (hU : MeasurableSet U) (f : Cartesian → ℝ) :
    (∫ y in F '' U, f y) = ∫ x in U, jacobian F x * f (F x) :=
  integral_image_eq_integral_abs_det_fderiv_smul volume hU
    (fun x _ ↦ (chart_derivative F hF x).hasFDerivWithinAt) F.injective.injOn f

theorem integral_pullDensity (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F)
    {U : Set Cartesian} (hU : MeasurableSet U) (q : Cartesian → ℝ) :
    (∫ x in U, pullDensity F q x) = ∫ y in F '' U, q y :=
  (integral_chart F hF hU q).symm

theorem jacobian_pos (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F)
    (hI : ContDiff ℝ 1 F.symm) (x : Cartesian) : 0 < jacobian F x := by
  have hComp := (chart_derivative F.symm hI (F x)).comp x (chart_derivative F hF x)
  have hId : (F.symm : Cartesian → Cartesian) ∘ F = id := funext F.symm_apply_apply
  rw [hId] at hComp
  have hDeriv := hComp.unique (hasFDerivAt_id x)
  have hDet := congrArg (fun A : Cartesian →L[ℝ] Cartesian ↦ A.det) hDeriv
  change (LinearMap.comp _ _).det = LinearMap.id.det at hDet
  rw [LinearMap.det_comp, LinearMap.det_id] at hDet
  apply abs_pos.mpr
  intro hZero
  change (fderiv ℝ F x).toLinearMap.det = 0 at hZero
  rw [hZero, mul_zero] at hDet
  exact zero_ne_one hDet

/-- The Piola pushforward preserves the weak divergence equation. -/
theorem weakDivergence_pushVelocity (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F)
    (hI : ContDiff ℝ 1 F.symm) {U : Set Cartesian} (hU : MeasurableSet U)
    (w : Cartesian → Cartesian) (q : Cartesian → ℝ)
    (hw : WeakDivergence U w (pullDensity F q)) :
    WeakDivergence (F '' U) (pushVelocity F w) q := by
  intro φ hφ hφK hφU
  let ψ : Cartesian → ℝ := φ ∘ F
  have hψ : ContDiff ℝ 1 ψ := hφ.comp hF
  have hψK : HasCompactSupport ψ := hφK.comp_homeomorph F
  have hψU : tsupport ψ ⊆ U := by
    intro x hx
    rw [show ψ = φ ∘ F from rfl, tsupport_comp_eq_preimage φ F] at hx
    obtain ⟨y, hy, hyx⟩ := hφU hx
    exact F.injective hyx ▸ hy
  have hGradient (x : Cartesian) :
      ⟪fderiv ℝ F x (w x), gradient φ (F x)⟫_ℝ = ⟪w x, gradient ψ x⟫_ℝ := by
    rw [real_inner_comm (gradient φ (F x)) _, real_inner_comm (gradient ψ x) _,
      inner_gradient_left, inner_gradient_left]
    have hComp := ((hφ.differentiable (by decide) (F x)).hasFDerivAt).comp x
      (chart_derivative F hF x)
    exact congrArg (fun A : Cartesian →L[ℝ] ℝ ↦ A (w x)) hComp.fderiv.symm
  calc
    (∫ y in F '' U, ⟪pushVelocity F w y, gradient φ y⟫_ℝ) =
        ∫ x in U, jacobian F x * ⟪pushVelocity F w (F x), gradient φ (F x)⟫_ℝ :=
      integral_chart F hF hU _
    _ = ∫ x in U, ⟪w x, gradient ψ x⟫_ℝ := by
      apply setIntegral_congr_fun hU
      intro x _
      change jacobian F x * ⟪pushVelocity F w (F x), gradient φ (F x)⟫_ℝ =
        ⟪w x, gradient ψ x⟫_ℝ
      rw [pushVelocity_apply_image, real_inner_smul_left, ← mul_assoc,
        mul_inv_cancel₀ (jacobian_pos F hF hI x).ne', one_mul, hGradient]
    _ = -(∫ x in U, pullDensity F q x * ψ x) := hw ψ hψ hψK hψU
    _ = -(∫ y in F '' U, q y * φ y) := by
      rw [integral_chart F hF hU (fun y ↦ q y * φ y)]
      congr 1
      apply setIntegral_congr_fun hU
      intro x _
      exact mul_assoc _ _ _

/-- Vanishing outside the reference support persists under transport. -/
theorem tsupport_pushVelocity_subset (F : Cartesian ≃ₜ Cartesian) (w : Cartesian → Cartesian) :
    tsupport (pushVelocity F w) ⊆ F '' tsupport w := by
  refine closure_minimal ?_ (F.isClosedMap _ isClosed_closure)
  intro y hy
  refine ⟨F.symm y, subset_tsupport w ?_, F.apply_symm_apply y⟩
  intro hz
  exact hy (by simp [pushVelocity, hz])

/-- A field supported away from the boundary and the end caps retains
compact support in the image of the cut domain. -/
theorem hasCompactSupport_pushVelocity (F : Cartesian ≃ₜ Cartesian)
    {w : Cartesian → Cartesian} (hw : HasCompactSupport w) :
    HasCompactSupport (pushVelocity F w) :=
  (hw.image F.continuous).of_isClosed_subset isClosed_closure (tsupport_pushVelocity_subset F w)

/-- The coefficient of the pushed field in the reference coordinates. -/
def coefficient (F : Cartesian ≃ₜ Cartesian) (x : Cartesian) : Cartesian →L[ℝ] Cartesian :=
  (jacobian F x)⁻¹ • fderiv ℝ F x

/-- The determinant of a Cartesian derivative matrix is `C¹` in its entries. -/
theorem contDiff_det_cartesian :
    ContDiff ℝ 1 (fun A : Cartesian →L[ℝ] Cartesian ↦ A.det) := by
  classical
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hEntry (i j : Fin 3) : ContDiff ℝ 1 (fun A : Cartesian →L[ℝ] Cartesian ↦
      LinearMap.toMatrix b b A.toLinearMap i j) := by
    simp only [LinearMap.toMatrix_apply]
    exact (b.coord i).toContinuousLinearMap.contDiff.comp
      (ContinuousLinearMap.apply ℝ Cartesian (b j)).contDiff
  simp only [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  exact contDiff_const.mul (contDiff_prod fun i _ ↦ hEntry (σ i) i)

/-- The absolute Jacobian of a `C²` chart with `C¹` inverse is `C¹`. -/
theorem contDiff_jacobian (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 2 F)
    (hI : ContDiff ℝ 1 F.symm) : ContDiff ℝ 1 (jacobian F) := by
  have hF₁ : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hDeriv : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hDet : ContDiff ℝ 1 (fun x ↦ (fderiv ℝ F x).det) := contDiff_det_cartesian.comp hDeriv
  exact contDiff_iff_contDiffAt.mpr fun x ↦ hDet.contDiffAt.abs (abs_pos.mp (jacobian_pos F hF₁ hI x))

/-- A (C^2) chart with (C^1) inverse gives a (C^1) Piola coefficient. -/
theorem contDiff_coefficient (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 2 F)
    (hI : ContDiff ℝ 1 F.symm) : ContDiff ℝ 1 (coefficient F) := by
  have hF₁ : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hDeriv : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  exact ((contDiff_jacobian F hF hI).inv fun x ↦ (jacobian_pos F hF₁ hI x).ne').smul hDeriv

theorem contDiff_pushVelocity (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 2 F)
    (hI : ContDiff ℝ 1 F.symm) {w : Cartesian → Cartesian} (hw : ContDiff ℝ 1 w) :
    ContDiff ℝ 1 (pushVelocity F w) :=
  ((contDiff_coefficient F hF hI).clm_apply hw).comp hI

/-- On smooth reference fields, the derivative of the Piola pushforward
follows from the product rule and the chain rule. -/
theorem hasFDerivAt_pushVelocity (F : Cartesian ≃ₜ Cartesian)
    {w : Cartesian → Cartesian} {x : Cartesian}
    {D : Cartesian →L[ℝ] Cartesian} {C : Cartesian →L[ℝ] (Cartesian →L[ℝ] Cartesian)}
    {I : Cartesian →L[ℝ] Cartesian}
    (hw : HasFDerivAt w D x) (hC : HasFDerivAt (coefficient F) C x)
    (hI : HasFDerivAt F.symm I (F x)) :
    HasFDerivAt (pushVelocity F w) (((coefficient F x).comp D + C.flip (w x)).comp I) (F x) := by
  have h := (hC.clm_apply hw)
  have h' : HasFDerivAt (fun y : Cartesian ↦ coefficient F y (w y))
      ((coefficient F x).comp D + C.flip (w x)) (F.symm (F x)) := by
    simpa only [Homeomorph.symm_apply_apply] using h
  exact h'.comp (F x) hI

theorem measurable_pushVelocity (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F)
    {w : Cartesian → Cartesian} (hw : Measurable w) : Measurable (pushVelocity F w) := by
  have hD := hF.continuous_fderiv one_ne_zero
  have hJ : Continuous (jacobian F) := (ContinuousLinearMap.continuous_det.comp hD).abs
  have hApp : Continuous (fun p : (Cartesian →L[ℝ] Cartesian) × Cartesian ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact ((hJ.measurable.comp F.symm.continuous.measurable).inv).smul
    (hApp.measurable.comp ((hD.measurable.comp F.symm.continuous.measurable).prodMk
      (hw.comp F.symm.continuous.measurable)))

private theorem L2_image_of_sq_bound {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F) {U : Set Cartesian}
    (hU : MeasurableSet U) {f : Cartesian → E} (hf : Measurable f) {g : Cartesian → ℝ}
    (hg : IntegrableOn g U) (hBound : ∀ x ∈ U, jacobian F x * ‖f (F x)‖ ^ 2 ≤ g x) :
    MemLp f 2 (volume.restrict (F '' U)) ∧ (∫ y in F '' U, ‖f y‖ ^ 2) ≤ ∫ x in U, g x := by
  let G : Cartesian → ℝ := fun x ↦ jacobian F x * ‖f (F x)‖ ^ 2
  have hMeas : Measurable G :=
    ((ContinuousLinearMap.continuous_det.comp (hF.continuous_fderiv one_ne_zero)).abs.measurable).mul
      ((hf.norm.pow_const 2).comp F.continuous.measurable)
  have hG₀ (x : Cartesian) : 0 ≤ G x := mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hInt : IntegrableOn G U := by
    refine hg.mono' hMeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hU] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hG₀ x)]
    exact hBound x hx
  have hImage : IntegrableOn (fun y ↦ ‖f y‖ ^ 2) (F '' U) :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hU
      (fun x _ ↦ (chart_derivative F hF x).hasFDerivWithinAt) F.injective.injOn _).2 hInt
  exact ⟨(memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2 hImage,
    (integral_chart F hF hU _).le.trans (setIntegral_mono_on hInt hg hU hBound)⟩

/-- A positive lower Jacobian bound and a bound on the chart derivative
control the squared (L^2) norm after transport. -/
theorem pushVelocity_L2 (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F)
    {U : Set Cartesian} (hU : MeasurableSet U) {w : Cartesian → Cartesian}
    (hw : Measurable w) (hw₂ : MemLp w 2 (volume.restrict U))
    {j C : ℝ} (hj : 0 < j) (hC : 0 ≤ C)
    (hJ : ∀ x ∈ U, j ≤ jacobian F x) (hD : ∀ x ∈ U, ‖fderiv ℝ F x‖ ≤ C) :
    MemLp (pushVelocity F w) 2 (volume.restrict (F '' U)) ∧
      (∫ y in F '' U, ‖pushVelocity F w y‖ ^ 2) ≤
        (C ^ 2 / j) * (∫ x in U, ‖w x‖ ^ 2) := by
  have hBound (x : Cartesian) (hx : x ∈ U) :
      jacobian F x * ‖pushVelocity F w (F x)‖ ^ 2 ≤ (C ^ 2 / j) * ‖w x‖ ^ 2 := by
    have hJx : 0 < jacobian F x := hj.trans_le (hJ x hx)
    have hDx : ‖fderiv ℝ F x (w x)‖ ≤ C * ‖w x‖ :=
      ((fderiv ℝ F x).le_opNorm (w x)).trans
        (mul_le_mul_of_nonneg_right (hD x hx) (norm_nonneg _))
    have hDx₂ : ‖fderiv ℝ F x (w x)‖ ^ 2 ≤ (C * ‖w x‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).2 hDx
    rw [pushVelocity_apply_image, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hJx)]
    calc
      _ = ‖fderiv ℝ F x (w x)‖ ^ 2 / jacobian F x := by field_simp
      _ ≤ (C * ‖w x‖) ^ 2 / jacobian F x := div_le_div_of_nonneg_right hDx₂ hJx.le
      _ ≤ (C * ‖w x‖) ^ 2 / j := div_le_div_of_nonneg_left (sq_nonneg _) hj (hJ x hx)
      _ = _ := by ring
  have hMajor : IntegrableOn (fun x ↦ (C ^ 2 / j) * ‖w x‖ ^ 2) U :=
    ((memLp_two_iff_integrable_sq_norm hw₂.aestronglyMeasurable).1 hw₂).const_mul (C ^ 2 / j)
  simpa only [integral_const_mul] using
    L2_image_of_sq_bound F hF hU (measurable_pushVelocity F hF hw) hMajor hBound

/-- The differentiated Piola map has a bound using the first derivative of
its coefficient, the inverse chart derivative, and the derivative of the
reference field. -/
theorem norm_fderiv_pushVelocity_le (F : Cartesian ≃ₜ Cartesian)
    {w : Cartesian → Cartesian} {x : Cartesian}
    (hw : DifferentiableAt ℝ w x) (hC : DifferentiableAt ℝ (coefficient F) x)
    (hI : DifferentiableAt ℝ F.symm (F x)) :
    ‖fderiv ℝ (pushVelocity F w) (F x)‖ ≤
      (‖coefficient F x‖ * ‖fderiv ℝ w x‖ + ‖fderiv ℝ (coefficient F) x‖ * ‖w x‖) *
        ‖fderiv ℝ F.symm (F x)‖ := by
  rw [(hasFDerivAt_pushVelocity F hw.hasFDerivAt hC.hasFDerivAt hI.hasFDerivAt).fderiv]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
  · exact ContinuousLinearMap.opNorm_comp_le _ _
  · simpa only [opNorm_flip] using (fderiv ℝ (coefficient F) x).flip.le_opNorm (w x)

/-- The gradient estimate on differentiable reference fields. The constant
uses a common bound on the Jacobian, Piola coefficient, its derivative, and
the inverse chart derivative. -/
theorem pushVelocity_gradient_L2 (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F)
    {U : Set Cartesian} (hU : MeasurableSet U) {w : Cartesian → Cartesian}
    (hw : ∀ x ∈ U, DifferentiableAt ℝ w x)
    (hC : ∀ x ∈ U, DifferentiableAt ℝ (coefficient F) x)
    (hI : ∀ x ∈ U, DifferentiableAt ℝ F.symm (F x))
    (hw₂ : MemLp w 2 (volume.restrict U))
    (hDw₂ : MemLp (fderiv ℝ w) 2 (volume.restrict U))
    {M : ℝ} (hM : 0 ≤ M)
    (hJ : ∀ x ∈ U, jacobian F x ≤ M) (hA : ∀ x ∈ U, ‖coefficient F x‖ ≤ M)
    (hDA : ∀ x ∈ U, ‖fderiv ℝ (coefficient F) x‖ ≤ M)
    (hDI : ∀ x ∈ U, ‖fderiv ℝ F.symm (F x)‖ ≤ M) :
    MemLp (fderiv ℝ (pushVelocity F w)) 2 (volume.restrict (F '' U)) ∧
      (∫ y in F '' U, ‖fderiv ℝ (pushVelocity F w) y‖ ^ 2) ≤
        (2 * M ^ 5) * (∫ x in U, ‖fderiv ℝ w x‖ ^ 2 + ‖w x‖ ^ 2) := by
  have hBound (x : Cartesian) (hx : x ∈ U) :
      jacobian F x * ‖fderiv ℝ (pushVelocity F w) (F x)‖ ^ 2 ≤
        (2 * M ^ 5) * (‖fderiv ℝ w x‖ ^ 2 + ‖w x‖ ^ 2) := by
    let a := ‖fderiv ℝ w x‖
    let b := ‖w x‖
    have hSum : 0 ≤ a + b := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hNorm := norm_fderiv_pushVelocity_le F (hw x hx) (hC x hx) (hI x hx)
    have hLinear : ‖fderiv ℝ (pushVelocity F w) (F x)‖ ≤ M ^ 2 * (a + b) := by
      calc
        _ ≤ (M * a + M * b) * M := hNorm.trans
          (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right (hA x hx) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (hDA x hx) (norm_nonneg _)))
            (hDI x hx) (norm_nonneg _) (add_nonneg (mul_nonneg hM (norm_nonneg _))
              (mul_nonneg hM (norm_nonneg _))))
        _ = _ := by ring
    have hSquared := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sq_nonneg M) hSum)).2 hLinear
    have hSumSq : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
    calc
      _ ≤ M * (M ^ 2 * (a + b)) ^ 2 := mul_le_mul (hJ x hx) hSquared (sq_nonneg _) hM
      _ = M ^ 5 * (a + b) ^ 2 := by ring
      _ ≤ M ^ 5 * (2 * (a ^ 2 + b ^ 2)) := mul_le_mul_of_nonneg_left hSumSq (pow_nonneg hM _)
      _ = _ := by dsimp only [a, b]; ring
  have hMajor : IntegrableOn (fun x ↦ (2 * M ^ 5) * (‖fderiv ℝ w x‖ ^ 2 + ‖w x‖ ^ 2)) U :=
    (((memLp_two_iff_integrable_sq_norm hDw₂.aestronglyMeasurable).1 hDw₂).add
      ((memLp_two_iff_integrable_sq_norm hw₂.aestronglyMeasurable).1 hw₂)).const_mul (2 * M ^ 5)
  simpa only [integral_const_mul] using
    L2_image_of_sq_bound F hF hU (measurable_fderiv ℝ _) hMajor hBound

/-- On a relatively compact cut-domain, a (C^2) Piola chart sends
(C^1) fields to (C^1) fields with a uniform squared Sobolev norm bound. -/
theorem pushVelocity_C2_H1 (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 2 F)
    (hI : ContDiff ℝ 1 F.symm) {U : Set Cartesian} (hU : MeasurableSet U)
    (hK : IsCompact (closure U)) (hNonempty : U.Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Cartesian → Cartesian, ContDiff ℝ 1 w →
      MemLp w 2 (volume.restrict U) → MemLp (fderiv ℝ w) 2 (volume.restrict U) →
      MemLp (pushVelocity F w) 2 (volume.restrict (F '' U)) ∧
      MemLp (fderiv ℝ (pushVelocity F w)) 2 (volume.restrict (F '' U)) ∧
      ((∫ y in F '' U, ‖pushVelocity F w y‖ ^ 2) +
        (∫ y in F '' U, ‖fderiv ℝ (pushVelocity F w) y‖ ^ 2)) ≤
        C * ((∫ x in U, ‖w x‖ ^ 2) + (∫ x in U, ‖fderiv ℝ w x‖ ^ 2)) := by
  have hF₁ : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hA := contDiff_coefficient F hF hI
  have hD := hF₁.continuous_fderiv one_ne_zero
  have hDA := hA.continuous_fderiv one_ne_zero
  have hDI := (hI.continuous_fderiv one_ne_zero).comp F.continuous
  have hJ : Continuous (jacobian F) := (ContinuousLinearMap.continuous_det.comp hD).abs
  have hNE : (closure U).Nonempty := hNonempty.mono subset_closure
  obtain ⟨a, _, hMin⟩ := hK.exists_isMinOn hNE hJ.continuousOn
  let j := jacobian F a
  have hj : 0 < j := jacobian_pos F hF₁ hI a
  have hLower (x : Cartesian) (hx : x ∈ U) : j ≤ jacobian F x := hMin (subset_closure hx)
  let G := fun x : Cartesian ↦ jacobian F x + ‖fderiv ℝ F x‖ + ‖coefficient F x‖ +
    ‖fderiv ℝ (coefficient F) x‖ + ‖fderiv ℝ F.symm (F x)‖
  have hG : Continuous G := (((hJ.add hD.norm).add hA.continuous.norm).add hDA.norm).add hDI.norm
  obtain ⟨b, _, hMax⟩ := hK.exists_isMaxOn hNE hG.continuousOn
  let M := G b
  have hM : 0 ≤ M := by dsimp only [M, G]; positivity [jacobian_pos F hF₁ hI b]
  have hUpper (x : Cartesian) (hx : x ∈ U) : G x ≤ M := hMax (subset_closure hx)
  have hBounds (x : Cartesian) (hx : x ∈ U) :
      jacobian F x ≤ M ∧ ‖fderiv ℝ F x‖ ≤ M ∧ ‖coefficient F x‖ ≤ M ∧
      ‖fderiv ℝ (coefficient F) x‖ ≤ M ∧ ‖fderiv ℝ F.symm (F x)‖ ≤ M := by
    have h := hUpper x hx
    dsimp only [G] at h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [jacobian_pos F hF₁ hI x, norm_nonneg (fderiv ℝ F x), norm_nonneg (coefficient F x),
        norm_nonneg (fderiv ℝ (coefficient F) x), norm_nonneg (fderiv ℝ F.symm (F x))]
  have hC₀ : 0 ≤ M ^ 2 / j := div_nonneg (sq_nonneg _) hj.le
  have hC₁ : 0 ≤ 2 * M ^ 5 := mul_nonneg (by norm_num) (pow_nonneg hM _)
  refine ⟨M ^ 2 / j + 2 * M ^ 5, add_nonneg hC₀ hC₁, ?_⟩
  intro w hw hw₂ hDw₂
  obtain ⟨hVel, hVelBound⟩ := pushVelocity_L2 F hF₁ hU hw.continuous.measurable hw₂ hj hM
    hLower (fun x hx ↦ (hBounds x hx).2.1)
  obtain ⟨hGrad, hGradBound⟩ := pushVelocity_gradient_L2 F hF₁ hU
    (fun x _ ↦ hw.differentiable one_ne_zero x)
    (fun x _ ↦ hA.differentiable one_ne_zero x) (fun x _ ↦ hI.differentiable one_ne_zero (F x))
    hw₂ hDw₂ hM (fun x hx ↦ (hBounds x hx).1) (fun x hx ↦ (hBounds x hx).2.2.1)
    (fun x hx ↦ (hBounds x hx).2.2.2.1) (fun x hx ↦ (hBounds x hx).2.2.2.2)
  have hwInt := (memLp_two_iff_integrable_sq_norm hw₂.aestronglyMeasurable).1 hw₂
  have hDwInt := (memLp_two_iff_integrable_sq_norm hDw₂.aestronglyMeasurable).1 hDw₂
  rw [integral_add hDwInt hwInt, add_comm (∫ x in U, ‖fderiv ℝ w x‖ ^ 2)] at hGradBound
  refine ⟨hVel, hGrad, (add_le_add hVelBound hGradBound).trans ?_⟩
  rw [add_mul]
  refine add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ hC₀
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

/-- The periodic affine field ((x_1,x_2,0)/2) that realizes a constant
divergence. -/
def transverseMeanField : Cartesian →L[ℝ] Cartesian :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ Cartesian -
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).smulRight (EuclideanSpace.single 2 1))

theorem divergenceOf_transverseMeanField : divergenceOf transverseMeanField = 1 := by
  have h0 : (2 : Fin 3) ≠ 0 := by decide
  have h1 : (2 : Fin 3) ≠ 1 := by decide
  rw [divergenceOf, Fin.sum_univ_three]
  norm_num [transverseMeanField, smul_apply, sub_apply, smulRight_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, EuclideanSpace.proj, h0, h1]

theorem transverseMeanField_axialComponent (x : Cartesian) : transverseMeanField x 2 = 0 := by
  simp [transverseMeanField, sub_apply, smulRight_apply,
    PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.proj]

theorem transverseMeanField_axialTranslation (x : Cartesian) (s : ℝ) :
    transverseMeanField (x + s • EuclideanSpace.single 2 1) = transverseMeanField x := by
  have hZero : transverseMeanField (EuclideanSpace.single 2 1) = 0 := by
    simp [transverseMeanField, sub_apply, smulRight_apply, EuclideanSpace.proj]
  rw [map_add, map_smul, hZero, smul_zero, add_zero]

section AugmentedLift

variable {V Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

private def meanZeroProjection (μ : Q →L[ℝ] ℝ) (q₁ : Q) (h₁ : μ q₁ = 1) :
    Q →L[ℝ] μ.ker :=
  (ContinuousLinearMap.id ℝ Q - μ.smulRight q₁).codRestrict μ.ker (fun q ↦ by
    change μ (q - μ q • q₁) = 0
    rw [map_sub, map_smul, smul_eq_mul, h₁, mul_one, sub_self])

/-- Split a divergence datum into its zero-integral part and its constant
part. Use the zero-trace inverse on the first part and the affine field on
the constant part. -/
def fullDivergenceLift (μ : Q →L[ℝ] ℝ) (q₁ : Q) (h₁ : μ q₁ = 1)
    (E₀ : μ.ker →L[ℝ] V) (mode : V) : Q →L[ℝ] V :=
  E₀.comp (meanZeroProjection μ q₁ h₁) + μ.smulRight mode

theorem fullDivergenceLift_rightInverse (D : V →L[ℝ] Q) (μ : Q →L[ℝ] ℝ)
    (q₁ : Q) (h₁ : μ q₁ = 1) (E₀ : μ.ker →L[ℝ] V)
    (h₀ : ∀ q : μ.ker, D (E₀ q) = q) (mode : V) (hMode : D mode = q₁) :
    Function.RightInverse (fullDivergenceLift μ q₁ h₁ E₀ mode) D := by
  intro q
  change D (E₀ (meanZeroProjection μ q₁ h₁ q) + μ q • mode) = q
  rw [map_add, map_smul, h₀, hMode]
  change q - μ q • q₁ + μ q • q₁ = q
  exact sub_add_cancel _ _

/-- Adjust the axial integral of the divergence lift by an axial
translation with nonzero axial integral. -/
def augmentedLift (E : Q →L[ℝ] V) (M : V →L[ℝ] ℝ) (e : V) :
    Q × ℝ →L[ℝ] V :=
  let u := E.comp (fst ℝ Q ℝ)
  u + (snd ℝ Q ℝ - M.comp u).smulRight ((M e)⁻¹ • e)

theorem augmentedLift_rightInverse (D : V →L[ℝ] Q) (E : Q →L[ℝ] V)
    (M : V →L[ℝ] ℝ) (e : V) (hE : Function.RightInverse E D)
    (hD : D e = 0) (hM : M e ≠ 0) :
    Function.RightInverse (augmentedLift E M e) (D.prod M) := by
  intro x
  change (D (E x.1 + (x.2 - M (E x.1)) • ((M e)⁻¹ • e)),
    M (E x.1 + (x.2 - M (E x.1)) • ((M e)⁻¹ • e))) = x
  apply Prod.ext
  · change D (E x.1 + (x.2 - M (E x.1)) • ((M e)⁻¹ • e)) = x.1
    rw [map_add, map_smul, map_smul, hD, smul_zero, smul_zero, add_zero, hE]
  · change M (E x.1 + (x.2 - M (E x.1)) • ((M e)⁻¹ • e)) = x.2
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      inv_mul_cancel₀ hM, mul_one]
    ring

/-- The augmented inverse with the Hilbert product norm used in
the weak traction problem. -/
theorem hilbertAugmentedLift_rightInverse (D : V →L[ℝ] Q) (E : Q →L[ℝ] V)
    (M : V →L[ℝ] ℝ) (e : V) (hE : Function.RightInverse E D)
    (hD : D e = 0) (hM : M e ≠ 0) :
    let J := WithLp.prodContinuousLinearEquiv 2 ℝ Q ℝ
    Function.RightInverse ((augmentedLift E M e).comp J.toContinuousLinearMap)
      (J.symm.toContinuousLinearMap.comp (D.prod M)) := by
  intro J x
  change J.symm ((D.prod M) (augmentedLift E M e (J x))) = x
  rw [augmentedLift_rightInverse D E M e hE hD hM (J x), J.symm_apply_apply]

end AugmentedLift

end

end DropFormation.Manuscript.AppA.Lemma01Piola
