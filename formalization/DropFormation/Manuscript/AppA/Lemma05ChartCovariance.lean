import DropFormation.Manuscript.AppA.Lemma02ChartL2Inverse
import DropFormation.Manuscript.AppA.Lemma05ChartMixedOperator

/-!
# Covariance of the shifted cap equations

Ordinary pullback transports the velocity, pressure and test velocity.
The momentum functional pairs with the inverse test pullback, and the
divergence datum pulls back with the volume Jacobian.
-/

namespace DropFormation.Manuscript.AppA.Lemma05ChartCovariance

open Filter MeasureTheory Set ContinuousLinearMap Lemma01Piola Lemma01PiolaDensity
open Lemma02ChartJets Lemma02ChartL2Inverse Lemma05CapHilbert Lemma05MixedInverse
open Lemma05ShiftedWeakForm Lemma05ChartMixedOperator AppC.Lemma02Stress
open Lemma02ZeroTrace (ScalarLp)
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

/-- A global differentiable chart of the reference cap onto the physical cap,
with bounds on the two differentials and their volume Jacobians. -/
structure CapChart (Ω Q : Set Cartesian) where
  chart : Cartesian ≃ₜ Cartesian
  contDiff_chart : ContDiff ℝ 1 chart
  contDiff_symm : ContDiff ℝ 1 chart.symm
  open_physical : IsOpen Ω
  open_reference : IsOpen Q
  preimage_eq : chart ⁻¹' Ω = Q
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  fderiv_le : ∀ x ∈ Q, ‖fderiv ℝ chart x‖ ≤ bound
  fderiv_symm_le : ∀ y ∈ Ω, ‖fderiv ℝ chart.symm y‖ ≤ bound
  jacobian_le : ∀ x ∈ Q, jacobian chart x ≤ bound
  jacobian_symm_le : ∀ y ∈ Ω, jacobian chart.symm y ≤ bound

variable {Ω Q : Set Cartesian}

theorem CapChart.symm_preimage_eq (c : CapChart Ω Q) : c.chart.symm ⁻¹' Q = Ω := by
  ext x
  simp [← c.preimage_eq]

theorem CapChart.image_eq (c : CapChart Ω Q) : c.chart '' Q = Ω :=
  (c.chart.image_eq_preimage_symm Q).trans c.symm_preimage_eq

def CapChart.symm (c : CapChart Ω Q) : CapChart Q Ω where
  chart := c.chart.symm
  contDiff_chart := c.contDiff_symm
  contDiff_symm := c.contDiff_chart
  open_physical := c.open_reference
  open_reference := c.open_physical
  preimage_eq := c.symm_preimage_eq
  bound := c.bound
  bound_nonneg := c.bound_nonneg
  fderiv_le := c.fderiv_symm_le
  fderiv_symm_le := c.fderiv_le
  jacobian_le := c.jacobian_symm_le
  jacobian_symm_le := c.jacobian_le

private theorem bound_on_compact {K : Set Cartesian} (hK : IsCompact K)
    {g : Cartesian → ℝ} (hg : Continuous g) : ∃ b, ∀ x ∈ K, g x ≤ b := by
  obtain ⟨b, hb⟩ := hK.bddAbove_image hg.continuousOn
  exact ⟨b, fun x hx => hb (mem_image_of_mem g hx)⟩

private theorem continuous_jacobian (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F) :
    Continuous (jacobian F) :=
  (ContinuousLinearMap.continuous_det.comp (hF.continuous_fderiv one_ne_zero)).abs

/-- The chart bounds on a bounded reference cap follow from continuity on its closure. -/
def CapChart.ofBounded (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F)
    (hI : ContDiff ℝ 1 F.symm) (hΩ : IsOpen Ω) (hPre : F ⁻¹' Ω = Q)
    (hQb : Bornology.IsBounded Q) : CapChart Ω Q := by
  classical
  have hK := hQb.isCompact_closure
  have hKΩ := hK.image F.continuous
  have hΩsub : Ω ⊆ F '' closure Q := by
    intro x hx
    refine ⟨F.symm x, subset_closure ?_, F.apply_symm_apply x⟩
    rw [← hPre]
    change F (F.symm x) ∈ Ω
    rwa [F.apply_symm_apply]
  let B := bound_on_compact hK (hF.continuous_fderiv one_ne_zero).norm
  let C := bound_on_compact hKΩ (hI.continuous_fderiv one_ne_zero).norm
  let D := bound_on_compact hK (continuous_jacobian F hF)
  let E := bound_on_compact hKΩ (continuous_jacobian F.symm hI)
  let M : ℝ := max 0 (max (max B.choose C.choose) (max D.choose E.choose))
  have hM : max (max B.choose C.choose) (max D.choose E.choose) ≤ M := le_max_right _ _
  refine ⟨F, hF, hI, hΩ, hPre ▸ hΩ.preimage F.continuous, hPre, M, le_max_left _ _, ?_, ?_, ?_, ?_⟩
  · exact fun x hx => (B.choose_spec x (subset_closure hx)).trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans hM))
  · exact fun x hx => (C.choose_spec x (hΩsub hx)).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans hM))
  · exact fun x hx => (D.choose_spec x (subset_closure hx)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans hM))
  · exact fun x hx => (E.choose_spec x (hΩsub hx)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hM))

private def velocityPullback (c : CapChart Ω Q) : CapVelocity Ω →L[ℝ] CapVelocity Q :=
  (toVelocityJets Q).symm.toContinuousLinearMap.comp
    ((chartPullbackBetweenJets c.chart c.contDiff_chart c.contDiff_symm c.open_physical
      c.preimage_eq c.jacobian_symm_le c.bound_nonneg c.fderiv_le).comp
      (toVelocityJets Ω).toContinuousLinearMap)

private theorem toVelocityJets_pullback (c : CapChart Ω Q) (v : CapVelocity Ω) :
    toVelocityJets Q (velocityPullback c v) =
      chartPullbackBetweenJets c.chart c.contDiff_chart c.contDiff_symm c.open_physical
        c.preimage_eq c.jacobian_symm_le c.bound_nonneg c.fderiv_le (toVelocityJets Ω v) := by
  simp only [velocityPullback, comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]

private theorem velocityPullback_symm (c : CapChart Ω Q) (v : CapVelocity Ω) :
    velocityPullback c.symm (velocityPullback c v) = v := by
  apply (toVelocityJets Ω).injective
  refine (toVelocityJets_pullback c.symm (velocityPullback c v)).trans
    ((congrArg _ (toVelocityJets_pullback c v)).trans ?_)
  exact chartPullbackBetweenJets_symm_apply c.chart c.contDiff_chart c.contDiff_symm
    c.open_physical c.open_reference c.preimage_eq c.symm_preimage_eq c.jacobian_symm_le
    c.bound_nonneg c.fderiv_le c.jacobian_le c.bound_nonneg c.fderiv_symm_le (toVelocityJets Ω v)

def CapChart.velocity (c : CapChart Ω Q) : CapVelocity Ω ≃L[ℝ] CapVelocity Q :=
  ContinuousLinearEquiv.equivOfInverse (velocityPullback c) (velocityPullback c.symm)
    (velocityPullback_symm c) (velocityPullback_symm c.symm)

theorem CapChart.velocity_value_ae (c : CapChart Ω Q) (v : CapVelocity Ω) :
    velocityProjection Q (c.velocity v) =ᵐ[volume.restrict Q]
      fun x => velocityProjection Ω v (c.chart x) := by
  change velocityProjection Q (velocityPullback c v) =ᵐ[_] _
  rw [← toVelocityJets_fst, toVelocityJets_pullback]
  exact coeFn_chartPullbackBetweenJets_value c.chart c.contDiff_chart c.contDiff_symm
    c.open_physical c.preimage_eq c.jacobian_symm_le c.bound_nonneg c.fderiv_le (toVelocityJets Ω v)

private theorem velocityPullback_gradient_ae (c : CapChart Ω Q) (v : CapVelocity Ω) :
    operatorGradientProjection Q (c.velocity v) =ᵐ[volume.restrict Q] fun x =>
      (operatorGradientProjection Ω v (c.chart x)).comp (fderiv ℝ c.chart x) := by
  change operatorGradientProjection Q (velocityPullback c v) =ᵐ[_] _
  rw [← toVelocityJets_snd, toVelocityJets_pullback]
  exact coeFn_chartPullbackBetweenJets_gradient c.chart c.contDiff_chart c.contDiff_symm
    c.open_physical c.preimage_eq c.jacobian_symm_le c.bound_nonneg c.fderiv_le (toVelocityJets Ω v)

private def pressurePullback (c : CapChart Ω Q) : ScalarLp Ω →L[ℝ] ScalarLp Q :=
  chartPullbackBetweenLp c.chart c.contDiff_symm c.open_physical.measurableSet
    c.preimage_eq c.jacobian_symm_le

private theorem pressurePullback_symm (c : CapChart Ω Q) (p : ScalarLp Ω) :
    pressurePullback c.symm (pressurePullback c p) = p :=
  chartPullbackBetweenLp_symm_apply c.chart c.contDiff_chart c.contDiff_symm
    c.open_physical.measurableSet c.open_reference.measurableSet
    c.preimage_eq c.symm_preimage_eq c.jacobian_symm_le c.jacobian_le p

def CapChart.pressure (c : CapChart Ω Q) : ScalarLp Ω ≃L[ℝ] ScalarLp Q :=
  ContinuousLinearEquiv.equivOfInverse (pressurePullback c) (pressurePullback c.symm)
    (pressurePullback_symm c) (pressurePullback_symm c.symm)

theorem CapChart.pressure_ae (c : CapChart Ω Q) (p : ScalarLp Ω) :
    c.pressure p =ᵐ[volume.restrict Q] fun x => p (c.chart x) :=
  coeFn_chartPullbackBetweenLp c.chart c.contDiff_symm c.open_physical.measurableSet
    c.preimage_eq c.jacobian_symm_le p

private theorem fderiv_comp_symm (c : CapChart Ω Q) (x : Cartesian) :
    (fderiv ℝ c.chart x).comp (fderiv ℝ c.chart.symm (c.chart x)) =
      ContinuousLinearMap.id ℝ Cartesian := by
  have h := ((c.contDiff_chart.differentiable one_ne_zero (c.chart.symm (c.chart x))).hasFDerivAt).comp
    (c.chart x) (c.contDiff_symm.differentiable one_ne_zero (c.chart x)).hasFDerivAt
  have hFun : (c.chart : Cartesian → Cartesian) ∘ c.chart.symm = (_root_.id : Cartesian → Cartesian) :=
    funext c.chart.apply_symm_apply
  rw [hFun, c.chart.symm_apply_apply] at h
  exact h.unique (hasFDerivAt_id (c.chart x))

private theorem recoveredGradient_ae (c : CapChart Ω Q) (J : MatrixCoefficient Q)
    (hJ : J =ᵐ[volume.restrict Q] fun x => fderiv ℝ c.chart.symm (c.chart x)) (v : CapVelocity Ω) :
    (fun x => (operatorGradientProjection Q (c.velocity v) x).comp (J x)) =ᵐ[volume.restrict Q]
      fun x => operatorGradientProjection Ω v (c.chart x) := by
  filter_upwards [velocityPullback_gradient_ae c v, hJ] with x hG hJx
  change operatorGradientProjection Q (c.velocity v) x =
    (operatorGradientProjection Ω v (c.chart x)).comp (fderiv ℝ c.chart x) at hG
  change J x = fderiv ℝ c.chart.symm (c.chart x) at hJx
  rw [hG, hJx, comp_assoc, fderiv_comp_symm c x, comp_id]

private theorem CapChart.integral (c : CapChart Ω Q) (f : Cartesian → ℝ) :
    (∫ x in Q, jacobian c.chart x * f (c.chart x)) = ∫ y in Ω, f y := by
  have h := integral_pullDensity c.chart c.contDiff_chart c.open_reference.measurableSet f
  rwa [c.image_eq] at h

private theorem jacobian_symm_mul (c : CapChart Ω Q) (x : Cartesian) :
    jacobian c.chart.symm (c.chart x) * jacobian c.chart x = 1 := by
  have hDet := congrArg (fun D : Cartesian →L[ℝ] Cartesian => D.det) (fderiv_comp_symm c x)
  change LinearMap.det ((fderiv ℝ c.chart x).toLinearMap.comp
    (fderiv ℝ c.chart.symm (c.chart x)).toLinearMap) =
      LinearMap.det (LinearMap.id : Cartesian →ₗ[ℝ] Cartesian) at hDet
  rw [LinearMap.det_comp, LinearMap.det_id] at hDet
  rw [mul_comm, jacobian, jacobian, ← abs_mul]
  exact (congrArg abs hDet).trans abs_one

private def densityPullbackAux (c : CapChart Ω Q) {U : Set Cartesian} (hU : c.chart '' Q = U) :
    ScalarLp U →L[ℝ] ScalarLp Q := by
  subst hU
  exact pullDensityLp c.chart c.contDiff_chart c.contDiff_symm c.open_reference.measurableSet
    c.bound_nonneg c.jacobian_le

private theorem densityPullbackAux_ae (c : CapChart Ω Q) {U : Set Cartesian}
    (hU : c.chart '' Q = U) (q : ScalarLp U) :
    densityPullbackAux c hU q =ᵐ[volume.restrict Q] fun x => jacobian c.chart x * q (c.chart x) := by
  subst hU
  exact pullDensityLp_coeFn c.chart c.contDiff_chart c.contDiff_symm c.open_reference.measurableSet
    c.bound_nonneg c.jacobian_le q

private def densityPullback (c : CapChart Ω Q) : ScalarLp Ω →L[ℝ] ScalarLp Q :=
  densityPullbackAux c c.image_eq

private theorem densityPullback_ae (c : CapChart Ω Q) (q : ScalarLp Ω) :
    densityPullback c q =ᵐ[volume.restrict Q] fun x => jacobian c.chart x * q (c.chart x) :=
  densityPullbackAux_ae c c.image_eq q

private theorem CapChart.quasiMeasurePreserving (c : CapChart Ω Q) :
    Measure.QuasiMeasurePreserving c.chart (volume.restrict Q) (volume.restrict Ω) := by
  have h := quasiMeasurePreserving_chart c.chart c.contDiff_chart c.contDiff_symm
    c.open_reference.measurableSet
  rwa [c.image_eq] at h

private theorem densityPullback_symm (c : CapChart Ω Q) (q : ScalarLp Ω) :
    densityPullback c.symm (densityPullback c q) = q := by
  apply Lp.ext
  filter_upwards [densityPullback_ae c.symm (densityPullback c q),
    c.symm.quasiMeasurePreserving.ae_eq_comp (densityPullback_ae c q)] with y hI hF
  change densityPullback c.symm (densityPullback c q) y =
    jacobian c.chart.symm y * densityPullback c q (c.chart.symm y) at hI
  change densityPullback c q (c.chart.symm y) =
    jacobian c.chart (c.chart.symm y) * q (c.chart (c.chart.symm y)) at hF
  have hJ := jacobian_symm_mul c (c.chart.symm y)
  rw [c.chart.apply_symm_apply] at hJ hF
  rw [hI, hF, ← mul_assoc, hJ, one_mul]

def CapChart.density (c : CapChart Ω Q) : ScalarLp Ω ≃L[ℝ] ScalarLp Q :=
  ContinuousLinearEquiv.equivOfInverse (densityPullback c) (densityPullback c.symm)
    (densityPullback_symm c) (densityPullback_symm c.symm)

theorem CapChart.density_ae (c : CapChart Ω Q) (q : ScalarLp Ω) :
    c.density q =ᵐ[volume.restrict Q] fun x => jacobian c.chart x * q (c.chart x) :=
  densityPullback_ae c q

end

end DropFormation.Manuscript.AppA.Lemma05ChartCovariance
