import DropFormation.Manuscript.AppA.Lemma02ChartL2Inverse
import DropFormation.Manuscript.AppA.Lemma02RigidOrthogonality
import DropFormation.Manuscript.AppC.Prop01GraphChange

/-!
# Physical strain and axial integral in radial coordinates

The physical weak strain is the strain of the reference weak derivative
composed with the inverse differential. The physical axial integral has
the radial Jacobian as a weight in the cylinder coordinates.
-/

open ContinuousLinearMap Filter Function MeasureTheory Set

namespace DropFormation.Manuscript.AppA.Lemma02RadialChartJets

open AppC.Prop01GraphChange Lemma01Piola Lemma01PiolaDensity Lemma02ChartJets Lemma02ChartL2Inverse Lemma02Korn
  Lemma02RigidOrthogonality Lemma02WeakH1Closed Lemma02ZeroTrace

/-- The strain of a physical field, pulled to the reference domain, is
computed from the actual reference derivative and the inverse differential. -/
theorem coeFn_graphChart_strain {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hc : ContDiff ℝ 1 h)
    (hp : ∀ z, 0 < h z) {Ω : Set Cartesian} (hΩ : IsOpen Ω) {C B : ℝ}
    (hJac : ∀ y ∈ Ω, jacobian (graphChart hR hc.continuous hp).symm y ≤ C) (hB : 0 ≤ B)
    (hDiff : ∀ x ∈ graphChart hR hc.continuous hp ⁻¹' Ω,
      ‖fderiv ℝ (graphChart hR hc.continuous hp) x‖ ≤ B) (j : VelocityJets Ω) :
    let F := graphChart hR hc.continuous hp
    let hF := graphChart_contDiff hR hc hp
    let hI := graphChart_symm_contDiff hR hc hp
    let v := chartPullbackJets F hF hI hΩ hJac hB hDiff j
    chartPullbackLp F hI hΩ.measurableSet hJac (strainProjection Ω j)
      =ᵐ[volume.restrict (F ⁻¹' Ω)] fun x =>
        strain ((v.val.2 x).comp (inverseDifferential R h x)) := by
  let F := graphChart hR hc.continuous hp
  let hF := graphChart_contDiff hR hc hp
  let hI := graphChart_symm_contDiff hR hc hp
  let U := F ⁻¹' Ω
  let v := chartPullbackJets F hF hI hΩ hJac hB hDiff j
  have hU : IsOpen U := hΩ.preimage F.continuous
  have hImage : F '' U = Ω := image_preimage_eq _ F.surjective
  have hPull : Measure.QuasiMeasurePreserving F (volume.restrict U) (volume.restrict Ω) := by
    rw [← hImage]
    exact quasiMeasurePreserving_chart F hF hI hU.measurableSet
  have hPhysical := hPull.ae (strainLp_ae Ω j.val.2)
  have hStrain := coeFn_chartPullbackLp F hI hΩ.measurableSet hJac (strainProjection Ω j)
  have hDerivative := coeFn_chartPullbackJets_gradient F hF hI hΩ hJac hB hDiff j
  change chartPullbackLp F hI hΩ.measurableSet hJac (strainProjection Ω j)
    =ᵐ[volume.restrict U] fun x => strain ((v.val.2 x).comp (inverseDifferential R h x))
  filter_upwards [hPhysical, hStrain, hDerivative] with x hS hP hD
  have hF' : fderiv ℝ F x = differential R h x :=
    (hasFDerivAt_graphChart hR hc.continuous hp (hc.differentiable one_ne_zero (x 2))).fderiv
  change (strainProjection Ω j) (F x) = strain (j.val.2 (F x)) at hS
  change v.val.2 x = (j.val.2 (F x)).comp (fderiv ℝ F x) at hD
  rw [hP, hS, hD, hF', ContinuousLinearMap.comp_assoc,
    differential_comp_inverse (R := R) (h := h) (x := x) hR.ne' (hp (x 2)).ne',
    ContinuousLinearMap.comp_id]

/-- Weighted axial integral of the ordinary pullback of the velocity jet. -/
theorem integral_axial_graphChart {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hc : ContDiff ℝ 1 h)
    (hp : ∀ z, 0 < h z) {Ω : Set Cartesian} (hΩ : IsOpen Ω) {C B : ℝ}
    (hJac : ∀ y ∈ Ω, jacobian (graphChart hR hc.continuous hp).symm y ≤ C) (hB : 0 ≤ B)
    (hDiff : ∀ x ∈ graphChart hR hc.continuous hp ⁻¹' Ω,
      ‖fderiv ℝ (graphChart hR hc.continuous hp) x‖ ≤ B) (j : VelocityJets Ω) :
    let F := graphChart hR hc.continuous hp
    let hF := graphChart_contDiff hR hc hp
    let hI := graphChart_symm_contDiff hR hc hp
    let v := chartPullbackJets F hF hI hΩ hJac hB hDiff j
    (∫ y in Ω, j.val.1 y 2) = ∫ x in F ⁻¹' Ω, (h (x 2) / R) ^ 2 * v.val.1 x 2 := by
  let F := graphChart hR hc.continuous hp
  let hF := graphChart_contDiff hR hc hp
  let hI := graphChart_symm_contDiff hR hc hp
  let U := F ⁻¹' Ω
  let v := chartPullbackJets F hF hI hΩ hJac hB hDiff j
  have hU : IsOpen U := hΩ.preimage F.continuous
  have hImage : F '' U = Ω := image_preimage_eq _ F.surjective
  change (∫ y in Ω, j.val.1 y 2) = ∫ x in U, (h (x 2) / R) ^ 2 * v.val.1 x 2
  calc
    _ = ∫ x in U, pullDensity F (fun y => j.val.1 y 2) x := by
      rw [integral_pullDensity F hF hU.measurableSet, hImage]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [coeFn_chartPullbackJets_value F hF hI hΩ hJac hB hDiff j] with x hx
      change v.val.1 x = j.val.1 (F x) at hx
      rw [pullDensity, graphChart_jacobian hR hc hp x, hx]

theorem coeFn_graphChartBetween_strain {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hc : ContDiff ℝ 1 h)
    (hp : ∀ z, 0 < h z) {Ω U : Set Cartesian} (hΩ : IsOpen Ω)
    (hU : graphChart hR hc.continuous hp ⁻¹' Ω = U) {C B : ℝ}
    (hJac : ∀ y ∈ Ω, jacobian (graphChart hR hc.continuous hp).symm y ≤ C) (hB : 0 ≤ B)
    (hDiff : ∀ x ∈ U, ‖fderiv ℝ (graphChart hR hc.continuous hp) x‖ ≤ B) (j : VelocityJets Ω) :
    let F := graphChart hR hc.continuous hp
    let hF := graphChart_contDiff hR hc hp
    let hI := graphChart_symm_contDiff hR hc hp
    let v := chartPullbackBetweenJets F hF hI hΩ hU hJac hB hDiff j
    chartPullbackBetweenLp F hI hΩ.measurableSet hU hJac (strainProjection Ω j)
      =ᵐ[volume.restrict U] fun x => strain ((v.val.2 x).comp (inverseDifferential R h x)) := by
  subst U
  exact coeFn_graphChart_strain hR hc hp hΩ hJac hB hDiff j

theorem integral_axial_graphChartBetween {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ} (hc : ContDiff ℝ 1 h)
    (hp : ∀ z, 0 < h z) {Ω U : Set Cartesian} (hΩ : IsOpen Ω)
    (hU : graphChart hR hc.continuous hp ⁻¹' Ω = U) {C B : ℝ}
    (hJac : ∀ y ∈ Ω, jacobian (graphChart hR hc.continuous hp).symm y ≤ C) (hB : 0 ≤ B)
    (hDiff : ∀ x ∈ U, ‖fderiv ℝ (graphChart hR hc.continuous hp) x‖ ≤ B) (j : VelocityJets Ω) :
    let F := graphChart hR hc.continuous hp
    let hF := graphChart_contDiff hR hc hp
    let hI := graphChart_symm_contDiff hR hc hp
    let v := chartPullbackBetweenJets F hF hI hΩ hU hJac hB hDiff j
    (∫ y in Ω, j.val.1 y 2) = ∫ x in U, (h (x 2) / R) ^ 2 * v.val.1 x 2 := by
  subst U
  exact integral_axial_graphChart hR hc hp hΩ hJac hB hDiff j

end DropFormation.Manuscript.AppA.Lemma02RadialChartJets
