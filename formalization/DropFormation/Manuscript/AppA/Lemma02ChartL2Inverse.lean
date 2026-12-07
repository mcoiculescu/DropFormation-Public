import DropFormation.Manuscript.AppA.Lemma02ChartJets

/-!
# Two-sided L² pullback bounds

The pullbacks for a chart and its inverse cancel on L² classes. The two
Jacobian bounds therefore give both norm comparisons for the strain.
-/

open Filter MeasureTheory Set

namespace DropFormation.Manuscript.AppA.Lemma02ChartL2Inverse

open Lemma01Piola Lemma01PiolaDensity Lemma02ChartJets Lemma02WeakH1Closed

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def chartPullbackBetweenLp (F : Cartesian ≃ₜ Cartesian) (hI : ContDiff ℝ 1 F.symm)
    {Ω U : Set Cartesian} (hΩ : MeasurableSet Ω) (hU : F ⁻¹' Ω = U)
    {C : ℝ} (hC : ∀ y ∈ Ω, jacobian F.symm y ≤ C) :
    Lp E 2 (volume.restrict Ω) →L[ℝ] Lp E 2 (volume.restrict U) := by
  subst U
  exact chartPullbackLp F hI hΩ hC

theorem coeFn_chartPullbackBetweenLp (F : Cartesian ≃ₜ Cartesian) (hI : ContDiff ℝ 1 F.symm)
    {Ω U : Set Cartesian} (hΩ : MeasurableSet Ω) (hU : F ⁻¹' Ω = U)
    {C : ℝ} (hC : ∀ y ∈ Ω, jacobian F.symm y ≤ C) (u : Lp E 2 (volume.restrict Ω)) :
    chartPullbackBetweenLp F hI hΩ hU hC u =ᵐ[volume.restrict U] fun x => u (F x) := by
  subst U
  exact coeFn_chartPullbackLp F hI hΩ hC u

theorem norm_chartPullbackBetweenLp_le (F : Cartesian ≃ₜ Cartesian) (hI : ContDiff ℝ 1 F.symm)
    {Ω U : Set Cartesian} (hΩ : MeasurableSet Ω) (hU : F ⁻¹' Ω = U)
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ y ∈ Ω, jacobian F.symm y ≤ C) (u : Lp E 2 (volume.restrict Ω)) :
    ‖chartPullbackBetweenLp F hI hΩ hU hC u‖ ≤ C ^ (1 / 2 : ℝ) * ‖u‖ := by
  subst U
  exact norm_chartPullbackLp_le F hI hΩ hC₀ hC u

theorem chartPullbackBetweenLp_symm_apply (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F)
    (hI : ContDiff ℝ 1 F.symm) {Ω U : Set Cartesian} (hΩ : MeasurableSet Ω) (hU : MeasurableSet U)
    (hPre : F ⁻¹' Ω = U) (hInvPre : F.symm ⁻¹' U = Ω) {C D : ℝ}
    (hC : ∀ y ∈ Ω, jacobian F.symm y ≤ C) (hD : ∀ x ∈ U, jacobian F x ≤ D)
    (u : Lp E 2 (volume.restrict Ω)) :
    chartPullbackBetweenLp F.symm hF hU hInvPre hD (chartPullbackBetweenLp F hI hΩ hPre hC u) = u := by
  apply Lp.ext
  let v := chartPullbackBetweenLp F hI hΩ hPre hC u
  have hImg : F.symm '' Ω = U := (F.toEquiv.image_symm_eq_preimage Ω).trans hPre
  have hQmp : Measure.QuasiMeasurePreserving F.symm (volume.restrict Ω) (volume.restrict U) := by
    rw [← hImg]
    exact quasiMeasurePreserving_chart F.symm hI hF hΩ
  have hv := hQmp.ae_eq_comp (coeFn_chartPullbackBetweenLp F hI hΩ hPre hC u)
  have hw := coeFn_chartPullbackBetweenLp F.symm hF hU hInvPre hD v
  filter_upwards [hv, hw] with x hx hx'
  change v (F.symm x) = u (F (F.symm x)) at hx
  rw [hx', hx, F.apply_symm_apply]

theorem norm_chartPullbackBetweenJets_value_le (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F)
    (hI : ContDiff ℝ 1 F.symm) {Ω U : Set Cartesian} (hΩ : IsOpen Ω) (hU : F ⁻¹' Ω = U)
    {C B : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ y ∈ Ω, jacobian F.symm y ≤ C) (hB : 0 ≤ B)
    (hDiff : ∀ x ∈ U, ‖fderiv ℝ F x‖ ≤ B) (j : VelocityJets Ω) :
    ‖(chartPullbackBetweenJets F hF hI hΩ hU hC hB hDiff j).val.1‖ ≤ C ^ (1 / 2 : ℝ) * ‖j.val.1‖ := by
  subst U
  exact norm_chartPullbackJets_value_le F hF hI hΩ hC₀ hC hB hDiff j

theorem norm_chartPullbackBetweenJets_sum_le (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F)
    (hI : ContDiff ℝ 1 F.symm) {Ω U : Set Cartesian} (hΩ : IsOpen Ω) (hU : F ⁻¹' Ω = U)
    {C B : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ y ∈ Ω, jacobian F.symm y ≤ C) (hB : 0 ≤ B)
    (hDiff : ∀ x ∈ U, ‖fderiv ℝ F x‖ ≤ B) (j : VelocityJets Ω) :
    let w := chartPullbackBetweenJets F hF hI hΩ hU hC hB hDiff j
    ‖w.val.1‖ + ‖w.val.2‖ ≤ max 1 B * C ^ (1 / 2 : ℝ) * (‖j.val.1‖ + ‖j.val.2‖) := by
  subst U
  exact norm_chartPullbackJets_sum_le F hF hI hΩ hC₀ hC hB hDiff j

end

end DropFormation.Manuscript.AppA.Lemma02ChartL2Inverse
