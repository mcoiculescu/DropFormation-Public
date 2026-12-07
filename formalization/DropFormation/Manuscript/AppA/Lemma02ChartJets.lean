import DropFormation.Manuscript.AppA.Lemma01PiolaDensity
import DropFormation.Manuscript.AppA.Lemma02C1ChartWeak
import DropFormation.Manuscript.AppA.Lemma02ChartCoefficients
import DropFormation.Manuscript.AppA.Lemma02WeakH1Closed
import DropFormation.Manuscript.AppA.Lemma03WeakUniqueness

/-!
# Bounded pullback of the weak velocity and derivative jets

The scalar Jacobian bounds the ordinary L² pullback. The differential
then acts on the pulled weak derivative by composition.
-/

open ContinuousLinearMap Filter Function MeasureTheory Set
open scoped ENNReal

namespace DropFormation.Manuscript.AppA.Lemma02ChartJets

open Lemma01Piola Lemma01PiolaDensity Lemma02C1ChartWeak Lemma02ChartCoefficients Lemma02ChartMeasure
  Lemma02WeakH1Closed Lemma03PhysicalH1 Lemma03WeakUniqueness

noncomputable section

private theorem chartMapPreserving (F : Cartesian ≃ₜ Cartesian) (Ω : Set Cartesian) :
    MeasurePreserving F (volume.restrict (F ⁻¹' Ω)) ((volume.restrict (F ⁻¹' Ω)).map F) :=
  ⟨F.continuous.measurable, rfl⟩

/-- Ordinary pullback of L² classes, with no density in the value formula. -/
def chartPullbackLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Cartesian ≃ₜ Cartesian) (hI : ContDiff ℝ 1 F.symm) {Ω : Set Cartesian}
    (hΩ : MeasurableSet Ω) {C : ℝ} (hC : ∀ y ∈ Ω, jacobian F.symm y ≤ C) :
    Lp E 2 (volume.restrict Ω) →L[ℝ] Lp E 2 (volume.restrict (F ⁻¹' Ω)) :=
  (Lp.compMeasurePreservingₗᵢ ℝ F (chartMapPreserving F Ω)).toContinuousLinearMap.comp
    (Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (map_restrict_chart_le F hI hΩ hC))

theorem coeFn_chartPullbackLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Cartesian ≃ₜ Cartesian) (hI : ContDiff ℝ 1 F.symm) {Ω : Set Cartesian}
    (hΩ : MeasurableSet Ω) {C : ℝ} (hC : ∀ y ∈ Ω, jacobian F.symm y ≤ C)
    (u : Lp E 2 (volume.restrict Ω)) :
    chartPullbackLp F hI hΩ hC u =ᵐ[volume.restrict (F ⁻¹' Ω)] fun x => u (F x) := by
  let hB := map_restrict_chart_le F hI hΩ hC
  let U := Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hB u
  have hIdent := (chartMapPreserving F Ω).quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hB u)
  exact (Lp.coeFn_compMeasurePreserving U (chartMapPreserving F Ω)).trans hIdent

theorem norm_chartPullbackLp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Cartesian ≃ₜ Cartesian) (hI : ContDiff ℝ 1 F.symm) {Ω : Set Cartesian}
    (hΩ : MeasurableSet Ω) {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ y ∈ Ω, jacobian F.symm y ≤ C)
    (u : Lp E 2 (volume.restrict Ω)) : ‖chartPullbackLp F hI hΩ hC u‖ ≤ C ^ (1 / 2 : ℝ) * ‖u‖ := by
  let hB := map_restrict_chart_le F hI hΩ hC
  let L : Lp E 2 (volume.restrict Ω) →L[ℝ] Lp E 2 ((volume.restrict (F ⁻¹' Ω)).map F) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hB
  change ‖(Lp.compMeasurePreservingₗᵢ ℝ F (chartMapPreserving F Ω)) (L u)‖ ≤ _
  rw [LinearIsometry.norm_map]
  refine (L.le_opNorm u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  simpa only [L, ENNReal.toReal_ofReal hC₀, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat] using
    (Lp.norm_LpToLpOfMeasureLeSMul_le (E := E) (p := 2) ENNReal.ofReal_ne_top hB)

abbrev Tensor := Cartesian →L[ℝ] Cartesian

/-- Composition on the right by a chart differential. -/
def rightComposition (A : Tensor) : Tensor →L[ℝ] Tensor := (compL ℝ Cartesian Cartesian Cartesian).flip A

@[simp] theorem rightComposition_apply (A D : Tensor) : rightComposition A D = D.comp A := rfl

theorem continuous_rightComposition : Continuous rightComposition :=
  (compL ℝ Cartesian Cartesian Cartesian).flip.continuous

theorem norm_rightComposition_le (A : Tensor) : ‖rightComposition A‖ ≤ ‖A‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun D => ?_
  rw [rightComposition_apply, mul_comm]
  exact ContinuousLinearMap.opNorm_comp_le D A

theorem norm_rightComposition_sub_le (A B : Tensor) :
    ‖rightComposition A - rightComposition B‖ ≤ ‖A - B‖ := by
  change ‖(compL ℝ Cartesian Cartesian Cartesian).flip A -
    (compL ℝ Cartesian Cartesian Cartesian).flip B‖ ≤ _
  rw [← map_sub]
  exact norm_rightComposition_le (A - B)

/-- The weak H¹ pullback along the chart, with the actual weak chain rule. -/
def chartPullbackJets (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F) (hI : ContDiff ℝ 1 F.symm)
    {Ω : Set Cartesian} (hΩ : IsOpen Ω) {C B : ℝ} (hC : ∀ y ∈ Ω, jacobian F.symm y ≤ C)
    (hB : 0 ≤ B) (hDiff : ∀ x ∈ F ⁻¹' Ω, ‖fderiv ℝ F x‖ ≤ B) :
    VelocityJets Ω →L[ℝ] VelocityJets (F ⁻¹' Ω) := by
  let U := F ⁻¹' Ω
  let μ := volume.restrict U
  let Q₀ := chartPullbackLp (E := Cartesian) F hI hΩ.measurableSet hC
  let Q₁ := chartPullbackLp (E := Tensor) F hI hΩ.measurableSet hC
  let T := fun x => rightComposition (fderiv ℝ F x)
  have hT : AEStronglyMeasurable T μ :=
    (continuous_rightComposition.comp (hF.continuous_fderiv one_ne_zero)).aestronglyMeasurable
  have hTb : ∀ᵐ x ∂μ, ‖T x‖ ≤ B :=
    (ae_restrict_mem (hΩ.preimage F.continuous).measurableSet).mono fun x hx =>
      (norm_rightComposition_le _).trans (hDiff x hx)
  let G := coefficientLp T hT hB hTb
  let L : VelocityJets Ω →L[ℝ] VelocityLp U × Lp Tensor 2 μ :=
    (Q₀.comp (velocityProjection Ω)).prod
      ((G.comp Q₁).comp ((snd ℝ (VelocityLp Ω) (Lp Tensor 2 (volume.restrict Ω))).domRestrict (weakH1Jets volume Ω)))
  refine L.codRestrict (weakH1Jets volume U) fun j => ?_
  have hu := coeFn_chartPullbackLp F hI hΩ.measurableSet hC j.val.1
  have hD := coeFn_chartPullbackLp F hI hΩ.measurableSet hC j.val.2
  have hG := coeFn_coefficientLp T hT hB hTb (Q₁ j.val.2)
  have hGrad : G (Q₁ j.val.2) =ᵐ[μ] fun x => (j.val.2 (F x)).comp (fderiv ℝ F x) :=
    hG.trans (hD.mono fun x hx => by
      change Q₁ j.val.2 x = j.val.2 (F x) at hx
      exact congrArg (fun A : Tensor => A.comp (fderiv ℝ F x)) hx)
  exact weakDerivative_congr
    (weakDerivative_chart F hF hI hΩ j.property (Lp.memLp j.val.1) (Lp.memLp j.val.2)) hu.symm hGrad.symm

theorem coeFn_chartPullbackJets_value (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F)
    (hI : ContDiff ℝ 1 F.symm) {Ω : Set Cartesian} (hΩ : IsOpen Ω) {C B : ℝ}
    (hC : ∀ y ∈ Ω, jacobian F.symm y ≤ C) (hB : 0 ≤ B)
    (hDiff : ∀ x ∈ F ⁻¹' Ω, ‖fderiv ℝ F x‖ ≤ B) (j : VelocityJets Ω) :
    (chartPullbackJets F hF hI hΩ hC hB hDiff j).val.1 =ᵐ[volume.restrict (F ⁻¹' Ω)]
      fun x => j.val.1 (F x) :=
  coeFn_chartPullbackLp F hI hΩ.measurableSet hC j.val.1

theorem coeFn_chartPullbackJets_gradient (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F)
    (hI : ContDiff ℝ 1 F.symm) {Ω : Set Cartesian} (hΩ : IsOpen Ω) {C B : ℝ}
    (hC : ∀ y ∈ Ω, jacobian F.symm y ≤ C) (hB : 0 ≤ B)
    (hDiff : ∀ x ∈ F ⁻¹' Ω, ‖fderiv ℝ F x‖ ≤ B) (j : VelocityJets Ω) :
    (chartPullbackJets F hF hI hΩ hC hB hDiff j).val.2 =ᵐ[volume.restrict (F ⁻¹' Ω)]
      fun x => (j.val.2 (F x)).comp (fderiv ℝ F x) := by
  let μ := volume.restrict (F ⁻¹' Ω)
  let Q := chartPullbackLp (E := Tensor) F hI hΩ.measurableSet hC
  let T := fun x => rightComposition (fderiv ℝ F x)
  have hT : AEStronglyMeasurable T μ :=
    (continuous_rightComposition.comp (hF.continuous_fderiv one_ne_zero)).aestronglyMeasurable
  have hTb : ∀ᵐ x ∂μ, ‖T x‖ ≤ B :=
    (ae_restrict_mem (hΩ.preimage F.continuous).measurableSet).mono fun x hx =>
      (norm_rightComposition_le _).trans (hDiff x hx)
  change (coefficientLp T hT hB hTb (Q j.val.2)) =ᵐ[μ] _
  refine (coeFn_coefficientLp T hT hB hTb (Q j.val.2)).trans ?_
  exact (coeFn_chartPullbackLp F hI hΩ.measurableSet hC j.val.2).mono fun x hx =>
    congrArg (fun A : Tensor => A.comp (fderiv ℝ F x)) hx

theorem norm_chartPullbackJets_value_le (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F)
    (hI : ContDiff ℝ 1 F.symm) {Ω : Set Cartesian} (hΩ : IsOpen Ω) {C B : ℝ}
    (hC₀ : 0 ≤ C) (hC : ∀ y ∈ Ω, jacobian F.symm y ≤ C) (hB : 0 ≤ B)
    (hDiff : ∀ x ∈ F ⁻¹' Ω, ‖fderiv ℝ F x‖ ≤ B) (j : VelocityJets Ω) :
    ‖(chartPullbackJets F hF hI hΩ hC hB hDiff j).val.1‖ ≤ C ^ (1 / 2 : ℝ) * ‖j.val.1‖ :=
  norm_chartPullbackLp_le F hI hΩ.measurableSet hC₀ hC j.val.1

theorem norm_chartPullbackJets_gradient_le (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F)
    (hI : ContDiff ℝ 1 F.symm) {Ω : Set Cartesian} (hΩ : IsOpen Ω) {C B : ℝ}
    (hC₀ : 0 ≤ C) (hC : ∀ y ∈ Ω, jacobian F.symm y ≤ C) (hB : 0 ≤ B)
    (hDiff : ∀ x ∈ F ⁻¹' Ω, ‖fderiv ℝ F x‖ ≤ B) (j : VelocityJets Ω) :
    ‖(chartPullbackJets F hF hI hΩ hC hB hDiff j).val.2‖ ≤ (B * C ^ (1 / 2 : ℝ)) * ‖j.val.2‖ := by
  let μ := volume.restrict (F ⁻¹' Ω)
  let Q := chartPullbackLp (E := Tensor) F hI hΩ.measurableSet hC
  let T := fun x => rightComposition (fderiv ℝ F x)
  have hT : AEStronglyMeasurable T μ :=
    (continuous_rightComposition.comp (hF.continuous_fderiv one_ne_zero)).aestronglyMeasurable
  have hTb : ∀ᵐ x ∂μ, ‖T x‖ ≤ B :=
    (ae_restrict_mem (hΩ.preimage F.continuous).measurableSet).mono fun x hx =>
      (norm_rightComposition_le _).trans (hDiff x hx)
  change ‖coefficientLp T hT hB hTb (Q j.val.2)‖ ≤ _
  refine (norm_coefficientLp_apply_le T hT hB hTb (Q j.val.2)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_chartPullbackLp_le F hI hΩ.measurableSet hC₀ hC j.val.2) hB

theorem norm_chartPullbackJets_sum_le (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F)
    (hI : ContDiff ℝ 1 F.symm) {Ω : Set Cartesian} (hΩ : IsOpen Ω) {C B : ℝ}
    (hC₀ : 0 ≤ C) (hC : ∀ y ∈ Ω, jacobian F.symm y ≤ C) (hB : 0 ≤ B)
    (hDiff : ∀ x ∈ F ⁻¹' Ω, ‖fderiv ℝ F x‖ ≤ B) (j : VelocityJets Ω) :
    let w := chartPullbackJets F hF hI hΩ hC hB hDiff j
    ‖w.val.1‖ + ‖w.val.2‖ ≤ max 1 B * C ^ (1 / 2 : ℝ) * (‖j.val.1‖ + ‖j.val.2‖) := by
  dsimp only
  have hV := norm_chartPullbackJets_value_le F hF hI hΩ hC₀ hC hB hDiff j
  have hD := norm_chartPullbackJets_gradient_le F hF hI hΩ hC₀ hC hB hDiff j
  refine (add_le_add hV hD).trans ?_
  rw [mul_add]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 B)
        (Real.rpow_nonneg hC₀ _)) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 B)
      (Real.rpow_nonneg hC₀ _)) (norm_nonneg _)

/-- The weak pullback when the reference domain is named by a geometric identity. -/
def chartPullbackBetweenJets (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F)
    (hI : ContDiff ℝ 1 F.symm) {Ω U : Set Cartesian} (hΩ : IsOpen Ω) (hU : F ⁻¹' Ω = U)
    {C B : ℝ} (hC : ∀ y ∈ Ω, jacobian F.symm y ≤ C) (hB : 0 ≤ B)
    (hDiff : ∀ x ∈ U, ‖fderiv ℝ F x‖ ≤ B) : VelocityJets Ω →L[ℝ] VelocityJets U := by
  subst U
  exact chartPullbackJets F hF hI hΩ hC hB hDiff

theorem coeFn_chartPullbackBetweenJets_value (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F)
    (hI : ContDiff ℝ 1 F.symm) {Ω U : Set Cartesian} (hΩ : IsOpen Ω) (hU : F ⁻¹' Ω = U)
    {C B : ℝ} (hC : ∀ y ∈ Ω, jacobian F.symm y ≤ C) (hB : 0 ≤ B)
    (hDiff : ∀ x ∈ U, ‖fderiv ℝ F x‖ ≤ B) (j : VelocityJets Ω) :
    (chartPullbackBetweenJets F hF hI hΩ hU hC hB hDiff j).val.1 =ᵐ[volume.restrict U]
      fun x => j.val.1 (F x) := by
  subst U
  exact coeFn_chartPullbackJets_value F hF hI hΩ hC hB hDiff j

theorem coeFn_chartPullbackBetweenJets_gradient (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F)
    (hI : ContDiff ℝ 1 F.symm) {Ω U : Set Cartesian} (hΩ : IsOpen Ω) (hU : F ⁻¹' Ω = U)
    {C B : ℝ} (hC : ∀ y ∈ Ω, jacobian F.symm y ≤ C) (hB : 0 ≤ B)
    (hDiff : ∀ x ∈ U, ‖fderiv ℝ F x‖ ≤ B) (j : VelocityJets Ω) :
    (chartPullbackBetweenJets F hF hI hΩ hU hC hB hDiff j).val.2 =ᵐ[volume.restrict U]
      fun x => (j.val.2 (F x)).comp (fderiv ℝ F x) := by
  subst U
  exact coeFn_chartPullbackJets_gradient F hF hI hΩ hC hB hDiff j

theorem chartPullbackBetweenJets_symm_apply (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 1 F)
    (hI : ContDiff ℝ 1 F.symm) {Ω U : Set Cartesian} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hPre : F ⁻¹' Ω = U) (hInvPre : F.symm ⁻¹' U = Ω) {C B D E : ℝ}
    (hC : ∀ y ∈ Ω, jacobian F.symm y ≤ C) (hB : 0 ≤ B) (hDiff : ∀ x ∈ U, ‖fderiv ℝ F x‖ ≤ B)
    (hD : ∀ x ∈ U, jacobian F x ≤ D) (hE : 0 ≤ E) (hInvDiff : ∀ y ∈ Ω, ‖fderiv ℝ F.symm y‖ ≤ E)
    (j : VelocityJets Ω) :
    chartPullbackBetweenJets F.symm hI hF hU hInvPre hD hE hInvDiff
      (chartPullbackBetweenJets F hF hI hΩ hPre hC hB hDiff j) = j := by
  apply weakH1Jets_value_injective hΩ
  apply Lp.ext
  let v := chartPullbackBetweenJets F hF hI hΩ hPre hC hB hDiff j
  let w := chartPullbackBetweenJets F.symm hI hF hU hInvPre hD hE hInvDiff v
  have hImg : F.symm '' Ω = U := by rw [← hPre]; exact F.toEquiv.image_symm_eq_preimage Ω
  have hQmp : Measure.QuasiMeasurePreserving F.symm (volume.restrict Ω) (volume.restrict U) := by
    rw [← hImg]
    exact quasiMeasurePreserving_chart F.symm hI hF hΩ.measurableSet
  have hv := hQmp.ae_eq_comp (coeFn_chartPullbackBetweenJets_value F hF hI hΩ hPre hC hB hDiff j)
  have hw := coeFn_chartPullbackBetweenJets_value F.symm hI hF hU hInvPre hD hE hInvDiff v
  filter_upwards [hv, hw] with x hx hx'
  change v.val.1 (F.symm x) = j.val.1 (F (F.symm x)) at hx
  change w.val.1 x = j.val.1 x
  rw [hx', hx, F.apply_symm_apply]

end

end DropFormation.Manuscript.AppA.Lemma02ChartJets
