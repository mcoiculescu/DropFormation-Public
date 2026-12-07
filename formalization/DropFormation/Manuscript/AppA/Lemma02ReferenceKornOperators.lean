import DropFormation.Manuscript.AppA.Lemma01MeanZeroDensity
import DropFormation.Manuscript.AppA.Lemma02ChartJets
import DropFormation.Manuscript.AppA.Lemma02ZeroTrace

/-!
# Strain and axial integral on the fixed domain

The reference operators apply the inverse chart differential to the weak
gradient and the Jacobian to the axial component of the velocity. Uniform
convergence of these coefficients gives convergence in operator norm.
-/

open ContinuousLinearMap Filter MeasureTheory Set
open scoped Topology

namespace DropFormation.Manuscript.AppA.Lemma02ReferenceKornOperators

open Lemma01MeanZeroDensity Lemma02ChartCoefficients Lemma02ChartJets Lemma02Korn
  Lemma02WeakH1Closed Lemma02ZeroTrace Lemma03PhysicalH1

noncomputable section

/-- The full weak derivative component of a velocity jet. -/
def gradientProjection (U : Set Cartesian) : VelocityJets U →L[ℝ] GradientLp U :=
  (snd ℝ (VelocityLp U) (GradientLp U)).domRestrict (weakH1Jets volume U)

@[simp] theorem gradientProjection_apply (U : Set Cartesian) (j : VelocityJets U) :
    gradientProjection U j = j.val.2 := rfl

private theorem ae_rightComposition_bound {μ : Measure Cartesian} {J : Cartesian → Tensor} {M : ℝ}
    (hJ : ∀ᵐ x ∂μ, ‖J x‖ ≤ M) : ∀ᵐ x ∂μ, ‖rightComposition (J x)‖ ≤ M :=
  hJ.mono fun x hx => (norm_rightComposition_le (J x)).trans hx

/-- The strain of the reference gradient composed with the inverse chart differential. -/
def referenceStrain (U : Set Cartesian) (J : Cartesian → Tensor)
    (hJ : AEStronglyMeasurable J (volume.restrict U)) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ᵐ x ∂volume.restrict U, ‖J x‖ ≤ M) : VelocityJets U →L[ℝ] GradientLp U :=
  (strainLp U).comp ((coefficientLp (fun x => rightComposition (J x))
    (continuous_rightComposition.comp_aestronglyMeasurable hJ) hM (ae_rightComposition_bound hBound)).comp
    (gradientProjection U))

theorem coeFn_referenceStrain (U : Set Cartesian) (J : Cartesian → Tensor)
    (hJ : AEStronglyMeasurable J (volume.restrict U)) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ᵐ x ∂volume.restrict U, ‖J x‖ ≤ M) (j : VelocityJets U) :
    referenceStrain U J hJ hM hBound j =ᵐ[volume.restrict U]
      fun x => strain ((j.val.2 x).comp (J x)) := by
  let T := fun x => rightComposition (J x)
  let hT := continuous_rightComposition.comp_aestronglyMeasurable hJ
  let B := coefficientLp T hT hM (ae_rightComposition_bound hBound)
  change strainLp U (B j.val.2) =ᵐ[volume.restrict U] _
  filter_upwards [strainLp_ae U (B j.val.2),
    coeFn_coefficientLp T hT hM (ae_rightComposition_bound hBound) j.val.2] with x hS hD
  rw [hS, hD, rightComposition_apply]

private def axialCoefficient (r : ℝ) : Cartesian →L[ℝ] ℝ :=
  r • EuclideanSpace.proj (2 : Fin 3)

private theorem continuous_axialCoefficient : Continuous axialCoefficient :=
  continuous_id.smul continuous_const

private theorem norm_axialCoefficient_le (r : ℝ) : ‖axialCoefficient r‖ ≤ ‖r‖ := by
  have hProj : ‖(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2)‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x => ?_
    change ‖x (2 : Fin 3)‖ ≤ 1 * ‖x‖
    simpa only [one_mul] using PiLp.norm_apply_le x (2 : Fin 3)
  rw [axialCoefficient, norm_smul]
  simpa only [mul_one] using (mul_le_mul_of_nonneg_left hProj (norm_nonneg r))

private theorem norm_axialCoefficient_sub_le (r s : ℝ) :
    ‖axialCoefficient r - axialCoefficient s‖ ≤ ‖r - s‖ := by
  simpa only [axialCoefficient, sub_smul] using norm_axialCoefficient_le (r - s)

private theorem ae_axialCoefficient_bound {μ : Measure Cartesian} {W : Cartesian → ℝ} {M : ℝ}
    (hW : ∀ᵐ x ∂μ, ‖W x‖ ≤ M) : ∀ᵐ x ∂μ, ‖axialCoefficient (W x)‖ ≤ M :=
  hW.mono fun x hx => (norm_axialCoefficient_le (W x)).trans hx

/-- The reference integral of the axial component weighted by the Jacobian. -/
def referenceAxialIntegral (U : Set Cartesian) [IsFiniteMeasure (volume.restrict U)]
    (W : Cartesian → ℝ) (hW : AEStronglyMeasurable W (volume.restrict U))
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ᵐ x ∂volume.restrict U, ‖W x‖ ≤ M) :
    VelocityJets U →L[ℝ] ℝ :=
  (l2IntegralCLM (volume.restrict U)).comp ((coefficientLp (fun x => axialCoefficient (W x))
    (continuous_axialCoefficient.comp_aestronglyMeasurable hW) hM (ae_axialCoefficient_bound hBound)).comp
    (velocityProjection U))

theorem referenceAxialIntegral_apply (U : Set Cartesian) [IsFiniteMeasure (volume.restrict U)]
    (W : Cartesian → ℝ) (hW : AEStronglyMeasurable W (volume.restrict U))
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ᵐ x ∂volume.restrict U, ‖W x‖ ≤ M) (j : VelocityJets U) :
    referenceAxialIntegral U W hW hM hBound j = ∫ x in U, W x * j.val.1 x 2 := by
  let T := fun x => axialCoefficient (W x)
  let hT := continuous_axialCoefficient.comp_aestronglyMeasurable hW
  let B := coefficientLp T hT hM (ae_axialCoefficient_bound hBound)
  change l2IntegralCLM (volume.restrict U) (B j.val.1) = _
  rw [l2IntegralCLM_apply]
  apply integral_congr_ae
  filter_upwards [coeFn_coefficientLp T hT hM (ae_axialCoefficient_bound hBound) j.val.1] with x hx
  exact hx

theorem continuousOn_referenceStrain {P : Type*} [TopologicalSpace P] {S : Set P}
    (U : Set Cartesian) (J : P → Cartesian → Tensor)
    (hJ : ∀ p, AEStronglyMeasurable (J p) (volume.restrict U))
    {M : P → ℝ} (hM : ∀ p, 0 ≤ M p) (hBound : ∀ p, ∀ᵐ x ∂volume.restrict U, ‖J p x‖ ≤ M p)
    (hCont : ∀ p ∈ S, ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝[S] p,
      ∀ᵐ x ∂volume.restrict U, ‖J q x - J p x‖ ≤ ε) :
    ContinuousOn (fun p => referenceStrain U (J p) (hJ p) (hM p) (hBound p)) S := by
  let T := fun p x => rightComposition (J p x)
  have hCoeff := continuousOn_coefficientLp T
    (fun p => continuous_rightComposition.comp_aestronglyMeasurable (hJ p)) hM
    (fun p => ae_rightComposition_bound (hBound p)) (S := S) (by
      intro p hp ε hε
      filter_upwards [hCont p hp ε hε] with q hq
      exact hq.mono fun x hx => (norm_rightComposition_sub_le _ _).trans hx)
  exact continuousOn_const.clm_comp (hCoeff.clm_comp continuousOn_const)

theorem continuousOn_referenceAxialIntegral {P : Type*} [TopologicalSpace P] {S : Set P}
    (U : Set Cartesian) [IsFiniteMeasure (volume.restrict U)] (W : P → Cartesian → ℝ)
    (hW : ∀ p, AEStronglyMeasurable (W p) (volume.restrict U))
    {M : P → ℝ} (hM : ∀ p, 0 ≤ M p) (hBound : ∀ p, ∀ᵐ x ∂volume.restrict U, ‖W p x‖ ≤ M p)
    (hCont : ∀ p ∈ S, ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝[S] p,
      ∀ᵐ x ∂volume.restrict U, ‖W q x - W p x‖ ≤ ε) :
    ContinuousOn (fun p => referenceAxialIntegral U (W p) (hW p) (hM p) (hBound p)) S := by
  let T := fun p x => axialCoefficient (W p x)
  have hCoeff := continuousOn_coefficientLp T
    (fun p => continuous_axialCoefficient.comp_aestronglyMeasurable (hW p)) hM
    (fun p => ae_axialCoefficient_bound (hBound p)) (S := S) (by
      intro p hp ε hε
      filter_upwards [hCont p hp ε hε] with q hq
      exact hq.mono fun x hx => (norm_axialCoefficient_sub_le _ _).trans hx)
  exact continuousOn_const.clm_comp (hCoeff.clm_comp continuousOn_const)

end

end DropFormation.Manuscript.AppA.Lemma02ReferenceKornOperators
