import DropFormation.Definitions.Stokes
import DropFormation.Definitions.TubeGeometryLemmas
import DropFormation.Manuscript.AppB.Lemma01LateralMeasure
import DropFormation.Manuscript.AppB.Lemma01OrthogonalAction
import DropFormation.Manuscript.AppB.Lemma01PolarAverage
import DropFormation.Manuscript.AppB.Lemma01WeakSymmetry
import DropFormation.Manuscript.AppB.ScreenedWeakBalance
import DropFormation.Manuscript.AppB.ScreenedWeight
import DropFormation.Manuscript.AppC.Lemma02RampCancellation
import DropFormation.Manuscript.AppC.Lemma02Stress
import DropFormation.Manuscript.AppC.Lemma03WallPolar
import DropFormation.Manuscript.AppC.Prop01GraphBoundary
import DropFormation.Manuscript.AppF.Lemma03WeakBalance
import DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm
import DropFormation.Manuscript.S02.Prop01
import DropFormation.Manuscript.S02.Prop01Balance
import DropFormation.Manuscript.S05.Prop01ComparisonField
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Screened weak balance and energy identity for Proposition 5.1

Translates the compact integration-by-parts balance, sectional axial force cancellation,
and global exponentially screened energy identity from Appendix F (`Lemma03WeakBalance`) to
the quintic comparison pair `(comparisonVelocity, comparisonPressure)` of Proposition 5.1.
-/

namespace DropFormation.Manuscript.S05.Prop01ScreenedIdentity

open Bornology ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace Interval Pointwise Topology

open DropFormation.Manuscript.AppB.Lemma01WeakSymmetry (lateralAreaDensity)
open DropFormation.Manuscript.AppB.Lemma01OrthogonalAction (angleHaar)
open DropFormation.Manuscript.AppB.Lemma01PolarAverage (wallPoint wallPoint_eq)
open DropFormation.Manuscript.AppB.ScreenedWeakBalance
  (axialStressColumn comovingField comovingField_eq hasFDerivAt_screenedTest
    screenedTest stress_pairing_screenedTestGradient)
open DropFormation.Manuscript.AppB.ScreenedWeight
  (abs_deriv_screeningWeight hasDerivAt_naturalCoordinate integrable_screeningWeight_inv_radius
    naturalCoordinate screeningWeight)
open DropFormation.Manuscript.AppC.Lemma02RampCancellation
  (ae_axial_ne measurableSet_rampSlab rampSlab setIntegral_rampSlab_eq_iterated)
open DropFormation.Manuscript.AppC.Lemma02Stress (frobeniusPairing gradientDensity strainDensity)
open DropFormation.Manuscript.AppF.Lemma03WeakBalance
  (globalWallMeasure measurePreserving_axialTransverse
    axialTransverse axialTransverse_symm_apply stress_ibp_on_volumeCut)
open DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm (naturalDistance)
open DropFormation.Manuscript.S02.Prop01Balance
  (axialForce axialForce_eq axialSectionIntegral sectionPoint)
open DropFormation.Manuscript.S05.Prop01ComparisonField
  (axialForce_comparison_ball capillaryWallTraction_eq_neg_curvature_smul_wallNormal
    comparisonAxialMean comparisonBodyForce comparisonBodyForce_periodic comparisonPressure
    comparisonPressure_periodic comparisonVelocity comparisonVelocity_periodic_shift
    comparisonWallTraction comparisonWallTraction_periodic contDiff_comparisonPressure
    contDiff_comparisonVelocity continuous_comparisonBodyForce continuous_comparisonWallTraction
    divergenceOf_comparisonVelocity fderiv_comparisonVelocity_periodic
    neg_laplacian_add_gradient_comparison rSq traction_comparison wallNormal
    wallNormal_liftCircle)

noncomputable section

def eAxial : Cartesian := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

theorem mem_liftedTube_iff {L : ℝ} {h : AddCircle L → ℝ} (hp : ∀ z, 0 < h z) {x : Cartesian} :
    x ∈ liftedTube h ↔ ‖(periodicProjection L x).1‖ < liftCircle L h (x 2) := by
  change periodicProjection L x ∈ tube h ↔ _
  rw [mem_tube_iff]
  · have hSq : ‖(periodicProjection L x).1‖ ^ 2 =
        ((periodicProjection L x).1 0) ^ 2 + ((periodicProjection L x).1 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change ((periodicProjection L x).1 0) ^ 2 + ((periodicProjection L x).1 1) ^ 2 <
        liftCircle L h (x 2) ^ 2 ↔ _
    rw [← hSq]
    exact sq_lt_sq₀ (norm_nonneg _) (hp _).le
  · exact hp _

theorem mem_liftedClosedTube_iff_transverse {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) {x : Cartesian} :
    x ∈ liftedClosedTube h ↔ ‖AppB.ScreenedPressureSlab.transversePart x‖ ≤ liftCircle L h (x 2) :=
  (mem_liftedClosedTube_iff_definingFunction_le hc hp).trans (by
    change x 0 ^ 2 + x 1 ^ 2 - liftCircle L h (x 2) ^ 2 ≤ 0 ↔ _
    have hr : ‖AppB.ScreenedPressureSlab.transversePart x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      rfl
    have hpos : 0 < liftCircle L h (x 2) := hp (x 2 : AddCircle L)
    rw [sub_nonpos, ← hr, sq_le_sq₀ (norm_nonneg _) hpos.le])

theorem mem_liftedClosedTube_of_mem_liftedSurface {L : ℝ} {h : AddCircle L → ℝ}
    {x : Cartesian} (hx : x ∈ liftedSurface h) : x ∈ liftedClosedTube h := by
  change periodicProjection L x ∈ closure (tube h)
  rw [closure_eq_self_union_frontier]
  exact Or.inr hx

private theorem volumeCut_subset_liftedTube {L : ℝ} {h : AddCircle L → ℝ} (hp : ∀ z, 0 < h z)
    (J : Set ℝ) : AppC.Lemma03WallPolar.volumeCut (liftCircle L h) J ⊆ liftedTube h := by
  intro x hx
  change x 2 ∈ _ ∧ ‖WithLp.toLp 2 ![x 0, x 1]‖ < liftCircle L h (x 2) at hx
  rw [mem_liftedTube_iff hp]
  exact hx.2

theorem rampSlab_Ioo_ae_eq_volumeCut_Ico {L : ℝ} (h : AddCircle L → ℝ) (c₁ c₂ : ℝ) :
    rampSlab (liftCircle L h) (Ioo c₁ c₂) =ᵐ[volume]
      AppC.Lemma03WallPolar.volumeCut (liftCircle L h) (Ico c₁ c₂) := by
  change (rampSlab (liftCircle L h) (Ioo c₁ c₂) : Set Cartesian) =ᵐ[volume]
    rampSlab (liftCircle L h) (Ico c₁ c₂)
  have hDiff : ∀ᵐ x : Cartesian, x 2 ≠ c₁ := ae_axial_ne c₁
  filter_upwards [hDiff] with x hx
  simp only [rampSlab, mem_Ioo, mem_Ico]
  exact propext ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1.le, h2⟩, h3⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨lt_of_le_of_ne h1 hx.symm, h2⟩, h3⟩⟩

private theorem transverse_coord_abs_le (a b : ℝ) :
    |a| ≤ ‖(WithLp.toLp 2 ![a, b] : Transverse)‖ ∧
      |b| ≤ ‖(WithLp.toLp 2 ![a, b] : Transverse)‖ :=
  ⟨by have h := PiLp.norm_apply_le (WithLp.toLp 2 ![a, b] : Transverse) 0
      rwa [Real.norm_eq_abs] at h,
    by have h := PiLp.norm_apply_le (WithLp.toLp 2 ![a, b] : Transverse) 1
       rwa [Real.norm_eq_abs] at h⟩

private def realAdjointCLM : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
  LinearMap.mkContinuous
    { toFun := ContinuousLinearMap.adjoint
      map_add' := fun A B => by
        apply ContinuousLinearMap.ext
        intro v
        apply ext_inner_left ℝ
        intro u
        rw [ContinuousLinearMap.adjoint_inner_right, add_apply, add_apply,
          inner_add_left, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
          ContinuousLinearMap.adjoint_inner_right]
      map_smul' := fun c A => by
        apply ContinuousLinearMap.ext
        intro v
        apply ext_inner_left ℝ
        intro u
        rw [ContinuousLinearMap.adjoint_inner_right, smul_apply, smul_apply,
          RingHom.id_apply, real_inner_smul_left, real_inner_smul_right,
          ContinuousLinearMap.adjoint_inner_right] }
    1
    fun A => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v => ?_
      by_cases hv : A.adjoint v = 0
      · change ‖A.adjoint v‖ ≤ ‖A‖ * ‖v‖; rw [hv, norm_zero]; positivity
      have hSq : ‖A.adjoint v‖ ^ 2 ≤ (‖A‖ * ‖v‖) * ‖A.adjoint v‖ := by
        calc
          ‖A.adjoint v‖ ^ 2 = ⟪A.adjoint v, A.adjoint v⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
          _ = ⟪A (A.adjoint v), v⟫_ℝ := ContinuousLinearMap.adjoint_inner_right A (A.adjoint v) v
          _ = ⟪v, A (A.adjoint v)⟫_ℝ := real_inner_comm _ _
          _ ≤ ‖v‖ * ‖A (A.adjoint v)‖ := real_inner_le_norm _ _
          _ ≤ ‖v‖ * (‖A‖ * ‖A.adjoint v‖) := by gcongr; exact A.le_opNorm _
          _ = (‖A‖ * ‖v‖) * ‖A.adjoint v‖ := by ring
      exact le_of_mul_le_mul_right (by simpa [sq] using hSq) (norm_pos_iff.mpr hv)

private def strainCLM : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (Cartesian →L[ℝ] Cartesian) + realAdjointCLM)

private theorem stress_one_eq (q : ℝ) (A : Cartesian →L[ℝ] Cartesian) :
    stress 1 q A = (-q) • ContinuousLinearMap.id ℝ Cartesian + (2 : ℝ) • strainCLM A := by
  ext v
  simp [stress, strain, strainCLM, realAdjointCLM, add_apply, smul_apply]

theorem continuousOn_stress_one {s : Set Cartesian} {q : Cartesian → ℝ}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian} (hq : ContinuousOn q s) (hA : ContinuousOn A s) :
    ContinuousOn (fun x => stress 1 (q x) (A x)) s := by
  simp_rw [stress_one_eq]
  exact (hq.neg.smul continuousOn_const).add
    ((continuousOn_const : ContinuousOn (fun _ : Cartesian => (2 : ℝ)) s).smul
      (strainCLM.continuous.comp_continuousOn hA))

theorem continuous_stress_one {q : Cartesian → ℝ}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian} (hq : Continuous q) (hA : Continuous A) :
    Continuous (fun x => stress 1 (q x) (A x)) := by
  simp_rw [stress_one_eq]
  exact (hq.neg.smul continuous_const).add
    ((continuous_const : Continuous (fun _ : Cartesian => (2 : ℝ))).smul
      (strainCLM.continuous.comp hA))

private theorem laplacianWithin_sub {u₁ u₂ : Cartesian → Cartesian} {U : Set Cartesian}
    (hOpen : IsOpen U) {x : Cartesian} (hx : x ∈ U)
    (hu₁ : ContDiffOn ℝ 2 u₁ U) (hu₂ : ContDiff ℝ 2 u₂) :
    InnerProductSpace.laplacianWithin (fun y => u₁ y - u₂ y) U x =
      InnerProductSpace.laplacianWithin u₁ U x - Laplacian.laplacian u₂ x := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis _ hOpen.uniqueDiffOn hx e,
    InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis _ hOpen.uniqueDiffOn hx e,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u₂ e]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1At : ContDiffAt ℝ 2 u₁ x := hu₁.contDiffAt (hOpen.mem_nhds hx)
  have hEq1 : iteratedFDerivWithin ℝ 2 (fun y => u₁ y - u₂ y) U x =
      iteratedFDeriv ℝ 2 (fun y => u₁ y - u₂ y) x :=
    iteratedFDerivWithin_of_isOpen 2 hOpen hx
  have hEq2 : iteratedFDerivWithin ℝ 2 u₁ U x = iteratedFDeriv ℝ 2 u₁ x :=
    iteratedFDerivWithin_of_isOpen 2 hOpen hx
  rw [hEq1, hEq2, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  have hFd : fderiv ℝ (fun y => u₁ y - u₂ y) =ᶠ[𝓝 x] fun y => fderiv ℝ u₁ y - fderiv ℝ u₂ y := by
    filter_upwards [hOpen.mem_nhds hx] with y hy
    exact fderiv_sub ((hu₁.contDiffAt (hOpen.mem_nhds hy)).differentiableAt (by decide))
      (hu₂.differentiable (by decide) y)
  have hd1 : DifferentiableAt ℝ (fderiv ℝ u₁) x :=
    (h1At.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hd2 : DifferentiableAt ℝ (fderiv ℝ u₂) x :=
    (hu₂.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero x
  have hSub : fderiv ℝ (fun y => fderiv ℝ u₁ y - fderiv ℝ u₂ y) x =
      fderiv ℝ (fderiv ℝ u₁) x - fderiv ℝ (fderiv ℝ u₂) x :=
    fderiv_sub hd1 hd2
  rw [hFd.fderiv_eq, hSub]
  simp

private theorem gradientWithin_sub {p₁ p₂ : Cartesian → ℝ} {U : Set Cartesian}
    (hOpen : IsOpen U) {x : Cartesian} (hx : x ∈ U)
    (hp₁ : ContDiffOn ℝ 1 p₁ U) (hp₂ : ContDiff ℝ 1 p₂) :
    gradientWithin (fun y => p₁ y - p₂ y) U x =
      gradientWithin p₁ U x - gradient p₂ x := by
  have hd1 : DifferentiableAt ℝ p₁ x := (hp₁.contDiffAt (hOpen.mem_nhds hx)).differentiableAt one_ne_zero
  have hd2 : DifferentiableAt ℝ p₂ x := hp₂.differentiable one_ne_zero x
  have hSub : fderiv ℝ (fun y => p₁ y - p₂ y) x = fderiv ℝ p₁ x - fderiv ℝ p₂ x :=
    fderiv_sub hd1 hd2
  unfold gradientWithin gradient
  rw [fderivWithin_of_isOpen hOpen hx, fderivWithin_of_isOpen hOpen hx, hSub, map_sub]

/-- Compactly supported weak balance for the quintic comparison difference `(W, Q)` on `rampSlab`. -/
theorem comparisonDiffWeakCompact {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 6 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {u : Velocity L} {p : Pressure L} (hs : ClassicalStokes 1 1 h u p)
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    {v : Cartesian → Cartesian} (hv1 : ContDiffOn ℝ 1 v (liftedClosedTube h))
    (hvSupp : ∀ x ∈ liftedClosedTube h, x 2 ∉ Ioo c₁ c₂ → v x = 0) :
    let hl := liftCircle L h
    let T := S02.Prop01.tension 1 1 (fun _ => h) (fun _ => u) (fun _ => p) 0
    let W := fun x => liftField L u x - comparisonVelocity hl T x
    let Q := fun x => liftField L p x - comparisonPressure hl T x
    (∫ x in rampSlab hl (Ioo c₁ c₂),
      frobeniusPairing (stress 1 (Q x) (fderiv ℝ W x)) (fderiv ℝ v x)) =
      (∫ x in rampSlab hl (Ioo c₁ c₂), ⟪-comparisonBodyForce hl T x, v x⟫_ℝ) +
        (∫ q in Ioo c₁ c₂ ×ˢ univ,
          ⟪-comparisonWallTraction hl T (wallPoint hl q.2 q.1), v (wallPoint hl q.2 q.1)⟫_ℝ
            ∂globalWallMeasure hl) := by
  intro hl T W Q
  have hp' : ∀ z : ℝ, 0 < hl z := fun z => hp (z : AddCircle L)
  have hcb : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  have hOpenU : IsOpen (liftedTube h) := isOpen_liftedTube hcb
  have hv2_comp : ContDiff ℝ 2 (comparisonVelocity hl T) := contDiff_comparisonVelocity hh hp' T
  have hp2_comp : ContDiff ℝ 2 (comparisonPressure hl T) := contDiff_comparisonPressure hh hp' T
  have hW2 : ContDiffOn ℝ 2 W (liftedTube h) :=
    hs.velocityInterior.sub hv2_comp.contDiffOn
  have hW1 : ContDiffOn ℝ 1 W (liftedClosedTube h) :=
    hs.velocityClosure.sub (hv2_comp.of_le (by norm_num)).contDiffOn
  have hQ1 : ContDiffOn ℝ 1 Q (liftedTube h) :=
    hs.pressureInterior.sub (hp2_comp.of_le (by norm_num)).contDiffOn
  have hQ0 : ContinuousOn Q (liftedClosedTube h) :=
    hs.pressureClosure.sub hp2_comp.continuous.continuousOn
  have hfCont : ContinuousOn (fun x => -comparisonBodyForce hl T x) (liftedClosedTube h) :=
    (continuous_comparisonBodyForce hh hp' T).neg.continuousOn
  have hMom : ∀ x ∈ liftedTube h,
      -InnerProductSpace.laplacianWithin W (liftedTube h) x +
        gradientWithin Q (liftedTube h) x = -comparisonBodyForce hl T x := by
    intro x hx
    rw [laplacianWithin_sub hOpenU hx hs.velocityInterior hv2_comp,
      gradientWithin_sub hOpenU hx hs.pressureInterior (hp2_comp.of_le (by norm_num))]
    have hSt : -InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) x +
        gradientWithin (liftField L p) (liftedTube h) x = 0 := by
      simpa only [neg_smul, one_smul] using hs.momentum x hx
    have hCmp := neg_laplacian_add_gradient_comparison isOpen_univ (hh.of_le (by norm_num))
      hh.contDiffOn hp' T (mem_univ (x 2))
    calc
      -(InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) x -
          Laplacian.laplacian (comparisonVelocity hl T) x) +
          (gradientWithin (liftField L p) (liftedTube h) x - gradient (comparisonPressure hl T) x)
          = (-InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) x +
              gradientWithin (liftField L p) (liftedTube h) x) -
            (-Laplacian.laplacian (comparisonVelocity hl T) x + gradient (comparisonPressure hl T) x) := by abel
      _ = 0 - comparisonBodyForce hl T x := by rw [hSt, hCmp]
      _ = -comparisonBodyForce hl T x := zero_sub _
  have hIncomp : ∀ x ∈ liftedTube h, divergenceOf (fderivWithin ℝ W (liftedTube h) x) = 0 := by
    intro x hx
    have h1 : DifferentiableAt ℝ (liftField L u) x :=
      ((hs.velocityInterior.of_le (by norm_num)).contDiffAt (hOpenU.mem_nhds hx)).differentiableAt one_ne_zero
    have h2 : DifferentiableAt ℝ (comparisonVelocity hl T) x := hv2_comp.differentiable (by decide) x
    rw [fderivWithin_of_isOpen hOpenU hx,
      show fderiv ℝ W x = fderiv ℝ (liftField L u) x - fderiv ℝ (comparisonVelocity hl T) x from
        fderiv_sub h1 h2]
    have hdiv1 : divergenceOf (fderiv ℝ (liftField L u) x) = 0 := by
      simpa only [fderivWithin_of_isOpen hOpenU hx] using hs.incompressible x hx
    have hdiv2 : divergenceOf (fderiv ℝ (comparisonVelocity hl T) x) = 0 :=
      divergenceOf_comparisonVelocity isOpen_univ (hh.of_le (by norm_num)) hh.contDiffOn hp' T (mem_univ _)
    have hdivSub (A B : Cartesian →L[ℝ] Cartesian) :
        divergenceOf (A - B) = divergenceOf A - divergenceOf B := by
      unfold divergenceOf; simp [Finset.sum_sub_distrib]
    rw [hdivSub, hdiv1, hdiv2, sub_zero]
  have hgCont : ContinuousOn
      (fun q : ℝ × Real.Angle => -comparisonWallTraction hl T (wallPoint hl q.2 q.1)) univ :=
    ((continuous_comparisonWallTraction hh hp' T).neg.comp
      (AppB.Lemma01LateralMeasure.continuous_wallPoint hh.continuous)).continuousOn
  have hTraction : ∀ x ∈ liftedSurface h,
      stress 1 (Q x) (fderivWithin ℝ W (liftedClosedTube h) x)
        (outwardNormal h (periodicProjection L x).1 (x 2)) =
      -comparisonWallTraction hl T x := by
    intro x hx
    have hUniqueCl := uniqueDiffOn_liftedClosedTube hcb hp (hh.of_le (by norm_num)).differentiable_one
    have hxCl : x ∈ liftedClosedTube h := mem_liftedClosedTube_of_mem_liftedSurface hx
    have hd1 : DifferentiableWithinAt ℝ (liftField L u) (liftedClosedTube h) x :=
      hs.velocityClosure.differentiableOn one_ne_zero _ hxCl
    have hd2 : DifferentiableWithinAt ℝ (comparisonVelocity hl T) (liftedClosedTube h) x :=
      (hv2_comp.differentiable (by decide) x).differentiableWithinAt
    have hfW : fderivWithin ℝ W (liftedClosedTube h) x =
        fderivWithin ℝ (liftField L u) (liftedClosedTube h) x -
          fderiv ℝ (comparisonVelocity hl T) x := by
      rw [show W = liftField L u - comparisonVelocity hl T from rfl,
        fderivWithin_sub (hUniqueCl x hxCl) hd1 hd2,
        fderivWithin_eq_fderiv (hUniqueCl x hxCl) (hv2_comp.differentiable (by decide) x)]
    have hStressSub (p₁ p₂ : ℝ) (A₁ A₂ : Cartesian →L[ℝ] Cartesian) (n : Cartesian) :
        stress 1 (p₁ - p₂) (A₁ - A₂) n = stress 1 p₁ A₁ n - stress 1 p₂ A₂ n := by
      ext i
      simp only [stress, strain, add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hadj : (A₁ - A₂).adjoint n i = A₁.adjoint n i - A₂.adjoint n i :=
        congrArg (fun M : Cartesian →L[ℝ] Cartesian => M n i) (realAdjointCLM.map_sub A₁ A₂)
      rw [hadj]
      ring
    have hxSurf : periodicProjection L x ∈ surface h := hx
    rw [surface_eq_radiusGraph hcb hp] at hxSurf
    have hxWallSq : rSq x = hl (x 2) ^ 2 := by
      have hNorm : ‖(periodicProjection L x).1‖ = hl (x 2) := hxSurf
      unfold rSq
      have hSq : x 0 ^ 2 + x 1 ^ 2 = ‖(periodicProjection L x).1‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
      rw [hSq, hNorm]
    have hTrU := hs.traction x hx
    rw [← wallNormal_liftCircle h x] at hTrU
    have hCap : (-curvature h (x 2)) • wallNormal hl x =
        AppC.Lemma06CapillaryExistence.capillaryWallTraction hl x := by
      rw [capillaryWallTraction_eq_neg_curvature_smul_wallNormal,
        AppC.Prop01GraphBoundary.graphCurvature_liftCircle]
    rw [hfW, hStressSub (liftField L p x) (comparisonPressure hl T x), ← wallNormal_liftCircle h x, hTrU]
    have hCmp := traction_comparison isOpen_univ (hh.of_le (by norm_num))
      (hh.of_le (by norm_num)).contDiffOn hp' T (mem_univ _) hxWallSq
    rw [← hCap] at hCmp
    rw [neg_one_mul, ← hCmp, neg_sub]
  have hIBP := stress_ibp_on_volumeCut (hh.of_le (by norm_num)) hp hW2 hW1 hQ1 hQ0 hfCont hMom hIncomp
    hgCont hTraction hc hv1 hvSupp
  have hAeSet : rampSlab hl (Ioo c₁ c₂) =ᵐ[volume]
      AppC.Lemma03WallPolar.volumeCut hl (Ico c₁ c₂) := rampSlab_Ioo_ae_eq_volumeCut_Ico h c₁ c₂
  have hCutSub : AppC.Lemma03WallPolar.volumeCut hl (Ico c₁ c₂) ⊆ liftedTube h :=
    volumeCut_subset_liftedTube hp _
  have hLHS_congr :
      (∫ x in rampSlab hl (Ioo c₁ c₂),
        frobeniusPairing (stress 1 (Q x) (fderiv ℝ W x)) (fderiv ℝ v x)) =
      ∫ x in AppC.Lemma03WallPolar.volumeCut hl (Ico c₁ c₂),
        frobeniusPairing (stress 1 (Q x) (fderivWithin ℝ W (liftedTube h) x))
          (fderivWithin ℝ v (liftedTube h) x) := by
    rw [setIntegral_congr_set hAeSet]
    refine setIntegral_congr_fun
      (measurableSet_rampSlab hh.continuous.measurable measurableSet_Ico)
      fun x hx => ?_
    rw [fderivWithin_of_isOpen hOpenU (hCutSub hx), fderivWithin_of_isOpen hOpenU (hCutSub hx)]
  have hForce_congr :
      (∫ x in rampSlab hl (Ioo c₁ c₂), ⟪-comparisonBodyForce hl T x, v x⟫_ℝ) =
        ∫ x in AppC.Lemma03WallPolar.volumeCut hl (Ico c₁ c₂), ⟪-comparisonBodyForce hl T x, v x⟫_ℝ :=
    setIntegral_congr_set hAeSet
  rw [hLHS_congr, hForce_congr, hIBP]

/-- Sectional axial stress residual integral vanishes for the comparison difference `(W, Q)`. -/
theorem comparisonDiffSliceAxialResidualEqZero {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 6 (liftCircle L h)) (hp : ∀ z, 0 < h z) {u : Velocity L} {p : Pressure L}
    (hs : ClassicalStokes 1 1 h u p) (z : ℝ) :
    let hl := liftCircle L h
    let T := S02.Prop01.tension 1 1 (fun _ => h) (fun _ => u) (fun _ => p) 0
    let W := fun x => liftField L u x - comparisonVelocity hl T x
    let Q := fun x => liftField L p x - comparisonPressure hl T x
    (∫ y in Metric.ball (0 : Transverse) (hl z),
      axialStressColumn Q (fun x => fderiv ℝ W x) (sectionPoint y z) 2) = 0 := by
  intro hl T W Q
  have hp' : ∀ t : ℝ, 0 < hl t := fun t => hp (t : AddCircle L)
  have hcb : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  have hOpenU : IsOpen (liftedTube h) := isOpen_liftedTube hcb
  have hSubU : liftedTube h ⊆ liftedClosedTube h := fun _ hx => subset_closure hx
  have hv2_comp : ContDiff ℝ 2 (comparisonVelocity hl T) := contDiff_comparisonVelocity hh hp' T
  have hp2_comp : ContDiff ℝ 2 (comparisonPressure hl T) := contDiff_comparisonPressure hh hp' T
  have hDiscComp := axialForce_comparison_ball (hh.of_le (by norm_num)) hp' T z
  have hAxEq := axialForce_eq hcb hp (hh.of_le (by norm_num)) hs z 0
  have hForceT : axialForce 1 1 h u p z = Real.pi * T := by
    rw [hAxEq]
    change axialForce 1 1 h u p 0 = Real.pi * (axialForce 1 1 h u p 0 / Real.pi)
    field_simp [Real.pi_ne_zero]
  have hDiscU :
      (∫ y in Metric.ball (0 : Transverse) (hl z),
        (S02.Prop01Balance.axialStressColumn 1 h u p (sectionPoint y z)) 2) =
        Real.pi * T - 2 * Real.pi * (hl z / Real.sqrt (1 + deriv hl z ^ 2)) := by
    change axialSectionIntegral h (S02.Prop01Balance.axialStressColumn 1 h u p) z = _
    unfold axialForce at hForceT
    simp only [mul_one] at hForceT
    linarith
  have hEqPts : ∀ y ∈ Metric.ball (0 : Transverse) (hl z),
      axialStressColumn Q (fun x => fderiv ℝ W x) (sectionPoint y z) 2 =
        (S02.Prop01Balance.axialStressColumn 1 h u p (sectionPoint y z)) 2 -
          (stress 1 (comparisonPressure hl T (sectionPoint y z))
            (fderiv ℝ (comparisonVelocity hl T) (sectionPoint y z)) (EuclideanSpace.single 2 1)).ofLp 2 := by
    intro y hy
    have hyTube : sectionPoint y z ∈ liftedTube h := by
      rw [mem_liftedTube_iff hp]
      have hProj1 : (periodicProjection L (sectionPoint y z)).1 = y := by
        ext i; fin_cases i <;> rfl
      have hAx2 : (sectionPoint y z) 2 = z := rfl
      rw [hProj1, hAx2]
      simpa [Metric.mem_ball, dist_zero_right] using hy
    have hFdB : fderivWithin ℝ (liftField L u) (liftedClosedTube h) (sectionPoint y z) =
        fderiv ℝ (liftField L u) (sectionPoint y z) :=
      (fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hyTube)
        (hs.velocityClosure.differentiableOn one_ne_zero _ (hSubU hyTube))).symm.trans
        (fderivWithin_of_isOpen hOpenU hyTube)
    have hd1 : DifferentiableAt ℝ (liftField L u) (sectionPoint y z) :=
      ((hs.velocityInterior.of_le (by norm_num)).contDiffAt (hOpenU.mem_nhds hyTube)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (comparisonVelocity hl T) (sectionPoint y z) :=
      hv2_comp.differentiable (by decide) (sectionPoint y z)
    have hWfd : fderiv ℝ W (sectionPoint y z) =
        fderiv ℝ (liftField L u) (sectionPoint y z) -
          fderiv ℝ (comparisonVelocity hl T) (sectionPoint y z) :=
      fderiv_sub hd1 hd2
    unfold axialStressColumn S02.Prop01Balance.axialStressColumn
    simp only [hWfd, hFdB, Q, stress, strain, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hadj : ((fderiv ℝ (liftField L u) (sectionPoint y z) -
          fderiv ℝ (comparisonVelocity hl T) (sectionPoint y z)).adjoint
        (EuclideanSpace.single 2 1)) 2 =
        (fderiv ℝ (liftField L u) (sectionPoint y z)).adjoint (EuclideanSpace.single 2 1) 2 -
        (fderiv ℝ (comparisonVelocity hl T) (sectionPoint y z)).adjoint (EuclideanSpace.single 2 1) 2 :=
      congrArg (fun M : Cartesian →L[ℝ] Cartesian => M (EuclideanSpace.single 2 1) 2)
        (realAdjointCLM.map_sub (fderiv ℝ (liftField L u) (sectionPoint y z))
          (fderiv ℝ (comparisonVelocity hl T) (sectionPoint y z)))
    change ((-(liftField L p (sectionPoint y z) - comparisonPressure hl T (sectionPoint y z))) *
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian) 2 +
        (2 * 1) * ((1 / 2 : ℝ) * ((fderiv ℝ (liftField L u) (sectionPoint y z) -
          fderiv ℝ (comparisonVelocity hl T) (sectionPoint y z)) (EuclideanSpace.single 2 1) 2 +
          ((fderiv ℝ (liftField L u) (sectionPoint y z) -
            fderiv ℝ (comparisonVelocity hl T) (sectionPoint y z)).adjoint
            (EuclideanSpace.single 2 1)) 2))) = _
    rw [hadj]
    have hSub2 : (fderiv ℝ (liftField L u) (sectionPoint y z) -
        fderiv ℝ (comparisonVelocity hl T) (sectionPoint y z)) (EuclideanSpace.single 2 1) 2 =
      fderiv ℝ (liftField L u) (sectionPoint y z) (EuclideanSpace.single 2 1) 2 -
        fderiv ℝ (comparisonVelocity hl T) (sectionPoint y z) (EuclideanSpace.single 2 1) 2 := rfl
    rw [hSub2]
    ring
  have hUniqueCl := uniqueDiffOn_liftedClosedTube hcb hp (hh.of_le (by norm_num)).differentiable_one
  have hDuCl : ContinuousOn (fderivWithin ℝ (liftField L u) (liftedClosedTube h)) (liftedClosedTube h) :=
    hs.velocityClosure.continuousOn_fderivWithin hUniqueCl le_rfl
  have hStressU_cont : ContinuousOn
      (fun x => stress 1 (liftField L p x) (fderivWithin ℝ (liftField L u) (liftedClosedTube h) x)
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) (liftedClosedTube h) :=
    (continuousOn_stress_one hs.pressureClosure hDuCl).clm_apply continuousOn_const
  have hStressC_cont : Continuous
      (fun x => stress 1 (comparisonPressure hl T x)
        (fderiv ℝ (comparisonVelocity hl T) x) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) :=
    (continuous_stress_one hp2_comp.continuous (hv2_comp.continuous_fderiv (by norm_num))).clm_apply
      continuous_const
  have hClosedBallSub : ∀ y ∈ Metric.closedBall (0 : Transverse) (hl z),
      sectionPoint y z ∈ liftedClosedTube h := fun y hy => by
    rw [mem_liftedClosedTube_iff_transverse hcb hp]
    have hEq : (!₂[y 0, y 1] : Transverse) = y := by ext i; fin_cases i <;> rfl
    simpa [AppB.ScreenedPressureSlab.transversePart, sectionPoint, hEq, Metric.mem_closedBall,
      dist_zero_right] using hy
  have hSecCont : Continuous (fun y : Transverse => sectionPoint y z) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp
      (continuous_pi fun i => by
        fin_cases i <;> [exact PiLp.continuous_apply 2 _ 0; exact PiLp.continuous_apply 2 _ 1; exact continuous_const])
  have hIntU : IntegrableOn (fun y : Transverse =>
      (S02.Prop01Balance.axialStressColumn 1 h u p (sectionPoint y z)) 2)
      (Metric.ball (0 : Transverse) (hl z)) :=
    ((EuclideanSpace.proj 2).continuous.comp_continuousOn
      (hStressU_cont.comp hSecCont.continuousOn hClosedBallSub)).integrableOn_compact
      (isCompact_closedBall 0 (hl z)) |>.mono_set Metric.ball_subset_closedBall
  have hIntC : IntegrableOn (fun y : Transverse =>
      (stress 1 (comparisonPressure hl T (sectionPoint y z))
        (fderiv ℝ (comparisonVelocity hl T) (sectionPoint y z)) (EuclideanSpace.single 2 1)).ofLp 2)
      (Metric.ball (0 : Transverse) (hl z)) :=
    ((EuclideanSpace.proj 2).continuous.comp (hStressC_cont.comp hSecCont)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (hl z)) |>.mono_set Metric.ball_subset_closedBall
  rw [setIntegral_congr_fun measurableSet_ball hEqPts, integral_sub hIntU hIntC, hDiscU]
  have hComp2 : (∫ y in Metric.ball (0 : Transverse) (hl z),
      (stress 1 (comparisonPressure hl T (sectionPoint y z))
        (fderiv ℝ (comparisonVelocity hl T) (sectionPoint y z)) (EuclideanSpace.single 2 1)).ofLp 2) =
      Real.pi * T - 2 * Real.pi * (hl z / Real.sqrt (1 + deriv hl z ^ 2)) := by
    have hDiscComp' : (∫ y in Metric.ball (0 : Transverse) (hl z),
        (stress 1 (comparisonPressure hl T (sectionPoint y z))
          (fderiv ℝ (comparisonVelocity hl T) (sectionPoint y z)) (EuclideanSpace.single 2 1)).ofLp 2) +
        2 * Real.pi * (hl z / Real.sqrt (1 + deriv hl z ^ 2)) = Real.pi * T := hDiscComp
    linarith [hDiscComp']
  rw [hComp2]
  ring

theorem comparisonWallTraction_wall_axial_eq (b : ℝ → ℝ) (T : ℝ)
    (θ : Real.Angle) (z : ℝ) :
    (comparisonWallTraction b T (wallPoint b θ z)).ofLp 2 =
      (comparisonWallTraction b T (wallPoint b 0 z)).ofLp 2 := by
  have hz (φ : Real.Angle) : (wallPoint b φ z).ofLp 2 = z := by rw [wallPoint_eq]; rfl
  simp only [comparisonWallTraction, hz]
  rfl

/-- On every slice `z₀`, the sectional integral of the comparison body force cancels
the perimeter-integrated axial wall traction residual. -/
theorem comparisonSliceMomentumSubTractionEqZero {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 6 (liftCircle L h)) (hp : ∀ z, 0 < h z) {u : Velocity L} {p : Pressure L}
    (hs : ClassicalStokes 1 1 h u p) (z₀ : ℝ) :
    let hl := liftCircle L h
    let T := S02.Prop01.tension 1 1 (fun _ => h) (fun _ => u) (fun _ => p) 0
    (∫ y in Metric.ball (0 : Transverse) (hl z₀),
      (-comparisonBodyForce hl T (sectionPoint y z₀)).ofLp 2) +
      lateralAreaDensity hl z₀ * (-comparisonWallTraction hl T (wallPoint hl 0 z₀)).ofLp 2 = 0 := by
  intro hl T
  have hp' : ∀ z : ℝ, 0 < hl z := fun z => hp (z : AddCircle L)
  have hcb : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  have hMomCont : Continuous (fun x => -comparisonBodyForce hl T x) :=
    (continuous_comparisonBodyForce hh hp' T).neg
  have hWallCont : Continuous (fun q : ℝ × Real.Angle => wallPoint hl q.2 q.1) :=
    AppB.Lemma01LateralMeasure.continuous_wallPoint hh.continuous
  have hTrCont : Continuous (fun q : ℝ × Real.Angle =>
      -comparisonWallTraction hl T (wallPoint hl q.2 q.1)) :=
    (continuous_comparisonWallTraction hh hp' T).neg.comp hWallCont
  let M_bulk (z : ℝ) : ℝ :=
    ∫ y in Metric.ball (0 : Transverse) (hl z), (-comparisonBodyForce hl T (sectionPoint y z)).ofLp 2
  let M_wall (z : ℝ) : ℝ :=
    lateralAreaDensity hl z * (-comparisonWallTraction hl T (wallPoint hl 0 z)).ofLp 2
  let R (z : ℝ) : ℝ := M_bulk z + M_wall z
  have hM_bulk_cont : Continuous M_bulk := by
    have hEq (z : ℝ) : M_bulk z = hl z ^ 2 *
        ∫ y in Metric.ball (0 : Transverse) 1,
          (-comparisonBodyForce hl T (sectionPoint (hl z • y) z)).ofLp 2 := by
      have hBall : (hl z) • Metric.ball (0 : Transverse) 1 = Metric.ball (0 : Transverse) (hl z) := by
        ext y
        simp only [Set.mem_smul_set_iff_inv_smul_mem₀ (hp' z).ne', Metric.mem_ball,
          dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hp' z)]
        exact ⟨fun hy => by simpa only [one_mul] using (inv_mul_lt_iff₀' (hp' z)).mp hy,
          fun hy => (inv_mul_lt_iff₀' (hp' z)).mpr (by simpa only [one_mul] using hy)⟩
      have hSc := Measure.setIntegral_comp_smul_of_pos (volume : Measure Transverse)
        (fun y => (-comparisonBodyForce hl T (sectionPoint y z)).ofLp 2)
        (Metric.ball (0 : Transverse) 1) (hp' z)
      rw [hBall, finrank_euclideanSpace_fin, smul_eq_mul] at hSc
      dsimp only [M_bulk]
      rw [hSc]
      field_simp [(hp' z).ne']
    rw [show M_bulk = fun z => hl z ^ 2 *
        ∫ y in Metric.ball (0 : Transverse) 1,
          (-comparisonBodyForce hl T (sectionPoint (hl z • y) z)).ofLp 2 from funext hEq]
    refine (hh.continuous.pow 2).mul ?_
    refine continuous_iff_continuousAt.mpr fun z₁ => ?_
    have hSecC : Continuous (fun q : ℝ × Transverse => sectionPoint (hl q.1 • q.2) q.1) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i
        · exact (hh.continuous.comp continuous_fst).mul
            ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)
        · exact (hh.continuous.comp continuous_fst).mul
            ((PiLp.continuous_apply 2 _ 1).comp continuous_snd)
        · exact continuous_fst)
    have hK_cont : Continuous (fun q : ℝ × Transverse =>
        (-comparisonBodyForce hl T (sectionPoint (hl q.1 • q.2) q.1)).ofLp 2) :=
      (EuclideanSpace.proj 2).continuous.comp (hMomCont.comp hSecC)
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := z₁ - 1) (b := z₁ + 1)).prod
        (isCompact_closedBall (0 : Transverse) 1)).exists_bound_of_continuousOn hK_cont.continuousOn
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => max C 0) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun z =>
        (hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhds (by linarith : z₁ - 1 < z₁) (by linarith : z₁ < z₁ + 1)] with z hz
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact (hC (z, y) ⟨Ioo_subset_Icc_self hz, Metric.ball_subset_closedBall hy⟩).trans (le_max_left _ _)
    · exact integrableOn_const measure_ball_lt_top.ne (by simp)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with y _
      exact (hK_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto
  have hM_wall_cont : Continuous M_wall := by
    have hh1 : ContDiff ℝ 1 hl := hh.of_le (by norm_num)
    have hDensC : Continuous (lateralAreaDensity hl) := by
      unfold lateralAreaDensity
      exact (continuous_const.mul hh.continuous).mul
        (Real.continuous_sqrt.comp (continuous_const.add (hh1.continuous_deriv_one.pow 2)))
    have hTr0 : Continuous (fun z => (-comparisonWallTraction hl T (wallPoint hl 0 z)).ofLp 2) :=
      (EuclideanSpace.proj 2).continuous.comp (hTrCont.comp (continuous_id.prodMk continuous_const))
    exact hDensC.mul hTr0
  have hR_cont : Continuous R := hM_bulk_cont.add hM_wall_cont
  have hBumpZero : ∀ {c₁ c₂ z_mid : ℝ} (hc : c₁ ≤ c₂) (B : ContDiffBump z_mid)
      (hSupp : tsupport (B : ℝ → ℝ) ⊆ Ioo c₁ c₂),
      (∫ z in Ioo c₁ c₂, (B z : ℝ) * R z) = 0 := by
    intro c₁ c₂ z_mid hc B hSupp
    let ψ : Cartesian → Cartesian := fun x => (B (x 2) : ℝ) • eAxial
    have hψ1 : ContDiffOn ℝ 1 ψ (liftedClosedTube h) :=
      (((B.contDiff : ContDiff ℝ 1 (B : ℝ → ℝ)).comp
        (EuclideanSpace.proj 2 : Cartesian →L[ℝ] ℝ).contDiff).smul contDiff_const).contDiffOn
    have hψSupp : ∀ x ∈ liftedClosedTube h, x 2 ∉ Ioo c₁ c₂ → ψ x = 0 := fun x _ hx => by
      have hxNot : x 2 ∉ tsupport (B : ℝ → ℝ) := fun hxT => hx (hSupp hxT)
      simp [ψ, image_eq_zero_of_notMem_tsupport hxNot]
    have hWeak := comparisonDiffWeakCompact hh hp hs hc hψ1 hψSupp
    let W := fun x => liftField L u x - comparisonVelocity hl T x
    let Q := fun x => liftField L p x - comparisonPressure hl T x
    have hOpenU : IsOpen (liftedTube h) := isOpen_liftedTube hcb
    have hSubU : liftedTube h ⊆ liftedClosedTube h := fun _ hx => subset_closure hx
    have hUniqueCl := uniqueDiffOn_liftedClosedTube hcb hp (hh.of_le (by norm_num)).differentiable_one
    have hv2_comp : ContDiff ℝ 2 (comparisonVelocity hl T) := contDiff_comparisonVelocity hh hp' T
    have hp2_comp : ContDiff ℝ 2 (comparisonPressure hl T) := contDiff_comparisonPressure hh hp' T
    have hW1 : ContDiffOn ℝ 1 W (liftedClosedTube h) :=
      hs.velocityClosure.sub (hv2_comp.of_le (by norm_num)).contDiffOn
    have hDWCl : ContinuousOn (fderivWithin ℝ W (liftedClosedTube h)) (liftedClosedTube h) :=
      hW1.continuousOn_fderivWithin hUniqueCl le_rfl
    have hQ0 : ContinuousOn Q (liftedClosedTube h) :=
      hs.pressureClosure.sub hp2_comp.continuous.continuousOn
    have hSlabMeas : MeasurableSet (rampSlab hl (Ioo c₁ c₂)) :=
      measurableSet_rampSlab hh.continuous.measurable measurableSet_Ioo
    have hBoxCompact : IsCompact ({x : Cartesian | x 2 ∈ Icc c₁ c₂} ∩ liftedClosedTube h) := by
      obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn hh.continuous.continuousOn
      refine Metric.isCompact_of_isClosed_isBounded
        ((isClosed_Icc.preimage (EuclideanSpace.proj 2 : Cartesian →L[ℝ] ℝ).continuous).inter
          (isClosed_closure.preimage (continuous_periodicProjection L))) ?_
      refine (Metric.isBounded_closedBall (x := (0 : Cartesian))
        (r := max Mb 0 + max Mb 0 + |c₁| + |c₂| + 1)).subset fun x hx => ?_
      have hbx : hl (x 2) ≤ max Mb 0 :=
        (Real.norm_of_nonneg (hp' (x 2)).le |>.symm.trans_le (hMb (x 2) hx.1)).trans (le_max_left _ _)
      have hTrans : ‖AppB.ScreenedPressureSlab.transversePart x‖ ≤ max Mb 0 :=
        ((mem_liftedClosedTube_iff_transverse hcb hp).mp hx.2).trans hbx
      have h0 : |x 0| ≤ max Mb 0 := (transverse_coord_abs_le (x 0) (x 1)).1.trans hTrans
      have h1 : |x 1| ≤ max Mb 0 := (transverse_coord_abs_le (x 0) (x 1)).2.trans hTrans
      have h2 : |x 2| ≤ |c₁| + |c₂| := abs_le.mpr
        ⟨by linarith [hx.1.1, neg_abs_le c₁, abs_nonneg c₂],
         by linarith [hx.1.2, le_abs_self c₂, abs_nonneg c₁]⟩
      have hNorm : ‖x‖ ≤ |x 0| + |x 1| + |x 2| := by
        have hsq : ‖x‖ ^ 2 ≤ (|x 0| + |x 1| + |x 2|) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
          nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2),
            sq_abs (x 0), sq_abs (x 1), sq_abs (x 2)]
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith
    have hBoxInt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Cartesian → F}
        (hf : ContinuousOn f ({x : Cartesian | x 2 ∈ Icc c₁ c₂} ∩ liftedClosedTube h)) :
        IntegrableOn f (rampSlab hl (Ioo c₁ c₂)) :=
      (hf.integrableOn_compact hBoxCompact).mono_set
        (fun x hx => ⟨Ioo_subset_Icc_self hx.1, hSubU (by rw [mem_liftedTube_iff hp]; exact hx.2)⟩)
    have hA_eq : ∀ x ∈ rampSlab hl (Ioo c₁ c₂),
        fderivWithin ℝ W (liftedClosedTube h) x = fderiv ℝ W x := fun x hx => by
      have hxTube : x ∈ liftedTube h := by rw [mem_liftedTube_iff hp]; exact hx.2
      rw [← fderivWithin_of_isOpen hOpenU hxTube,
        ← fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hxTube)
          (hW1.differentiableOn one_ne_zero _ (hSubU hxTube))]
    have hPairLHS : ∀ x ∈ rampSlab hl (Ioo c₁ c₂),
        frobeniusPairing (stress 1 (Q x) (fderiv ℝ W x)) (fderiv ℝ ψ x) =
          deriv (fun z => (B z : ℝ)) (x 2) * axialStressColumn Q (fun y => fderiv ℝ W y) x 2 := by
      intro x _
      have hDerivB : HasDerivAt (fun z : ℝ => (B z : ℝ)) (deriv (fun z => (B z : ℝ)) (x 2)) (x 2) :=
        ((B.contDiff : ContDiff ℝ 1 (B : ℝ → ℝ)).differentiable one_ne_zero (x 2)).hasDerivAt
      have hScalar := hDerivB.comp_hasFDerivAt x (EuclideanSpace.proj 2 : Cartesian →L[ℝ] ℝ).hasFDerivAt
      have hFψ : HasFDerivAt ψ
          ((deriv (fun z => (B z : ℝ)) (x 2) • (EuclideanSpace.proj 2 : Cartesian →L[ℝ] ℝ)).smulRight eAxial) x :=
        hScalar.smul_const eAxial
      rw [hFψ.fderiv]
      unfold frobeniusPairing axialStressColumn
      change (∑ j : Fin 3, ⟪stress 1 (Q x) (fderiv ℝ W x) (EuclideanSpace.single j (1 : ℝ)),
          (deriv (fun z => (B z : ℝ)) (x 2) * (EuclideanSpace.single j (1 : ℝ) : Cartesian) 2) •
            EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫_ℝ) =
        deriv (fun z => (B z : ℝ)) (x 2) *
          (stress 1 (Q x) (fderiv ℝ W x) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).ofLp 2
      have h0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Cartesian) 2 = 0 := by simp
      have h1 : (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : Cartesian) 2 = 0 := by simp
      have h2 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian) 2 = 1 := by simp
      rw [Fin.sum_univ_three, h0, h1, h2]
      simp only [mul_zero, zero_smul, inner_zero_right, zero_add, mul_one,
        real_inner_smul_right, EuclideanSpace.inner_single_right]
      simp
    have hVolInt : IntegrableOn (fun x =>
        deriv (fun z => (B z : ℝ)) (x 2) * axialStressColumn Q (fun y => fderiv ℝ W y) x 2)
        (rampSlab hl (Ioo c₁ c₂)) := by
      have hdC : Continuous (deriv (fun z => (B z : ℝ))) :=
        (B.contDiff : ContDiff ℝ 1 (B : ℝ → ℝ)).continuous_deriv_one
      have hSt : ContinuousOn (fun x =>
          deriv (fun z => (B z : ℝ)) (x 2) *
            (stress 1 (Q x) (fderivWithin ℝ W (liftedClosedTube h) x) (EuclideanSpace.single 2 1)).ofLp 2)
          ({x : Cartesian | x 2 ∈ Icc c₁ c₂} ∩ liftedClosedTube h) :=
        (hdC.comp (EuclideanSpace.proj 2).continuous).continuousOn.mul
          ((EuclideanSpace.proj 2).continuous.comp_continuousOn
            ((continuousOn_stress_one (hQ0.mono Set.inter_subset_right)
              (hDWCl.mono Set.inter_subset_right)).clm_apply continuousOn_const))
      refine (hBoxInt hSt).congr_fun (fun x hx => ?_) hSlabMeas
      dsimp only [axialStressColumn]
      rw [hA_eq x hx]
      rfl
    have hLHSZero : (∫ x in rampSlab hl (Ioo c₁ c₂),
        frobeniusPairing (stress 1 (Q x) (fderiv ℝ W x)) (fderiv ℝ ψ x)) = 0 := by
      rw [setIntegral_congr_fun hSlabMeas hPairLHS,
        setIntegral_rampSlab_eq_iterated hh.continuous.measurable measurableSet_Ioo hVolInt]
      have hZeroZ (z : ℝ) : (∫ y in Metric.ball (0 : Transverse) (hl z),
          deriv (fun t => (B t : ℝ)) ((sectionPoint y z) 2) *
            axialStressColumn Q (fun w => fderiv ℝ W w) (sectionPoint y z) 2) = 0 := by
        simp_rw [show ∀ y : Transverse, (sectionPoint y z) 2 = z from fun _ => rfl]
        rw [integral_const_mul, comparisonDiffSliceAxialResidualEqZero hh hp hs z, mul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioo (fun z _ => hZeroZ z), integral_zero]
    have hBulkInt : IntegrableOn (fun x => (B (x 2) : ℝ) * (-comparisonBodyForce hl T x).ofLp 2)
        (rampSlab hl (Ioo c₁ c₂)) := by
      have hCont : ContinuousOn (fun x => (B (x 2) : ℝ) * (-comparisonBodyForce hl T x).ofLp 2)
          ({x : Cartesian | x 2 ∈ Icc c₁ c₂} ∩ liftedClosedTube h) :=
        ((B.continuous.comp (EuclideanSpace.proj 2).continuous).mul
          ((EuclideanSpace.proj 2).continuous.comp hMomCont)).continuousOn
      exact hBoxInt hCont
    have hBulkEq : (∫ x in rampSlab hl (Ioo c₁ c₂), ⟪-comparisonBodyForce hl T x, ψ x⟫_ℝ) =
        ∫ z in Ioo c₁ c₂, (B z : ℝ) * M_bulk z := by
      have hFun : (fun x : Cartesian => ⟪-comparisonBodyForce hl T x, ψ x⟫_ℝ) =
          fun x => (B (x 2) : ℝ) * (-comparisonBodyForce hl T x).ofLp 2 := by
        funext x
        simp [ψ, eAxial, real_inner_smul_right, EuclideanSpace.inner_single_right]
      rw [hFun, setIntegral_rampSlab_eq_iterated hh.continuous.measurable measurableSet_Ioo hBulkInt]
      refine setIntegral_congr_fun measurableSet_Ioo fun z _ => ?_
      simp_rw [show ∀ y : Transverse, (sectionPoint y z) 2 = z from fun _ => rfl]
      rw [integral_const_mul]
    have hWallEq : (∫ q in Ioo c₁ c₂ ×ˢ univ,
        ⟪-comparisonWallTraction hl T (wallPoint hl q.2 q.1), ψ (wallPoint hl q.2 q.1)⟫_ℝ
          ∂globalWallMeasure hl) = ∫ z in Ioo c₁ c₂, (B z : ℝ) * M_wall z := by
      have hh1 : ContDiff ℝ 1 hl := hh.of_le (by norm_num)
      have hDensCont : Continuous (lateralAreaDensity hl) := by
        unfold lateralAreaDensity
        exact (continuous_const.mul hh.continuous).mul
          (Real.continuous_sqrt.comp (continuous_const.add (hh1.continuous_deriv_one.pow 2)))
      let νJ : Measure ℝ := (volume.restrict (Ioo c₁ c₂)).withDensity
        (fun z => ENNReal.ofReal (lateralAreaDensity hl z))
      have hRestr : (globalWallMeasure hl).restrict (Ioo c₁ c₂ ×ˢ univ) = νJ.prod angleHaar := by
        unfold globalWallMeasure
        dsimp only [νJ]
        rw [← Measure.prod_restrict, ← restrict_withDensity measurableSet_Ioo, Measure.restrict_univ]
      have hFinJ : IsFiniteMeasure νJ := by
        obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := c₁) (b := c₂)).exists_bound_of_continuousOn
          hDensCont.continuousOn
        refine ⟨?_⟩
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
        calc
          ∫⁻ z in Ioo c₁ c₂, ENNReal.ofReal (lateralAreaDensity hl z)
              ≤ ∫⁻ _z in Ioo c₁ c₂, ENNReal.ofReal (max Mp 0) := by
                refine setLIntegral_mono' measurableSet_Ioo fun z hz => ENNReal.ofReal_le_ofReal ?_
                have hNonneg : 0 ≤ lateralAreaDensity hl z := by
                  unfold lateralAreaDensity
                  exact mul_nonneg (mul_nonneg (by positivity) (hp' z).le) (Real.sqrt_nonneg _)
                exact ((Real.norm_of_nonneg hNonneg).symm.trans_le
                  (hMp z (Ioo_subset_Icc_self hz))).trans (le_max_left _ _)
          _ = ENNReal.ofReal (max Mp 0) * volume (Ioo c₁ c₂) := setLIntegral_const _ _
          _ < ⊤ := by
              rw [Real.volume_Ioo]
              exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      have hΦCont : Continuous (fun q : ℝ × Real.Angle =>
          ⟪-comparisonWallTraction hl T (wallPoint hl q.2 q.1), ψ (wallPoint hl q.2 q.1)⟫_ℝ) := by
        have hΨWall : Continuous (fun q : ℝ × Real.Angle => ψ (wallPoint hl q.2 q.1)) := by
          have hAxWall (q : ℝ × Real.Angle) : wallPoint hl q.2 q.1 2 = q.1 := by rw [wallPoint_eq]; rfl
          have hPsiEq : (fun q : ℝ × Real.Angle => ψ (wallPoint hl q.2 q.1)) =
              fun q => (B q.1 : ℝ) • eAxial := funext fun q => by simp [ψ, hAxWall q]
          rw [hPsiEq]
          exact (B.continuous.comp continuous_fst).smul continuous_const
        exact hTrCont.inner hΨWall
      have hIntWall : Integrable (fun q : ℝ × Real.Angle =>
          ⟪-comparisonWallTraction hl T (wallPoint hl q.2 q.1), ψ (wallPoint hl q.2 q.1)⟫_ℝ)
          (νJ.prod angleHaar) := by
        obtain ⟨Mb, hMb⟩ := ((isCompact_Icc (a := c₁) (b := c₂)).prod
          (CompactSpace.isCompact_univ : IsCompact (univ : Set Real.Angle))).exists_bound_of_continuousOn
          hΦCont.continuousOn
        refine Integrable.of_bound hΦCont.aestronglyMeasurable (max Mb 0) ?_
        have h1 : νJ {z | z ∉ Ioo c₁ c₂} = 0 := by
          rw [← ae_iff]
          dsimp only [νJ]
          exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
        have h2 : (νJ.prod angleHaar) {q | q.1 ∉ Ioo c₁ c₂} = 0 := by
          have hSetEq : {q : ℝ × Real.Angle | q.1 ∉ Ioo c₁ c₂} = Prod.fst ⁻¹' (Ioo c₁ c₂)ᶜ := rfl
          rw [hSetEq, Measure.prod_apply_symm (measurableSet_Ioo.compl.preimage measurable_fst)]
          simp_rw [show ∀ y : Real.Angle, ((fun x => (x, y)) ⁻¹' Prod.fst ⁻¹' (Ioo c₁ c₂)ᶜ) =
            {z | z ∉ Ioo c₁ c₂} from fun _ => rfl, h1, lintegral_zero]
        filter_upwards [ae_iff.mp h2] with q hq
        exact (hMb q ⟨Ioo_subset_Icc_self hq, trivial⟩).trans (le_max_left _ _)
      rw [hRestr, integral_prod _ hIntWall]
      dsimp only [νJ]
      rw [integral_withDensity_eq_integral_toReal_smul₀ hDensCont.measurable.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine setIntegral_congr_fun measurableSet_Ioo fun z _ => ?_
      have hNonneg : 0 ≤ lateralAreaDensity hl z := by
        unfold lateralAreaDensity
        exact mul_nonneg (mul_nonneg (by positivity) (hp' z).le) (Real.sqrt_nonneg _)
      have hIn (θ : Real.Angle) :
          ⟪-comparisonWallTraction hl T (wallPoint hl θ z), ψ (wallPoint hl θ z)⟫_ℝ =
            (B z : ℝ) * (-comparisonWallTraction hl T (wallPoint hl 0 z)).ofLp 2 := by
        have hAx : wallPoint hl θ z 2 = z := by rw [wallPoint_eq]; rfl
        simp only [ψ, hAx, real_inner_smul_right, eAxial, EuclideanSpace.inner_single_right,
          PiLp.neg_apply, comparisonWallTraction_wall_axial_eq, one_mul]
        rfl
      simp_rw [hIn]
      rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
        ENNReal.toReal_ofReal hNonneg, smul_eq_mul]
      dsimp [M_wall]
      ring
    have hIntB : IntegrableOn (fun z => (B z : ℝ) * M_bulk z) (Ioo c₁ c₂) :=
      (B.continuous.mul hM_bulk_cont).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
        Ioo_subset_Icc_self
    have hIntW : IntegrableOn (fun z => (B z : ℝ) * M_wall z) (Ioo c₁ c₂) :=
      (B.continuous.mul hM_wall_cont).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
        Ioo_subset_Icc_self
    dsimp only at hWeak
    rw [hLHSZero, hBulkEq, hWallEq] at hWeak
    calc
      (∫ z in Ioo c₁ c₂, (B z : ℝ) * R z)
          = ∫ z in Ioo c₁ c₂, ((B z : ℝ) * M_bulk z + (B z : ℝ) * M_wall z) := by
              refine setIntegral_congr_fun measurableSet_Ioo fun z _ => ?_
              dsimp [R]; ring
      _ = (∫ z in Ioo c₁ c₂, (B z : ℝ) * M_bulk z) + ∫ z in Ioo c₁ c₂, (B z : ℝ) * M_wall z :=
          integral_add hIntB hIntW
      _ = 0 := hWeak.symm
  have contradiction_of_pos {f : ℝ → ℝ} (hf_cont : Continuous f) (hz₀ : 0 < f z₀)
      (hfBump : ∀ {c₁ c₂ z_mid : ℝ}, c₁ ≤ c₂ → ∀ B : ContDiffBump z_mid,
        tsupport (B : ℝ → ℝ) ⊆ Ioo c₁ c₂ → ∫ z in Ioo c₁ c₂, (B z : ℝ) * f z = 0) : False := by
    obtain ⟨δ, hδ, hBall⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := z₀)) (f z₀ / 2)
      (by linarith)
    let B : ContDiffBump z₀ := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
    have hSupp : tsupport (B : ℝ → ℝ) ⊆ Ioo (z₀ - δ) (z₀ + δ) := fun z hz => by
      rw [B.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at hz
      have hr : B.rOut = δ / 2 := rfl
      rw [hr] at hz
      exact ⟨by linarith, by linarith⟩
    have hZero := hfBump (by linarith : z₀ - δ ≤ z₀ + δ) B hSupp
    have hGeOn : ∀ z ∈ Ioo (z₀ - δ) (z₀ + δ), 0 ≤ (B z : ℝ) * f z := fun z hz => by
      have hDist : dist z z₀ < δ := by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hfz : f z₀ / 2 ≤ f z := by
        have := abs_lt.mp (by simpa [Real.dist_eq] using hBall hDist)
        linarith
      exact mul_nonneg B.nonneg (by linarith)
    have hIntTot : IntegrableOn (fun z => (B z : ℝ) * f z) (Ioo (z₀ - δ) (z₀ + δ)) :=
      (B.continuous.mul hf_cont).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
        Ioo_subset_Icc_self
    have hSub : Icc (z₀ - δ / 4) (z₀ + δ / 4) ⊆ Ioo (z₀ - δ) (z₀ + δ) := fun z hz =>
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hIccGe : ∫ z in Icc (z₀ - δ / 4) (z₀ + δ / 4), (B z : ℝ) * f z ≤
        ∫ z in Ioo (z₀ - δ) (z₀ + δ), (B z : ℝ) * f z := by
      refine setIntegral_mono_set hIntTot ?_ hSub.eventuallyLE
      refine Eventually.of_forall fun z => ?_
      change 0 ≤ (B z : ℝ) * f z
      by_cases hmem : z ∈ Ioo (z₀ - δ) (z₀ + δ)
      · exact hGeOn z hmem
      · have hnot : z ∉ tsupport (B : ℝ → ℝ) := fun hm => hmem (hSupp hm)
        simp [image_eq_zero_of_notMem_tsupport hnot]
    have hLower : (δ / 2) * (f z₀ / 2) ≤ ∫ z in Icc (z₀ - δ / 4) (z₀ + δ / 4), (B z : ℝ) * f z := by
      have hPt : ∀ z ∈ Icc (z₀ - δ / 4) (z₀ + δ / 4), f z₀ / 2 ≤ (B z : ℝ) * f z := fun z hz => by
        have hMem : z ∈ Metric.closedBall z₀ B.rIn := by
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
          have hr : B.rIn = δ / 4 := rfl
          rw [hr]
          exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
        rw [B.one_of_mem_closedBall hMem, one_mul]
        have hDist : dist z z₀ < δ := by
          rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
        have := abs_lt.mp (by simpa [Real.dist_eq] using hBall hDist)
        linarith
      have hMono := setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne (by simp))
        (hIntTot.mono_set hSub) measurableSet_Icc hPt
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at hMono
      refine le_trans (le_of_eq (by ring)) hMono
    linarith [mul_pos (half_pos hδ) (half_pos hz₀)]
  by_contra hNe
  rcases lt_or_gt_of_ne hNe with hNeg | hPos
  · refine contradiction_of_pos hR_cont.neg (neg_pos.mpr hNeg) fun {c₁ c₂ z_mid} hc B hSupp => ?_
    calc
      (∫ z in Ioo c₁ c₂, (B z : ℝ) * (-R z))
          = -(∫ z in Ioo c₁ c₂, (B z : ℝ) * R z) := by
            simp_rw [mul_neg, integral_neg]
      _ = 0 := by rw [hBumpZero hc B hSupp, neg_zero]
  · exact contradiction_of_pos hR_cont hPos hBumpZero

private theorem periodic_cartesian_shift {M : ℝ} [Fact (0 < M)] {E : Type*} {f : Cartesian → E}
    (hf : ∀ x : Cartesian, f (x + M • eAxial) = f x) (n : ℤ) (y : Cartesian) :
    f (y + (n : ℝ) • (M • eAxial)) = f y := by
  have hNat : ∀ (k : ℕ) (w : Cartesian), f (w + (k : ℝ) • (M • eAxial)) = f w := by
    intro k w
    induction k generalizing w with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc]
      calc
        f ((w + (k : ℝ) • (M • eAxial)) + M • eAxial) =
            f (w + (k : ℝ) • (M • eAxial)) := hf _
        _ = f w := ih w
  cases n with
  | ofNat k => simpa using hNat k y
  | negSucc k =>
    have hk : ((Int.negSucc k : ℤ) : ℝ) = -((k + 1 : ℕ) : ℝ) := by simp
    rw [hk, neg_smul]
    symm
    calc
      f y = f ((y - ((k + 1 : ℕ) : ℝ) • (M • eAxial)) +
          ((k + 1 : ℕ) : ℝ) • (M • eAxial)) := by rw [sub_add_cancel]
      _ = f (y - ((k + 1 : ℕ) : ℝ) • (M • eAxial)) := hNat (k + 1) _
      _ = f (y + -(((k + 1 : ℕ) : ℝ) • (M • eAxial))) := by rw [sub_eq_add_neg]

private theorem exists_fundamental_shift {M : ℝ} [Fact (0 < M)] (b : AddCircle M → ℝ) (x : Cartesian) :
    ∃ n : ℤ, (x + (n : ℝ) • (M • eAxial)) 2 ∈ Ico (0 : ℝ) M ∧
      (x ∈ liftedClosedTube b → x + (n : ℝ) • (M • eAxial) ∈ liftedClosedTube b) := by
  let y₀ := AddCircle.equivIco M 0 (x 2 : AddCircle M)
  have hCoe : ((y₀ : ℝ) : AddCircle M) = (x 2 : AddCircle M) := AddCircle.coe_equivIco
  have hSub : (y₀ : ℝ) - x 2 ∈ AddSubgroup.zmultiples M := by
    rw [sub_eq_neg_add]
    exact QuotientAddGroup.eq.mp hCoe.symm
  rcases AddSubgroup.mem_zmultiples_iff.mp hSub with ⟨n, hn⟩
  have hyIco : (y₀ : ℝ) ∈ Ico (0 : ℝ) M := ⟨y₀.2.1, by linarith [y₀.2.2]⟩
  refine ⟨n, ?_, ?_⟩
  · have h2 : (x + (n : ℝ) • (M • eAxial)) 2 = (y₀ : ℝ) := by
      have hn' : (n : ℝ) * M = (y₀ : ℝ) - x 2 := by simpa [zsmul_eq_mul] using hn
      simp [eAxial, PiLp.add_apply, PiLp.smul_apply]
      linarith
    rw [h2]
    exact hyIco
  · intro hx
    have hProj : periodicProjection M (x + (n : ℝ) • (M • eAxial)) = periodicProjection M x := by
      apply Prod.ext
      · ext i; fin_cases i <;> simp [periodicProjection, eAxial, PiLp.add_apply, PiLp.smul_apply]
      · simp only [periodicProjection, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [show (eAxial : Cartesian) 2 = 1 from rfl, mul_one]
        have hn' : (n : ℝ) * M = (y₀ : ℝ) - x 2 := by simpa [zsmul_eq_mul] using hn
        have hsum : x 2 + (n : ℝ) * M = (y₀ : ℝ) := by linarith
        rw [hsum]
        exact hCoe
    change periodicProjection M (x + (n : ℝ) • (M • eAxial)) ∈ closure (tube b)
    rw [hProj]
    exact hx

private theorem integrable_screeningWeight_linear {b : ℝ → ℝ} {m H μ z₀ : ℝ}
    (hb : Continuous b) (hpos : ∀ z, 0 < b z) (_hm : 0 < m) (hH : 0 < H)
    (hBound : ∀ z, m ≤ b z ∧ b z ≤ H) (hμ : 0 < μ) :
    Integrable (fun z : ℝ => screeningWeight b μ z₀ z * (1 + |z|)) := by
  have hw := integrable_screeningWeight_inv_radius (z₀ := z₀) hb hpos hH
    (fun z => (hBound z).2) (div_pos hμ (by norm_num : (0 : ℝ) < 2))
  let C := (1 + |z₀| + 2 * H / μ) * H
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hDom : Integrable (fun z => C * (screeningWeight b (μ / 2) z₀ z * (b z)⁻¹)) :=
    hw.1.const_mul C
  have hCont : Continuous (fun z : ℝ => screeningWeight b μ z₀ z * (1 + |z|)) := by
    have hNat : Continuous (naturalCoordinate b z₀) := continuous_iff_continuousAt.mpr fun z =>
      (hasDerivAt_naturalCoordinate hb hpos z₀ z).continuousAt
    exact (Real.continuous_exp.comp (hNat.abs.const_mul (-μ))).mul (continuous_const.add continuous_abs)
  refine hDom.mono' hCont.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  have hw0 : 0 ≤ screeningWeight b μ z₀ z := (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (mul_nonneg hw0 (by positivity))]
  let d := naturalDistance b z₀ z
  have hd_lower : |z - z₀| / H ≤ d := by
    have hInv : Continuous (fun t => (b t)⁻¹) := hb.inv₀ fun t => (hpos t).ne'
    rcases le_total z₀ z with hle | hle
    · have hMono := intervalIntegral.integral_mono_on (μ := volume) hle intervalIntegrable_const
        (hInv.intervalIntegrable z₀ z) (fun t _ => inv_anti₀ (hpos t) (hBound t).2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hMono
      have hd_eq : d = ∫ t in z₀..z, (b t)⁻¹ := by
        dsimp only [d]; unfold naturalDistance
        exact abs_of_nonneg (intervalIntegral.integral_nonneg hle fun t _ => inv_nonneg.mpr (hpos t).le)
      rw [hd_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith [div_eq_mul_inv (z - z₀) H, mul_comm (z - z₀) H⁻¹]
    · have hMono := intervalIntegral.integral_mono_on (μ := volume) hle intervalIntegrable_const
        (hInv.intervalIntegrable z z₀) (fun t _ => inv_anti₀ (hpos t) (hBound t).2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hMono
      have hd_eq : d = ∫ t in z..z₀, (b t)⁻¹ := by
        dsimp only [d]; unfold naturalDistance
        rw [intervalIntegral.integral_symm z z₀, abs_neg]
        exact abs_of_nonneg (intervalIntegral.integral_nonneg hle fun t _ => inv_nonneg.mpr (hpos t).le)
      rw [hd_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith [div_eq_mul_inv (z₀ - z) H, mul_comm (z₀ - z) H⁻¹]
  have hz_le : |z| ≤ |z₀| + H * d := by
    have htri : |z| ≤ |z - z₀| + |z₀| := by
      have := abs_add_le (z - z₀) z₀
      simpa using this
    have hHd : |z - z₀| ≤ H * d := (div_le_iff₀ hH).mp hd_lower |>.trans_eq (mul_comm _ _)
    linarith
  have hd_exp : (μ / 2 * d) * Real.exp (-(μ / 2) * d) ≤ 1 := by
    have h1 := Real.add_one_le_exp (μ / 2 * d)
    have h2 : μ / 2 * d ≤ Real.exp (μ / 2 * d) := by linarith
    have hPos := Real.exp_pos (-(μ / 2) * d)
    calc
      (μ / 2 * d) * Real.exp (-(μ / 2) * d) ≤ Real.exp (μ / 2 * d) * Real.exp (-(μ / 2) * d) :=
        mul_le_mul_of_nonneg_right h2 hPos.le
      _ = Real.exp 0 := by rw [← Real.exp_add]; congr 1; ring
      _ = 1 := Real.exp_zero
  have hd_exp' : d * Real.exp (-(μ / 2) * d) ≤ 2 / μ := by
    have h2 : (μ / 2) * (d * Real.exp (-(μ / 2) * d)) ≤ 1 := by linarith
    calc
      d * Real.exp (-(μ / 2) * d) ≤ 1 / (μ / 2) := (le_div_iff₀ (half_pos hμ)).mpr (by linarith)
      _ = 2 / μ := by ring
  have hSplit : screeningWeight b μ z₀ z =
      screeningWeight b (μ / 2) z₀ z * Real.exp (-(μ / 2) * d) := by
    unfold screeningWeight
    rw [← Real.exp_add]
    congr 1; change -μ * d = -(μ / 2) * d + -(μ / 2) * d; ring
  have hOneB : (1 : ℝ) ≤ H * (b z)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (hpos z), one_mul]
    exact (hBound z).2
  calc
    screeningWeight b μ z₀ z * (1 + |z|)
        ≤ screeningWeight b μ z₀ z * (1 + |z₀| + H * d) :=
          mul_le_mul_of_nonneg_left (by linarith) hw0
    _ = screeningWeight b (μ / 2) z₀ z *
          ((1 + |z₀|) * Real.exp (-(μ / 2) * d) + H * (d * Real.exp (-(μ / 2) * d))) := by
          rw [hSplit]; ring
    _ ≤ screeningWeight b (μ / 2) z₀ z * ((1 + |z₀|) * 1 + H * (2 / μ)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.exp_pos _).le
          · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.exp_zero, Real.exp_le_exp]
            exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos hμ).le) (abs_nonneg _)
          · exact mul_le_mul_of_nonneg_left hd_exp' hH.le
    _ = (1 + |z₀| + 2 * H / μ) * screeningWeight b (μ / 2) z₀ z := by ring
    _ ≤ (1 + |z₀| + 2 * H / μ) * (screeningWeight b (μ / 2) z₀ z * (H * (b z)⁻¹)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact le_mul_of_one_le_right (Real.exp_pos _).le hOneB
    _ = C * (screeningWeight b (μ / 2) z₀ z * (b z)⁻¹) := by dsimp [C]; ring

private theorem integrableOn_liftedTube_of_screeningWeight {L' : ℝ} {b : AddCircle L' → ℝ}
    {m H μ z₀ C_F : ℝ} (hb : Continuous (liftCircle L' b)) (hp : ∀ z, 0 < b z)
    (hm : 0 < m) (hH : 0 < H) (hBound : ∀ z, m ≤ liftCircle L' b z ∧ liftCircle L' b z ≤ H)
    (hμ : 0 < μ) (hC : 0 ≤ C_F) {F : Cartesian → ℝ}
    (hMeas : AEStronglyMeasurable F (volume.restrict (liftedTube b)))
    (hLE : ∀ x ∈ liftedTube b, ‖F x‖ ≤ C_F * (screeningWeight (liftCircle L' b) μ z₀ (x 2) * (1 + |x 2|))) :
    IntegrableOn F (liftedTube b) := by
  let br := liftCircle L' b
  have hbp : ∀ z, 0 < br z := fun z => hp (z : AddCircle L')
  have hInt1D := integrable_screeningWeight_linear (z₀ := z₀) hb hbp hm hH hBound hμ
  classical
  let w (z : ℝ) := screeningWeight br μ z₀ z * (1 + |z|)
  have hProdInt : Integrable (fun p : ℝ × Transverse =>
      if p.2 ∈ Metric.ball (0 : Transverse) H then C_F * w p.1 else 0) volume := by
    rw [Measure.volume_eq_prod]
    let f₁ (z : ℝ) : ℝ := C_F * w z
    let f₂ (y : Transverse) : ℝ := if y ∈ Metric.ball (0 : Transverse) H then 1 else 0
    have hf₁ : Integrable f₁ volume := hInt1D.const_mul C_F
    have hBall1 : IntegrableOn (fun _ : Transverse => (1 : ℝ)) (Metric.ball (0 : Transverse) H) volume :=
      integrableOn_const measure_ball_lt_top.ne (by simp)
    have hf₂ : Integrable f₂ volume :=
      (hBall1.integrable_indicator measurableSet_ball).congr
        (Eventually.of_forall fun y => by
          dsimp only [f₂]
          by_cases hy : y ∈ Metric.ball (0 : Transverse) H <;> simp [Set.indicator, hy])
    exact (hf₁.mul_prod hf₂).congr (Eventually.of_forall fun p => by
      dsimp [f₁, f₂]
      split_ifs <;> ring)
  have hMP := measurePreserving_axialTransverse
  refine ⟨hMeas, ?_⟩
  dsimp only [HasFiniteIntegral]
  rw [← lintegral_indicator (isOpen_liftedTube (continuous_coinduced_dom.mpr hb)).measurableSet]
  have hPush := hMP.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
    (fun p : ℝ × Transverse =>
      if axialTransverse.symm p ∈ liftedTube b then (‖F (axialTransverse.symm p)‖ₑ) else 0)
  have hInd : ∀ x : Cartesian,
      (liftedTube b).indicator (fun x => ‖F x‖ₑ) x =
        (fun p : ℝ × Transverse =>
          if axialTransverse.symm p ∈ liftedTube b then ‖F (axialTransverse.symm p)‖ₑ else 0)
          (axialTransverse x) := fun x => by
    by_cases h : x ∈ liftedTube b <;> simp [Set.indicator, axialTransverse.symm_apply_apply, h]
  have hLiftInt : (∫⁻ x : Cartesian, (liftedTube b).indicator (fun x => ‖F x‖ₑ) x) ≤
      ∫⁻ p : ℝ × Transverse,
        ‖if p.2 ∈ Metric.ball (0 : Transverse) H then C_F * w p.1 else 0‖ₑ := by
    calc
      (∫⁻ x, (liftedTube b).indicator (fun x => ‖F x‖ₑ) x)
          = ∫⁻ p : ℝ × Transverse,
              if axialTransverse.symm p ∈ liftedTube b then ‖F (axialTransverse.symm p)‖ₑ else 0 := by
            simp_rw [hInd]
            rw [hPush]
      _ ≤ ∫⁻ p : ℝ × Transverse, ‖if p.2 ∈ Metric.ball (0 : Transverse) H then C_F * w p.1 else 0‖ₑ := by
            refine lintegral_mono fun p => ?_
            rw [axialTransverse_symm_apply]
            by_cases hp_in : sectionPoint p.2 p.1 ∈ liftedTube b
            · have hNormBall : p.2 ∈ Metric.ball (0 : Transverse) H := by
                rw [mem_liftedTube_iff hp] at hp_in
                have hTrans : (periodicProjection L' (sectionPoint p.2 p.1)).1 = p.2 := by
                  ext i; fin_cases i <;> rfl
                rw [hTrans] at hp_in
                have hp_lt : ‖p.2‖ < br p.1 := hp_in
                simpa [Metric.mem_ball, dist_zero_right] using hp_lt.trans_le (hBound p.1).2
              split_ifs
              · have hw_nn : 0 ≤ C_F * w p.1 := by
                  dsimp only [w]
                  exact mul_nonneg hC (mul_nonneg (Real.exp_pos _).le (by positivity))
                rw [← ofReal_norm (F _), ← ofReal_norm (C_F * w p.1),
                  Real.norm_of_nonneg hw_nn]
                exact ENNReal.ofReal_le_ofReal (by
                  simpa only [show (sectionPoint p.2 p.1) 2 = p.1 from rfl] using hLE _ hp_in)
            · split_ifs <;> simp
  exact hLiftInt.trans_lt hProdInt.hasFiniteIntegral

private theorem contDiff_naturalCoordinate {b : ℝ → ℝ} (hb : ContDiff ℝ 1 b) (hp : ∀ z, 0 < b z)
    (z₀ : ℝ) : ContDiff ℝ 1 (naturalCoordinate b z₀) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z => (hasDerivAt_naturalCoordinate hb.continuous hp z₀ z).differentiableAt, ?_⟩
  have hDerivEq : deriv (naturalCoordinate b z₀) = fun z => (b z)⁻¹ := funext fun z =>
    (hasDerivAt_naturalCoordinate hb.continuous hp z₀ z).deriv
  rw [hDerivEq]
  exact hb.continuous.inv₀ fun z => (hp z).ne'

set_option maxHeartbeats 1000000 in
/-- Global exponentially screened energy identity for the quintic comparison difference `(W, Q)`. -/
theorem comparisonDiffScreenedEnergyIdentity {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 6 (liftCircle L h)) (hp : ∀ z, 0 < h z) {u : Velocity L} {p : Pressure L}
    (hs : ClassicalStokes 1 1 h u p) {μ : ℝ} (z₀ : ℝ) (hμ : 0 < μ) :
    let hl := liftCircle L h
    let T := S02.Prop01.tension 1 1 (fun _ => h) (fun _ => u) (fun _ => p) 0
    let W := fun x => liftField L u x - comparisonVelocity hl T x
    let Q := fun x => liftField L p x - comparisonPressure hl T x
    IntegrableOn (fun x => screeningWeight hl μ z₀ (x 2) * strainDensity (fderiv ℝ W x)) (liftedTube h) ∧
    IntegrableOn (fun x => screeningWeight hl μ z₀ (x 2) * ⟪-comparisonBodyForce hl T x, W x⟫_ℝ) (liftedTube h) ∧
    Integrable (fun q : ℝ × Real.Angle => screeningWeight hl μ z₀ q.1 *
      ⟪comparisonWallTraction hl T (wallPoint hl q.2 q.1), W (wallPoint hl q.2 q.1)⟫_ℝ) (globalWallMeasure hl) ∧
    IntegrableOn (fun x => deriv (screeningWeight hl μ z₀) (x 2) *
      ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ) (liftedTube h) ∧
    (2 * (∫ x in liftedTube h, screeningWeight hl μ z₀ (x 2) * strainDensity (fderiv ℝ W x)) =
      (∫ x in liftedTube h, screeningWeight hl μ z₀ (x 2) * ⟪-comparisonBodyForce hl T x, W x⟫_ℝ) -
      (∫ q : ℝ × Real.Angle, screeningWeight hl μ z₀ q.1 *
        ⟪comparisonWallTraction hl T (wallPoint hl q.2 q.1),
          W (wallPoint hl q.2 q.1)⟫_ℝ ∂globalWallMeasure hl) -
      (∫ x in liftedTube h, deriv (screeningWeight hl μ z₀) (x 2) *
        ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ)) := by
  intro hl T W Q
  have hL : 0 < L := Fact.out
  have hp' : ∀ z : ℝ, 0 < hl z := fun z => hp (z : AddCircle L)
  have hcb : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  have hOpenU : IsOpen (liftedTube h) := isOpen_liftedTube hcb
  have hClosedU : IsClosed (liftedClosedTube h) :=
    isClosed_closure.preimage (continuous_periodicProjection L)
  have hSubU : liftedTube h ⊆ liftedClosedTube h := fun _ hx => subset_closure hx
  have hUniqueCl := uniqueDiffOn_liftedClosedTube hcb hp (hh.of_le (by norm_num)).differentiable_one
  have hv2_comp : ContDiff ℝ 2 (comparisonVelocity hl T) := contDiff_comparisonVelocity hh hp' T
  have hp2_comp : ContDiff ℝ 2 (comparisonPressure hl T) := contDiff_comparisonPressure hh hp' T
  have hW1 : ContDiffOn ℝ 1 W (liftedClosedTube h) :=
    hs.velocityClosure.sub (hv2_comp.of_le (by norm_num)).contDiffOn
  have hDWClCont : ContinuousOn (fderivWithin ℝ W (liftedClosedTube h)) (liftedClosedTube h) :=
    hW1.continuousOn_fderivWithin hUniqueCl le_rfl
  have hQ0 : ContinuousOn Q (liftedClosedTube h) :=
    hs.pressureClosure.sub hp2_comp.continuous.continuousOn
  have hPerB : Function.Periodic hl L := liftCircle_periodic h
  obtain ⟨m_b, hmb_pos, hm_min⟩ : ∃ m_b > 0, ∀ z : ℝ, m_b ≤ hl z := by
    obtain ⟨z_min, _, hz_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨(0 : ℝ), left_mem_Icc.mpr hL.le⟩ hh.continuous.continuousOn
    refine ⟨hl z_min, hp' z_min, fun z => ?_⟩
    let y₀ := AddCircle.equivIco L 0 (z : AddCircle L)
    have hCoe : ((y₀ : ℝ) : AddCircle L) = (z : AddCircle L) := AddCircle.coe_equivIco
    have hEq : hl z = hl (y₀ : ℝ) := (congrArg h hCoe).symm
    rw [hEq]
    exact hz_min ⟨y₀.2.1, by linarith [y₀.2.2]⟩
  obtain ⟨H_raw, hH_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hh.continuous.continuousOn : ContinuousOn hl (Icc 0 L))
  let H_b := max H_raw m_b
  have hHb_pos : 0 < H_b := lt_of_lt_of_le hmb_pos (le_max_right _ _)
  have hB_band : ∀ z : ℝ, m_b ≤ hl z ∧ hl z ≤ H_b := fun z => by
    refine ⟨hm_min z, ?_⟩
    let y₀ := AddCircle.equivIco L 0 (z : AddCircle L)
    have hCoe : ((y₀ : ℝ) : AddCircle L) = (z : AddCircle L) := AddCircle.coe_equivIco
    have hEq : hl z = hl (y₀ : ℝ) := (congrArg h hCoe).symm
    rw [hEq]
    exact (Real.norm_of_nonneg (hp' (y₀ : ℝ)).le |>.symm.trans_le
      (hH_raw (y₀ : ℝ) ⟨y₀.2.1, by linarith [y₀.2.2]⟩)).trans (le_max_left _ _)
  let R_fund : ℝ := H_b + H_b + L + 1
  let K_fund : Set Cartesian := liftedClosedTube h ∩ Metric.closedBall (0 : Cartesian) R_fund
  have hK_fund : IsCompact K_fund :=
    (isCompact_closedBall 0 R_fund).of_isClosed_subset
      (hClosedU.inter Metric.isClosed_closedBall) inter_subset_right
  have hMemK_fund : ∀ x ∈ liftedClosedTube h, x 2 ∈ Ico (0 : ℝ) L → x ∈ K_fund := fun x hx hx2 => by
    refine ⟨hx, ?_⟩
    change periodicProjection L x ∈ closure (tube h) at hx
    rw [closure_eq_self_union_frontier, ← surface, surface_eq_radiusGraph hcb hp] at hx
    have hxRad : ‖WithLp.toLp 2 ![x 0, x 1]‖ ≤ hl (x 2) := by
      rcases hx with hIn | hSurf
      · rw [mem_tube_iff (hp _)] at hIn
        have hSq : ‖WithLp.toLp 2 ![x 0, x 1]‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
        exact (sq_le_sq₀ (norm_nonneg _) (hp' _).le).mp (by rw [hSq]; exact hIn.le)
      · exact (hSurf : ‖WithLp.toLp 2 ![x 0, x 1]‖ = hl (x 2)).le
    have hbx := (hB_band (x 2)).2
    have h0 : |x 0| ≤ H_b := (transverse_coord_abs_le (x 0) (x 1)).1.trans (hxRad.trans hbx)
    have h1 : |x 1| ≤ H_b := (transverse_coord_abs_le (x 0) (x 1)).2.trans (hxRad.trans hbx)
    have h2 : |x 2| ≤ L := by rw [abs_of_nonneg hx2.1]; exact hx2.2.le
    have hNorm : ‖x‖ ≤ |x 0| + |x 1| + |x 2| := by
      have hsq : ‖x‖ ^ 2 ≤ (|x 0| + |x 1| + |x 2|) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2),
          sq_abs (x 0), sq_abs (x 1), sq_abs (x 2)]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [hNorm, h0, h1, h2]
  let a : ℝ := -(comparisonAxialMean hl T L) / L
  let W_com := comovingField a W
  have hW_com_cont : ContinuousOn W_com (liftedClosedTube h) := by
    have haCont : Continuous (fun x : Cartesian => (a * x 2) • eAxial) :=
      (continuous_const.mul (EuclideanSpace.proj 2).continuous).smul continuous_const
    exact (hW1.continuousOn.sub haCont.continuousOn).congr fun x _ => by
      dsimp only [W_com, eAxial]; rw [Pi.sub_apply, comovingField_eq a W x]
  have hW_com_per : ∀ x : Cartesian, W_com (x + L • eAxial) = W_com x := fun x => by
    have hLF : liftField L u (x + L • eAxial) = liftField L u x := by
      change u (WithLp.toLp 2 ![(x + L • eAxial) 0, (x + L • eAxial) 1],
          ((x + L • eAxial) 2 : AddCircle L)) =
        u (WithLp.toLp 2 ![x 0, x 1], (x 2 : AddCircle L))
      congr 1
      apply Prod.ext
      · ext i; fin_cases i <;> simp [eAxial, PiLp.add_apply, PiLp.smul_apply]
      · simp [eAxial, PiLp.add_apply, PiLp.smul_apply]
    have hComp : comparisonVelocity hl T (x + L • eAxial) =
        comparisonVelocity hl T x + comparisonAxialMean hl T L • eAxial := by
      simpa [eAxial] using
        comparisonVelocity_periodic_shift (hh.of_le (by norm_num)) hp' hPerB T x
    have hAx : (x + L • eAxial) 2 = x 2 + L := by simp [eAxial, PiLp.add_apply, PiLp.smul_apply]
    simp only [W_com, comovingField_eq, W, hAx, hLF, hComp]
    change liftField L u x - (comparisonVelocity hl T x + comparisonAxialMean hl T L • eAxial) -
        (a * (x 2 + L)) • eAxial =
      liftField L u x - comparisonVelocity hl T x - (a * x 2) • eAxial
    have hDriftEq : comparisonAxialMean hl T L + a * L = 0 := by
      dsimp [a]; field_simp [hL.ne']; ring
    rw [sub_sub, sub_sub, add_assoc (comparisonVelocity hl T x), ← add_smul,
      show comparisonAxialMean hl T L + a * (x 2 + L) = a * x 2 by
        calc
          comparisonAxialMean hl T L + a * (x 2 + L) = (comparisonAxialMean hl T L + a * L) + a * x 2 := by ring
          _ = 0 + a * x 2 := by rw [hDriftEq]
          _ = a * x 2 := zero_add _]
  have hDW_per : ∀ x ∈ liftedClosedTube h,
      fderivWithin ℝ W (liftedClosedTube h) (x + L • eAxial) =
        fderivWithin ℝ W (liftedClosedTube h) x := fun x hx => by
    have hmem : ∀ y, y ∈ liftedClosedTube h ↔ y + L • eAxial ∈ liftedClosedTube h := fun y => by
      have hProj : periodicProjection L (y + L • eAxial) = periodicProjection L y := by
        apply Prod.ext
        · ext i; fin_cases i <;> simp [periodicProjection, eAxial, PiLp.add_apply, PiLp.smul_apply]
        · simp [periodicProjection, eAxial, PiLp.add_apply, PiLp.smul_apply]
      change periodicProjection L y ∈ closure (tube h) ↔
        periodicProjection L (y + L • eAxial) ∈ closure (tube h)
      rw [hProj]
    have hx' : x + L • eAxial ∈ liftedClosedTube h := (hmem x).1 hx
    have h1 : fderivWithin ℝ (fun y => liftField L u (y + L • eAxial)) (liftedClosedTube h) x =
        fderivWithin ℝ (liftField L u) (liftedClosedTube h) (x + L • eAxial) := by
      have hc1 : HasFDerivWithinAt (fun y : Cartesian => y + L • eAxial)
          (ContinuousLinearMap.id ℝ Cartesian) (liftedClosedTube h) x :=
        ((hasFDerivAt_id x).add_const (L • eAxial)).hasFDerivWithinAt
      have hfd := (hs.velocityClosure.differentiableOn one_ne_zero _ hx').hasFDerivWithinAt.comp
        x hc1 (fun y hy => (hmem y).1 hy)
      exact (hfd.fderivWithin (hUniqueCl x hx)).trans (by simp)
    have hU_eq : (fun y => liftField L u (y + L • eAxial)) = liftField L u := funext fun y => by
      have hProj : periodicProjection L (y + L • eAxial) = periodicProjection L y := by
        apply Prod.ext
        · ext i; fin_cases i <;> simp [periodicProjection, eAxial, PiLp.add_apply, PiLp.smul_apply]
        · simp [periodicProjection, eAxial, PiLp.add_apply, PiLp.smul_apply]
      change u (periodicProjection L (y + L • eAxial)) = u (periodicProjection L y)
      rw [hProj]
    rw [hU_eq] at h1
    have hfd_u : fderivWithin ℝ (liftField L u) (liftedClosedTube h) (x + L • eAxial) =
        fderivWithin ℝ (liftField L u) (liftedClosedTube h) x := h1.symm
    have hfd_c : fderiv ℝ (comparisonVelocity hl T) (x + L • eAxial) =
        fderiv ℝ (comparisonVelocity hl T) x := by
      simpa [eAxial] using
        fderiv_comparisonVelocity_periodic (hh.of_le (by norm_num)) hp' hPerB T x
    have h1d : DifferentiableWithinAt ℝ (liftField L u) (liftedClosedTube h) x :=
      hs.velocityClosure.differentiableOn one_ne_zero _ hx
    have h1d' : DifferentiableWithinAt ℝ (liftField L u) (liftedClosedTube h) (x + L • eAxial) :=
      hs.velocityClosure.differentiableOn one_ne_zero _ hx'
    have h2d : DifferentiableWithinAt ℝ (comparisonVelocity hl T) (liftedClosedTube h) x :=
      (hv2_comp.differentiable (by decide) x).differentiableWithinAt
    have h2d' : DifferentiableWithinAt ℝ (comparisonVelocity hl T) (liftedClosedTube h) (x + L • eAxial) :=
      (hv2_comp.differentiable (by decide) _).differentiableWithinAt
    change fderivWithin ℝ (liftField L u - comparisonVelocity hl T) (liftedClosedTube h) (x + L • eAxial) =
      fderivWithin ℝ (liftField L u - comparisonVelocity hl T) (liftedClosedTube h) x
    rw [fderivWithin_sub (hUniqueCl _ hx') h1d' h2d',
      fderivWithin_sub (hUniqueCl _ hx) h1d h2d,
      fderivWithin_eq_fderiv (hUniqueCl _ hx') (hv2_comp.differentiable (by decide) _),
      fderivWithin_eq_fderiv (hUniqueCl _ hx) (hv2_comp.differentiable (by decide) _),
      hfd_u, hfd_c]
  have hQ_per : ∀ x : Cartesian, Q (x + L • eAxial) = Q x := fun x => by
    have hLF : liftField L p (x + L • eAxial) = liftField L p x := by
      change p (WithLp.toLp 2 ![(x + L • eAxial) 0, (x + L • eAxial) 1],
          ((x + L • eAxial) 2 : AddCircle L)) =
        p (WithLp.toLp 2 ![x 0, x 1], (x 2 : AddCircle L))
      congr 1
      apply Prod.ext
      · ext i; fin_cases i <;> simp [eAxial, PiLp.add_apply, PiLp.smul_apply]
      · simp [eAxial, PiLp.add_apply, PiLp.smul_apply]
    simp only [Q, hLF]
    dsimp only [eAxial]
    exact congrArg (fun q => liftField L p x - q) (comparisonPressure_periodic hPerB T x)
  have hQ_shift (n : ℤ) (x : Cartesian) : Q (x + (n : ℝ) • (L • eAxial)) = Q x :=
    periodic_cartesian_shift hQ_per n x
  have hW_com_shift (n : ℤ) (x : Cartesian) : W_com (x + (n : ℝ) • (L • eAxial)) = W_com x :=
    periodic_cartesian_shift hW_com_per n x
  have hDW_shift (n : ℤ) (x : Cartesian) (hx : x ∈ liftedClosedTube h) :
      fderivWithin ℝ W (liftedClosedTube h) (x + (n : ℝ) • (L • eAxial)) =
        fderivWithin ℝ W (liftedClosedTube h) x := by
    have hPerCl : ∀ y, y ∈ liftedClosedTube h → y + L • eAxial ∈ liftedClosedTube h := fun y hy => by
      have hEq1 : periodicProjection L (y + L • eAxial) = periodicProjection L y := by
        apply Prod.ext
        · ext i; fin_cases i <;> simp [periodicProjection, eAxial, PiLp.add_apply, PiLp.smul_apply]
        · simp [periodicProjection, eAxial, PiLp.add_apply, PiLp.smul_apply]
      change periodicProjection L (y + L • eAxial) ∈ closure (tube h)
      rw [hEq1]; exact hy
    have hNat : ∀ (k : ℕ) (y : Cartesian), y ∈ liftedClosedTube h →
        fderivWithin ℝ W (liftedClosedTube h) (y + (k : ℝ) • (L • eAxial)) =
          fderivWithin ℝ W (liftedClosedTube h) y := fun k y hy => by
      induction k generalizing y with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc]
        have hy1 : y + L • eAxial ∈ liftedClosedTube h := hPerCl y hy
        rw [show (y + (k : ℝ) • (L • eAxial)) + L • eAxial =
            (y + L • eAxial) + (k : ℝ) • (L • eAxial) by abel, ih _ hy1, hDW_per y hy]
    cases n with
    | ofNat k => simpa using hNat k x hx
    | negSucc k =>
      have hk : ((Int.negSucc k : ℤ) : ℝ) = -((k + 1 : ℕ) : ℝ) := by simp
      rw [hk, neg_smul]
      let z := x + -(((k + 1 : ℕ) : ℝ) • (L • eAxial))
      have hz_mem : z ∈ liftedClosedTube h := by
        have hProj : periodicProjection L z = periodicProjection L x := by
          apply Prod.ext
          · ext i; fin_cases i <;> simp [z, periodicProjection, eAxial, PiLp.add_apply, PiLp.smul_apply]
          · simp only [z, periodicProjection, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
            rw [show (eAxial : Cartesian) 2 = 1 from rfl, mul_one,
              show -(↑(k + 1) * L) = (-(k + 1 : ℤ) : ℝ) * L by push_cast; ring]
            symm
            rw [QuotientAddGroup.eq]
            exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-(k + 1 : ℤ), by simp [zsmul_eq_mul]⟩
        change periodicProjection L z ∈ closure (tube h)
        rw [hProj]; exact hx
      calc
        fderivWithin ℝ W (liftedClosedTube h) z =
            fderivWithin ℝ W (liftedClosedTube h) (z + ((k + 1 : ℕ) : ℝ) • (L • eAxial)) :=
          (hNat (k + 1) z hz_mem).symm
        _ = fderivWithin ℝ W (liftedClosedTube h) x := by
          rw [show z + ((k + 1 : ℕ) : ℝ) • (L • eAxial) = x by dsimp [z]; abel]
  have hMomCont : Continuous (fun x => -comparisonBodyForce hl T x) :=
    (continuous_comparisonBodyForce hh hp' T).neg
  have hMom_per : ∀ x : Cartesian,
      -comparisonBodyForce hl T (x + L • eAxial) = -comparisonBodyForce hl T x := fun x => by
    dsimp only [eAxial]
    exact congrArg Neg.neg (comparisonBodyForce_periodic hPerB T x)
  have hMom_shift (n : ℤ) (x : Cartesian) :
      -comparisonBodyForce hl T (x + (n : ℝ) • (L • eAxial)) = -comparisonBodyForce hl T x :=
    periodic_cartesian_shift (M := L) (f := fun y => -comparisonBodyForce hl T y) hMom_per n x
  have hStressCont : ContinuousOn (fun x => stress 1 (Q x) (fderivWithin ℝ W (liftedClosedTube h) x))
      (liftedClosedTube h) :=
    continuousOn_stress_one hQ0 hDWClCont
  have hWallCont : Continuous (fun q : ℝ × Real.Angle => wallPoint hl q.2 q.1) :=
    AppB.Lemma01LateralMeasure.continuous_wallPoint hh.continuous
  have hTrCont : Continuous (fun q : ℝ × Real.Angle =>
      comparisonWallTraction hl T (wallPoint hl q.2 q.1)) :=
    (continuous_comparisonWallTraction hh hp' T).comp hWallCont
  have hDensCont : Continuous (lateralAreaDensity hl) := by
    unfold lateralAreaDensity
    exact (continuous_const.mul hh.continuous).mul
      (Real.continuous_sqrt.comp (continuous_const.add
        (((hh.of_le (by norm_num) : ContDiff ℝ 1 hl).continuous_deriv_one).pow 2)))
  obtain ⟨Cw_raw, hCw_raw⟩ := hK_fund.exists_bound_of_continuousOn (hW_com_cont.mono inter_subset_left)
  obtain ⟨Cdw_raw, hCdw_raw⟩ := hK_fund.exists_bound_of_continuousOn (hDWClCont.mono inter_subset_left)
  obtain ⟨Cs_raw, hCs_raw⟩ := hK_fund.exists_bound_of_continuousOn (hStressCont.mono inter_subset_left)
  obtain ⟨Cf_raw, hCf_raw⟩ := hK_fund.exists_bound_of_continuousOn (hMomCont.continuousOn.mono inter_subset_left)
  obtain ⟨Cg_raw, hCg_raw⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := L)).prod
      (CompactSpace.isCompact_univ : IsCompact (univ : Set Real.Angle))).exists_bound_of_continuousOn
    hTrCont.continuousOn
  obtain ⟨Cdens_raw, hCdens_raw⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    hDensCont.continuousOn
  let Cw := max Cw_raw 0
  let Cdw := max Cdw_raw 0
  let Cs := max Cs_raw 0
  let Cf := max Cf_raw 0
  let Cg := max Cg_raw 0
  let Cdens := max Cdens_raw 0
  have hCw_bd : ∀ x ∈ liftedClosedTube h, ‖W_com x‖ ≤ Cw := fun x hx => by
    obtain ⟨n, hnIco, hnCl⟩ := exists_fundamental_shift h x
    rw [← hW_com_shift n x]
    exact (hCw_raw _ (hMemK_fund _ (hnCl hx) hnIco)).trans (le_max_left _ _)
  have hW_lin_bd : ∀ x ∈ liftedClosedTube h, ‖W x‖ ≤ (Cw + |a|) * (1 + |x 2|) := fun x hx => by
    have hEq : W x = W_com x + (a * x 2) • eAxial := by
      simp [W_com, comovingField_eq, eAxial]
    have hAxN : ‖(a * x 2) • eAxial‖ = |a| * |x 2| := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, show ‖eAxial‖ = 1 by simp [eAxial], mul_one]
    have hle := (norm_add_le _ _).trans (add_le_add (hCw_bd x hx) hAxN.le)
    rw [← hEq] at hle
    nlinarith [abs_nonneg (x 2), abs_nonneg a, show 0 ≤ Cw from le_max_right _ _]
  have hDW_bd : ∀ x ∈ liftedClosedTube h, ‖fderivWithin ℝ W (liftedClosedTube h) x‖ ≤ Cdw := fun x hx => by
    obtain ⟨n, hnIco, hnCl⟩ := exists_fundamental_shift h x
    rw [← hDW_shift n x hx]
    exact (hCdw_raw _ (hMemK_fund _ (hnCl hx) hnIco)).trans (le_max_left _ _)
  have hS_bd : ∀ x ∈ liftedClosedTube h,
      ‖stress 1 (Q x) (fderivWithin ℝ W (liftedClosedTube h) x)‖ ≤ Cs := fun x hx => by
    obtain ⟨n, hnIco, hnCl⟩ := exists_fundamental_shift h x
    have hStressEq : stress 1 (Q x) (fderivWithin ℝ W (liftedClosedTube h) x) =
        stress 1 (Q (x + (n : ℝ) • (L • eAxial)))
          (fderivWithin ℝ W (liftedClosedTube h) (x + (n : ℝ) • (L • eAxial))) := by
      rw [hQ_shift n x, hDW_shift n x hx]
    rw [hStressEq]
    exact (hCs_raw _ (hMemK_fund _ (hnCl hx) hnIco)).trans (le_max_left _ _)
  have hF_bd : ∀ x ∈ liftedClosedTube h, ‖-comparisonBodyForce hl T x‖ ≤ Cf := fun x hx => by
    obtain ⟨n, hnIco, hnCl⟩ := exists_fundamental_shift h x
    rw [← hMom_shift n x]
    exact (hCf_raw _ (hMemK_fund _ (hnCl hx) hnIco)).trans (le_max_left _ _)
  have hG_bd : ∀ q : ℝ × Real.Angle, ‖comparisonWallTraction hl T (wallPoint hl q.2 q.1)‖ ≤ Cg := fun q => by
    let y₀s := AddCircle.equivIco L 0 (q.1 : AddCircle L)
    let y₀ : ℝ := (y₀s : ℝ)
    have hCoe : (y₀ : AddCircle L) = (q.1 : AddCircle L) := AddCircle.coe_equivIco
    have hSub : q.1 - y₀ ∈ AddSubgroup.zmultiples L := by
      rw [← neg_add_eq_sub]; exact QuotientAddGroup.eq.mp hCoe
    rcases AddSubgroup.mem_zmultiples_iff.mp hSub with ⟨n, hn⟩
    have hn' : q.1 = y₀ + (n : ℝ) * L := by
      have := congrArg (· + y₀) (show (n : ℝ) * L = q.1 - y₀ by simpa [zsmul_eq_mul] using hn)
      linarith
    have hWp : wallPoint hl q.2 q.1 = wallPoint hl q.2 y₀ + (n : ℝ) • (L • eAxial) := by
      rw [wallPoint_eq, wallPoint_eq, show hl q.1 = hl y₀ from (congrArg h hCoe).symm]
      ext i; fin_cases i <;> simp [eAxial, PiLp.add_apply, PiLp.smul_apply, hn']
    have hTrEq : comparisonWallTraction hl T (wallPoint hl q.2 q.1) =
        comparisonWallTraction hl T (wallPoint hl q.2 y₀) := by
      have hPerTr : ∀ w : Cartesian, comparisonWallTraction hl T (w + L • eAxial) =
          comparisonWallTraction hl T w := fun w => by
        dsimp only [eAxial]
        exact comparisonWallTraction_periodic hPerB T w
      rw [hWp]
      exact periodic_cartesian_shift hPerTr n _
    rw [hTrEq]
    exact (hCg_raw (y₀, q.2) ⟨Ico_subset_Icc_self ⟨y₀s.2.1, by linarith [y₀s.2.2]⟩, trivial⟩).trans
      (le_max_left _ _)
  have hDens_bd : ∀ z : ℝ, lateralAreaDensity hl z ≤ Cdens := fun z => by
    let y₀s := AddCircle.equivIco L 0 (z : AddCircle L)
    let y₀ : ℝ := (y₀s : ℝ)
    have hCoe : (y₀ : AddCircle L) = (z : AddCircle L) := AddCircle.coe_equivIco
    have hSub : z - y₀ ∈ AddSubgroup.zmultiples L := by
      rw [← neg_add_eq_sub]; exact QuotientAddGroup.eq.mp hCoe
    rcases AddSubgroup.mem_zmultiples_iff.mp hSub with ⟨n, hn⟩
    have hz_eq : z = y₀ + (n : ℝ) * L := by
      have := congrArg (· + y₀) (show (n : ℝ) * L = z - y₀ by simpa [zsmul_eq_mul] using hn)
      linarith
    have hPerD : ∀ t, lateralAreaDensity hl (t + L) = lateralAreaDensity hl t := fun t => by
      have hD1 : deriv hl (t + L) = deriv hl t := by
        rw [← deriv_comp_add_const hl L, show (fun s => hl (s + L)) = hl from funext hPerB]
      simp [lateralAreaDensity, hPerB t, hD1]
    have hShiftD : ∀ (m : ℤ) (t : ℝ), lateralAreaDensity hl (t + (m : ℝ) * L) = lateralAreaDensity hl t :=
      fun m t => by
        have := periodic_cartesian_shift (M := L) (f := fun x : Cartesian => lateralAreaDensity hl (x 2))
          (fun x => by simp [eAxial, PiLp.add_apply, PiLp.smul_apply, hPerD]) m (sectionPoint 0 t)
        simpa [sectionPoint, eAxial, PiLp.add_apply, PiLp.smul_apply] using this
    rw [hz_eq, hShiftD n y₀]
    exact (Real.norm_of_nonneg (by unfold lateralAreaDensity; exact mul_nonneg (mul_nonneg (by positivity) (hp' y₀).le) (Real.sqrt_nonneg _)) |>.symm.trans_le
      (hCdens_raw y₀ (Ico_subset_Icc_self ⟨y₀s.2.1, by linarith [y₀s.2.2]⟩))).trans
      (le_max_left _ _)
  have hScrCont : Continuous (screeningWeight hl μ z₀) := by
    have hNat : Continuous (naturalCoordinate hl z₀) := continuous_iff_continuousAt.mpr fun z =>
      (hasDerivAt_naturalCoordinate hh.continuous hp' z₀ z).continuousAt
    exact Real.continuous_exp.comp (hNat.abs.const_mul (-μ))
  have hWallMeas : ∀ q : ℝ × Real.Angle, wallPoint hl q.2 q.1 ∈ liftedClosedTube h := fun q => by
    rw [mem_liftedClosedTube_iff_transverse hcb hp]
    rw [wallPoint_eq]
    have hSq : ‖AppB.ScreenedPressureSlab.transversePart
        (WithLp.toLp 2 ![hl q.1 * q.2.cos, hl q.1 * q.2.sin, q.1])‖ ^ 2 = hl q.1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      change (hl q.1 * q.2.cos) ^ 2 + (hl q.1 * q.2.sin) ^ 2 = _
      calc
        (hl q.1 * q.2.cos) ^ 2 + (hl q.1 * q.2.sin) ^ 2
            = hl q.1 ^ 2 * (q.2.cos ^ 2 + q.2.sin ^ 2) := by ring
        _ = hl q.1 ^ 2 := by rw [Real.Angle.cos_sq_add_sin_sq, mul_one]
    exact (sq_le_sq₀ (norm_nonneg _) (hp' q.1).le).mp (hSq.le)
  have hWallAx : ∀ q : ℝ × Real.Angle, wallPoint hl q.2 q.1 2 = q.1 := fun q => by rw [wallPoint_eq]; rfl
  have hDW_openCont : ContinuousOn (fun x => fderiv ℝ W x) (liftedTube h) :=
    (hDWClCont.mono hSubU).congr fun x hx => by
      rw [← fderivWithin_of_isOpen hOpenU hx,
        ← fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hx)
          (hW1.differentiableOn one_ne_zero _ (hSubU hx))]
  have hStrainCont : ContinuousOn (fun x => strainDensity (fderiv ℝ W x)) (liftedTube h) := by
    unfold strainDensity gradientDensity
    exact continuousOn_finsetSum Finset.univ fun j _ =>
      ((strainCLM.continuous.comp_continuousOn hDW_openCont).clm_apply continuousOn_const).norm.pow 2
  have hAxStressCont : ContinuousOn (fun x => axialStressColumn Q (fun y => fderiv ℝ W y) x) (liftedTube h) :=
    (hStressCont.mono hSubU |>.congr fun x hx => by
      dsimp only
      rw [← fderivWithin_of_isOpen hOpenU hx,
        ← fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hx)
          (hW1.differentiableOn one_ne_zero _ (hSubU hx))]).clm_apply continuousOn_const
  have hInt1 : IntegrableOn (fun x => screeningWeight hl μ z₀ (x 2) * strainDensity (fderiv ℝ W x))
      (liftedTube h) := by
    have hStrainBd : ∀ x ∈ liftedTube h, strainDensity (fderiv ℝ W x) ≤ 9 * Cdw ^ 2 := fun x hx => by
      have hfd : fderiv ℝ W x = fderivWithin ℝ W (liftedClosedTube h) x := by
        rw [← fderivWithin_of_isOpen hOpenU hx,
          ← fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hx)
            (hW1.differentiableOn one_ne_zero _ (hSubU hx))]
      have hNorm : ‖fderiv ℝ W x‖ ≤ Cdw := hfd ▸ hDW_bd x (hSubU hx)
      have hCdw0 : 0 ≤ Cdw := le_max_right _ _
      have hStrainLe (A : Cartesian →L[ℝ] Cartesian) : strainDensity A ≤ 9 * ‖A‖ ^ 2 := by
        have hCoord (i j : Fin 3) : |strain A (EuclideanSpace.single j 1) i| ≤ ‖A‖ := by
          have hE : strain A (EuclideanSpace.single j 1) i =
              (A (EuclideanSpace.single j 1) i + A (EuclideanSpace.single i 1) j) / 2 := by
            have hAdj : (A.adjoint (EuclideanSpace.single j (1 : ℝ))).ofLp i =
                (A (EuclideanSpace.single i (1 : ℝ))).ofLp j := by
              have h1 : (A.adjoint (EuclideanSpace.single j (1 : ℝ))).ofLp i =
                  ⟪EuclideanSpace.single i (1 : ℝ), A.adjoint (EuclideanSpace.single j (1 : ℝ))⟫_ℝ := by
                simp [EuclideanSpace.inner_single_left]
              rw [h1, ContinuousLinearMap.adjoint_inner_right]
              simp [EuclideanSpace.inner_single_right]
            simp only [strain, smul_apply, add_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hAdj]
            ring
          rw [hE]
          have h1 : |A (EuclideanSpace.single j 1) i| ≤ ‖A‖ :=
            (PiLp.norm_apply_le (A (EuclideanSpace.single j 1)) i).trans
              ((A.le_opNorm (EuclideanSpace.single j (1 : ℝ))).trans
                (by rw [show ‖(EuclideanSpace.single j (1 : ℝ) : Cartesian)‖ = 1 by
                  rw [PiLp.norm_single]; norm_num, mul_one]))
          have h2 : |A (EuclideanSpace.single i 1) j| ≤ ‖A‖ :=
            (PiLp.norm_apply_le (A (EuclideanSpace.single i 1)) j).trans
              ((A.le_opNorm (EuclideanSpace.single i (1 : ℝ))).trans
                (by rw [show ‖(EuclideanSpace.single i (1 : ℝ) : Cartesian)‖ = 1 by
                  rw [PiLp.norm_single]; norm_num, mul_one]))
          have hAbsHalf : |(A (EuclideanSpace.single j 1) i + A (EuclideanSpace.single i 1) j) / 2| =
              |A (EuclideanSpace.single j 1) i + A (EuclideanSpace.single i 1) j| / 2 := by
            rw [abs_div, abs_two]
          linarith [abs_add_le (A (EuclideanSpace.single j 1) i) (A (EuclideanSpace.single i 1) j), hAbsHalf]
        change (∑ j : Fin 3, ‖strain A (EuclideanSpace.single j 1)‖ ^ 2) ≤ 9 * ‖A‖ ^ 2
        simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        have hSq (i j : Fin 3) : strain A (EuclideanSpace.single j 1) i ^ 2 ≤ ‖A‖ ^ 2 := by
          simpa [sq_abs] using sq_le_sq₀ (abs_nonneg _) (norm_nonneg _) |>.mpr (hCoord i j)
        linarith [hSq 0 0, hSq 1 0, hSq 2 0, hSq 0 1, hSq 1 1, hSq 2 1, hSq 0 2, hSq 1 2, hSq 2 2]
      exact (hStrainLe _).trans (mul_le_mul_of_nonneg_left (sq_le_sq₀ (norm_nonneg _) hCdw0 |>.mpr hNorm) (by norm_num))
    have hContOn : ContinuousOn (fun x => screeningWeight hl μ z₀ (x 2) * strainDensity (fderiv ℝ W x)) (liftedTube h) :=
      ((hScrCont.comp (EuclideanSpace.proj 2).continuous).continuousOn).mul hStrainCont
    refine integrableOn_liftedTube_of_screeningWeight (z₀ := z₀) (C_F := 9 * Cdw ^ 2)
      hh.continuous hp hmb_pos hHb_pos hB_band hμ (by positivity)
      (hContOn.aestronglyMeasurable hOpenU.measurableSet) fun x hx => ?_
    have hW₀ : 0 ≤ screeningWeight hl μ z₀ (x 2) := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hW₀ (AppC.Lemma02Stress.strainDensity_nonneg _))]
    calc
      screeningWeight hl μ z₀ (x 2) * strainDensity (fderiv ℝ W x)
          ≤ screeningWeight hl μ z₀ (x 2) * (9 * Cdw ^ 2) :=
            mul_le_mul_of_nonneg_left (hStrainBd x hx) hW₀
      _ ≤ (9 * Cdw ^ 2) * (screeningWeight hl μ z₀ (x 2) * (1 + |x 2|)) := by
            have h1 : (1 : ℝ) ≤ 1 + |x 2| := le_add_of_nonneg_right (abs_nonneg _)
            calc
              screeningWeight hl μ z₀ (x 2) * (9 * Cdw ^ 2)
                  = (9 * Cdw ^ 2) * (screeningWeight hl μ z₀ (x 2) * 1) := by ring
              _ ≤ (9 * Cdw ^ 2) * (screeningWeight hl μ z₀ (x 2) * (1 + |x 2|)) := by gcongr
  have hInt2 : IntegrableOn (fun x => screeningWeight hl μ z₀ (x 2) * ⟪-comparisonBodyForce hl T x, W x⟫_ℝ)
      (liftedTube h) := by
    have hContOn : ContinuousOn (fun x => screeningWeight hl μ z₀ (x 2) * ⟪-comparisonBodyForce hl T x, W x⟫_ℝ)
        (liftedTube h) :=
      (hScrCont.comp (EuclideanSpace.proj 2).continuous).continuousOn.mul
        (hMomCont.continuousOn.inner (hW1.continuousOn.mono hSubU))
    refine integrableOn_liftedTube_of_screeningWeight (z₀ := z₀) (C_F := Cf * (Cw + |a|))
      hh.continuous hp hmb_pos hHb_pos hB_band hμ
      (mul_nonneg (le_max_right _ _) (by positivity))
      (hContOn.aestronglyMeasurable hOpenU.measurableSet) fun x hx => ?_
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ screeningWeight hl μ z₀ (x 2) from (Real.exp_pos _).le)]
    have hInn := (abs_real_inner_le_norm (-comparisonBodyForce hl T x) (W x)).trans
      (mul_le_mul (hF_bd x (hSubU hx)) (hW_lin_bd x (hSubU hx)) (norm_nonneg _) (le_max_right _ _))
    calc
      screeningWeight hl μ z₀ (x 2) * ‖⟪-comparisonBodyForce hl T x, W x⟫_ℝ‖
          ≤ screeningWeight hl μ z₀ (x 2) * (Cf * ((Cw + |a|) * (1 + |x 2|))) :=
            mul_le_mul_of_nonneg_left hInn (Real.exp_pos _).le
      _ = (Cf * (Cw + |a|)) * (screeningWeight hl μ z₀ (x 2) * (1 + |x 2|)) := by ring
  have hInt3 : Integrable (fun q : ℝ × Real.Angle => screeningWeight hl μ z₀ q.1 *
      ⟪comparisonWallTraction hl T (wallPoint hl q.2 q.1), W (wallPoint hl q.2 q.1)⟫_ℝ)
      (globalWallMeasure hl) := by
    have hContW : Continuous (fun q : ℝ × Real.Angle =>
        screeningWeight hl μ z₀ q.1 *
          ⟪comparisonWallTraction hl T (wallPoint hl q.2 q.1), W (wallPoint hl q.2 q.1)⟫_ℝ) :=
      (hScrCont.comp continuous_fst).mul ((continuous_comparisonWallTraction hh hp' T |>.comp hWallCont).inner
        (hW1.continuousOn.comp_continuous hWallCont hWallMeas))
    have hIntLin := integrable_screeningWeight_linear (z₀ := z₀) hh.continuous hp' hmb_pos hHb_pos hB_band hμ
    refine ⟨hContW.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    unfold globalWallMeasure
    let ν_ax := volume.withDensity (fun z => ENNReal.ofReal (lateralAreaDensity hl z))
    have hBoundW : ∀ q : ℝ × Real.Angle,
        ‖screeningWeight hl μ z₀ q.1 *
          ⟪comparisonWallTraction hl T (wallPoint hl q.2 q.1), W (wallPoint hl q.2 q.1)⟫_ℝ‖ₑ ≤
        ENNReal.ofReal (Cg * (Cw + |a|) * (screeningWeight hl μ z₀ q.1 * (1 + |q.1|))) := fun q => by
      rw [Real.enorm_eq_ofReal_abs, ← Real.norm_eq_abs, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ screeningWeight hl μ z₀ q.1 from (Real.exp_pos _).le)]
      have hInn := (abs_real_inner_le_norm (comparisonWallTraction hl T (wallPoint hl q.2 q.1))
          (W (wallPoint hl q.2 q.1))).trans
        (mul_le_mul (hG_bd q) (by simpa only [hWallAx] using hW_lin_bd _ (hWallMeas q))
          (norm_nonneg _) (le_max_right _ _))
      exact ENNReal.ofReal_le_ofReal (by
        calc
          screeningWeight hl μ z₀ q.1 * ‖⟪_, _⟫_ℝ‖
              ≤ screeningWeight hl μ z₀ q.1 * (Cg * ((Cw + |a|) * (1 + |q.1|))) :=
                mul_le_mul_of_nonneg_left hInn (Real.exp_pos _).le
          _ = Cg * (Cw + |a|) * (screeningWeight hl μ z₀ q.1 * (1 + |q.1|)) := by ring)
    calc
      (∫⁻ q : ℝ × Real.Angle, ‖screeningWeight hl μ z₀ q.1 *
          ⟪comparisonWallTraction hl T (wallPoint hl q.2 q.1), W (wallPoint hl q.2 q.1)⟫_ℝ‖ₑ ∂(ν_ax.prod angleHaar))
          ≤ ∫⁻ q : ℝ × Real.Angle, ENNReal.ofReal (Cg * (Cw + |a|) *
              (screeningWeight hl μ z₀ q.1 * (1 + |q.1|))) ∂(ν_ax.prod angleHaar) :=
            lintegral_mono hBoundW
      _ = ∫⁻ z : ℝ, ∫⁻ _ : Real.Angle, ENNReal.ofReal (Cg * (Cw + |a|) *
              (screeningWeight hl μ z₀ z * (1 + |z|))) ∂angleHaar ∂ν_ax := by
            have hAEM : AEMeasurable (fun q : ℝ × Real.Angle =>
                ENNReal.ofReal (Cg * (Cw + |a|) * (screeningWeight hl μ z₀ q.1 * (1 + |q.1|))))
                (ν_ax.prod angleHaar) :=
              ((continuous_const.mul ((hScrCont.comp continuous_fst).mul
                (continuous_const.add (continuous_abs.comp continuous_fst)))).measurable.ennreal_ofReal).aemeasurable
            rw [lintegral_prod _ hAEM]
      _ = ∫⁻ z : ℝ, ENNReal.ofReal (Cg * (Cw + |a|) * (screeningWeight hl μ z₀ z * (1 + |z|))) ∂ν_ax := by
            refine lintegral_congr fun z => ?_
            rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ z : ℝ, ENNReal.ofReal (lateralAreaDensity hl z) *
            ENNReal.ofReal (Cg * (Cw + |a|) * (screeningWeight hl μ z₀ z * (1 + |z|))) := by
            have hMz : Measurable (fun z : ℝ =>
                ENNReal.ofReal (Cg * (Cw + |a|) * (screeningWeight hl μ z₀ z * (1 + |z|)))) :=
              (continuous_const.mul (hScrCont.mul (continuous_const.add continuous_abs))).measurable.ennreal_ofReal
            dsimp only [ν_ax]
            rw [lintegral_withDensity_eq_lintegral_mul _ hDensCont.measurable.ennreal_ofReal hMz]
            rfl
      _ ≤ ∫⁻ z : ℝ, ENNReal.ofReal (Cdens * (Cg * (Cw + |a|)) * (screeningWeight hl μ z₀ z * (1 + |z|))) := by
            refine lintegral_mono fun z => ?_
            have hLatNN : 0 ≤ lateralAreaDensity hl z := by
              unfold lateralAreaDensity
              exact mul_nonneg (mul_nonneg (by positivity) (hp' z).le) (Real.sqrt_nonneg _)
            have hTailNN : 0 ≤ Cg * (Cw + |a|) * (screeningWeight hl μ z₀ z * (1 + |z|)) :=
              mul_nonneg (mul_nonneg (le_max_right _ _) (by positivity))
                (mul_nonneg (Real.exp_pos _).le (by positivity))
            rw [← ENNReal.ofReal_mul hLatNN]
            exact ENNReal.ofReal_le_ofReal (by
              calc
                lateralAreaDensity hl z * (Cg * (Cw + |a|) * (screeningWeight hl μ z₀ z * (1 + |z|)))
                    ≤ Cdens * (Cg * (Cw + |a|) * (screeningWeight hl μ z₀ z * (1 + |z|))) :=
                      mul_le_mul_of_nonneg_right (hDens_bd z) hTailNN
                _ = Cdens * (Cg * (Cw + |a|)) * (screeningWeight hl μ z₀ z * (1 + |z|)) := by ring)
      _ < ⊤ := by
            have hFin := (hIntLin.const_mul (Cdens * (Cg * (Cw + |a|)))).hasFiniteIntegral
            rw [HasFiniteIntegral] at hFin
            refine lt_of_eq_of_lt (lintegral_congr fun z => ?_) hFin
            have hNN : 0 ≤ Cdens * (Cg * (Cw + |a|)) * (screeningWeight hl μ z₀ z * (1 + |z|)) :=
              mul_nonneg (mul_nonneg (le_max_right _ _) (mul_nonneg (le_max_right _ _) (by positivity)))
                (mul_nonneg (Real.exp_pos _).le (by positivity))
            rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hNN]
  have hInt4 : IntegrableOn (fun x => deriv (screeningWeight hl μ z₀) (x 2) *
      ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ) (liftedTube h) := by
    have hAE_ne : ∀ᵐ x ∂(volume.restrict (liftedTube h)), x 2 ≠ z₀ :=
      ae_restrict_of_ae (ae_axial_ne z₀)
    have hMeas4 : AEStronglyMeasurable (fun x => deriv (screeningWeight hl μ z₀) (x 2) *
        ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ) (volume.restrict (liftedTube h)) :=
      (((measurable_deriv (screeningWeight hl μ z₀)).comp
        (EuclideanSpace.proj 2).continuous.measurable).aestronglyMeasurable).mul
          ((hAxStressCont.inner (hW1.continuousOn.mono hSubU)).aestronglyMeasurable hOpenU.measurableSet)
    have hC4 : 0 ≤ (μ / m_b) * (Cs * (Cw + |a|)) :=
      mul_nonneg (div_pos hμ hmb_pos).le (mul_nonneg (le_max_right _ _) (by positivity))
    let F4_alt (x : Cartesian) : ℝ :=
      if x 2 ≠ z₀ then deriv (screeningWeight hl μ z₀) (x 2) *
        ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ else 0
    have hAE_eq4 : (fun x => deriv (screeningWeight hl μ z₀) (x 2) *
        ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ) =ᵐ[volume.restrict (liftedTube h)] F4_alt := by
      filter_upwards [hAE_ne] with x hx
      simp [F4_alt, hx]
    have hInt4_alt : IntegrableOn F4_alt (liftedTube h) := by
      refine integrableOn_liftedTube_of_screeningWeight (z₀ := z₀) hh.continuous hp hmb_pos hHb_pos hB_band hμ hC4
        (hMeas4.congr hAE_eq4) fun x hx => ?_
      dsimp only [F4_alt]
      split_ifs with hxz
      · rw [norm_mul]
        have hRate := abs_deriv_screeningWeight hh.continuous hp' hμ.le hxz
        have hDeriv_le : |deriv (screeningWeight hl μ z₀) (x 2)| ≤
            (μ / m_b) * screeningWeight hl μ z₀ (x 2) := by
          have hInv : (hl (x 2))⁻¹ ≤ m_b⁻¹ := inv_anti₀ hmb_pos (hm_min (x 2))
          have hEq : |deriv (screeningWeight hl μ z₀) (x 2)| =
              μ * (hl (x 2))⁻¹ * screeningWeight hl μ z₀ (x 2) := by
            have := congrArg (· * (hl (x 2))⁻¹) hRate
            field_simp [(hp' (x 2)).ne'] at this ⊢
            linarith
          rw [hEq]
          calc
            μ * (hl (x 2))⁻¹ * screeningWeight hl μ z₀ (x 2)
                ≤ μ * m_b⁻¹ * screeningWeight hl μ z₀ (x 2) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInv hμ.le) (Real.exp_pos _).le
            _ = (μ / m_b) * screeningWeight hl μ z₀ (x 2) := by ring
        have hS1 : ‖axialStressColumn Q (fun y => fderiv ℝ W y) x‖ ≤ Cs := by
          have hfd : fderiv ℝ W x = fderivWithin ℝ W (liftedClosedTube h) x := by
            rw [← fderivWithin_of_isOpen hOpenU hx,
              ← fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hx)
                (hW1.differentiableOn one_ne_zero _ (hSubU hx))]
          have hNorm1 : ‖(EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian)‖ = 1 := by
            rw [PiLp.norm_single]; norm_num
          rw [show axialStressColumn Q (fun y => fderiv ℝ W y) x =
            (stress 1 (Q x) (fderiv ℝ W x)) (EuclideanSpace.single 2 1) from rfl, hfd]
          exact ((stress 1 (Q x) (fderivWithin ℝ W (liftedClosedTube h) x)).le_opNorm _).trans
            (by rw [hNorm1, mul_one]; exact hS_bd x (hSubU hx))
        have hInn := (abs_real_inner_le_norm (axialStressColumn Q (fun y => fderiv ℝ W y) x) (W x)).trans
          (mul_le_mul hS1 (hW_lin_bd x (hSubU hx)) (norm_nonneg _) (le_max_right _ _))
        rw [Real.norm_eq_abs]
        calc
          |deriv (screeningWeight hl μ z₀) (x 2)| * ‖⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ‖
              ≤ ((μ / m_b) * screeningWeight hl μ z₀ (x 2)) * (Cs * ((Cw + |a|) * (1 + |x 2|))) :=
                mul_le_mul hDeriv_le hInn (norm_nonneg _) (mul_nonneg (div_pos hμ hmb_pos).le (Real.exp_pos _).le)
          _ = (μ / m_b) * (Cs * (Cw + |a|)) * (screeningWeight hl μ z₀ (x 2) * (1 + |x 2|)) := by ring
      · rw [norm_zero]
        exact mul_nonneg hC4 (mul_nonneg (Real.exp_pos _).le (by positivity))
    exact hInt4_alt.congr hAE_eq4.symm
  let B0 : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hB0_deriv_bd : ∃ Cχ > (0 : ℝ), ∀ t : ℝ, |deriv (B0 : ℝ → ℝ) t| ≤ Cχ := by
    have hContD : Continuous (deriv (B0 : ℝ → ℝ)) :=
      (B0.contDiff : ContDiff ℝ 1 (B0 : ℝ → ℝ)).continuous_deriv_one
    obtain ⟨C, hC⟩ := isCompact_closedBall (0 : ℝ) 2 |>.exists_bound_of_continuousOn hContD.continuousOn
    refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t => ?_⟩
    by_cases ht : t ∈ Metric.closedBall (0 : ℝ) 2
    · exact (hC t ht).trans (le_max_left _ _)
    · have hNotT : t ∉ tsupport (B0 : ℝ → ℝ) := by rw [B0.tsupport_eq]; exact ht
      have hEv : (B0 : ℝ → ℝ) =ᶠ[𝓝 t] 0 := by
        filter_upwards [(isClosed_tsupport (f := (B0 : ℝ → ℝ))).isOpen_compl.mem_nhds hNotT] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hd0 : deriv (B0 : ℝ → ℝ) t = 0 := by rw [hEv.deriv_eq]; exact congrFun (deriv_const' (0 : ℝ)) t
      rw [hd0, abs_zero]
      exact (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).le
  rcases hB0_deriv_bd with ⟨Cχ, hCχ_pos, hB0_deriv⟩
  let χ (n : ℕ) (z : ℝ) : ℝ := B0 (z / ((n : ℝ) + 1))
  let R_seq (n : ℕ) : ℝ := 2 * ((n : ℝ) + 1) + 1
  let ε_seq (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  let E_seq (n : ℕ) (z : ℝ) : ℝ :=
    Real.exp (-μ * Real.sqrt (naturalCoordinate hl z₀ z ^ 2 + ε_seq n ^ 2))
  let φ (n : ℕ) (z : ℝ) : ℝ := χ n z * E_seq n z
  have hNatCD : ContDiff ℝ 1 (naturalCoordinate hl z₀) :=
    contDiff_naturalCoordinate (hh.of_le (by norm_num)) hp' z₀
  have hφ_cd (n : ℕ) : ContDiff ℝ 1 (φ n) := by
    have hχ : ContDiff ℝ 1 (χ n) :=
      (B0.contDiff : ContDiff ℝ 1 (B0 : ℝ → ℝ)).comp (contDiff_id.div_const _)
    have hInnerPos (z : ℝ) : naturalCoordinate hl z₀ z ^ 2 + ε_seq n ^ 2 ≠ 0 := by
      have hε : 0 < ε_seq n := by dsimp [ε_seq]; positivity
      positivity
    have hSq : ContDiff ℝ 1 (fun z => Real.sqrt (naturalCoordinate hl z₀ z ^ 2 + ε_seq n ^ 2)) :=
      ((hNatCD.pow 2).add contDiff_const).sqrt hInnerPos
    exact hχ.mul (contDiff_const.mul hSq).exp
  have hφ_supp (n : ℕ) (z : ℝ) (hz : z ∉ Ioo (-R_seq n) (R_seq n)) :
      φ n z = 0 ∧ deriv (φ n) z = 0 := by
    have hOut : 2 * ((n : ℝ) + 1) < |z| := by
      have h1 : R_seq n ≤ |z| := by
        by_contra hlt
        rw [not_le, abs_lt] at hlt
        exact hz hlt
      dsimp [R_seq] at h1
      linarith
    have hEv : χ n =ᶠ[𝓝 z] 0 := by
      have hDiv : 2 < |z / ((n : ℝ) + 1)| := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        exact (lt_div_iff₀ (by positivity)).mpr (by linarith)
      have hNot : z / ((n : ℝ) + 1) ∉ Metric.closedBall (0 : ℝ) 2 := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; linarith
      have hOpenOut : IsOpen {t : ℝ | t / ((n : ℝ) + 1) ∉ Metric.closedBall (0 : ℝ) 2} :=
        Metric.isClosed_closedBall.isOpen_compl.preimage (continuous_id.div_const _)
      filter_upwards [hOpenOut.mem_nhds hNot] with t ht
      change (B0 (t / ((n : ℝ) + 1)) : ℝ) = 0
      refine image_eq_zero_of_notMem_tsupport ?_
      rw [B0.tsupport_eq]
      exact ht
    have hEvφ : φ n =ᶠ[𝓝 z] 0 := hEv.mono fun t ht => by simp [φ, ht]
    exact ⟨hEvφ.self_of_nhds, by rw [hEvφ.deriv_eq]; exact congrFun (deriv_const' (0 : ℝ)) z⟩
  have hφ_le (n : ℕ) (z : ℝ) : 0 ≤ φ n z ∧ φ n z ≤ screeningWeight hl μ z₀ z := by
    refine ⟨mul_nonneg B0.nonneg (Real.exp_pos _).le, ?_⟩
    have hE_le : E_seq n z ≤ screeningWeight hl μ z₀ z := by
      unfold E_seq screeningWeight naturalDistance
      rw [Real.exp_le_exp]
      have hSq : |naturalCoordinate hl z₀ z| ≤ Real.sqrt (naturalCoordinate hl z₀ z ^ 2 + ε_seq n ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      exact mul_le_mul_of_nonpos_left hSq (neg_nonpos.mpr hμ.le)
    calc
      χ n z * E_seq n z ≤ 1 * E_seq n z := mul_le_mul_of_nonneg_right B0.le_one (Real.exp_pos _).le
      _ ≤ screeningWeight hl μ z₀ z := by simpa using hE_le
  have hφ_deriv_le (n : ℕ) (z : ℝ) :
      |deriv (φ n) z| ≤ (Cχ + μ / m_b) * screeningWeight hl μ z₀ z := by
    have hχD : HasDerivAt (χ n) (((n : ℝ) + 1)⁻¹ * deriv (B0 : ℝ → ℝ) (z / ((n : ℝ) + 1))) z := by
      have hB := ((B0.contDiff : ContDiff ℝ 1 (B0 : ℝ → ℝ)).differentiable one_ne_zero
        (z / ((n : ℝ) + 1))).hasDerivAt
      have hDiv : HasDerivAt (fun t : ℝ => t / ((n : ℝ) + 1)) (((n : ℝ) + 1)⁻¹) z := by
        simpa using (hasDerivAt_id z).div_const ((n : ℝ) + 1)
      change HasDerivAt (fun t : ℝ => (B0 : ℝ → ℝ) (t / ((n : ℝ) + 1))) _ z
      exact (hB.comp z hDiv).congr_deriv (mul_comm _ _)
    let r_z := Real.sqrt (naturalCoordinate hl z₀ z ^ 2 + ε_seq n ^ 2)
    have hr_pos : 0 < r_z := Real.sqrt_pos.2 (by dsimp [ε_seq]; positivity)
    have hE_deriv : HasDerivAt (E_seq n)
        (-μ * (naturalCoordinate hl z₀ z / r_z * (hl z)⁻¹) * E_seq n z) z := by
      have hNat := hasDerivAt_naturalCoordinate hh.continuous hp' z₀ z
      have hSq : HasDerivAt (fun t => naturalCoordinate hl z₀ t ^ 2 + ε_seq n ^ 2)
          (2 * naturalCoordinate hl z₀ z * (hl z)⁻¹) z := by
        refine ((hNat.pow 2).add_const (ε_seq n ^ 2)).congr_deriv ?_
        dsimp [hl]; ring
      have hRt := hSq.sqrt (by positivity)
      have hMul := hRt.const_mul (-μ)
      refine hMul.exp.congr_deriv ?_
      change Real.exp (-μ * r_z) * (-μ * (2 * naturalCoordinate hl z₀ z * (hl z)⁻¹ / (2 * r_z))) = _
      have hEqE : Real.exp (-μ * r_z) = E_seq n z := rfl
      rw [hEqE]
      field_simp [hr_pos.ne']
    have hProd := hχD.mul hE_deriv
    change |deriv (χ n * E_seq n) z| ≤ (Cχ + μ / m_b) * screeningWeight hl μ z₀ z
    rw [hProd.deriv]
    have hB1 : |deriv (χ n) z| ≤ Cχ := by
      rw [hχD.deriv, abs_mul, abs_of_pos (by positivity : 0 < ((n : ℝ) + 1)⁻¹)]
      have hn1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      calc
        ((n : ℝ) + 1)⁻¹ * |deriv (B0 : ℝ → ℝ) (z / ((n : ℝ) + 1))|
            ≤ 1 * Cχ := mul_le_mul hn1 (hB0_deriv _) (abs_nonneg _) zero_le_one
        _ = Cχ := one_mul _
    have hRatio : |naturalCoordinate hl z₀ z / r_z| ≤ 1 := by
      rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have hE_bd : E_seq n z ≤ screeningWeight hl μ z₀ z := by
      unfold E_seq screeningWeight naturalDistance
      rw [Real.exp_le_exp]
      have hSq : |naturalCoordinate hl z₀ z| ≤ r_z := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      exact mul_le_mul_of_nonpos_left hSq (neg_nonpos.mpr hμ.le)
    have hED_bd : |-μ * (naturalCoordinate hl z₀ z / r_z * (hl z)⁻¹) * E_seq n z| ≤
        (μ / m_b) * screeningWeight hl μ z₀ z := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hμ.le, abs_mul,
        abs_of_pos (inv_pos.mpr (hp' z)), abs_of_pos (Real.exp_pos _)]
      have hInv : (hl z)⁻¹ ≤ m_b⁻¹ := inv_anti₀ hmb_pos (hm_min z)
      calc
        μ * (|naturalCoordinate hl z₀ z / r_z| * (hl z)⁻¹) * E_seq n z
            ≤ μ * (1 * m_b⁻¹) * screeningWeight hl μ z₀ z :=
              mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hRatio hInv (inv_nonneg.mpr (hp' z).le) zero_le_one) hμ.le)
                hE_bd (Real.exp_pos _).le (by positivity)
        _ = (μ / m_b) * screeningWeight hl μ z₀ z := by ring
    calc
      |(((n : ℝ) + 1)⁻¹ * deriv (B0 : ℝ → ℝ) (z / ((n : ℝ) + 1))) * E_seq n z +
          χ n z * (-μ * (naturalCoordinate hl z₀ z / r_z * (hl z)⁻¹) * E_seq n z)|
          ≤ |((n : ℝ) + 1)⁻¹ * deriv (B0 : ℝ → ℝ) (z / ((n : ℝ) + 1))| * |E_seq n z| +
              |χ n z| * |-μ * (naturalCoordinate hl z₀ z / r_z * (hl z)⁻¹) * E_seq n z| := by
            have := abs_add_le
              ((((n : ℝ) + 1)⁻¹ * deriv (B0 : ℝ → ℝ) (z / ((n : ℝ) + 1))) * E_seq n z)
              (χ n z * (-μ * (naturalCoordinate hl z₀ z / r_z * (hl z)⁻¹) * E_seq n z))
            simpa only [abs_mul] using this
      _ ≤ Cχ * screeningWeight hl μ z₀ z + 1 * ((μ / m_b) * screeningWeight hl μ z₀ z) := by
            refine add_le_add
              (mul_le_mul (by simpa only [hχD.deriv] using hB1)
                (by rw [abs_of_pos (Real.exp_pos _)]; exact hE_bd) (abs_nonneg _) hCχ_pos.le)
              (mul_le_mul (by rw [abs_of_nonneg B0.nonneg]; exact B0.le_one) hED_bd (abs_nonneg _) zero_le_one)
      _ = (Cχ + μ / m_b) * screeningWeight hl μ z₀ z := by ring
  have hφ_tend (z : ℝ) : Tendsto (fun n : ℕ => φ n z) atTop (𝓝 (screeningWeight hl μ z₀ z)) := by
    have hχ_tend : ∀ᶠ n : ℕ in atTop, χ n z = 1 := by
      refine Filter.eventually_atTop.2 ⟨Nat.ceil |z| + 1, fun n hn => ?_⟩
      have hn' : |z| < (n : ℝ) + 1 := by
        have hCeil : |z| ≤ (Nat.ceil |z| : ℝ) := Nat.le_ceil _
        have hLt : (Nat.ceil |z| : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : Nat.ceil |z| < n + 1)
        exact hCeil.trans_lt hLt
      have hMem : z / ((n : ℝ) + 1) ∈ Metric.closedBall (0 : ℝ) B0.rIn := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        exact (div_le_one (by positivity)).mpr hn'.le
      exact B0.one_of_mem_closedBall hMem
    have hε_tend : Tendsto (fun n : ℕ => ε_seq n) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hSqrt : Tendsto (fun n : ℕ => Real.sqrt (naturalCoordinate hl z₀ z ^ 2 + ε_seq n ^ 2)) atTop
        (𝓝 (naturalDistance hl z₀ z)) := by
      have h0 : Tendsto (fun n : ℕ => naturalCoordinate hl z₀ z ^ 2 + ε_seq n ^ 2) atTop
          (𝓝 (naturalCoordinate hl z₀ z ^ 2 + 0 ^ 2)) :=
        tendsto_const_nhds.add (hε_tend.pow 2)
      have h1 : Tendsto (fun n : ℕ => Real.sqrt (naturalCoordinate hl z₀ z ^ 2 + ε_seq n ^ 2))
          atTop (𝓝 (Real.sqrt (naturalCoordinate hl z₀ z ^ 2 + 0 ^ 2))) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp h0
      simpa only [zero_mul, add_zero, pow_two, Real.sqrt_mul_self_eq_abs,
        AppB.ScreenedWeight.naturalDistance_eq_abs_naturalCoordinate] using h1
    have hE_tend : Tendsto (E_seq · z) atTop (𝓝 (screeningWeight hl μ z₀ z)) :=
      Real.continuous_exp.continuousAt.tendsto.comp (hSqrt.const_mul (-μ))
    simpa only [one_mul] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).congr'
        (hχ_tend.mono fun n hn => hn.symm) |>.mul hE_tend)
  have hφ_deriv_tend {z : ℝ} (hz : z ≠ z₀) :
      Tendsto (fun n : ℕ => deriv (φ n) z) atTop (𝓝 (deriv (screeningWeight hl μ z₀) z)) := by
    have hMono : StrictMono (naturalCoordinate hl z₀) := strictMono_of_deriv_pos fun x => by
      rw [(hasDerivAt_naturalCoordinate hh.continuous hp' z₀ x).deriv]; exact inv_pos.mpr (hp' x)
    have hd_ne : naturalCoordinate hl z₀ z ≠ 0 := by
      have hZeroNat : (0 : ℝ) = naturalCoordinate hl z₀ z₀ := by simp [naturalCoordinate]
      rw [hZeroNat]
      exact fun hEq => hz (hMono.injective hEq)
    have hχ_const : ∀ᶠ n : ℕ in atTop, χ n z = 1 ∧ deriv (χ n) z = 0 := by
      refine Filter.eventually_atTop.2 ⟨Nat.ceil |z| + 2, fun n hn => ?_⟩
      have hn' : |z| + 1 < (n : ℝ) + 1 := by
        have h1 : |z| ≤ (Nat.ceil |z| : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil |z| : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast (by omega : Nat.ceil |z| + 1 < n + 1)
        linarith
      have hEv : χ n =ᶠ[𝓝 z] 1 := by
        have hOpen : IsOpen {t : ℝ | |t| < (n : ℝ) + 1} := isOpen_lt continuous_abs continuous_const
        have hzIn : z ∈ {t : ℝ | |t| < (n : ℝ) + 1} := (lt_add_one |z|).trans hn'
        filter_upwards [hOpen.mem_nhds hzIn] with t ht
        refine B0.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        exact (div_le_one (by positivity)).mpr ht.le
      exact ⟨hEv.self_of_nhds, by rw [hEv.deriv_eq]; exact congrFun (deriv_const' (1 : ℝ)) z⟩
    have hSign : Tendsto (fun n : ℕ => naturalCoordinate hl z₀ z /
        Real.sqrt (naturalCoordinate hl z₀ z ^ 2 + ε_seq n ^ 2)) atTop
        (𝓝 (if 0 < naturalCoordinate hl z₀ z then 1 else -1)) := by
      have hε_tend : Tendsto (fun n : ℕ => ε_seq n) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hSqrt : Tendsto (fun n : ℕ => Real.sqrt (naturalCoordinate hl z₀ z ^ 2 + ε_seq n ^ 2)) atTop
          (𝓝 |naturalCoordinate hl z₀ z|) := by
        have h0 : Tendsto (fun n : ℕ => Real.sqrt (naturalCoordinate hl z₀ z ^ 2 + ε_seq n ^ 2)) atTop
            (𝓝 (Real.sqrt (naturalCoordinate hl z₀ z ^ 2 + (0 : ℝ) ^ 2))) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp
            ((tendsto_const_nhds (x := naturalCoordinate hl z₀ z ^ 2)).add (hε_tend.pow 2))
        rwa [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs] at h0
      have hDiv := (tendsto_const_nhds (x := naturalCoordinate hl z₀ z)).div hSqrt (abs_ne_zero.mpr hd_ne)
      refine hDiv.trans_eq ?_
      split_ifs with hPosD
      · rw [abs_of_pos hPosD, div_self hd_ne]
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hPosD) hd_ne), div_neg, div_self hd_ne]
    have hDerivSW : deriv (screeningWeight hl μ z₀) z =
        -μ * ((if 0 < naturalCoordinate hl z₀ z then (1 : ℝ) else -1) * (hl z)⁻¹) *
          screeningWeight hl μ z₀ z := by
      have hNat := hasDerivAt_naturalCoordinate hh.continuous hp' z₀ z
      split_ifs with hPosD
      · have hEq : screeningWeight hl μ z₀ =ᶠ[𝓝 z] fun x => Real.exp (-μ * naturalCoordinate hl z₀ x) :=
          (hNat.continuousAt.eventually (lt_mem_nhds hPosD)).mono fun x hx => by
            rw [screeningWeight, AppB.ScreenedWeight.naturalDistance_eq_abs_naturalCoordinate, abs_of_pos hx]
        rw [hEq.deriv_eq, (hNat.const_mul (-μ)).exp.deriv, screeningWeight,
          AppB.ScreenedWeight.naturalDistance_eq_abs_naturalCoordinate, abs_of_pos hPosD]
        ring
      · have hNeg := lt_of_le_of_ne (not_lt.mp hPosD) hd_ne
        have hEq : screeningWeight hl μ z₀ =ᶠ[𝓝 z] fun x => Real.exp (μ * naturalCoordinate hl z₀ x) :=
          (hNat.continuousAt.eventually (gt_mem_nhds hNeg)).mono fun x hx => by
            rw [screeningWeight, AppB.ScreenedWeight.naturalDistance_eq_abs_naturalCoordinate,
              abs_of_neg hx, neg_mul_neg]
        rw [hEq.deriv_eq, (hNat.const_mul μ).exp.deriv, screeningWeight,
          AppB.ScreenedWeight.naturalDistance_eq_abs_naturalCoordinate, abs_of_neg hNeg, neg_mul_neg]
        ring
    have hE_tend : Tendsto (E_seq · z) atTop (𝓝 (screeningWeight hl μ z₀ z)) := by
      have hε_tend : Tendsto (fun n : ℕ => ε_seq n) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hSqrt : Tendsto (fun n : ℕ => Real.sqrt (naturalCoordinate hl z₀ z ^ 2 + ε_seq n ^ 2)) atTop
          (𝓝 (naturalDistance hl z₀ z)) := by
        have h0 : Tendsto (fun n : ℕ => Real.sqrt (naturalCoordinate hl z₀ z ^ 2 + ε_seq n ^ 2)) atTop
            (𝓝 (Real.sqrt (naturalCoordinate hl z₀ z ^ 2 + (0 : ℝ) ^ 2))) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp
            ((tendsto_const_nhds (x := naturalCoordinate hl z₀ z ^ 2)).add (hε_tend.pow 2))
        rwa [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs,
          ← AppB.ScreenedWeight.naturalDistance_eq_abs_naturalCoordinate] at h0
      exact Real.continuous_exp.continuousAt.tendsto.comp (hSqrt.const_mul (-μ))
    have hDerivForm (n : ℕ) : deriv (φ n) z =
        deriv (χ n) z * E_seq n z +
          χ n z * (-μ * (naturalCoordinate hl z₀ z /
            Real.sqrt (naturalCoordinate hl z₀ z ^ 2 + ε_seq n ^ 2) * (hl z)⁻¹) * E_seq n z) := by
      have hχDiff : DifferentiableAt ℝ (χ n) z :=
        ((B0.contDiff : ContDiff ℝ 1 (B0 : ℝ → ℝ)).comp
          (contDiff_id.div_const ((n : ℝ) + 1))).differentiable one_ne_zero z
      have hNat := hasDerivAt_naturalCoordinate hh.continuous hp' z₀ z
      have hr_pos : 0 < Real.sqrt (naturalCoordinate hl z₀ z ^ 2 + ε_seq n ^ 2) :=
        Real.sqrt_pos.2 (by dsimp [ε_seq]; positivity)
      have hSq : HasDerivAt (fun t => naturalCoordinate hl z₀ t ^ 2 + ε_seq n ^ 2)
          (2 * naturalCoordinate hl z₀ z * (hl z)⁻¹) z := by
        refine ((hNat.pow 2).add_const (ε_seq n ^ 2)).congr_deriv ?_; dsimp [hl]; ring
      have hE_d : HasDerivAt (E_seq n)
          (-μ * (naturalCoordinate hl z₀ z /
            Real.sqrt (naturalCoordinate hl z₀ z ^ 2 + ε_seq n ^ 2) * (hl z)⁻¹) * E_seq n z) z := by
        refine (hSq.sqrt (by positivity)).const_mul (-μ) |>.exp.congr_deriv ?_
        change Real.exp (-μ * Real.sqrt (naturalCoordinate hl z₀ z ^ 2 + ε_seq n ^ 2)) *
            (-μ * (2 * naturalCoordinate hl z₀ z * (hl z)⁻¹ /
              (2 * Real.sqrt (naturalCoordinate hl z₀ z ^ 2 + ε_seq n ^ 2)))) = _
        have hEqE : Real.exp (-μ * Real.sqrt (naturalCoordinate hl z₀ z ^ 2 + ε_seq n ^ 2)) =
            E_seq n z := rfl
        rw [hEqE]
        field_simp [hr_pos.ne']
      exact (hχDiff.hasDerivAt.mul hE_d).deriv
    rw [hDerivSW]
    have hT :=
      (((tendsto_const_nhds (x := (0 : ℝ))).congr' (hχ_const.mono fun n hn => hn.2.symm)).mul hE_tend).add
        (((tendsto_const_nhds (x := (1 : ℝ))).congr' (hχ_const.mono fun n hn => hn.1.symm)).mul
          (((hSign.mul (tendsto_const_nhds (x := (hl z)⁻¹))).const_mul (-μ)).mul hE_tend))
    have hSimp := hT.congr' (Eventually.of_forall fun n => (hDerivForm n).symm)
    simpa only [zero_mul, one_mul, zero_add] using hSimp
  have hStep_n (n : ℕ) :
      2 * (∫ x in liftedTube h, φ n (x 2) * strainDensity (fderiv ℝ W x)) =
        (∫ x in liftedTube h, φ n (x 2) * ⟪-comparisonBodyForce hl T x, W x⟫_ℝ) -
        (∫ q : ℝ × Real.Angle, φ n q.1 *
          ⟪comparisonWallTraction hl T (wallPoint hl q.2 q.1), W (wallPoint hl q.2 q.1)⟫_ℝ
            ∂globalWallMeasure hl) -
        (∫ x in liftedTube h, deriv (φ n) (x 2) *
          ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ) := by
    let v_n : Cartesian → Cartesian := screenedTest (φ n) 0 W
    have hv_eq (x : Cartesian) : v_n x = φ n (x 2) • W x := by
      simp [v_n, screenedTest, comovingField_eq]
    have hv_cd : ContDiffOn ℝ 1 v_n (liftedClosedTube h) := by
      have hv_fun : v_n = fun x => φ n (x 2) • W x := funext hv_eq
      rw [hv_fun]
      exact (((hφ_cd n).comp (EuclideanSpace.proj 2 : Cartesian →L[ℝ] ℝ).contDiff).contDiffOn).smul hW1
    have hv_supp : ∀ x ∈ liftedClosedTube h, x 2 ∉ Ioo (-R_seq n) (R_seq n) → v_n x = 0 := by
      intro x _ hx
      simp [hv_eq x, (hφ_supp n (x 2) hx).1]
    have hWeak := comparisonDiffWeakCompact hh hp hs (by dsimp [R_seq]; linarith) hv_cd hv_supp
    have hPair_n (x : Cartesian) (hx : x ∈ rampSlab hl (Ioo (-R_seq n) (R_seq n))) :
        frobeniusPairing (stress 1 (Q x) (fderiv ℝ W x)) (fderiv ℝ v_n x) =
          2 * (φ n (x 2) * strainDensity (fderiv ℝ W x)) +
            deriv (φ n) (x 2) * ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ := by
      have hxTube : x ∈ liftedTube h := by rw [mem_liftedTube_iff hp]; exact hx.2
      have hd1 : DifferentiableAt ℝ (liftField L u) x :=
        ((hs.velocityInterior.of_le (by norm_num)).contDiffAt (hOpenU.mem_nhds hxTube)).differentiableAt one_ne_zero
      have hd2 : DifferentiableAt ℝ (comparisonVelocity hl T) x := hv2_comp.differentiable (by decide) x
      have hWDiff : HasFDerivAt W (fderiv ℝ W x) x := (hd1.sub hd2).hasFDerivAt
      have hDv := hasFDerivAt_screenedTest (a := 0) (((hφ_cd n).differentiable one_ne_zero (x 2))) hWDiff
      rw [hDv.fderiv]
      have hDivW : divergenceOf (fderiv ℝ W x) = 0 := by
        rw [show fderiv ℝ W x = fderiv ℝ (liftField L u) x - fderiv ℝ (comparisonVelocity hl T) x from
          fderiv_sub hd1 hd2]
        have hdiv1 : divergenceOf (fderiv ℝ (liftField L u) x) = 0 := by
          have hIncomp := hs.incompressible x hxTube
          rwa [fderivWithin_of_isOpen hOpenU hxTube] at hIncomp
        have hdiv2 : divergenceOf (fderiv ℝ (comparisonVelocity hl T) x) = 0 :=
          divergenceOf_comparisonVelocity isOpen_univ (hh.of_le (by norm_num)) hh.contDiffOn hp' T (mem_univ _)
        have hdivSub (A B : Cartesian →L[ℝ] Cartesian) :
            divergenceOf (A - B) = divergenceOf A - divergenceOf B := by
          unfold divergenceOf; simp [Finset.sum_sub_distrib]
        rw [hdivSub, hdiv1, hdiv2, sub_zero]
      have hPair := stress_pairing_screenedTestGradient (φ n) 0 W Q (fun y => fderiv ℝ W y) x hDivW
      simp only [zero_mul, sub_zero, comovingField_eq, zero_smul] at hPair
      exact hPair
    have hSlab : rampSlab hl (Ioo (-R_seq n) (R_seq n)) ⊆ liftedTube h := fun x hx => by
      rw [mem_liftedTube_iff hp]; exact hx.2
    have hMeasSlab : MeasurableSet (rampSlab hl (Ioo (-R_seq n) (R_seq n))) :=
      measurableSet_rampSlab hh.continuous.measurable measurableSet_Ioo
    have hExtBulk : ∀ {G : Cartesian → ℝ} (_hGInt : IntegrableOn G (liftedTube h))
        (hGSupp : ∀ x ∈ liftedTube h, x 2 ∉ Ioo (-R_seq n) (R_seq n) → G x = 0),
        (∫ x in rampSlab hl (Ioo (-R_seq n) (R_seq n)), G x) = ∫ x in liftedTube h, G x := by
      intro G _hGInt hGSupp
      rw [← integral_indicator hMeasSlab, ← integral_indicator hOpenU.measurableSet]
      congr 1; ext x
      by_cases hx : x ∈ liftedTube h
      · by_cases h2 : x 2 ∈ Ioo (-R_seq n) (R_seq n)
        · have hxs : x ∈ rampSlab hl (Ioo (-R_seq n) (R_seq n)) :=
            ⟨h2, (mem_liftedTube_iff hp).mp hx⟩
          rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hx]
        · have hxs : x ∉ rampSlab hl (Ioo (-R_seq n) (R_seq n)) := fun h => h2 h.1
          rw [Set.indicator_of_notMem hxs, Set.indicator_of_mem hx, hGSupp x hx h2]
      · have hxs : x ∉ rampSlab hl (Ioo (-R_seq n) (R_seq n)) := fun h => hx (hSlab h)
        rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hx]
    have hDom2_int : IntegrableOn (fun x => Cf * (Cw + |a|) *
        (screeningWeight hl μ z₀ (x 2) * (1 + |x 2|))) (liftedTube h) :=
      integrableOn_liftedTube_of_screeningWeight (z₀ := z₀) (C_F := Cf * (Cw + |a|))
        hh.continuous hp hmb_pos hHb_pos hB_band hμ
        (mul_nonneg (le_max_right _ _) (by positivity))
        ((continuous_const.mul ((hScrCont.comp (EuclideanSpace.proj 2).continuous).mul
          (continuous_const.add (continuous_abs.comp (EuclideanSpace.proj 2).continuous)))).continuousOn.aestronglyMeasurable
          hOpenU.measurableSet)
        fun x _ => le_of_eq (Real.norm_of_nonneg (show 0 ≤ Cf * (Cw + |a|) *
          (screeningWeight hl μ z₀ (x 2) * (1 + |x 2|)) from
          mul_nonneg (mul_nonneg (le_max_right _ _) (by positivity))
            (mul_nonneg (Real.exp_pos _).le (by positivity))))
    have hDom4_int : IntegrableOn (fun x => (Cχ + μ / m_b) * (Cs * (Cw + |a|)) *
        (screeningWeight hl μ z₀ (x 2) * (1 + |x 2|))) (liftedTube h) :=
      integrableOn_liftedTube_of_screeningWeight (z₀ := z₀) (C_F := (Cχ + μ / m_b) * (Cs * (Cw + |a|)))
        hh.continuous hp hmb_pos hHb_pos hB_band hμ
        (mul_nonneg (by positivity) (mul_nonneg (le_max_right _ _) (by positivity)))
        ((continuous_const.mul ((hScrCont.comp (EuclideanSpace.proj 2).continuous).mul
          (continuous_const.add (continuous_abs.comp (EuclideanSpace.proj 2).continuous)))).continuousOn.aestronglyMeasurable
          hOpenU.measurableSet)
        fun x _ => le_of_eq (Real.norm_of_nonneg (show 0 ≤ (Cχ + μ / m_b) * (Cs * (Cw + |a|)) *
          (screeningWeight hl μ z₀ (x 2) * (1 + |x 2|)) from
          mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (le_max_right _ _) (by positivity)))
            (mul_nonneg (Real.exp_pos _).le (by positivity))))
    have hInt1_n : IntegrableOn (fun x => φ n (x 2) * strainDensity (fderiv ℝ W x)) (liftedTube h) :=
      hInt1.mono'
        (((hφ_cd n).continuous.comp (EuclideanSpace.proj 2).continuous).continuousOn.mul
          hStrainCont |>.aestronglyMeasurable hOpenU.measurableSet)
        (Eventually.of_forall fun x => by
          rw [norm_mul, Real.norm_of_nonneg (hφ_le n (x 2)).1,
            Real.norm_of_nonneg (AppC.Lemma02Stress.strainDensity_nonneg _)]
          exact mul_le_mul_of_nonneg_right (hφ_le n (x 2)).2 (AppC.Lemma02Stress.strainDensity_nonneg _))
    have hInt2_n : IntegrableOn (fun x => φ n (x 2) * ⟪-comparisonBodyForce hl T x, W x⟫_ℝ) (liftedTube h) :=
      hDom2_int.mono'
        ((((hφ_cd n).continuous.comp (EuclideanSpace.proj 2).continuous).continuousOn.mul
          (hMomCont.continuousOn.inner (hW1.continuousOn.mono hSubU))).aestronglyMeasurable hOpenU.measurableSet)
        (ae_restrict_of_forall_mem hOpenU.measurableSet fun x hx => by
          rw [norm_mul, Real.norm_of_nonneg (hφ_le n (x 2)).1]
          have hInn := (abs_real_inner_le_norm (-comparisonBodyForce hl T x) (W x)).trans
            (mul_le_mul (hF_bd x (hSubU hx)) (hW_lin_bd x (hSubU hx)) (norm_nonneg _) (le_max_right _ _))
          calc
            φ n (x 2) * ‖⟪-comparisonBodyForce hl T x, W x⟫_ℝ‖
                ≤ screeningWeight hl μ z₀ (x 2) * (Cf * ((Cw + |a|) * (1 + |x 2|))) :=
                  mul_le_mul (hφ_le n (x 2)).2 hInn (norm_nonneg _) (Real.exp_pos _).le
            _ = Cf * (Cw + |a|) * (screeningWeight hl μ z₀ (x 2) * (1 + |x 2|)) := by ring)
    have hInt4_n : IntegrableOn (fun x => deriv (φ n) (x 2) *
        ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ) (liftedTube h) :=
      hDom4_int.mono'
        ((((((hφ_cd n).continuous_deriv_one).comp (EuclideanSpace.proj 2).continuous).continuousOn).mul
          (hAxStressCont.inner (hW1.continuousOn.mono hSubU))).aestronglyMeasurable hOpenU.measurableSet)
        (ae_restrict_of_forall_mem hOpenU.measurableSet fun x hx => by
          rw [norm_mul, Real.norm_eq_abs]
          have hS1 : ‖axialStressColumn Q (fun y => fderiv ℝ W y) x‖ ≤ Cs := by
            have hfd : fderiv ℝ W x = fderivWithin ℝ W (liftedClosedTube h) x := by
              rw [← fderivWithin_of_isOpen hOpenU hx,
                ← fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hx)
                  (hW1.differentiableOn one_ne_zero _ (hSubU hx))]
            have hNorm1 : ‖(EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian)‖ = 1 := by
              rw [PiLp.norm_single]; norm_num
            rw [show axialStressColumn Q (fun y => fderiv ℝ W y) x =
              (stress 1 (Q x) (fderiv ℝ W x)) (EuclideanSpace.single 2 1) from rfl, hfd]
            exact ((stress 1 (Q x) (fderivWithin ℝ W (liftedClosedTube h) x)).le_opNorm _).trans
              (by rw [hNorm1, mul_one]; exact hS_bd x (hSubU hx))
          have hInn := (abs_real_inner_le_norm (axialStressColumn Q (fun y => fderiv ℝ W y) x) (W x)).trans
            (mul_le_mul hS1 (hW_lin_bd x (hSubU hx)) (norm_nonneg _) (le_max_right _ _))
          calc
            |deriv (φ n) (x 2)| * ‖⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ‖
                ≤ ((Cχ + μ / m_b) * screeningWeight hl μ z₀ (x 2)) * (Cs * ((Cw + |a|) * (1 + |x 2|))) :=
                  mul_le_mul (hφ_deriv_le n (x 2)) hInn (norm_nonneg _) (mul_nonneg (by positivity) (Real.exp_pos _).le)
            _ = (Cχ + μ / m_b) * (Cs * (Cw + |a|)) * (screeningWeight hl μ z₀ (x 2) * (1 + |x 2|)) := by ring)
    have hExt1 : (∫ x in rampSlab hl (Ioo (-R_seq n) (R_seq n)),
        φ n (x 2) * strainDensity (fderiv ℝ W x)) =
        ∫ x in liftedTube h, φ n (x 2) * strainDensity (fderiv ℝ W x) :=
      hExtBulk hInt1_n fun x _ hx => by simp [(hφ_supp n (x 2) hx).1]
    have hExt2 : (∫ x in rampSlab hl (Ioo (-R_seq n) (R_seq n)),
        φ n (x 2) * ⟪-comparisonBodyForce hl T x, W x⟫_ℝ) =
        ∫ x in liftedTube h, φ n (x 2) * ⟪-comparisonBodyForce hl T x, W x⟫_ℝ :=
      hExtBulk hInt2_n fun x _ hx => by simp [(hφ_supp n (x 2) hx).1]
    have hExt4 : (∫ x in rampSlab hl (Ioo (-R_seq n) (R_seq n)),
        deriv (φ n) (x 2) * ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ) =
        ∫ x in liftedTube h, deriv (φ n) (x 2) *
          ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ :=
      hExtBulk hInt4_n fun x _ hx => by simp [(hφ_supp n (x 2) hx).2]
    have hExt3 : (∫ q in Ioo (-R_seq n) (R_seq n) ×ˢ univ,
        φ n q.1 * ⟪comparisonWallTraction hl T (wallPoint hl q.2 q.1),
          W (wallPoint hl q.2 q.1)⟫_ℝ ∂globalWallMeasure hl) =
        ∫ q : ℝ × Real.Angle, φ n q.1 *
          ⟪comparisonWallTraction hl T (wallPoint hl q.2 q.1),
            W (wallPoint hl q.2 q.1)⟫_ℝ ∂globalWallMeasure hl := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_
      have hq1 : q.1 ∉ Ioo (-R_seq n) (R_seq n) := fun hmem => hq ⟨hmem, trivial⟩
      simp [(hφ_supp n q.1 hq1).1]
    have hLHS_n :
        (∫ x in rampSlab hl (Ioo (-R_seq n) (R_seq n)),
          frobeniusPairing (stress 1 (Q x) (fderiv ℝ W x)) (fderiv ℝ v_n x)) =
          2 * (∫ x in liftedTube h, φ n (x 2) * strainDensity (fderiv ℝ W x)) +
            ∫ x in liftedTube h, deriv (φ n) (x 2) *
              ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ := by
      rw [setIntegral_congr_fun hMeasSlab hPair_n,
        integral_add ((hInt1_n.mono_set hSlab).const_mul 2) (hInt4_n.mono_set hSlab),
        integral_const_mul, hExt1, hExt4]
    have hBulk_n :
        (∫ x in rampSlab hl (Ioo (-R_seq n) (R_seq n)),
          ⟪-comparisonBodyForce hl T x, v_n x⟫_ℝ) =
          ∫ x in liftedTube h, φ n (x 2) * ⟪-comparisonBodyForce hl T x, W x⟫_ℝ := by
      have hEqFun : ∀ x, ⟪-comparisonBodyForce hl T x, v_n x⟫_ℝ =
          φ n (x 2) * ⟪-comparisonBodyForce hl T x, W x⟫_ℝ := fun x => by
        simp [hv_eq x, real_inner_smul_right]
      simp_rw [hEqFun]
      exact hExt2
    have hWall_n :
        (∫ q in Ioo (-R_seq n) (R_seq n) ×ˢ univ,
          ⟪-comparisonWallTraction hl T (wallPoint hl q.2 q.1),
            v_n (wallPoint hl q.2 q.1)⟫_ℝ ∂globalWallMeasure hl) =
          -(∫ q : ℝ × Real.Angle, φ n q.1 *
            ⟪comparisonWallTraction hl T (wallPoint hl q.2 q.1),
              W (wallPoint hl q.2 q.1)⟫_ℝ ∂globalWallMeasure hl) := by
      have hEqFun : ∀ q : ℝ × Real.Angle,
          ⟪-comparisonWallTraction hl T (wallPoint hl q.2 q.1), v_n (wallPoint hl q.2 q.1)⟫_ℝ =
            -(φ n q.1 * ⟪comparisonWallTraction hl T (wallPoint hl q.2 q.1),
              W (wallPoint hl q.2 q.1)⟫_ℝ) := fun q => by
        simp [hv_eq _, hWallAx q, inner_neg_left, real_inner_smul_right]
      simp_rw [hEqFun, integral_neg, hExt3]
    dsimp only at hWeak
    rw [hLHS_n, hBulk_n, hWall_n] at hWeak
    linarith
  have hDom2_int : IntegrableOn (fun x => Cf * (Cw + |a|) *
      (screeningWeight hl μ z₀ (x 2) * (1 + |x 2|))) (liftedTube h) :=
    integrableOn_liftedTube_of_screeningWeight (z₀ := z₀) (C_F := Cf * (Cw + |a|))
      hh.continuous hp hmb_pos hHb_pos hB_band hμ
      (mul_nonneg (le_max_right _ _) (by positivity))
      ((continuous_const.mul ((hScrCont.comp (EuclideanSpace.proj 2).continuous).mul
        (continuous_const.add (continuous_abs.comp (EuclideanSpace.proj 2).continuous)))).continuousOn.aestronglyMeasurable
        hOpenU.measurableSet)
      fun x _ => le_of_eq (Real.norm_of_nonneg (show 0 ≤ Cf * (Cw + |a|) *
        (screeningWeight hl μ z₀ (x 2) * (1 + |x 2|)) from
        mul_nonneg (mul_nonneg (le_max_right _ _) (by positivity))
          (mul_nonneg (Real.exp_pos _).le (by positivity))))
  have hDom4_int : IntegrableOn (fun x => (Cχ + μ / m_b) * (Cs * (Cw + |a|)) *
      (screeningWeight hl μ z₀ (x 2) * (1 + |x 2|))) (liftedTube h) :=
    integrableOn_liftedTube_of_screeningWeight (z₀ := z₀) (C_F := (Cχ + μ / m_b) * (Cs * (Cw + |a|)))
      hh.continuous hp hmb_pos hHb_pos hB_band hμ
      (mul_nonneg (by positivity) (mul_nonneg (le_max_right _ _) (by positivity)))
      ((continuous_const.mul ((hScrCont.comp (EuclideanSpace.proj 2).continuous).mul
        (continuous_const.add (continuous_abs.comp (EuclideanSpace.proj 2).continuous)))).continuousOn.aestronglyMeasurable
        hOpenU.measurableSet)
      fun x _ => le_of_eq (Real.norm_of_nonneg (show 0 ≤ (Cχ + μ / m_b) * (Cs * (Cw + |a|)) *
        (screeningWeight hl μ z₀ (x 2) * (1 + |x 2|)) from
        mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (le_max_right _ _) (by positivity)))
          (mul_nonneg (Real.exp_pos _).le (by positivity))))
  have hLim1 : Tendsto (fun n : ℕ => 2 * (∫ x in liftedTube h, φ n (x 2) * strainDensity (fderiv ℝ W x)))
      atTop (𝓝 (2 * (∫ x in liftedTube h, screeningWeight hl μ z₀ (x 2) * strainDensity (fderiv ℝ W x)))) := by
    refine tendsto_const_nhds.mul ?_
    refine tendsto_integral_of_dominated_convergence
      (fun x => screeningWeight hl μ z₀ (x 2) * strainDensity (fderiv ℝ W x)) ?_ hInt1 ?_ ?_
    · intro n
      exact (((hφ_cd n).continuous.comp (EuclideanSpace.proj 2).continuous).continuousOn.mul
        hStrainCont).aestronglyMeasurable hOpenU.measurableSet
    · intro n
      filter_upwards with x
      rw [norm_mul, Real.norm_of_nonneg (hφ_le n (x 2)).1,
        Real.norm_of_nonneg (AppC.Lemma02Stress.strainDensity_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hφ_le n (x 2)).2 (AppC.Lemma02Stress.strainDensity_nonneg _)
    · filter_upwards with x
      exact (hφ_tend (x 2)).mul tendsto_const_nhds
  have hLim2 : Tendsto (fun n : ℕ => ∫ x in liftedTube h, φ n (x 2) * ⟪-comparisonBodyForce hl T x, W x⟫_ℝ)
      atTop (𝓝 (∫ x in liftedTube h, screeningWeight hl μ z₀ (x 2) * ⟪-comparisonBodyForce hl T x, W x⟫_ℝ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => Cf * (Cw + |a|) * (screeningWeight hl μ z₀ (x 2) * (1 + |x 2|))) ?_ hDom2_int ?_ ?_
    · intro n
      exact (((hφ_cd n).continuous.comp (EuclideanSpace.proj 2).continuous).continuousOn.mul
        (hMomCont.continuousOn.inner (hW1.continuousOn.mono hSubU))).aestronglyMeasurable hOpenU.measurableSet
    · intro n
      filter_upwards [ae_restrict_mem hOpenU.measurableSet] with x hx
      rw [norm_mul, Real.norm_of_nonneg (hφ_le n (x 2)).1]
      have hInn := (abs_real_inner_le_norm (-comparisonBodyForce hl T x) (W x)).trans
        (mul_le_mul (hF_bd x (hSubU hx)) (hW_lin_bd x (hSubU hx)) (norm_nonneg _) (le_max_right _ _))
      calc
        φ n (x 2) * ‖⟪-comparisonBodyForce hl T x, W x⟫_ℝ‖
            ≤ screeningWeight hl μ z₀ (x 2) * (Cf * ((Cw + |a|) * (1 + |x 2|))) :=
              mul_le_mul (hφ_le n (x 2)).2 hInn (norm_nonneg _) (Real.exp_pos _).le
        _ = Cf * (Cw + |a|) * (screeningWeight hl μ z₀ (x 2) * (1 + |x 2|)) := by ring
    · filter_upwards with x
      exact (hφ_tend (x 2)).mul tendsto_const_nhds
  have hLim3 : Tendsto (fun n : ℕ => ∫ q : ℝ × Real.Angle, φ n q.1 *
      ⟪comparisonWallTraction hl T (wallPoint hl q.2 q.1), W (wallPoint hl q.2 q.1)⟫_ℝ ∂globalWallMeasure hl)
      atTop (𝓝 (∫ q : ℝ × Real.Angle, screeningWeight hl μ z₀ q.1 *
        ⟪comparisonWallTraction hl T (wallPoint hl q.2 q.1), W (wallPoint hl q.2 q.1)⟫_ℝ ∂globalWallMeasure hl)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun q => screeningWeight hl μ z₀ q.1 *
        ‖⟪comparisonWallTraction hl T (wallPoint hl q.2 q.1), W (wallPoint hl q.2 q.1)⟫_ℝ‖) ?_ ?_ ?_ ?_
    · intro n
      exact (((hφ_cd n).continuous.comp continuous_fst).mul
        ((continuous_comparisonWallTraction hh hp' T |>.comp hWallCont).inner
          (hW1.continuousOn.comp_continuous hWallCont hWallMeas))).aestronglyMeasurable
    · exact hInt3.norm.congr (Eventually.of_forall fun q => by
        dsimp only
        rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ screeningWeight hl μ z₀ q.1 from (Real.exp_pos _).le)])
    · intro n
      filter_upwards with q
      rw [norm_mul, Real.norm_of_nonneg (hφ_le n q.1).1]
      exact mul_le_mul_of_nonneg_right (hφ_le n q.1).2 (norm_nonneg _)
    · filter_upwards with q
      exact (hφ_tend q.1).mul tendsto_const_nhds
  have hLim4 : Tendsto (fun n : ℕ => ∫ x in liftedTube h, deriv (φ n) (x 2) *
      ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ)
      atTop (𝓝 (∫ x in liftedTube h, deriv (screeningWeight hl μ z₀) (x 2) *
        ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => (Cχ + μ / m_b) * (Cs * (Cw + |a|)) * (screeningWeight hl μ z₀ (x 2) * (1 + |x 2|)))
      ?_ hDom4_int ?_ ?_
    · intro n
      exact (((((hφ_cd n).continuous_deriv_one).comp (EuclideanSpace.proj 2).continuous).continuousOn).mul
        (hAxStressCont.inner (hW1.continuousOn.mono hSubU))).aestronglyMeasurable hOpenU.measurableSet
    · intro n
      filter_upwards [ae_restrict_mem hOpenU.measurableSet] with x hx
      rw [norm_mul, Real.norm_eq_abs]
      have hS1 : ‖axialStressColumn Q (fun y => fderiv ℝ W y) x‖ ≤ Cs := by
        have hfd : fderiv ℝ W x = fderivWithin ℝ W (liftedClosedTube h) x := by
          rw [← fderivWithin_of_isOpen hOpenU hx,
            ← fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hx)
              (hW1.differentiableOn one_ne_zero _ (hSubU hx))]
        have hNorm1 : ‖(EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian)‖ = 1 := by
          rw [PiLp.norm_single]; norm_num
        rw [show axialStressColumn Q (fun y => fderiv ℝ W y) x =
          (stress 1 (Q x) (fderiv ℝ W x)) (EuclideanSpace.single 2 1) from rfl, hfd]
        exact ((stress 1 (Q x) (fderivWithin ℝ W (liftedClosedTube h) x)).le_opNorm _).trans
          (by rw [hNorm1, mul_one]; exact hS_bd x (hSubU hx))
      have hInn := (abs_real_inner_le_norm (axialStressColumn Q (fun y => fderiv ℝ W y) x) (W x)).trans
        (mul_le_mul hS1 (hW_lin_bd x (hSubU hx)) (norm_nonneg _) (le_max_right _ _))
      calc
        |deriv (φ n) (x 2)| * ‖⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ‖
            ≤ ((Cχ + μ / m_b) * screeningWeight hl μ z₀ (x 2)) * (Cs * ((Cw + |a|) * (1 + |x 2|))) :=
              mul_le_mul (hφ_deriv_le n (x 2)) hInn (norm_nonneg _) (mul_nonneg (by positivity) (Real.exp_pos _).le)
        _ = (Cχ + μ / m_b) * (Cs * (Cw + |a|)) * (screeningWeight hl μ z₀ (x 2) * (1 + |x 2|)) := by ring
    · filter_upwards [ae_restrict_of_ae (ae_axial_ne z₀)] with x hx
      exact (hφ_deriv_tend hx).mul tendsto_const_nhds
  exact ⟨hInt1, hInt2, hInt3, hInt4,
    tendsto_nhds_unique (hLim1.congr fun n => hStep_n n) ((hLim2.sub hLim3).sub hLim4)⟩

end

end DropFormation.Manuscript.S05.Prop01ScreenedIdentity