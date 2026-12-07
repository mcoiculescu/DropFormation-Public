import DropFormation.Manuscript.AppB.ScreenedWeight
import DropFormation.Manuscript.AppC.Lemma02RampCancellation
import DropFormation.Manuscript.AppC.Lemma02Stress
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The weak balance with the screened periodic test

The test multiplies the drift-corrected velocity by the axial screening
weight. The derivative of the subtracted drift pairs with the sectional
axial stress. Its volume integral vanishes by equal sectional forces.
-/

namespace DropFormation.Manuscript.AppB.ScreenedWeakBalance

open Filter MeasureTheory Set AppC.Lemma02RampCancellation AppC.Lemma02Stress
open DropFormation.Manuscript.S02.Prop01Balance (sectionPoint)
open scoped InnerProductSpace

noncomputable section

private def axialUnit : Cartesian := EuclideanSpace.single 2 1

private def axialProjection : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj 2

/-- The linear axial drift acquired by the comparison velocity per period. -/
def axialDrift (a : ℝ) : Cartesian →L[ℝ] Cartesian :=
  a • axialProjection.smulRight axialUnit

def comovingField (a : ℝ) (W : Cartesian → Cartesian) (x : Cartesian) : Cartesian :=
  W x - axialDrift a x

theorem comovingField_eq (a : ℝ) (W : Cartesian → Cartesian) (x : Cartesian) :
    comovingField a W x = W x - (a * x 2) • EuclideanSpace.single 2 1 := by
  simp only [comovingField, axialDrift, axialProjection, axialUnit, smul_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, smul_smul]

theorem rampSlab_liftCircle {L : ℝ} (h : AddCircle L → ℝ) (J : Set ℝ) :
    rampSlab (liftCircle L h) J = liftedTube h ∩ {x | x 2 ∈ J} := by
  ext x
  exact and_comm

/-- The axial weight times the drift-corrected velocity. -/
def screenedTest (ψ : ℝ → ℝ) (a : ℝ) (W : Cartesian → Cartesian) (x : Cartesian) : Cartesian :=
  ψ (x 2) • comovingField a W x

def screenedTestGradient (ψ : ℝ → ℝ) (a : ℝ) (W : Cartesian → Cartesian)
    (A : Cartesian → Cartesian →L[ℝ] Cartesian) (x : Cartesian) : Cartesian →L[ℝ] Cartesian :=
  rampTestGradient (ψ (x 2)) (deriv ψ (x 2)) (comovingField a W x) (A x) - ψ (x 2) • axialDrift a

/-- The product rule for the actual screened test at an axial differentiability point. -/
theorem hasFDerivAt_screenedTest {ψ : ℝ → ℝ} {a : ℝ} {W : Cartesian → Cartesian}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian} {x : Cartesian}
    (hψ : DifferentiableAt ℝ ψ (x 2)) (hW : HasFDerivAt W (A x) x) :
    HasFDerivAt (screenedTest ψ a W) (screenedTestGradient ψ a W A x) x := by
  have hScalar : HasFDerivAt (fun y : Cartesian => ψ (y 2))
      (deriv ψ (x 2) • axialProjection) x :=
    hψ.hasDerivAt.comp_hasFDerivAt (f := axialProjection) x axialProjection.hasFDerivAt
  have hComoving : HasFDerivAt (comovingField a W) (A x - axialDrift a) x :=
    hW.sub (axialDrift a).hasFDerivAt
  have hProduct : HasFDerivAt (screenedTest ψ a W)
      (ψ (x 2) • (A x - axialDrift a) +
        ((deriv ψ (x 2)) • axialProjection).smulRight (comovingField a W x)) x :=
    hScalar.smul hComoving
  have hRank : ((deriv ψ (x 2)) • axialProjection).smulRight (comovingField a W x) =
      (deriv ψ (x 2)) • axialProjection.smulRight (comovingField a W x) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      smul_smul]
  refine hProduct.congr_fderiv ?_
  rw [screenedTestGradient, rampTestGradient, smul_sub, hRank]
  unfold axialProjection
  abel

/-- The intrinsic weight test has the prescribed gradient almost everywhere. -/
theorem ae_hasFDerivAt_screeningWeight_test {h : ℝ → ℝ} {μ z₀ a : ℝ}
    {D : Set Cartesian} {W : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hh : Continuous h) (hpos : ∀ z, 0 < h z) (hμ : 0 < μ)
    (hW : ∀ᵐ x ∂(volume.restrict D), HasFDerivAt W (A x) x) :
    ∀ᵐ x ∂(volume.restrict D), HasFDerivAt (screenedTest (ScreenedWeight.screeningWeight h μ z₀) a W)
      (screenedTestGradient (ScreenedWeight.screeningWeight h μ z₀) a W A x) x := by
  filter_upwards [ae_restrict_of_ae (ae_axial_ne z₀), hW] with x hx hxW
  apply hasFDerivAt_screenedTest _ hxW
  apply differentiableAt_of_deriv_ne_zero
  intro hZero
  have hRate := ScreenedWeight.abs_deriv_screeningWeight hh hpos hμ.le hx
  rw [hZero, abs_zero, mul_zero] at hRate
  exact (mul_pos hμ (Real.exp_pos _)).ne' hRate.symm

def axialStressColumn (p : Cartesian → ℝ) (A : Cartesian → Cartesian →L[ℝ] Cartesian)
    (x : Cartesian) : Cartesian :=
  stress 1 (p x) (A x) axialUnit

private theorem pairing_sub_right (S A B : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing S (A - B) = frobeniusPairing S A - frobeniusPairing S B := by
  simp only [frobeniusPairing, sub_apply, inner_sub_right,
    Finset.sum_sub_distrib]

private theorem pairing_smul_right (c : ℝ) (S B : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing S (c • B) = c * frobeniusPairing S B := by
  simp only [frobeniusPairing, smul_apply, real_inner_smul_right,
    Finset.mul_sum]

theorem stress_pairing_screenedTestGradient (ψ : ℝ → ℝ) (a : ℝ)
    (W : Cartesian → Cartesian) (p : Cartesian → ℝ) (A : Cartesian → Cartesian →L[ℝ] Cartesian)
    (x : Cartesian) (hDiv : divergenceOf (A x) = 0) :
    frobeniusPairing (stress 1 (p x) (A x)) (screenedTestGradient ψ a W A x) =
      2 * (ψ (x 2) * strainDensity (A x)) +
        deriv ψ (x 2) * ⟪axialStressColumn p A x, comovingField a W x⟫_ℝ -
        a * (ψ (x 2) * axialStressColumn p A x 2) := by
  have hZeroRamp : rampTestGradient 0 1 axialUnit (A x) = axialProjection.smulRight axialUnit := by
    apply ContinuousLinearMap.ext
    intro v
    simp [rampTestGradient, axialProjection]
  have hRank : frobeniusPairing (stress 1 (p x) (A x)) (axialProjection.smulRight axialUnit) =
      (stress 1 (p x) (A x) axialUnit) 2 := by
    rw [← hZeroRamp, stress_pairing_rampTestGradient 0 1 _ _ _ hDiv]
    simp [axialUnit, EuclideanSpace.inner_single_right]
  rw [screenedTestGradient, pairing_sub_right, stress_pairing_rampTestGradient _ _ _ _ _ hDiv,
    axialDrift, pairing_smul_right, pairing_smul_right, hRank]
  unfold axialStressColumn axialUnit
  ring

/-- The exact weighted strain identity after the axial drift term cancels on each disk. -/
theorem screenedEnergy_eq_of_tested_weakIdentity {Γ : Type*} [MeasurableSpace Γ]
    {σ : Measure Γ} {wallPoint : Γ → Cartesian}
    {h ψ : ℝ → ℝ} {J : Set ℝ} {a : ℝ} {W f : Cartesian → Cartesian} {g : Γ → Cartesian}
    {p : Cartesian → ℝ} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hh : Measurable h) (hJ : MeasurableSet J)
    (hDiv : ∀ᵐ x ∂(volume.restrict (rampSlab h J)), divergenceOf (A x) = 0)
    (hEnergy : IntegrableOn (fun x => ψ (x 2) * strainDensity (A x)) (rampSlab h J))
    (hCross : IntegrableOn (fun x => deriv ψ (x 2) *
      ⟪axialStressColumn p A x, comovingField a W x⟫_ℝ) (rampSlab h J))
    (hDrift : IntegrableOn (fun x => ψ (x 2) * axialStressColumn p A x 2) (rampSlab h J))
    (hForce : ∀ᵐ z ∂(volume.restrict J),
      (∫ y in Metric.ball (0 : Transverse) (h z), axialStressColumn p A (sectionPoint y z) 2) = 0)
    (hWeak : (∫ x in rampSlab h J,
      frobeniusPairing (stress 1 (p x) (A x)) (screenedTestGradient ψ a W A x)) =
      (∫ x in rampSlab h J, ⟪f x, screenedTest ψ a W x⟫_ℝ) -
        (∫ x, ⟪g x, screenedTest ψ a W (wallPoint x)⟫_ℝ ∂σ)) :
    2 * (∫ x in rampSlab h J, ψ (x 2) * strainDensity (A x)) =
      (∫ x in rampSlab h J, ψ (x 2) * ⟪f x, comovingField a W x⟫_ℝ) -
        (∫ x, ψ (wallPoint x 2) * ⟪g x, comovingField a W (wallPoint x)⟫_ℝ ∂σ) -
        (∫ x in rampSlab h J, deriv ψ (x 2) * ⟪axialStressColumn p A x, comovingField a W x⟫_ℝ) := by
  have hCancel := setIntegral_weighted_axialStress_eq_zero hh hJ hDrift hForce
  have hPair : (fun x => frobeniusPairing (stress 1 (p x) (A x))
      (screenedTestGradient ψ a W A x)) =ᵐ[volume.restrict (rampSlab h J)] fun x =>
      2 * (ψ (x 2) * strainDensity (A x)) +
        deriv ψ (x 2) * ⟪axialStressColumn p A x, comovingField a W x⟫_ℝ -
        a * (ψ (x 2) * axialStressColumn p A x 2) := by
    filter_upwards [hDiv] with x hx
    exact stress_pairing_screenedTestGradient ψ a W p A x hx
  have hEnergyCross : IntegrableOn (fun x => 2 * (ψ (x 2) * strainDensity (A x)) +
      deriv ψ (x 2) * ⟪axialStressColumn p A x, comovingField a W x⟫_ℝ) (rampSlab h J) :=
    (hEnergy.const_mul 2).add hCross
  rw [integral_congr_ae hPair, integral_sub hEnergyCross (hDrift.const_mul a),
    integral_add (hEnergy.const_mul 2) hCross, integral_const_mul, integral_const_mul,
    hCancel, mul_zero, sub_zero] at hWeak
  simp only [screenedTest, real_inner_smul_right] at hWeak
  exact eq_sub_of_add_eq hWeak

end

end DropFormation.Manuscript.AppB.ScreenedWeakBalance
