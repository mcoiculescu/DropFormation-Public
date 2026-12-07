import DropFormation.Manuscript.AppA.Lemma01Piola
import DropFormation.Manuscript.AppC.Lemma02RampCancellation
import DropFormation.Manuscript.S02.Prop01Slab
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The axial-bump correction for a divergence datum of nonzero integral

The transverse affine field times the axial bump has total divergence one.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace DropFormation.Manuscript.AppC.Lemma02MeanLift

open AppA.Lemma01Piola Lemma02RampCancellation
open S02.Prop01Balance (sectionPoint)

noncomputable def bumpCoefficient (h ζ : ℝ → ℝ) (z : ℝ) : ℝ :=
  ζ z / (Real.pi * h z ^ 2)

noncomputable def bumpLift (h ζ : ℝ → ℝ) (x : Cartesian) : Cartesian :=
  bumpCoefficient h ζ (x 2) • transverseMeanField x

theorem bumpLift_eq_zero_of_bump_eq_zero {h ζ : ℝ → ℝ} {x : Cartesian} (hx : ζ (x 2) = 0) :
    bumpLift h ζ x = 0 := by simp [bumpLift, bumpCoefficient, hx]

theorem divergenceOf_bumpLift {h ζ : ℝ → ℝ} (hh : Differentiable ℝ h)
    (hPos : ∀ z, 0 < h z) (hζ : Differentiable ℝ ζ) (x : Cartesian) :
    divergenceOf (fderiv ℝ (bumpLift h ζ) x) = bumpCoefficient h ζ (x 2) := by
  let axial : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  let c := bumpCoefficient h ζ
  have hPi : Differentiable ℝ (fun _ : ℝ => Real.pi) := differentiable_const _
  have hC : Differentiable ℝ c := hζ.div (hPi.mul (hh.pow 2))
    fun z => mul_ne_zero Real.pi_ne_zero (pow_ne_zero _ (hPos z).ne')
  have hD : fderiv ℝ (c ∘ axial) x = (deriv c (x 2)) • axial := by
    have hd := ((hC (x 2)).hasDerivAt).comp_hasFDerivAt x axial.hasFDerivAt
    rw [hd.fderiv]
  have hA : DifferentiableAt ℝ (c ∘ axial) x := (hC.comp axial.differentiable).differentiableAt
  change divergenceOf (fderiv ℝ (fun y => (c ∘ axial) y • transverseMeanField y) x) = c (x 2)
  rw [fderiv_fun_smul hA transverseMeanField.differentiableAt, transverseMeanField.fderiv, hD]
  change divergenceOf (c (x 2) • transverseMeanField +
    ((deriv c (x 2)) • axial).smulRight (transverseMeanField x)) = c (x 2)
  have hCross (i : Fin 3) :
      ((deriv c (x 2) • axial).smulRight (transverseMeanField x))
        (EuclideanSpace.single i 1) i = 0 := by
    by_cases hi : i = 2
    · subst i
      simp [transverseMeanField_axialComponent]
    · have hAxial : axial (EuclideanSpace.single i 1) = 0 := by
        simp [axial, Ne.symm hi]
      simp [hAxial]
  calc
    _ = c (x 2) * divergenceOf transverseMeanField := by
      simp only [divergenceOf, add_apply, smul_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hCross, add_zero, Finset.mul_sum]
    _ = _ := by rw [divergenceOf_transverseMeanField, mul_one]

theorem integral_divergence_bumpLift {h ζ : ℝ → ℝ} (hh : Differentiable ℝ h)
    (hPos : ∀ z, 0 < h z) (hζ : Differentiable ℝ ζ) {J : Set ℝ} (hJ : MeasurableSet J)
    (hInt : IntegrableOn (fun x => bumpCoefficient h ζ (x 2)) (rampSlab h J))
    (hMean : (∫ z in J, ζ z) = 1) :
    (∫ x in rampSlab h J, divergenceOf (fderiv ℝ (bumpLift h ζ) x)) = 1 := by
  have hSlice (z : ℝ) :
      (∫ y in Metric.ball (0 : Transverse) (h z), bumpCoefficient h ζ ((sectionPoint y z) 2)) = ζ z := by
    change (∫ _y in Metric.ball (0 : Transverse) (h z), bumpCoefficient h ζ z) = ζ z
    rw [S02.Prop01Slab.integral_radialEuclideanDisc (fun _ => bumpCoefficient h ζ z) (hPos z).le,
      intervalIntegral.integral_mul_const, integral_id, zero_pow (by norm_num), sub_zero, bumpCoefficient]
    field_simp [Real.pi_ne_zero, (hPos z).ne']
  calc
    _ = ∫ x in rampSlab h J, bumpCoefficient h ζ (x 2) := by
      apply integral_congr_ae
      exact Eventually.of_forall (divergenceOf_bumpLift hh hPos hζ)
    _ = ∫ z in J, ∫ y in Metric.ball (0 : Transverse) (h z),
        bumpCoefficient h ζ ((sectionPoint y z) 2) := setIntegral_rampSlab_eq_iterated hh.continuous.measurable hJ hInt
    _ = 1 := by simpa only [hSlice] using hMean

end DropFormation.Manuscript.AppC.Lemma02MeanLift
