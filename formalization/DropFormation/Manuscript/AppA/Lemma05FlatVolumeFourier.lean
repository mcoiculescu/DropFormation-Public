import DropFormation.Manuscript.AppA.Lemma05FlatVolumeAlgebra
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Fourier transformation of the whole-space Stokes equations in Lemma A.5

Schwartz derivatives are transformed in mathlib's Fourier convention. The
formula in (an:flat-volume) is applied at the corresponding angular frequency.
-/

open scoped FourierTransform InnerProductSpace LineDeriv SchwartzMap
open FourierTransform

namespace DropFormation.Manuscript.AppA.Lemma05FlatVolumeFourier

open Lemma05FlatVolumeAlgebra

noncomputable section

abbrev Field := SchwartzMap Frequency ℂ

local notation "ℱ" => (𝓕 : Field → Field)

private theorem fourier_add_field (f g : Field) : ℱ (f + g) = ℱ f + ℱ g :=
  (SchwartzMap.fourierTransformCLM ℂ).map_add f g

private theorem fourier_smul_field (a : ℂ) (f : Field) : ℱ (a • f) = a • ℱ f :=
  (SchwartzMap.fourierTransformCLM ℂ).map_smul a f

def angular (ζ : Frequency) : Frequency := (2 * Real.pi) • ζ

def derivative (j : Fin 3) (v : Field) : Field := ∂_{EuclideanSpace.single j (1 : ℝ)} v

def laplacian (v : Field) : Field := ∑ j, derivative j (derivative j v)

def divergence (v : Fin 3 → Field) : Field := ∑ j, derivative j (v j)

theorem fourier_derivative (v : Field) (j : Fin 3) (ζ : Frequency) :
    (ℱ (derivative j v)) ζ =
      Complex.I * (angular ζ j : ℂ) * (ℱ v) ζ := by
  let e : Frequency := EuclideanSpace.single j 1
  have hTemp : (inner ℝ · e).HasTemperateGrowth := by fun_prop
  have hInner : inner ℝ ζ e = ζ j := by simp [e, EuclideanSpace.inner_single_right]
  change (ℱ (∂_{e} v)) ζ = _
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hTemp,
    Complex.real_smul, smul_eq_mul, hInner, angular, PiLp.smul_apply, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring

theorem fourier_laplacian (v : Field) (ζ : Frequency) :
    (ℱ (laplacian v)) ζ = -radiusSq (angular ζ) * (ℱ v) ζ := by
  simp only [laplacian, Fin.sum_univ_three, fourier_add_field, add_apply, fourier_derivative,
    ← sum_coords_sq]
  linear_combination
    (((angular ζ 0 : ℂ) ^ 2 + (angular ζ 1 : ℂ) ^ 2 +
      (angular ζ 2 : ℂ) ^ 2) * (ℱ v) ζ) * Complex.I_mul_I

theorem fourier_divergence (v : Fin 3 → Field) (ζ : Frequency) :
    (ℱ (divergence v)) ζ =
      Complex.I * dot (angular ζ) (fun j => (ℱ (v j)) ζ) := by
  simp only [divergence, dot, Fin.sum_univ_three, fourier_add_field, add_apply, fourier_derivative]
  ring

/-- The force after the Cartesian Fourier transform. -/
theorem fourier_force (η : ℝ) (f : Fin 3 → Field) (Φ : Fin 3 → Fin 3 → Field)
    (d : Field) (j : Fin 3) (ζ : Frequency) :
    (ℱ (f j + divergence (Φ j) + (η : ℂ) • derivative j d)) ζ =
      rhs η (angular ζ) (fun k => (ℱ (f k)) ζ)
        (fun l k => (ℱ (Φ l k)) ζ) ((ℱ d) ζ) j := by
  simp only [fourier_add_field, add_apply, fourier_divergence, fourier_smul_field, smul_apply, smul_eq_mul,
    fourier_derivative, rhs, dot, fluxContract, mul_assoc]

/-- The Fourier coefficients of a Schwartz solution of the flat equations satisfy
the manuscript formulas at every nonzero angular frequency. -/
theorem flatVolume_fourier {η : ℝ} (hη : 0 < η)
    (v f : Fin 3 → Field) (π d : Field) (Φ : Fin 3 → Fin 3 → Field)
    (hMomentum : ∀ j, (-(η : ℂ)) • laplacian (v j) + derivative j π =
      f j + divergence (Φ j) + (η : ℂ) • derivative j d)
    (hDivergence : divergence v = d) {ζ : Frequency} (hζ : ζ ≠ 0) :
    (fun j => (ℱ (v j)) ζ) =
      velocity η (angular ζ) (rhs η (angular ζ) (fun j => (ℱ (f j)) ζ)
        (fun j k => (ℱ (Φ j k)) ζ) ((ℱ d) ζ)) ((ℱ d) ζ) ∧
    (ℱ π) ζ =
      pressure η (angular ζ) (rhs η (angular ζ) (fun j => (ℱ (f j)) ζ)
        (fun j k => (ℱ (Φ j k)) ζ) ((ℱ d) ζ)) ((ℱ d) ζ) := by
  have hAngular : angular ζ ≠ 0 := smul_ne_zero (by positivity : 2 * Real.pi ≠ 0) hζ
  apply formulas_of_equations hη hAngular
  · intro j
    have h := congrArg (fun g : Field => (ℱ g) ζ) (hMomentum j)
    change (ℱ ((-(η : ℂ)) • laplacian (v j) + derivative j π)) ζ =
      (ℱ (f j + divergence (Φ j) + (η : ℂ) • derivative j d)) ζ at h
    rw [fourier_force] at h
    simpa only [fourier_add_field, add_apply, fourier_smul_field, smul_apply, smul_eq_mul,
      fourier_laplacian, fourier_derivative, neg_mul, mul_neg, neg_neg, ← mul_assoc] using h
  · rw [← fourier_divergence, hDivergence]

end

end DropFormation.Manuscript.AppA.Lemma05FlatVolumeFourier
