import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Whole-space Stokes Fourier algebra in Lemma A.5

The frequency vector is the angular frequency in equation (an:flat-volume).
The bilinear contraction in the modal equations pairs the real frequency
coordinates with the complex Fourier coefficients.
-/

namespace DropFormation.Manuscript.AppA.Lemma05FlatVolumeAlgebra

noncomputable section

abbrev Frequency := EuclideanSpace ℝ (Fin 3)
abbrev Velocity := Fin 3 → ℂ
abbrev Flux := Fin 3 → Fin 3 → ℂ

def radiusSq (ξ : Frequency) : ℂ := (‖ξ‖ ^ (2 : ℕ) : ℝ)

def dot (ξ : Frequency) (v : Velocity) : ℂ :=
  ∑ j, (ξ j : ℂ) * v j

def fluxContract (ξ : Frequency) (Φ : Flux) : Velocity :=
  fun j => ∑ k, (ξ k : ℂ) * Φ j k

def project (ξ : Frequency) (v : Velocity) : Velocity :=
  fun j => v j - (ξ j : ℂ) * (dot ξ v / radiusSq ξ)

def rhs (η : ℝ) (ξ : Frequency) (f : Velocity) (Φ : Flux) (d : ℂ) : Velocity :=
  fun j => f j + Complex.I * fluxContract ξ Φ j + (η : ℂ) * Complex.I * (ξ j : ℂ) * d

def velocity (η : ℝ) (ξ : Frequency) (F : Velocity) (d : ℂ) : Velocity :=
  fun j => project ξ F j / ((η : ℂ) * radiusSq ξ) - Complex.I * (ξ j : ℂ) * d / radiusSq ξ

def pressure (η : ℝ) (ξ : Frequency) (F : Velocity) (d : ℂ) : ℂ :=
  (η : ℂ) * d - Complex.I * dot ξ F / radiusSq ξ

theorem radiusSq_ne_zero {ξ : Frequency} (hξ : ξ ≠ 0) : radiusSq ξ ≠ 0 := by
  unfold radiusSq
  exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)

theorem sum_coords_sq (ξ : Frequency) : ∑ j, (ξ j : ℂ) ^ 2 = radiusSq ξ := by
  unfold radiusSq
  rw [EuclideanSpace.real_norm_sq_eq]
  push_cast
  rfl

theorem dot_add (ξ : Frequency) (u v : Velocity) :
    dot ξ (u + v) = dot ξ u + dot ξ v := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot_sub (ξ : Frequency) (u v : Velocity) :
    dot ξ (u - v) = dot ξ u - dot ξ v := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem dot_mul (ξ : Frequency) (a : ℂ) (v : Velocity) :
    dot ξ (fun j => a * v j) = a * dot ξ v := by
  rw [dot, dot, Finset.mul_sum]
  congr 1
  ext j
  ring

theorem dot_radial (ξ : Frequency) (a : ℂ) :
    dot ξ (fun j => (ξ j : ℂ) * a) = radiusSq ξ * a := by
  rw [← sum_coords_sq, Finset.sum_mul, dot]
  congr 1
  ext j
  ring

theorem dot_project {ξ : Frequency} (hξ : ξ ≠ 0) (v : Velocity) :
    dot ξ (project ξ v) = 0 := by
  change dot ξ (v - fun j => (ξ j : ℂ) * (dot ξ v / radiusSq ξ)) = 0
  rw [dot_sub, dot_radial]
  field_simp [radiusSq_ne_zero hξ]
  ring

/-- The longitudinal projection uses the unit angular frequency. -/
theorem project_unit (ξ : Frequency) (v : Velocity) (j : Fin 3) :
    project ξ v j =
      v j - ((ξ j : ℂ) / (‖ξ‖ : ℂ)) * ∑ k, ((ξ k : ℂ) / (‖ξ‖ : ℂ)) * v k := by
  have hSum : (∑ k, ((ξ k : ℂ) / (‖ξ‖ : ℂ)) * v k) =
      (∑ k, (ξ k : ℂ) * v k) / (‖ξ‖ : ℂ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hSum]
  unfold project radiusSq
  rw [Complex.ofReal_pow, pow_two]
  simp only [dot, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Equation (an:flat-volume) solves the modal momentum and divergence equations. -/
theorem formulas_solve {η : ℝ} (hη : 0 < η) {ξ : Frequency} (hξ : ξ ≠ 0)
    (F : Velocity) (d : ℂ) :
    (∀ j, (η : ℂ) * radiusSq ξ * velocity η ξ F d j +
      Complex.I * (ξ j : ℂ) * pressure η ξ F d = F j) ∧
    Complex.I * dot ξ (velocity η ξ F d) = d := by
  have hηC : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have hQ := radiusSq_ne_zero hξ
  constructor
  · intro j
    unfold velocity pressure project
    linear_combination (norm := (field_simp [hηC, hQ]; ring))
      (-(ξ j : ℂ) * dot ξ F / radiusSq ξ) * Complex.I_mul_I
  · have hVelocity : velocity η ξ F d =
        (fun j => ((η : ℂ) * radiusSq ξ)⁻¹ * project ξ F j) -
        (fun j => (ξ j : ℂ) * (Complex.I * d / radiusSq ξ)) := by
      funext j
      simp only [velocity, Pi.sub_apply]
      ring
    rw [hVelocity, dot_sub, dot_mul, dot_project hξ, dot_radial]
    linear_combination (norm := (field_simp [hQ]; ring)) -d * Complex.I_mul_I

/-- Pointwise identification of the Fourier coefficients in any solution. -/
theorem formulas_of_equations {η : ℝ} (hη : 0 < η) {ξ : Frequency} (hξ : ξ ≠ 0)
    (v F : Velocity) (π d : ℂ)
    (hEquation : ∀ j, (η : ℂ) * radiusSq ξ * v j + Complex.I * (ξ j : ℂ) * π = F j)
    (hDivergence : Complex.I * dot ξ v = d) :
    v = velocity η ξ F d ∧ π = pressure η ξ F d := by
  have hηC : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have hQ := radiusSq_ne_zero hξ
  have hMom : F =
      (fun j => ((η : ℂ) * radiusSq ξ) * v j) +
      (fun j => (ξ j : ℂ) * (Complex.I * π)) := by
    funext j
    simp only [Pi.add_apply, ← hEquation]
    ring
  have hContract :
      dot ξ F = (η : ℂ) * radiusSq ξ * dot ξ v + radiusSq ξ * (Complex.I * π) := by
    nth_rw 1 [hMom]
    rw [dot_add, dot_mul, dot_radial]
  have hp : π = pressure η ξ F d := by
    unfold pressure
    linear_combination (norm := (field_simp [hQ]; ring))
      (Complex.I / radiusSq ξ) * hContract + (η : ℂ) * hDivergence + π * Complex.I_mul_I
  refine ⟨funext fun j => ?_, hp⟩
  apply mul_left_cancel₀ (mul_ne_zero hηC hQ)
  linear_combination hEquation j - (formulas_solve hη hξ F d).1 j -
    Complex.I * (ξ j : ℂ) * hp

def velocityForce (η : ℝ) (ξ : Frequency) (f : Velocity) : Velocity :=
  fun j => project ξ f j / ((η : ℂ) * radiusSq ξ)

def velocityFlux (η : ℝ) (ξ : Frequency) (Φ : Flux) : Velocity :=
  fun j => Complex.I * project ξ (fluxContract ξ Φ) j / ((η : ℂ) * radiusSq ξ)

def velocityDivergence (ξ : Frequency) (d : ℂ) : Velocity :=
  fun j => -Complex.I * (ξ j : ℂ) * d / radiusSq ξ

def pressureForce (ξ : Frequency) (f : Velocity) : ℂ :=
  -Complex.I * dot ξ f / radiusSq ξ

def pressureFlux (ξ : Frequency) (Φ : Flux) : ℂ :=
  dot ξ (fluxContract ξ Φ) / radiusSq ξ

def pressureDivergence (η : ℝ) (d : ℂ) : ℂ :=
  2 * (η : ℂ) * d

theorem dot_rhs (η : ℝ) (ξ : Frequency) (f : Velocity) (Φ : Flux) (d : ℂ) :
    dot ξ (rhs η ξ f Φ d) =
      dot ξ f + Complex.I * dot ξ (fluxContract ξ Φ) + radiusSq ξ * ((η : ℂ) * Complex.I * d) := by
  have hRhs : rhs η ξ f Φ d =
      f + (fun j => Complex.I * fluxContract ξ Φ j) +
        (fun j => (ξ j : ℂ) * ((η : ℂ) * Complex.I * d)) := by
    funext j
    simp only [rhs, Pi.add_apply]
    ring
  rw [hRhs, dot_add, dot_add, dot_mul, dot_radial]

/-- The three input blocks of the velocity and pressure formulas. -/
theorem formulas_blocks (η : ℝ) {ξ : Frequency} (hξ : ξ ≠ 0)
    (f : Velocity) (Φ : Flux) (d : ℂ) :
    velocity η ξ (rhs η ξ f Φ d) d =
      velocityForce η ξ f + velocityFlux η ξ Φ + velocityDivergence ξ d ∧
    pressure η ξ (rhs η ξ f Φ d) d =
      pressureForce ξ f + pressureFlux ξ Φ + pressureDivergence η d := by
  have hQ := radiusSq_ne_zero hξ
  constructor
  · funext j
    simp only [velocity, velocityForce, velocityFlux, velocityDivergence, project,
      Pi.add_apply, dot_rhs, rhs]
    rw [add_div, add_div, mul_div_cancel_left₀ _ hQ]
    ring
  · unfold pressure pressureForce pressureFlux pressureDivergence
    rw [dot_rhs]
    linear_combination (norm := (field_simp [hQ]; ring))
      (-(dot ξ (fluxContract ξ Φ) / radiusSq ξ + (η : ℂ) * d)) * Complex.I_mul_I

end

end DropFormation.Manuscript.AppA.Lemma05FlatVolumeAlgebra
