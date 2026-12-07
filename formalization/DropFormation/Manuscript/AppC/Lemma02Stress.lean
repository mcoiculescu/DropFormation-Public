import DropFormation.Manuscript.AppA.Lemma02Korn
import Mathlib.Tactic.Ring

/-!
# Stress contractions in the ramp test of Lemma C.2
-/

open scoped InnerProductSpace

namespace DropFormation.Manuscript.AppC.Lemma02Stress

private noncomputable def coordVector (i : Fin 3) : Cartesian := EuclideanSpace.single i 1

noncomputable def frobeniusPairing (S A : Cartesian →L[ℝ] Cartesian) : ℝ :=
  ∑ j : Fin 3, ⟪S (coordVector j), A (coordVector j)⟫_ℝ

noncomputable def gradientDensity (A : Cartesian →L[ℝ] Cartesian) : ℝ :=
  ∑ j : Fin 3, ‖A (coordVector j)‖ ^ 2

noncomputable def strainDensity (A : Cartesian →L[ℝ] Cartesian) : ℝ :=
  gradientDensity (strain A)

theorem strainDensity_nonneg (A : Cartesian →L[ℝ] Cartesian) : 0 ≤ strainDensity A := by
  unfold strainDensity gradientDensity
  exact Finset.sum_nonneg fun j _ => sq_nonneg ‖strain A (coordVector j)‖

private theorem pairing_id_left (A : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing (ContinuousLinearMap.id ℝ Cartesian) A = divergenceOf A := by
  simp [frobeniusPairing, divergenceOf, coordVector, EuclideanSpace.inner_single_left]

private theorem pairing_add_left (S T A : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing (S + T) A = frobeniusPairing S A + frobeniusPairing T A := by
  simp only [frobeniusPairing, add_apply, inner_add_left,
    Finset.sum_add_distrib]

private theorem pairing_smul_left (c : ℝ) (S A : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing (c • S) A = c * frobeniusPairing S A := by
  simp only [frobeniusPairing, smul_apply, real_inner_smul_left,
    Finset.mul_sum]

private theorem pairing_strain_left (A : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing (strain A) A = strainDensity A := by
  have hEntry (i j : Fin 3) : strain A (coordVector j) i =
      (A (coordVector j) i + A (coordVector i) j) / 2 := AppA.Lemma02Korn.strain_entry A i j
  simp only [frobeniusPairing, strainDensity, gradientDensity, PiLp.inner_apply, Real.inner_apply,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hEntry]
  ring

theorem stress_pairing (p : ℝ) (A B : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing (stress 1 p A) B = 2 * frobeniusPairing (strain A) B - p * divergenceOf B := by
  rw [stress, pairing_add_left, pairing_smul_left, pairing_smul_left, pairing_id_left,
    show (2 : ℝ) * 1 = 2 by norm_num]
  ring

theorem stress_pairing_velocityGradient (p : ℝ) (A : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing (stress 1 p A) A = 2 * strainDensity A - p * divergenceOf A := by
  rw [stress_pairing, pairing_strain_left]

theorem two_frobeniusPairing_le_quadratic {c : ℝ} (hc : 0 < c)
    (S A : Cartesian →L[ℝ] Cartesian) :
    2 * frobeniusPairing S A ≤ c * gradientDensity S + c⁻¹ * gradientDensity A := by
  have hVector (X Y : Cartesian) : 2 * ⟪X, Y⟫_ℝ ≤ c * ‖X‖ ^ 2 + c⁻¹ * ‖Y‖ ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hc
    have hCoeff : (c * ‖X‖ ^ 2 + c⁻¹ * ‖Y‖ ^ 2) * c = c ^ 2 * ‖X‖ ^ 2 + ‖Y‖ ^ 2 := by
      field_simp [hc.ne']
    rw [hCoeff]
    have hCauchy := mul_le_mul_of_nonneg_right (real_inner_le_norm X Y) hc.le
    nlinarith only [hCauchy, sq_nonneg (c * ‖X‖ - ‖Y‖)]
  simp only [frobeniusPairing, gradientDensity, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => hVector _ _

noncomputable def rampTestGradient (χ χ' : ℝ) (w : Cartesian)
    (A : Cartesian →L[ℝ] Cartesian) : Cartesian →L[ℝ] Cartesian :=
  χ • A + χ' • (EuclideanSpace.proj (2 : Fin 3)).smulRight w

theorem stress_pairing_rampTestGradient (χ χ' p : ℝ) (w : Cartesian)
    (A : Cartesian →L[ℝ] Cartesian) (hDiv : divergenceOf A = 0) :
    frobeniusPairing (stress 1 p A) (rampTestGradient χ χ' w A) =
      2 * (χ * strainDensity A) + χ' * ⟪stress 1 p A (EuclideanSpace.single 2 1), w⟫_ℝ := by
  let S := stress 1 p A
  change frobeniusPairing S (rampTestGradient χ χ' w A) = _
  have hRank : (∑ j : Fin 3,
      ⟪S (coordVector j), (EuclideanSpace.proj (2 : Fin 3)).smulRight w (coordVector j)⟫_ℝ) =
      ⟪S (coordVector 2), w⟫_ℝ := by
    rw [Finset.sum_eq_single (2 : Fin 3)]
    · simp [coordVector]
    · intro j _ hj
      have hj' : (2 : Fin 3) ≠ j := Ne.symm hj
      simp [coordVector, hj']
    · simp
  calc
    _ = χ * frobeniusPairing S A + χ' * ⟪S (coordVector 2), w⟫_ℝ := by
      simp only [rampTestGradient, frobeniusPairing, add_apply,
        smul_apply, inner_add_right, real_inner_smul_right,
        Finset.sum_add_distrib, ← Finset.mul_sum, hRank]
    _ = _ := by
      rw [show S = stress 1 p A from rfl, stress_pairing_velocityGradient, hDiv, mul_zero, sub_zero]
      simp only [coordVector]
      ring

theorem stressColumn_sq_le (p : ℝ) (A : Cartesian →L[ℝ] Cartesian) :
    ‖stress 1 p A (EuclideanSpace.single 2 1)‖ ^ 2 ≤ 8 * strainDensity A + 2 * p ^ 2 := by
  let e := coordVector 2
  have hUnit : ‖e‖ = 1 := by simp [e, coordVector, PiLp.norm_single]
  have hCol := norm_add_le ((-p) • e) ((2 : ℝ) • strain A e)
  simp only [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    hUnit, mul_one] at hCol
  have hStress : stress 1 p A e = (-p) • e + (2 : ℝ) • strain A e := by simp [stress]
  rw [← hStress] at hCol
  have hSquared := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hCol
  have hPartial : ‖strain A e‖ ^ 2 ≤ strainDensity A :=
    Finset.single_le_sum (f := fun j : Fin 3 => ‖strain A (coordVector j)‖ ^ 2)
      (fun j _ => sq_nonneg ‖strain A (coordVector j)‖) (Finset.mem_univ 2)
  change ‖stress 1 p A e‖ ^ 2 ≤ 8 * strainDensity A + 2 * p ^ 2
  nlinarith only [hSquared, hPartial, sq_nonneg (|p| - 2 * ‖strain A e‖), sq_abs p]

end DropFormation.Manuscript.AppC.Lemma02Stress
