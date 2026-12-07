import DropFormation.Manuscript.AppC.Lemma02LpPressure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Relating the L² pressure estimate to physical strain energies
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace DropFormation.Manuscript.AppC.Lemma02LpPressure

open AppA.Lemma02KornNorm AppA.Lemma02ZeroTrace Lemma02Stress

/-- The squared L² norm is the integral of the squared pointwise norm. -/
theorem sq_norm_toLp_eq_integral {F : Type*} [NormedAddCommGroup F]
    {μ : Measure Cartesian} {f : Cartesian → F} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, MeasureTheory.toReal_eLpNorm hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  have hPow : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
  rw [hPow, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun x => sq_nonneg ‖f x‖)

private theorem norm_gradient_sq_le_density (A : Cartesian →L[ℝ] Cartesian) :
    ‖A‖ ^ 2 ≤ 81 * gradientDensity A := by
  have hDensity : 0 ≤ gradientDensity A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hCol (j : Fin 3) : ‖A (EuclideanSpace.single j 1)‖ ≤ Real.sqrt (gradientDensity A) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hDensity]
    exact Finset.single_le_sum
      (f := fun i : Fin 3 => ‖A (EuclideanSpace.single i 1)‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hEntry (i j : Fin 3) : ‖gradientEntry i j A‖ ≤ Real.sqrt (gradientDensity A) := by
    rw [gradientEntry_apply]
    exact (PiLp.norm_apply_le _ _).trans (hCol j)
  have hOp : ‖A‖ ≤ 9 * Real.sqrt (gradientDensity A) := by
    calc
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖gradientEntry i j A‖ := norm_gradient_le_sum_entries A
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, Real.sqrt (gradientDensity A) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hEntry i j
      _ = _ := by simp only [Fin.sum_univ_three]; ring
  calc
    _ ≤ (9 * Real.sqrt (gradientDensity A)) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hOp
    _ = _ := by rw [mul_pow, Real.sq_sqrt hDensity]; norm_num

theorem strainLp_sq_norm_le_strainEnergy (Ω : Set Cartesian) {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hA : MemLp A 2 (volume.restrict Ω))
    (hDensity : IntegrableOn (fun x => strainDensity (A x)) Ω) :
    ‖strainLp Ω (hA.toLp A)‖ ^ 2 ≤ 81 * (∫ x in Ω, strainDensity (A x)) := by
  let D := strainLp Ω (hA.toLp A)
  have hD := Lp.memLp D
  have hDA : D =ᵐ[volume.restrict Ω] fun x => strain (A x) := by
    filter_upwards [strainLp_ae Ω (hA.toLp A), hA.coeFn_toLp] with x hd hx
    exact hd.trans (congrArg strain hx)
  have hDI : IntegrableOn (fun x => ‖D x‖ ^ 2) Ω :=
    (memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).mp hD
  have hDAE : ∀ᵐ x ∂volume.restrict Ω, ‖D x‖ ^ 2 ≤ 81 * strainDensity (A x) := by
    filter_upwards [hDA] with x hx
    rw [hx]
    exact norm_gradient_sq_le_density (strain (A x))
  change ‖D‖ ^ 2 ≤ _
  rw [← Lp.toLp_coeFn D hD, sq_norm_toLp_eq_integral, ← integral_const_mul]
  exact integral_mono_ae hDI (hDensity.const_mul 81) hDAE

end DropFormation.Manuscript.AppC.Lemma02LpPressure
