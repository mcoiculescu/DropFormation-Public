import DropFormation.Definitions.Geometry
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The mean and gradient norms in Appendix A.2

The weak derivative tested against a density of integral one recovers the
mean of each gradient entry from its fluctuation and the velocity. The
finite coordinate expansion then bounds the full operator-valued L² norm.
-/

namespace DropFormation.Manuscript.AppA.Lemma02KornNorm

open Filter MeasureTheory
open scoped InnerProductSpace

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The scalar estimate after the divergence lift has bounded the fluctuation.
Here `one` represents the constant function one and `ψ` is the unit-integral test. -/
theorem scalar_korn_from_fluctuation {g g₀ one v ψ dψ : Lp ℝ 2 μ} {c : ℝ}
    (hdecomp : g = g₀ + c • one) (hnormalize : ⟪one, ψ⟫_ℝ = 1)
    (hweak : ⟪g, ψ⟫_ℝ = -⟪v, dψ⟫_ℝ) :
    ‖g‖ ≤ (1 + ‖one‖ * ‖ψ‖) * ‖g₀‖ + ‖one‖ * ‖dψ‖ * ‖v‖ := by
  have hc : c = -(⟪g₀, ψ⟫_ℝ + ⟪v, dψ⟫_ℝ) := by
    rw [hdecomp, inner_add_left, real_inner_smul_left, hnormalize, mul_one] at hweak
    linarith
  have hmean : |c| ≤ ‖g₀‖ * ‖ψ‖ + ‖v‖ * ‖dψ‖ := by
    rw [hc, abs_neg]
    exact (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
  calc
    ‖g‖ ≤ ‖g₀‖ + ‖c • one‖ := hdecomp ▸ norm_add_le _ _
    _ = ‖g₀‖ + |c| * ‖one‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖g₀‖ + (‖g₀‖ * ‖ψ‖ + ‖v‖ * ‖dψ‖) * ‖one‖ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hmean (norm_nonneg _))
    _ = _ := by ring

private def unitVector (i : Fin 3) : Cartesian := EuclideanSpace.single i 1

/-- Real Cartesian gradient entry in row `i` and column `j`. -/
def gradientEntry (i j : Fin 3) : (Cartesian →L[ℝ] Cartesian) →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ Cartesian (unitVector j))

theorem gradientEntry_apply (i j : Fin 3) (A : Cartesian →L[ℝ] Cartesian) :
    gradientEntry i j A = A (EuclideanSpace.single j 1) i := rfl

private theorem norm_unitVector (i : Fin 3) : ‖unitVector i‖ = 1 := by
  change ‖(PiLp.single 2 i (1 : ℝ) : Cartesian)‖ = 1
  rw [PiLp.norm_single, norm_one]

theorem norm_gradientEntry_le_one (i j : Fin 3) : ‖gradientEntry i j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
  change ‖A (unitVector j) i‖ ≤ 1 * ‖A‖
  calc
    ‖A (unitVector j) i‖ ≤ ‖A (unitVector j)‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖A‖ * ‖unitVector j‖ := A.le_opNorm _
    _ = 1 * ‖A‖ := by rw [norm_unitVector, mul_one, one_mul]

private theorem cartesian_expansion (x : Cartesian) : (∑ i, x i • unitVector i) = x := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, unitVector] using
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x

private theorem norm_cartesian_le_sum (x : Cartesian) : ‖x‖ ≤ ∑ i, ‖x i‖ := by
  calc
    ‖x‖ = ‖∑ i, x i • unitVector i‖ := by rw [cartesian_expansion]
    _ ≤ ∑ i, ‖x i • unitVector i‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_smul, norm_unitVector, mul_one]

/-- The operator norm is bounded by the sum of the absolute values of its entries. -/
theorem norm_gradient_le_sum_entries (A : Cartesian →L[ℝ] Cartesian) :
    ‖A‖ ≤ ∑ i, ∑ j, ‖gradientEntry i j A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg (gradientEntry i j A))
    fun x => ?_
  have hAx : A x = ∑ j, x j • A (unitVector j) := by
    calc
      A x = A (∑ j, x j • unitVector j) := by rw [cartesian_expansion]
      _ = _ := by simp only [map_sum, map_smul]
  calc
    ‖A x‖ = ‖∑ j, x j • A (unitVector j)‖ := congrArg norm hAx
    _ ≤ ∑ j, ‖x j • A (unitVector j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖x‖ * ∑ i, ‖gradientEntry i j A‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le _ _) (norm_cartesian_le_sum _) (norm_nonneg _) (norm_nonneg _)
    _ = (∑ i, ∑ j, ‖gradientEntry i j A‖) * ‖x‖ := by
      rw [← Finset.mul_sum, mul_comm, Finset.sum_comm]

/-- The operator-valued L² norm is bounded by the sum of the nine scalar L² norms. -/
theorem norm_Lp_gradient_le_sum_entries (A : Lp (Cartesian →L[ℝ] Cartesian) 2 μ) :
    ‖A‖ ≤ ∑ i, ∑ j, ‖(gradientEntry i j).compLp A‖ := by
  let entryNorm (ij : Fin 3 × Fin 3) : Lp ℝ 2 μ :=
    (lipschitzWith_one_norm (E := ℝ)).compLp norm_zero ((gradientEntry ij.1 ij.2).compLp A)
  have hEntry (ij : Fin 3 × Fin 3) : ⇑(entryNorm ij) =ᵐ[μ]
      fun x => ‖gradientEntry ij.1 ij.2 (A x)‖ := by
    filter_upwards [(lipschitzWith_one_norm (E := ℝ)).coeFn_compLp norm_zero
      ((gradientEntry ij.1 ij.2).compLp A), (gradientEntry ij.1 ij.2).coeFn_compLp A]
      with x hNorm hCoordinate
    exact hNorm.trans (congrArg norm hCoordinate)
  have hSum : ‖A‖ ≤ ‖∑ ij, entryNorm ij‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ entryNorm, eventually_all.2 hEntry]
      with x hx hEntries
    rw [hx, Real.norm_eq_abs]
    simp_rw [hEntries]
    exact (by simpa only [Fintype.sum_prod_type] using norm_gradient_le_sum_entries (A x) :
      ‖A x‖ ≤ ∑ ij : Fin 3 × Fin 3, ‖gradientEntry ij.1 ij.2 (A x)‖).trans (le_abs_self _)
  calc
    ‖A‖ ≤ ‖∑ ij, entryNorm ij‖ := hSum
    _ ≤ ∑ ij, ‖entryNorm ij‖ := norm_sum_le _ _
    _ ≤ ∑ ij : Fin 3 × Fin 3, ‖(gradientEntry ij.1 ij.2).compLp A‖ := by
      refine Finset.sum_le_sum fun ij _ => ?_
      simpa only [entryNorm, NNReal.coe_one, one_mul] using
        (lipschitzWith_one_norm (E := ℝ)).norm_compLp_le norm_zero ((gradientEntry ij.1 ij.2).compLp A)
    _ = _ := by rw [Fintype.sum_prod_type]

end

end DropFormation.Manuscript.AppA.Lemma02KornNorm
