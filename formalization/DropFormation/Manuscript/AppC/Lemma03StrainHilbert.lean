import DropFormation.Manuscript.AppA.Lemma03PhysicalGradient
import DropFormation.Manuscript.AppC.Lemma02Stress
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Hilbert realization of the strain energy

The A.1 Frobenius coordinates carry the matrix Hilbert structure. Applying
the same coordinate map in `L²` gives the energy inner product used in the
infinite-tube variational solve.
-/

namespace DropFormation.Manuscript.AppC.Lemma03StrainHilbert

open ContinuousLinearMap MeasureTheory
open AppA.Lemma01ZeroTraceGraph (FrobeniusGradient)
open AppA.Lemma03PhysicalGradient (cartesianFrobenius cartesianFrobenius_apply)
open Lemma02Stress (frobeniusPairing gradientDensity strainDensity)
open scoped InnerProductSpace

noncomputable section

abbrev Columns := FrobeniusGradient

/-- Represent a linear map by its columns in the orthonormal Cartesian basis. -/
def columns : (Cartesian →L[ℝ] Cartesian) →L[ℝ] Columns :=
  cartesianFrobenius.toContinuousLinearMap

theorem columns_apply (A : Cartesian →L[ℝ] Cartesian) (i j : Fin 3) :
    columns A (i, j) = A (EuclideanSpace.single j 1) i := cartesianFrobenius_apply A i j

theorem inner_columns (A B : Cartesian →L[ℝ] Cartesian) :
    ⟪columns A, columns B⟫_ℝ = frobeniusPairing A B := by
  simp only [frobeniusPairing, PiLp.inner_apply, Real.inner_apply, Fintype.sum_prod_type, columns_apply]
  exact Finset.sum_comm

theorem norm_columns_sq (A : Cartesian →L[ℝ] Cartesian) : ‖columns A‖ ^ 2 = gradientDensity A := by
  rw [← real_inner_self_eq_norm_sq, inner_columns, frobeniusPairing, gradientDensity]
  simp only [real_inner_self_eq_norm_sq]

theorem norm_columns_strain_sq (A : Cartesian →L[ℝ] Cartesian) :
    ‖columns (strain A)‖ ^ 2 = strainDensity A := norm_columns_sq (strain A)

theorem columns_injective : Function.Injective columns := cartesianFrobenius.injective

theorem inner_toLp_columns {μ : Measure Cartesian} {A B : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hA : MemLp (fun x => columns (A x)) 2 μ) (hB : MemLp (fun x => columns (B x)) 2 μ) :
    ⟪hA.toLp (fun x => columns (A x)), hB.toLp (fun x => columns (B x))⟫_ℝ =
      ∫ x, frobeniusPairing (A x) (B x) ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hA.coeFn_toLp, hB.coeFn_toLp] with x hAx hBx
  rw [hAx, hBx, inner_columns]

end

end DropFormation.Manuscript.AppC.Lemma03StrainHilbert
