import DropFormation.Manuscript.AppA.Lemma01PiolaGraph

/-!
The Cartesian derivative used in the collar proof and the Frobenius
gradient used in Appendix A.1 encode the same matrix entries. Their
squared norms differ by at most the spatial dimension.
-/

open MeasureTheory
open scoped ENNReal

namespace DropFormation.Manuscript.AppA.Lemma03PhysicalGradient

open Lemma01PiolaGraph Lemma01ZeroTraceGraph

/-- Cartesian operator entries in the Frobenius norm. The component
index comes first and the derivative index comes second. -/
noncomputable def cartesianFrobenius :
    (Cartesian →L[ℝ] Cartesian) ≃L[ℝ] FrobeniusGradient :=
  (((WithLp.linearEquiv 2 ℝ (Fin 3 × Fin 3 → ℝ)).trans
    (LinearEquiv.curry ℝ ℝ (Fin 3) (Fin 3))).trans
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)).toContinuousLinearEquiv.symm

@[simp] theorem cartesianFrobenius_apply (D : Cartesian →L[ℝ] Cartesian) (i j : Fin 3) :
    cartesianFrobenius D (i, j) = D (EuclideanSpace.single j 1) i := by
  change (Matrix.toEuclideanLin.symm D.toLinearMap) i j = _
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  change LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis D.toLinearMap i j = _
  rw [LinearMap.toMatrix_apply]
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe]

/-- The operator and the A.1 smooth gradient have identical entries. -/
theorem cartesianFrobenius_fderiv (u : Cartesian → Cartesian) (x : Cartesian) :
    cartesianFrobenius (fderiv ℝ u x) = gradientEntries u x := by
  ext ij
  rcases ij with ⟨i, j⟩
  simp

theorem opNorm_sq_le_cartesianFrobenius_sq (D : Cartesian →L[ℝ] Cartesian) :
    ‖D‖ ^ 2 ≤ ‖cartesianFrobenius D‖ ^ 2 := by
  have h := opNorm_fderiv_sq_le_gradientEntries_sq (⇑D) (0 : Cartesian)
  rw [← cartesianFrobenius_fderiv, D.fderiv] at h
  exact h

theorem cartesianFrobenius_sq_le_three_opNorm_sq (D : Cartesian →L[ℝ] Cartesian) :
    ‖cartesianFrobenius D‖ ^ 2 ≤ 3 * ‖D‖ ^ 2 := by
  have h := gradientEntries_sq_le_three_opNorm_fderiv_sq (⇑D) (0 : Cartesian)
  rw [← cartesianFrobenius_fderiv, D.fderiv] at h
  exact h

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {p : ℝ≥0∞}

theorem memLp_cartesianFrobenius_iff {D : Y → Cartesian →L[ℝ] Cartesian} :
    MemLp (cartesianFrobenius ∘ D) p μ ↔ MemLp D p μ := by
  constructor
  · intro h
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using
      cartesianFrobenius.symm.toContinuousLinearMap.comp_memLp' h
  · intro h
    exact cartesianFrobenius.toContinuousLinearMap.comp_memLp' h

theorem memLp_cartesianFrobenius_symm_iff {A : Y → FrobeniusGradient} :
    MemLp (cartesianFrobenius.symm ∘ A) p μ ↔ MemLp A p μ := by
  simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using
    (memLp_cartesianFrobenius_iff (μ := μ) (p := p) (D := cartesianFrobenius.symm ∘ A)).symm

/-- Equivalence of the squared gradient contributions to the H¹ norm,
with constants one and three. This applies also to restricted measures. -/
theorem integral_cartesianFrobenius_sq_bounds {D : Y → Cartesian →L[ℝ] Cartesian}
    (hD : MemLp D 2 μ) :
    (∫ x, ‖D x‖ ^ 2 ∂μ) ≤ (∫ x, ‖cartesianFrobenius (D x)‖ ^ 2 ∂μ) ∧
      (∫ x, ‖cartesianFrobenius (D x)‖ ^ 2 ∂μ) ≤ 3 * (∫ x, ‖D x‖ ^ 2 ∂μ) := by
  have hF : MemLp (cartesianFrobenius ∘ D) 2 μ := memLp_cartesianFrobenius_iff.mpr hD
  have hDint := (memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).mp hD
  have hFint := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  constructor
  · exact integral_mono hDint hFint fun x => opNorm_sq_le_cartesianFrobenius_sq (D x)
  · rw [← integral_const_mul]
    exact integral_mono hFint (hDint.const_mul 3) fun x => cartesianFrobenius_sq_le_three_opNorm_sq (D x)

end DropFormation.Manuscript.AppA.Lemma03PhysicalGradient
