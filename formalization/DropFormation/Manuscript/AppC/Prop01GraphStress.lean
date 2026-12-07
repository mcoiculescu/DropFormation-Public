import DropFormation.Manuscript.AppC.Lemma02Stress
import DropFormation.Manuscript.AppC.Prop01GraphChange
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Exact divergence and weak stress on the fixed cylinder

The identities below identify the geometric coefficients in the weak
Stokes problem for Proposition C.1. The integral identity is for classical
fields and test functions.
-/

namespace DropFormation.Manuscript.AppC.Prop01GraphStress

open ContinuousLinearMap MeasureTheory Set
open Prop01GraphChange
open Lemma02Stress (frobeniusPairing)
open scoped InnerProductSpace Topology

noncomputable section

private def unitCoordinate (i : Fin 3) : Cartesian := EuclideanSpace.single i 1

/-- The Cartesian divergence of a derivative matrix is its trace. -/
theorem divergenceOf_eq_trace (A : Cartesian →L[ℝ] Cartesian) :
    divergenceOf A = LinearMap.trace ℝ Cartesian A.toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner A.toLinearMap (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [divergenceOf, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

private theorem coordinate_expansion (A : Cartesian →L[ℝ] Cartesian) (x : Cartesian) (i : Fin 3) :
    A x i = ∑ j : Fin 3, x j * A (unitCoordinate j) i := by
  have h : (∑ j : Fin 3, x j • unitCoordinate j) = x := by
    simpa only [unitCoordinate, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  have hA := congrArg ((EuclideanSpace.proj i).comp A) h
  simpa only [map_sum, map_smul, ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj,
    smul_eq_mul] using hA.symm

private theorem adjoint_coordinate (A : Cartesian →L[ℝ] Cartesian) (i j : Fin 3) :
    A.adjoint (unitCoordinate j) i = A (unitCoordinate i) j := by
  simpa [unitCoordinate, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using
    A.adjoint_inner_right (unitCoordinate i) (unitCoordinate j)

/-- Moving a right factor in the weak stress contraction transposes it. -/
theorem frobenius_comp_adjoint (S B J : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing (S.comp J.adjoint) B = frobeniusPairing S (B.comp J) := by
  change (∑ j : Fin 3, ⟪S (J.adjoint (unitCoordinate j)), B (unitCoordinate j)⟫_ℝ) =
    ∑ j : Fin 3, ⟪S (unitCoordinate j), B (J (unitCoordinate j))⟫_ℝ
  have hLeft (i j : Fin 3) : S (J.adjoint (unitCoordinate j)) i =
      ∑ k : Fin 3, J (unitCoordinate k) j * S (unitCoordinate k) i := by
    simp_rw [coordinate_expansion S (J.adjoint (unitCoordinate j)) i, adjoint_coordinate]
  have hRight (i j : Fin 3) : B (J (unitCoordinate j)) i =
      ∑ k : Fin 3, J (unitCoordinate j) k * B (unitCoordinate k) i :=
    coordinate_expansion B (J (unitCoordinate j)) i
  simp only [PiLp.inner_apply, Real.inner_apply]
  simp_rw [hLeft, hRight]
  simp only [Fin.sum_univ_three]
  ring

theorem frobenius_smul (c : ℝ) (S B : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing (c • S) B = c * frobeniusPairing S B := by
  simp only [frobeniusPairing, smul_apply, real_inner_smul_left, Finset.mul_sum]

/-- Multiplying the reference gradient by `J` recovers the physical gradient. -/
theorem fderiv_pullback_comp_inverse {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ}
    (hc : ContDiff ℝ 1 h) (hh : ∀ z, 0 < h z) {u : Cartesian → Cartesian} {x : Cartesian}
    (hu : DifferentiableAt ℝ u (graphChart hR hc.continuous hh x)) :
    (fderiv ℝ (u ∘ graphChart hR hc.continuous hh) x).comp (inverseDifferential R h x) =
      fderiv ℝ u (graphChart hR hc.continuous hh x) := by
  have hd : HasFDerivAt (graphChart hR hc.continuous hh) (differential R h x) x :=
    hasFDerivAt_graphChart hR hc.continuous hh (hc.differentiable (by norm_num) _)
  have hv := (hu.hasFDerivAt.comp x hd).fderiv
  rw [hv, ContinuousLinearMap.comp_assoc, differential_comp_inverse hR.ne' (hh _).ne',
    ContinuousLinearMap.comp_id]

/-- `tr(∇V J)` is the physical divergence at the image point. -/
theorem divergence_pullback {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ}
    (hc : ContDiff ℝ 1 h) (hh : ∀ z, 0 < h z) {u : Cartesian → Cartesian} {x : Cartesian}
    (hu : DifferentiableAt ℝ u (graphChart hR hc.continuous hh x)) :
    LinearMap.trace ℝ Cartesian
      ((fderiv ℝ (u ∘ graphChart hR hc.continuous hh) x).comp
        (inverseDifferential R h x)).toLinearMap =
      divergenceOf (fderiv ℝ u (graphChart hR hc.continuous hh x)) := by
  rw [fderiv_pullback_comp_inverse hR hc hh hu, divergenceOf_eq_trace]

/-- `(h/R)² (2 sym(∇V J) − Q I) Jᵗ`, as a tensor in reference coordinates. -/
def pulledWeakStress (R : ℝ) (h : ℝ → ℝ) (V : Cartesian → Cartesian)
    (Q : Cartesian → ℝ) (x : Cartesian) : Cartesian →L[ℝ] Cartesian :=
  (h (x 2) / R) ^ 2 • (stress 1 (Q x) ((fderiv ℝ V x).comp (inverseDifferential R h x))).comp
    (inverseDifferential R h x).adjoint

theorem pulledWeakStress_eq_cylinder {R : ℝ} (hR : R ≠ 0) {h : ℝ → ℝ}
    {x : Cartesian} (hValue : h (x 2) = R) (hSlope : deriv h (x 2) = 0)
    (V : Cartesian → Cartesian) (Q : Cartesian → ℝ) :
    pulledWeakStress R h V Q x = stress 1 (Q x) (fderiv ℝ V x) := by
  have hJ : inverseDifferential R h x = ContinuousLinearMap.id ℝ Cartesian := by
    apply ContinuousLinearMap.ext
    intro v
    ext i
    fin_cases i <;> simp [inverseDifferential, hValue, hSlope, hR]
  simp [pulledWeakStress, hValue, hR, hJ, ContinuousLinearMap.adjoint_id]

/-- On the straight ends the pulled stress has the cylinder coefficients. -/
theorem pulledWeakStress_eq_cylinder_off_Icc {R a b : ℝ} (hR : R ≠ 0) {h : ℝ → ℝ}
    (hFlat : ∀ z ∉ Icc a b, h z = R) {x : Cartesian} (hx : x 2 ∉ Icc a b)
    (V : Cartesian → Cartesian) (Q : Cartesian → ℝ) :
    pulledWeakStress R h V Q x = stress 1 (Q x) (fderiv ℝ V x) := by
  have hLocal : h =ᶠ[nhds (x 2)] (fun _ => R) :=
    Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hx) hFlat
  have hd : deriv h (x 2) = 0 := by simpa only [deriv_const] using hLocal.deriv_eq
  exact pulledWeakStress_eq_cylinder hR (hFlat (x 2) hx) hd V Q

/-- Exact transformation of the weak stress integral for smooth fields. -/
theorem integral_stress_pullback {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ}
    (hc : ContDiff ℝ 1 h) (hh : ∀ z, 0 < h z) {U : Set Cartesian} (hU : MeasurableSet U)
    {u v : Cartesian → Cartesian} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (p : Cartesian → ℝ) :
    let Θ := graphChart hR hc.continuous hh
    (∫ y in Θ '' U, frobeniusPairing (stress 1 (p y) (fderiv ℝ u y)) (fderiv ℝ v y)) =
      ∫ x in U, frobeniusPairing (pulledWeakStress R h (u ∘ Θ) (p ∘ Θ) x)
        (fderiv ℝ (v ∘ Θ) x) := by
  dsimp only
  rw [integral_graphChart hR hc hh hU]
  apply setIntegral_congr_fun hU
  intro x _
  dsimp only
  have hDu := fderiv_pullback_comp_inverse hR hc hh (x := x) (hu.differentiable_one _)
  have hDv := fderiv_pullback_comp_inverse hR hc hh (x := x) (hv.differentiable_one _)
  simp only [pulledWeakStress, frobenius_smul, frobenius_comp_adjoint, hDu, hDv, Function.comp_apply]

end

end DropFormation.Manuscript.AppC.Prop01GraphStress
