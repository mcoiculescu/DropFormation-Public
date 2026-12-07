import DropFormation.Manuscript.AppA.Lemma02ZeroTrace
import DropFormation.Manuscript.AppB.Lemma01AverageL2
import DropFormation.Manuscript.AppB.Lemma01WeakDerivativeAction

/-!
# Orthogonal equivariance of the weak Cauchy stress

The pointwise transformation of the strain extends to an almost-everywhere
transformation of the stress associated with the weak velocity derivative.
-/

namespace DropFormation.Manuscript.AppB.Lemma01StressAction

open Filter MeasureTheory
open AppA.Lemma02ZeroTrace AppA.Lemma03LocalMollify
open Lemma01AverageL2 Lemma01TensorAverage Lemma01VectorPairing Lemma01WeakDerivativeAction
open ScreenedPressureSlab (unitSlab)
open scoped InnerProductSpace

theorem tensorConjugation_adjoint (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (D : Tensor) :
    tensorConjugation A (ContinuousLinearMap.adjoint D) =
      ContinuousLinearMap.adjoint (tensorConjugation A D) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  calc
    ⟪tensorConjugation A (ContinuousLinearMap.adjoint D) x, y⟫_ℝ =
        ⟪ContinuousLinearMap.adjoint D (A x), A y⟫_ℝ := by
      rw [tensorConjugation_apply, A.symm.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]
    _ = ⟪A x, D (A y)⟫_ℝ := ContinuousLinearMap.adjoint_inner_left D (A y) (A x)
    _ = ⟪x, tensorConjugation A D y⟫_ℝ := A.inner_map_eq_flip x (D (A y))
    _ = ⟪ContinuousLinearMap.adjoint (tensorConjugation A D) x, y⟫_ℝ :=
      (ContinuousLinearMap.adjoint_inner_left (tensorConjugation A D) y x).symm

theorem tensorConjugation_strain (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (D : Tensor) :
    tensorConjugation A (strain D) = strain (tensorConjugation A D) := by
  simp only [strain, map_smul, map_add, tensorConjugation_adjoint]

theorem tensorConjugation_stress (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (η p : ℝ) (D : Tensor) :
    tensorConjugation A (stress η p D) = stress η p (tensorConjugation A D) := by
  have hId : tensorConjugation A (ContinuousLinearMap.id ℝ Cartesian) =
      ContinuousLinearMap.id ℝ Cartesian := by
    apply ContinuousLinearMap.ext
    intro x
    exact A.symm_apply_apply x
  simp only [stress, map_add, map_smul, tensorConjugation_strain, hId]

/-- Symmetry of the velocity and scalar pressure gives symmetry of the weak stress. -/
theorem stress_tensorPull_ae_eq {h : ℝ → ℝ} {a η : ℝ}
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hOpen : IsOpen (unitSlab h a))
    (hA : ∀ x, A x ∈ unitSlab h a ↔ x ∈ unitSlab h a)
    {u : Cartesian → Cartesian} {D : Cartesian → Tensor} {p : Cartesian → ℝ}
    (hu : WeakDerivative volume (unitSlab h a) u D)
    (hD : MemLp D 2 (volume.restrict (unitSlab h a)))
    (hU : ∀ x ∈ unitSlab h a, u (A x) = A (u x))
    (hp : ∀ᵐ x ∂volume.restrict (unitSlab h a), p (A x) = p x) :
    ∀ᵐ x ∂volume.restrict (unitSlab h a),
      tensorConjugation A (stress η (p (A x)) (D (A x))) = stress η (p x) (D x) := by
  filter_upwards [tensorPull_ae_eq_of_equivariant A hOpen hA hu hD hU, hp] with x hxD hxP
  rw [tensorConjugation_stress, hxD, hxP]

/-- The prescribed scalar divergence of an equivariant weak velocity is already invariant. -/
theorem divergence_ae_eq_of_equivariant {h : ℝ → ℝ} {a : ℝ}
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hOpen : IsOpen (unitSlab h a))
    (hA : ∀ x, A x ∈ unitSlab h a ↔ x ∈ unitSlab h a)
    {u : Cartesian → Cartesian} {D : Cartesian → Tensor} {q : Cartesian → ℝ}
    (hu : WeakDerivative volume (unitSlab h a) u D)
    (hD : MemLp D 2 (volume.restrict (unitSlab h a)))
    (hU : ∀ x ∈ unitSlab h a, u (A x) = A (u x))
    (hq : (fun x => divergenceOf (D x)) =ᵐ[volume.restrict (unitSlab h a)] q) :
    ∀ᵐ x ∂volume.restrict (unitSlab h a), q (A x) = q x := by
  have hMeasure := measurePreserving_unitSlab_restrict A hOpen.measurableSet hA
  have hPull := hMeasure.quasiMeasurePreserving.ae_eq_comp hq
  filter_upwards [hq, hPull, tensorPull_ae_eq_of_equivariant A hOpen hA hu hD hU] with x hqx hqAx hDir
  change divergenceOf (D (A x)) = q (A x) at hqAx
  rw [← hqAx, ← hqx, ← divergenceOf_tensorConjugation A (D (A x)), hDir]

set_option maxHeartbeats 800000 in
theorem memLp_strain {Ω : Set Cartesian} {D : Cartesian → Tensor}
    (hD : MemLp D 2 (volume.restrict Ω)) : MemLp (fun x => strain (D x)) 2 (volume.restrict Ω) := by
  let A := hD.toLp D
  have hAe : (fun x => strain (A x)) =ᵐ[volume.restrict Ω] (fun x => strain (D x)) :=
    hD.coeFn_toLp.mono fun _ hx => congrArg strain hx
  have hStrain : MemLp (strainLp Ω A) 2 (volume.restrict Ω) := Lp.memLp (strainLp Ω A)
  exact hStrain.ae_eq ((strainLp_ae Ω A).trans hAe)

set_option maxHeartbeats 1700000 in
/-- The product pairings with the weak stress are meaningful at H¹/L² regularity. -/
theorem memLp_stress {Ω : Set Cartesian} {η : ℝ}
    {D : Cartesian → Tensor} {p : Cartesian → ℝ} (hD : MemLp D 2 (volume.restrict Ω))
    (hp : MemLp p 2 (volume.restrict Ω)) :
    MemLp (fun x => stress η (p x) (D x)) 2 (volume.restrict Ω) := by
  let I : Tensor := ContinuousLinearMap.id ℝ Cartesian
  have hpI : MemLp (fun x => p x • I) 2 (volume.restrict Ω) :=
    (ContinuousLinearMap.toSpanSingleton ℝ I).comp_memLp' hp
  have hS : MemLp (fun x => (2 * η) • strain (D x)) 2 (volume.restrict Ω) :=
    (memLp_strain hD).const_smul (2 * η)
  refine (hS.sub hpI).ae_eq (Eventually.of_forall fun x => ?_)
  change (2 * η) • strain (D x) - p x • I = stress η (p x) (D x)
  rw [stress, sub_eq_add_neg, add_comm]
  exact congrArg (fun T : Tensor => T + (2 * η) • strain (D x)) (neg_smul (p x) I).symm

end DropFormation.Manuscript.AppB.Lemma01StressAction
