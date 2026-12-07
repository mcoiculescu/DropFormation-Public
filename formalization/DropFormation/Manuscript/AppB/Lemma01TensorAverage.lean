import DropFormation.Manuscript.AppB.Lemma01OrthogonalAction
import DropFormation.Manuscript.AppC.Lemma02Stress
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Tensor averaging for Lemma B.1

The tensor flux is pulled back by conjugation with each transverse
orthogonal map. Averaging over rotations and the reflected rotations
preserves the operator-norm bounds and the Hölder modulus. The Frobenius
pairing of the weak stress is invariant under the same conjugation.
-/

namespace DropFormation.Manuscript.AppB.Lemma01TensorAverage

open MeasureTheory Set
open Lemma01OrthogonalAction
open ScreenedPressureSlab (unitSlab)
open scoped InnerProductSpace

noncomputable section

abbrev Tensor := Cartesian →L[ℝ] Cartesian

/-- Pull back a tensor by an orthogonal change of coordinates. -/
def tensorConjugation (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) : Tensor ≃L[ℝ] Tensor :=
  A.symm.toContinuousLinearEquiv.arrowCongr A.symm.toContinuousLinearEquiv

@[simp] theorem tensorConjugation_apply (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (T : Tensor)
    (x : Cartesian) : tensorConjugation A T x = A.symm (T (A x)) := rfl

theorem tensorConjugation_symm (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) :
    (tensorConjugation A).symm = tensorConjugation A.symm := by
  ext T x
  rfl

private theorem norm_tensorConjugation_le (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (T : Tensor) :
    ‖tensorConjugation A T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro x
  simpa only [tensorConjugation_apply, A.symm.norm_map, A.norm_map] using T.le_opNorm (A x)

theorem norm_tensorConjugation (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (T : Tensor) :
    ‖tensorConjugation A T‖ = ‖T‖ := by
  refine le_antisymm (norm_tensorConjugation_le A T) ?_
  simpa only [← tensorConjugation_symm A, ContinuousLinearEquiv.symm_apply_apply] using
    norm_tensorConjugation_le A.symm (tensorConjugation A T)

theorem dist_tensorConjugation (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (T S : Tensor) :
    dist (tensorConjugation A T) (tensorConjugation A S) = dist T S := by
  simp only [dist_eq_norm, ← map_sub, norm_tensorConjugation]

theorem continuous_rotation_tensorConjugation :
    Continuous (fun p : Real.Angle × Tensor => tensorConjugation (rotation p.1) p.2) := by
  apply continuous_clm_apply.mpr
  intro w
  have hArg : Continuous (fun p : Real.Angle × Tensor => rotation p.1 w) :=
    continuous_rotation_uncurry.comp (continuous_fst.prodMk continuous_const)
  have hValue : Continuous (fun p : Real.Angle × Tensor => p.2 (rotation p.1 w)) :=
    continuous_snd.clm_apply hArg
  simpa only [Function.comp_def, tensorConjugation_apply, rotation_symm] using
    continuous_rotation_uncurry.comp ((continuous_neg.comp continuous_fst).prodMk hValue)

set_option maxHeartbeats 1200000 in
theorem continuousOn_tensorConjugation_orbit {h : ℝ → ℝ} {a : ℝ} {Φ : Cartesian → Tensor}
    (hΦ : ContinuousOn Φ (unitSlab h a)) {x : Cartesian} (hx : x ∈ unitSlab h a) :
    Continuous (fun θ : Real.Angle => tensorConjugation (rotation θ) (Φ (rotation θ x))) := by
  have hOrbit : Continuous (fun θ : Real.Angle => rotation θ x) :=
    continuous_rotation_uncurry.comp (continuous_id.prodMk continuous_const)
  have hField : Continuous (fun θ : Real.Angle => Φ (rotation θ x)) := by
    rw [← continuousOn_univ]
    exact hΦ.comp hOrbit.continuousOn (fun θ _ => (rotation_mem_unitSlab θ h a x).2 hx)
  have hPair : Continuous (fun θ : Real.Angle => (θ, Φ (rotation θ x))) :=
    continuous_id.prodMk hField
  exact Continuous.comp'
    (f := fun θ : Real.Angle => (θ, Φ (rotation θ x)))
    (g := fun p : Real.Angle × Tensor => tensorConjugation (rotation p.1) p.2)
    continuous_rotation_tensorConjugation hPair

theorem integrable_tensorConjugation_orbit {h : ℝ → ℝ} {a : ℝ} {Φ : Cartesian → Tensor}
    (hΦ : ContinuousOn Φ (unitSlab h a)) {x : Cartesian} (hx : x ∈ unitSlab h a) :
    Integrable (fun θ : Real.Angle => tensorConjugation (rotation θ) (Φ (rotation θ x))) angleHaar :=
  (continuousOn_tensorConjugation_orbit hΦ hx).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def rotationalTensorAverage (Φ : Cartesian → Tensor) (x : Cartesian) : Tensor :=
  ∫ θ : Real.Angle, tensorConjugation (rotation θ) (Φ (rotation θ x)) ∂angleHaar

/-- Both components of the transverse orthogonal group have weight one half. -/
def orthogonalTensorAverage (Φ : Cartesian → Tensor) (x : Cartesian) : Tensor :=
  (1 / 2 : ℝ) • (rotationalTensorAverage Φ x +
    tensorConjugation reflection (rotationalTensorAverage Φ (reflection x)))

private theorem tensorConjugation_rotation_add (θ φ : Real.Angle) (T : Tensor) :
    tensorConjugation (rotation (θ + φ)) T =
      tensorConjugation (rotation φ) (tensorConjugation (rotation θ) T) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [tensorConjugation_apply, rotation_symm]
  have h : -(θ + φ) = -φ + -θ := by abel
  rw [h, rotation_add θ φ, rotation_add (-φ) (-θ)]

theorem tensorConjugation_reflection_rotation (θ : Real.Angle) (T : Tensor) :
    tensorConjugation reflection (tensorConjugation (rotation (-θ)) T) =
      tensorConjugation (rotation θ) (tensorConjugation reflection T) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [tensorConjugation_apply, reflection_symm, rotation_symm, neg_neg]
  rw [reflection_rotation θ (T (rotation (-θ) (reflection x))), reflection_rotation θ x]

theorem rotationalTensorAverage_rotate {h : ℝ → ℝ} {a : ℝ} {Φ : Cartesian → Tensor}
    (hΦ : ContinuousOn Φ (unitSlab h a)) {x : Cartesian} (hx : x ∈ unitSlab h a)
    (φ : Real.Angle) : rotationalTensorAverage Φ (rotation φ x) =
      tensorConjugation (rotation (-φ)) (rotationalTensorAverage Φ x) := by
  let f (θ : Real.Angle) := tensorConjugation (rotation θ) (Φ (rotation θ x))
  have hf : Integrable f angleHaar := integrable_tensorConjugation_orbit hΦ hx
  calc
    _ = ∫ θ : Real.Angle, tensorConjugation (rotation (-φ)) (f (θ + φ)) ∂angleHaar := by
      apply integral_congr_ae
      filter_upwards with θ
      change tensorConjugation (rotation θ) (Φ (rotation θ (rotation φ x))) =
        tensorConjugation (rotation (-φ))
          (tensorConjugation (rotation (θ + φ)) (Φ (rotation (θ + φ) x)))
      rw [← tensorConjugation_rotation_add, add_neg_cancel_right, rotation_add θ φ]
    _ = tensorConjugation (rotation (-φ)) (∫ θ : Real.Angle, f (θ + φ) ∂angleHaar) :=
      (tensorConjugation (rotation (-φ))).toContinuousLinearMap.integral_comp_comm (hf.comp_add_right φ)
    _ = _ := congrArg (tensorConjugation (rotation (-φ)))
      (integral_add_right_eq_self (μ := angleHaar) f φ)

theorem orthogonalTensorAverage_rotate {h : ℝ → ℝ} {a : ℝ} {Φ : Cartesian → Tensor}
    (hΦ : ContinuousOn Φ (unitSlab h a)) {x : Cartesian} (hx : x ∈ unitSlab h a)
    (φ : Real.Angle) : orthogonalTensorAverage Φ (rotation φ x) =
      tensorConjugation (rotation (-φ)) (orthogonalTensorAverage Φ x) := by
  have hSx := (reflection_mem_unitSlab h a x).2 hx
  have hConj (T : Tensor) :
      tensorConjugation reflection (tensorConjugation (rotation φ) T) =
        tensorConjugation (rotation (-φ)) (tensorConjugation reflection T) := by
    simpa only [neg_neg] using tensorConjugation_reflection_rotation (-φ) T
  simp only [orthogonalTensorAverage, reflection_rotation φ x,
    rotationalTensorAverage_rotate hΦ hx φ, rotationalTensorAverage_rotate hΦ hSx (-φ),
    neg_neg, map_smul, map_add, hConj]

theorem orthogonalTensorAverage_reflect (Φ : Cartesian → Tensor) (x : Cartesian) :
    orthogonalTensorAverage Φ (reflection x) =
      tensorConjugation reflection (orthogonalTensorAverage Φ x) := by
  have h (T : Tensor) : tensorConjugation reflection (tensorConjugation reflection T) = T := by
    simpa only [tensorConjugation_symm, reflection_symm] using
      (tensorConjugation reflection).symm_apply_apply T
  simp only [orthogonalTensorAverage, reflection_involution, map_smul, map_add, h]
  rw [add_comm]

theorem norm_rotationalTensorAverage_le {h : ℝ → ℝ} {a K : ℝ} {Φ : Cartesian → Tensor}
    (hΦ : ∀ y ∈ unitSlab h a, ‖Φ y‖ ≤ K) {x : Cartesian} (hx : x ∈ unitSlab h a) :
    ‖rotationalTensorAverage Φ x‖ ≤ K := by
  unfold rotationalTensorAverage
  have hb : ∀ᵐ θ ∂angleHaar, ‖tensorConjugation (rotation θ) (Φ (rotation θ x))‖ ≤ K := by
    filter_upwards with θ
    rw [norm_tensorConjugation]
    exact hΦ _ ((rotation_mem_unitSlab θ h a x).2 hx)
  simpa using norm_integral_le_of_norm_le_const hb

theorem norm_orthogonalTensorAverage_le {h : ℝ → ℝ} {a K : ℝ} {Φ : Cartesian → Tensor}
    (hΦ : ∀ y ∈ unitSlab h a, ‖Φ y‖ ≤ K) {x : Cartesian} (hx : x ∈ unitSlab h a) :
    ‖orthogonalTensorAverage Φ x‖ ≤ K := by
  have hSx := (reflection_mem_unitSlab h a x).2 hx
  unfold orthogonalTensorAverage
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    _ ≤ (1 / 2 : ℝ) * (‖rotationalTensorAverage Φ x‖ + ‖rotationalTensorAverage Φ (reflection x)‖) := by
      rw [← norm_tensorConjugation reflection (rotationalTensorAverage Φ (reflection x))]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (K + K) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (norm_rotationalTensorAverage_le hΦ hx)
        (norm_rotationalTensorAverage_le hΦ hSx)) (by norm_num)
    _ = K := by ring

theorem dist_rotationalTensorAverage_le {h : ℝ → ℝ} {a : ℝ} {Φ : Cartesian → Tensor}
    (hΦ : ContinuousOn Φ (unitSlab h a)) {ω : ℝ → ℝ}
    (hω : ∀ x ∈ unitSlab h a, ∀ y ∈ unitSlab h a, dist (Φ x) (Φ y) ≤ ω (dist x y))
    {x y : Cartesian} (hx : x ∈ unitSlab h a) (hy : y ∈ unitSlab h a) :
    dist (rotationalTensorAverage Φ x) (rotationalTensorAverage Φ y) ≤ ω (dist x y) := by
  rw [dist_eq_norm]
  unfold rotationalTensorAverage
  rw [← integral_sub (integrable_tensorConjugation_orbit hΦ hx)
    (integrable_tensorConjugation_orbit hΦ hy)]
  have hb : ∀ᵐ θ ∂angleHaar,
      ‖tensorConjugation (rotation θ) (Φ (rotation θ x)) -
        tensorConjugation (rotation θ) (Φ (rotation θ y))‖ ≤ ω (dist x y) := by
    filter_upwards with θ
    rw [← dist_eq_norm, dist_tensorConjugation, ← (rotation θ).isometry.dist_eq x y]
    exact hω _ ((rotation_mem_unitSlab θ h a x).2 hx) _ ((rotation_mem_unitSlab θ h a y).2 hy)
  simpa using norm_integral_le_of_norm_le_const hb

/-- The tensor average preserves any uniform modulus, including Hölder moduli. -/
theorem dist_orthogonalTensorAverage_le {h : ℝ → ℝ} {a : ℝ} {Φ : Cartesian → Tensor}
    (hΦ : ContinuousOn Φ (unitSlab h a)) {ω : ℝ → ℝ}
    (hω : ∀ x ∈ unitSlab h a, ∀ y ∈ unitSlab h a, dist (Φ x) (Φ y) ≤ ω (dist x y))
    {x y : Cartesian} (hx : x ∈ unitSlab h a) (hy : y ∈ unitSlab h a) :
    dist (orthogonalTensorAverage Φ x) (orthogonalTensorAverage Φ y) ≤ ω (dist x y) := by
  have hxy := dist_rotationalTensorAverage_le hΦ hω hx hy
  have hSxy := dist_rotationalTensorAverage_le hΦ hω ((reflection_mem_unitSlab h a x).2 hx)
    ((reflection_mem_unitSlab h a y).2 hy)
  rw [reflection.isometry.dist_eq, dist_eq_norm] at hSxy
  rw [dist_eq_norm] at hxy
  let X := rotationalTensorAverage Φ x
  let Y := rotationalTensorAverage Φ y
  let U := tensorConjugation reflection (rotationalTensorAverage Φ (reflection x))
  let V := tensorConjugation reflection (rotationalTensorAverage Φ (reflection y))
  have hUV : ‖U - V‖ ≤ ω (dist x y) := by
    simpa only [U, V, ← map_sub, norm_tensorConjugation] using hSxy
  rw [dist_eq_norm]
  change ‖(1 / 2 : ℝ) • (X + U) - (1 / 2 : ℝ) • (Y + V)‖ ≤ ω (dist x y)
  rw [← smul_sub (1 / 2 : ℝ) (X + U) (Y + V),
    show X + U - (Y + V) = (X - Y) + (U - V) by abel,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    _ ≤ (1 / 2 : ℝ) * (‖X - Y‖ + ‖U - V‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (ω (dist x y) + ω (dist x y)) :=
      mul_le_mul_of_nonneg_left (add_le_add hxy hUV) (by norm_num)
    _ = _ := by ring

open AppC.Lemma02Stress (frobeniusPairing)

private theorem frobeniusPairing_eq_sum_basis (T S : Tensor)
    (b : OrthonormalBasis (Fin 3) ℝ Cartesian) :
    frobeniusPairing T S = ∑ j : Fin 3, ⟪T (b j), S (b j)⟫_ℝ := by
  let C := T.adjoint.comp S
  calc
    _ = LinearMap.trace ℝ Cartesian C.toLinearMap := by
      rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
      unfold frobeniusPairing
      apply Finset.sum_congr rfl
      intro j _
      rw [EuclideanSpace.basisFun_apply]
      exact (T.adjoint_inner_right _ _).symm
    _ = _ := by
      rw [LinearMap.trace_eq_sum_inner _ b]
      apply Finset.sum_congr rfl
      intro j _
      exact T.adjoint_inner_right _ _

/-- The pointwise stress contraction is independent of the orthogonal coordinates. -/
theorem frobeniusPairing_tensorConjugation (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (T S : Tensor) :
    frobeniusPairing (tensorConjugation A T) (tensorConjugation A S) = frobeniusPairing T S := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [frobeniusPairing_eq_sum_basis _ _ b, frobeniusPairing_eq_sum_basis T S (b.map A)]
  simp only [tensorConjugation_apply, LinearIsometryEquiv.inner_map_map, OrthonormalBasis.map_apply]

theorem frobeniusPairing_tensorConjugation_left (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (T S : Tensor) :
    frobeniusPairing (tensorConjugation A T) S =
      frobeniusPairing T (tensorConjugation A.symm S) := by
  simpa only [← tensorConjugation_symm A, ContinuousLinearEquiv.apply_symm_apply] using
    frobeniusPairing_tensorConjugation A T (tensorConjugation A.symm S)

/-- Contracting with a fixed test derivative is a continuous linear functional. -/
def frobeniusPairingFunctional (S : Tensor) : Tensor →L[ℝ] ℝ :=
  ∑ j : Fin 3, (innerSL ℝ (S (EuclideanSpace.single j 1))).comp
    (ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single j 1))

@[simp] theorem frobeniusPairingFunctional_apply (T S : Tensor) :
    frobeniusPairingFunctional S T = frobeniusPairing T S := by
  unfold frobeniusPairingFunctional frobeniusPairing
  rw [sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply]
  exact real_inner_comm _ _

theorem frobeniusPairing_rotationalTensorAverage {h : ℝ → ℝ} {a : ℝ}
    {Φ : Cartesian → Tensor} (hΦ : ContinuousOn Φ (unitSlab h a))
    {x : Cartesian} (hx : x ∈ unitSlab h a) (S : Tensor) :
    frobeniusPairing (rotationalTensorAverage Φ x) S =
      ∫ θ : Real.Angle, frobeniusPairing (tensorConjugation (rotation θ) (Φ (rotation θ x))) S
        ∂angleHaar := by
  simpa only [frobeniusPairingFunctional_apply, rotationalTensorAverage] using
    ((frobeniusPairingFunctional S).integral_comp_comm (integrable_tensorConjugation_orbit hΦ hx)).symm

end

end DropFormation.Manuscript.AppB.Lemma01TensorAverage
