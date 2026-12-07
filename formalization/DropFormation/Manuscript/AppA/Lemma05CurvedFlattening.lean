import DropFormation.Manuscript.AppA.Lemma05NormalShear
import DropFormation.Manuscript.AppA.Lemma05Statement
import DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
import DropFormation.Manuscript.AppA.Lemma03LocalMollify
import DropFormation.Manuscript.AppA.Lemma03MollifierConvergence
import DropFormation.Manuscript.AppC.Lemma02Stress
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Curved boundary flattening and perturbation bounds in Lemma A.5

Constructs the rotated tangent-plane boundary re-graphing and the scaled
flattening diffeomorphism `Θ_λ(y) = (y', y₂ + a_tan(λ y') / λ)` for any
`BoundaryChart U c R (max 2 (k + 1)) β K`, proves `ClosedPatchJets` /
`HolderData` / `LittleData` / `ForceBound` / `l2Norm` pullback and pushforward
estimates, and pulls a `LocalWeakSolution` back to the flat half-space with
explicit `O(K λ)` perturbation terms `(Φ_err, d_err, b_err)`.
-/

namespace DropFormation.Manuscript.AppA.Lemma05CurvedFlattening

open Filter Function MeasureTheory Metric Set Topology ContinuousLinearMap
open DropFormation
open DropFormation.Manuscript.AppA.Lemma05Statement
open DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
open DropFormation.Manuscript.AppA.Lemma03LocalMollify
open DropFormation.Manuscript.AppA.Lemma03MollifierConvergence
open DropFormation.Manuscript.AppA.Lemma03Translation
open DropFormation.Manuscript.AppC.Lemma02Stress
open scoped BigOperators ContDiff Convolution ENNReal InnerProductSpace NNReal Pointwise Topology

noncomputable section

/-! ## Section 1: Half-space geometry, Frobenius/isometry identities, and 2D determinant -/

section GeometryAndLinearAlgebra

/-- The flat open upper half-space `{x | 0 < x 2}`. -/
def flatHalfSpace : Set Cartesian := {x : Cartesian | 0 < x 2}

/-- The closed upper half-space `{x | 0 ≤ x 2}`. -/
def flatClosedHalfSpace : Set Cartesian := {x : Cartesian | 0 ≤ x 2}

lemma isOpen_flatHalfSpace : IsOpen flatHalfSpace :=
  isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)

lemma measurableSet_flatHalfSpace : MeasurableSet flatHalfSpace :=
  isOpen_flatHalfSpace.measurableSet

/-- Coordinate basis vector `e_i` in `ℝ³`. -/
def basis3 (i : Fin 3) : Cartesian := EuclideanSpace.single i (1 : ℝ)

/-- Coordinate basis vector `e_i` in `ℝ²`. -/
def basis2 (i : Fin 2) : Transverse := EuclideanSpace.single i (1 : ℝ)

@[simp] lemma basis3_apply (i j : Fin 3) : basis3 i j = if j = i then 1 else 0 := by
  simp [basis3, PiLp.single_apply]

@[simp] lemma basis2_apply (i j : Fin 2) : basis2 i j = if j = i then 1 else 0 := by
  simp [basis2, PiLp.single_apply]

@[simp] lemma norm_basis3 (i : Fin 3) : ‖basis3 i‖ = 1 := by
  simp [basis3, PiLp.norm_single]

@[simp] lemma norm_basis2 (i : Fin 2) : ‖basis2 i‖ = 1 := by
  simp [basis2, PiLp.norm_single]

@[simp] lemma inner_basis3_right (v : Cartesian) (i : Fin 3) : ⟪v, basis3 i⟫_ℝ = v i := by
  fin_cases i <;> simp [basis3, PiLp.inner_apply, PiLp.single_apply]

@[simp] lemma inner_basis3_left (i : Fin 3) (v : Cartesian) : ⟪basis3 i, v⟫_ℝ = v i := by
  rw [real_inner_comm, inner_basis3_right]

lemma expand_cartesian (v : Cartesian) : v = ∑ j : Fin 3, v j • basis3 j := by
  ext m
  fin_cases m <;> simp [Fin.sum_univ_three]

/-- Embed transverse point `w` at vertical height `y` in `ℝ³`. -/
def toFlatPlane (w : Transverse) (y : ℝ) : Cartesian := WithLp.toLp 2 ![w 0, w 1, y]

/-- Flat boundary pairing `∫_{ℝ²} ⟨b(w,0), ψ(w,0)⟩ dw`. -/
def flatWallPairing (b ψ : Cartesian → Cartesian) : ℝ :=
  ∫ w : Transverse, ⟪b (toFlatPlane w 0), ψ (toFlatPlane w 0)⟫_ℝ

/-- Linear projection `Cartesian →L[ℝ] Transverse` onto the first two coordinates. -/
def horizontalCLM : Cartesian →L[ℝ] Transverse :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i : Fin 2 => EuclideanSpace.proj i.castSucc)

@[simp] lemma horizontalCLM_apply (x : Cartesian) : horizontalCLM x = horizontal x := by
  ext i
  fin_cases i <;> rfl

lemma norm_horizontalCLM_le : ‖horizontalCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, ← Real.sqrt_sq (norm_nonneg (horizontalCLM x)), ← Real.sqrt_sq (norm_nonneg x)]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_three]
  have hH0 : horizontal x 0 = x 0 := rfl
  have hH1 : horizontal x 1 = x 1 := rfl
  simp only [horizontalCLM_apply]
  rw [hH0, hH1]
  linarith [sq_nonneg (x 2)]

/-- Linear embedding `toFlatPlane · y_last` as a `CLM` on `(Transverse × ℝ)`. -/
def toFlatPlaneCLM : Transverse × ℝ →L[ℝ] Cartesian :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i : Fin 3 =>
      match i with
      | 0 => (EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ Transverse ℝ)
      | 1 => (EuclideanSpace.proj (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ Transverse ℝ)
      | 2 => ContinuousLinearMap.snd ℝ Transverse ℝ)

@[simp] lemma toFlatPlaneCLM_apply (w : Transverse) (y : ℝ) :
    toFlatPlaneCLM (w, y) = toFlatPlane w y := by
  ext i
  fin_cases i <;> rfl

lemma continuous_toFlatPlane_zero : Continuous (fun w : Transverse => toFlatPlane w 0) :=
  (toFlatPlaneCLM.continuous.comp (continuous_id.prodMk continuous_const)).congr fun w =>
    toFlatPlaneCLM_apply w 0

lemma norm_toFlatPlane_zero (w : Transverse) : ‖toFlatPlane w 0‖ = ‖w‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (toFlatPlane w 0)), ← Real.sqrt_sq (norm_nonneg w)]
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_two]
  simp [toFlatPlane]

@[simp] lemma horizontal_basis3_two : horizontal (basis3 2) = 0 := by
  ext i
  fin_cases i <;> simp [horizontal, basis3]

@[simp] lemma horizontal_toFlatPlane (w : Transverse) (y : ℝ) :
    horizontal (toFlatPlane w y) = w := by
  ext i
  fin_cases i <;> rfl

lemma toFlatPlane_eq_add_smul (w : Transverse) (y : ℝ) :
    toFlatPlane w y = toFlatPlane w 0 + y • basis3 2 := by
  ext i
  fin_cases i <;> simp [toFlatPlane, basis3]

lemma eq_toFlatPlane_horizontal (z : Cartesian) :
    z = toFlatPlane (horizontal z) (z 2) := by
  ext i
  fin_cases i <;> rfl

lemma basis3_orthog_sum (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) (j k : Fin 3) :
    (∑ i : Fin 3, (e.symm (basis3 i) j) * (e.symm (basis3 i) k)) =
      if j = k then (1 : ℝ) else 0 := by
  have hEntry (i m : Fin 3) : e.symm (basis3 i) m = e (basis3 m) i := by
    have h1 := e.inner_map_map (e.symm (basis3 i)) (basis3 m)
    rw [e.apply_symm_apply, inner_basis3_left, inner_basis3_right] at h1
    exact h1.symm
  simp_rw [hEntry]
  have hInner : (∑ i : Fin 3, e (basis3 j) i * e (basis3 k) i) =
      ⟪e (basis3 j), e (basis3 k)⟫_ℝ := by
    simp only [PiLp.inner_apply, Real.inner_apply]
  rw [hInner, e.inner_map_map, inner_basis3_left, basis3_apply, eq_comm]

lemma divergenceOf_conj_isometry (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) (A : Tensor) :
    divergenceOf (e.toContinuousLinearMap.comp (A.comp e.symm.toContinuousLinearMap)) =
      divergenceOf A := by
  unfold divergenceOf
  change (∑ i : Fin 3, e (A (e.symm (basis3 i))) i) = ∑ j : Fin 3, A (basis3 j) j
  have hTerm (i : Fin 3) :
      e (A (e.symm (basis3 i))) i =
        ∑ j : Fin 3, ∑ k : Fin 3, (e.symm (basis3 i) j) * (e.symm (basis3 i) k) *
          (A (basis3 j) k) := by
    have hSymm : e.symm (basis3 i) = ∑ j : Fin 3, (e.symm (basis3 i) j) • basis3 j :=
      expand_cartesian (e.symm (basis3 i))
    have hEi : e (A (e.symm (basis3 i))) i = ⟪e (A (e.symm (basis3 i))), e (e.symm (basis3 i))⟫_ℝ := by
      rw [e.apply_symm_apply, inner_basis3_right]
    rw [hEi, e.inner_map_map (A (e.symm (basis3 i))) (e.symm (basis3 i))]
    conv_lhs => rw [hSymm]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right, inner_basis3_right]
    ring
  simp_rw [hTerm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  calc
    ∑ k : Fin 3, ∑ i : Fin 3, e.symm (basis3 i) j * e.symm (basis3 i) k * A (basis3 j) k
      = ∑ k : Fin 3, (∑ i : Fin 3, e.symm (basis3 i) j * e.symm (basis3 i) k) * A (basis3 j) k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ k : Fin 3, (if j = k then (1 : ℝ) else 0) * A (basis3 j) k := by
          refine Finset.sum_congr rfl fun k _ => by rw [basis3_orthog_sum]
    _ = A (basis3 j) j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro hj; exact absurd (Finset.mem_univ j) hj

lemma frobeniusPairing_conj_isometry (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) (S A : Tensor) :
    frobeniusPairing
        (e.toContinuousLinearMap.comp (S.comp e.symm.toContinuousLinearMap))
        (e.toContinuousLinearMap.comp (A.comp e.symm.toContinuousLinearMap)) =
      frobeniusPairing S A := by
  unfold frobeniusPairing
  change (∑ i : Fin 3, ⟪e (S (e.symm (basis3 i))), e (A (e.symm (basis3 i)))⟫_ℝ) =
    ∑ j : Fin 3, ⟪S (basis3 j), A (basis3 j)⟫_ℝ
  have hInner (i : Fin 3) :
      ⟪e (S (e.symm (basis3 i))), e (A (e.symm (basis3 i)))⟫_ℝ =
        ∑ j : Fin 3, ∑ k : Fin 3, (e.symm (basis3 i) j) * (e.symm (basis3 i) k) *
          ⟪S (basis3 j), A (basis3 k)⟫_ℝ := by
    rw [e.inner_map_map]
    have hSymm : e.symm (basis3 i) = ∑ j : Fin 3, (e.symm (basis3 i) j) • basis3 j :=
      expand_cartesian (e.symm (basis3 i))
    conv_lhs => rw [hSymm]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  simp_rw [hInner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  calc
    ∑ k : Fin 3, ∑ i : Fin 3,
        e.symm (basis3 i) j * e.symm (basis3 i) k * ⟪S (basis3 j), A (basis3 k)⟫_ℝ
      = ∑ k : Fin 3, (∑ i : Fin 3, e.symm (basis3 i) j * e.symm (basis3 i) k) *
          ⟪S (basis3 j), A (basis3 k)⟫_ℝ := by
          refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
    _ = ∑ k : Fin 3, (if j = k then (1 : ℝ) else 0) * ⟪S (basis3 j), A (basis3 k)⟫_ℝ := by
          refine Finset.sum_congr rfl fun k _ => by rw [basis3_orthog_sum]
    _ = ⟪S (basis3 j), A (basis3 j)⟫_ℝ := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro hj; exact absurd (Finset.mem_univ j) hj

lemma frobeniusPairing_comp_right_adjoint (S A J : Tensor) :
    frobeniusPairing S (A.comp J) =
      frobeniusPairing (S.comp (ContinuousLinearMap.adjoint J)) A := by
  unfold frobeniusPairing
  change (∑ i : Fin 3, ⟪S (basis3 i), A (J (basis3 i))⟫_ℝ) =
    ∑ k : Fin 3, ⟪S (ContinuousLinearMap.adjoint J (basis3 k)), A (basis3 k)⟫_ℝ
  have hExpandJ (i : Fin 3) :
      J (basis3 i) = ∑ k : Fin 3, (J (basis3 i) k) • basis3 k :=
    expand_cartesian (J (basis3 i))
  have hExpandAdj (k : Fin 3) :
      ContinuousLinearMap.adjoint J (basis3 k) =
        ∑ i : Fin 3, (J (basis3 i) k) • basis3 i := by
    ext i
    have h1 : ⟪ContinuousLinearMap.adjoint J (basis3 k), basis3 i⟫_ℝ = ⟪basis3 k, J (basis3 i)⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_left J _ _
    rw [inner_basis3_right, inner_basis3_left] at h1
    rw [h1]
    fin_cases i <;> simp [Fin.sum_univ_three]
  have hLHS :
      (∑ i : Fin 3, ⟪S (basis3 i), A (J (basis3 i))⟫_ℝ) =
        ∑ i : Fin 3, ∑ k : Fin 3, J (basis3 i) k * ⟪S (basis3 i), A (basis3 k)⟫_ℝ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [hExpandJ i, map_sum]
    simp only [map_smul, inner_sum, real_inner_smul_right]
  have hRHS :
      (∑ k : Fin 3, ⟪S (ContinuousLinearMap.adjoint J (basis3 k)), A (basis3 k)⟫_ℝ) =
        ∑ k : Fin 3, ∑ i : Fin 3, J (basis3 i) k * ⟪S (basis3 i), A (basis3 k)⟫_ℝ := by
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => rw [hExpandAdj k, map_sum]
    simp only [map_smul, sum_inner, real_inner_smul_left]
  rw [hLHS, hRHS, Finset.sum_comm]

lemma adjoint_conj_isometry (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) (A : Tensor) :
    ContinuousLinearMap.adjoint (e.toContinuousLinearMap.comp (A.comp e.symm.toContinuousLinearMap)) =
      e.toContinuousLinearMap.comp ((ContinuousLinearMap.adjoint A).comp e.symm.toContinuousLinearMap) := by
  refine ContinuousLinearMap.ext fun x => ?_
  refine ext_inner_right ℝ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  dsimp only [ContinuousLinearMap.comp_apply]
  have he : ∀ z : Cartesian, e.toContinuousLinearMap z = e z := fun _ => rfl
  have hes : ∀ z : Cartesian, e.symm.toContinuousLinearMap z = e.symm z := fun _ => rfl
  simp_rw [he, hes]
  calc
    ⟪x, e (A (e.symm y))⟫_ℝ = ⟪e (e.symm x), e (A (e.symm y))⟫_ℝ := by rw [e.apply_symm_apply]
    _ = ⟪e.symm x, A (e.symm y)⟫_ℝ := e.inner_map_map _ _
    _ = ⟪ContinuousLinearMap.adjoint A (e.symm x), e.symm y⟫_ℝ :=
        (ContinuousLinearMap.adjoint_inner_left A _ _).symm
    _ = ⟪e (ContinuousLinearMap.adjoint A (e.symm x)), e (e.symm y)⟫_ℝ :=
        (e.inner_map_map _ _).symm
    _ = ⟪e (ContinuousLinearMap.adjoint A (e.symm x)), y⟫_ℝ := by rw [e.apply_symm_apply]

lemma stress_conj_isometry (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) (η p : ℝ) (A : Tensor) :
    e.toContinuousLinearMap.comp ((stress η p A).comp e.symm.toContinuousLinearMap) =
      stress η p (e.toContinuousLinearMap.comp (A.comp e.symm.toContinuousLinearMap)) := by
  ext v
  have he : ∀ z : Cartesian, e.toContinuousLinearMap z = e z := fun _ => rfl
  have hes : ∀ z : Cartesian, e.symm.toContinuousLinearMap z = e.symm z := fun _ => rfl
  simp only [stress, strain, adjoint_conj_isometry, ContinuousLinearMap.comp_apply,
    add_apply, smul_apply, ContinuousLinearMap.id_apply]
  simp_rw [he, hes]
  simp only [map_add, map_smul, e.apply_symm_apply]

lemma frobeniusPairing_add_left (S T A : Tensor) :
    frobeniusPairing (S + T) A = frobeniusPairing S A + frobeniusPairing T A := by
  simp [frobeniusPairing, inner_add_left, Finset.sum_add_distrib]

lemma frobeniusPairing_smul_left (c : ℝ) (S A : Tensor) :
    frobeniusPairing (c • S) A = c * frobeniusPairing S A := by
  simp [frobeniusPairing, real_inner_smul_left, Finset.mul_sum]

lemma norm_frobeniusPairing_le (S A : Tensor) :
    |frobeniusPairing S A| ≤ 3 * ‖S‖ * ‖A‖ := by
  unfold frobeniusPairing
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ j : Fin 3, |⟪S (basis3 j), A (basis3 j)⟫_ℝ|
      ≤ ∑ j : Fin 3, ‖S‖ * ‖A‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj : ‖basis3 j‖ = 1 := by simp [basis3, PiLp.norm_single]
          refine (abs_real_inner_le_norm _ _).trans ?_
          calc
            ‖S (basis3 j)‖ * ‖A (basis3 j)‖
              ≤ (‖S‖ * ‖basis3 j‖) * (‖A‖ * ‖basis3 j‖) :=
                  mul_le_mul (S.le_opNorm _) (A.le_opNorm _) (norm_nonneg _) (by positivity)
            _ = ‖S‖ * ‖A‖ := by rw [hj, mul_one, mul_one]
    _ = 3 * ‖S‖ * ‖A‖ := by simp; ring

/-- 2D determinant of a linear map `M : Transverse →L[ℝ] Transverse`. -/
def det2 (M : Transverse →L[ℝ] Transverse) : ℝ :=
  M (basis2 0) 0 * M (basis2 1) 1 - M (basis2 0) 1 * M (basis2 1) 0

/-- 2D adjugate linear map of `M : Transverse →L[ℝ] Transverse`. -/
def adj2 (M : Transverse →L[ℝ] Transverse) : Transverse →L[ℝ] Transverse :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i : Fin 2 =>
      match i with
      | 0 => M (basis2 1) 1 • EuclideanSpace.proj (0 : Fin 2) -
          M (basis2 1) 0 • EuclideanSpace.proj (1 : Fin 2)
      | 1 => -(M (basis2 0) 1 • EuclideanSpace.proj (0 : Fin 2)) +
          M (basis2 0) 0 • EuclideanSpace.proj (1 : Fin 2))

lemma expand_transverse (v : Transverse) :
    v = v 0 • basis2 0 + v 1 • basis2 1 := by
  ext i
  fin_cases i <;> simp [basis2]

lemma det2_comp_adj2 (M : Transverse →L[ℝ] Transverse) :
    M.comp (adj2 M) = det2 M • ContinuousLinearMap.id ℝ Transverse := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = v 0 • basis2 0 + v 1 • basis2 1 := expand_transverse v
  have hadj : adj2 M v =
      (M (basis2 1) 1 * v 0 - M (basis2 1) 0 * v 1) • basis2 0 +
      (-M (basis2 0) 1 * v 0 + M (basis2 0) 0 * v 1) • basis2 1 := by
    ext i
    fin_cases i <;> simp [adj2, basis2]
  rw [ContinuousLinearMap.comp_apply, hadj, map_add, map_smul, map_smul,
    smul_apply, ContinuousLinearMap.id_apply]
  ext i
  fin_cases i
  · conv_rhs => rw [hv]
    simp [det2, basis2]; ring
  · conv_rhs => rw [hv]
    simp [det2, basis2]; ring

lemma adj2_comp_det2 (M : Transverse →L[ℝ] Transverse) :
    (adj2 M).comp M = det2 M • ContinuousLinearMap.id ℝ Transverse := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = v 0 • basis2 0 + v 1 • basis2 1 := expand_transverse v
  have hMv : M v = v 0 • M (basis2 0) + v 1 • M (basis2 1) := by
    conv_lhs => rw [hv, map_add, map_smul, map_smul]
  rw [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply]
  ext i
  fin_cases i
  · simp [adj2, hMv, det2]; ring
  · simp [adj2, hMv, det2]; ring

/-- Bilinear wrapper showing `adj2` is a bounded linear map on `Transverse →L[ℝ] Transverse`. -/
def adj2CLM : (Transverse →L[ℝ] Transverse) →L[ℝ] (Transverse →L[ℝ] Transverse) :=
  LinearMap.mkContinuous
    { toFun := adj2
      map_add' := fun M N => by
        ext v i
        fin_cases i <;> simp [adj2] <;> ring
      map_smul' := fun c M => by
        ext v i
        fin_cases i <;> simp [adj2] <;> ring }
    2
    (fun M => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have hNorm (i : Fin 2) : ‖M (basis2 i)‖ ≤ ‖M‖ := by
        simpa using M.le_opNorm (basis2 i)
      have hEntry (i j : Fin 2) : |M (basis2 i) j| ≤ ‖M‖ := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le (M (basis2 i)) j).trans (hNorm i)
      have hSq : ‖adj2 M v‖ ^ 2 ≤ (2 * ‖M‖ * ‖v‖) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        have hvSq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        have hA0 : |M (basis2 1) 1| ≤ ‖M‖ := hEntry 1 1
        have hA1 : |M (basis2 1) 0| ≤ ‖M‖ := hEntry 1 0
        have hB0 : |M (basis2 0) 1| ≤ ‖M‖ := hEntry 0 1
        have hB1 : |M (basis2 0) 0| ≤ ‖M‖ := hEntry 0 0
        have hSq0 : (M (basis2 1) 1 * v 0 - M (basis2 1) 0 * v 1) ^ 2 ≤
            2 * ‖M‖ ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by
          nlinarith [sq_abs (M (basis2 1) 1), sq_abs (M (basis2 1) 0),
            (sq_le_sq₀ (abs_nonneg _) (norm_nonneg M)).mpr hA0,
            (sq_le_sq₀ (abs_nonneg _) (norm_nonneg M)).mpr hA1,
            sq_nonneg (M (basis2 1) 1 * v 0 + M (basis2 1) 0 * v 1)]
        have hSq1 : (-M (basis2 0) 1 * v 0 + M (basis2 0) 0 * v 1) ^ 2 ≤
            2 * ‖M‖ ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by
          nlinarith [sq_abs (M (basis2 0) 1), sq_abs (M (basis2 0) 0),
            (sq_le_sq₀ (abs_nonneg _) (norm_nonneg M)).mpr hB0,
            (sq_le_sq₀ (abs_nonneg _) (norm_nonneg M)).mpr hB1,
            sq_nonneg (M (basis2 0) 1 * v 0 + M (basis2 0) 0 * v 1)]
        have hadj0 : adj2 M v 0 = M (basis2 1) 1 * v 0 - M (basis2 1) 0 * v 1 := by
          simp [adj2, basis2]
        have hadj1 : adj2 M v 1 = -M (basis2 0) 1 * v 0 + M (basis2 0) 0 * v 1 := by
          simp [adj2, basis2]
        rw [hadj0, hadj1]
        calc
          (M (basis2 1) 1 * v 0 - M (basis2 1) 0 * v 1) ^ 2 +
              (-M (basis2 0) 1 * v 0 + M (basis2 0) 0 * v 1) ^ 2
              ≤ 2 * ‖M‖ ^ 2 * (v 0 ^ 2 + v 1 ^ 2) + 2 * ‖M‖ ^ 2 * (v 0 ^ 2 + v 1 ^ 2) :=
                add_le_add hSq0 hSq1
          _ = 4 * ‖M‖ ^ 2 * ‖v‖ ^ 2 := by rw [← hvSq]; ring
          _ = (2 * ‖M‖ * ‖v‖) ^ 2 := by ring
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hSq)

lemma norm_adj2CLM_le : ‖adj2CLM‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- If `∀ v, c * ‖v‖ ≤ ‖M v‖` with `0 < c`, then `c ^ 2 ≤ |det2 M|`. -/
lemma abs_det2_ge_sq_of_coercive {M : Transverse →L[ℝ] Transverse} {c : ℝ} (hc : 0 < c)
    (hM : ∀ v : Transverse, c * ‖v‖ ≤ ‖M v‖) : c ^ 2 ≤ |det2 M| := by
  let u₁ := M (basis2 0)
  let u₂ := M (basis2 1)
  have hb0 : ‖basis2 0‖ = 1 := by simp [basis2, PiLp.norm_single]
  have hu1_ge : c ≤ ‖u₁‖ := by simpa [u₁, hb0] using hM (basis2 0)
  have hu1_pos : 0 < ‖u₁‖ := hc.trans_le hu1_ge
  let v : Transverse := (‖u₁‖ ^ 2) • basis2 1 - ⟪u₁, u₂⟫_ℝ • basis2 0
  have hv_sq : ‖v‖ ^ 2 = ‖u₁‖ ^ 4 + ⟪u₁, u₂⟫_ℝ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [v, basis2]; ring
  have hMv : M v = (‖u₁‖ ^ 2) • u₂ - ⟪u₁, u₂⟫_ℝ • u₁ := by
    simp [v, u₁, u₂, map_sub, map_smul]
  have hMv_sq : ‖M v‖ ^ 2 = ‖u₁‖ ^ 2 * (det2 M) ^ 2 := by
    rw [hMv, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hU1 : ‖u₁‖ ^ 2 = u₁ 0 ^ 2 + u₁ 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hInn : ⟪u₁, u₂⟫_ℝ = u₁ 0 * u₂ 0 + u₁ 1 * u₂ 1 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    change (‖u₁‖ ^ 2 * u₂ 0 - ⟪u₁, u₂⟫_ℝ * u₁ 0) ^ 2 +
        (‖u₁‖ ^ 2 * u₂ 1 - ⟪u₁, u₂⟫_ℝ * u₁ 1) ^ 2 =
      ‖u₁‖ ^ 2 * (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) ^ 2
    rw [hInn]
    conv_lhs => rw [hU1]
    rw [hU1]
    ring
  have hCoerc : c ^ 2 * ‖v‖ ^ 2 ≤ ‖M v‖ ^ 2 := by
    have := (sq_le_sq₀ (by positivity) (norm_nonneg (M v))).mpr (hM v)
    simpa [mul_pow] using this
  rw [hv_sq, hMv_sq] at hCoerc
  have hDiv : c ^ 2 * ‖u₁‖ ^ 2 ≤ (det2 M) ^ 2 := by
    have h1 : c ^ 2 * ‖u₁‖ ^ 4 ≤ ‖u₁‖ ^ 2 * (det2 M) ^ 2 := by
      nlinarith [sq_nonneg c, sq_nonneg ⟪u₁, u₂⟫_ℝ]
    nlinarith [sq_pos_of_pos hu1_pos]
  have hSqLe : (c ^ 2) ^ 2 ≤ (det2 M) ^ 2 := by
    have : c ^ 2 ≤ ‖u₁‖ ^ 2 := (sq_le_sq₀ hc.le hu1_pos.le).mpr hu1_ge
    nlinarith [sq_nonneg c]
  rw [← sq_abs (det2 M)] at hSqLe
  exact (sq_le_sq₀ (sq_nonneg c) (abs_nonneg _)).mp hSqLe

/-- Bilinear polarization of `det2`, satisfying `det2Bilin M M = det2 M`. -/
def det2Bilin :
    (Transverse →L[ℝ] Transverse) →L[ℝ] (Transverse →L[ℝ] Transverse) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun M =>
        { toFun := fun N => M (basis2 0) 0 * N (basis2 1) 1 - M (basis2 0) 1 * N (basis2 1) 0
          map_add' := fun N₁ N₂ => by simp; ring
          map_smul' := fun c N => by simp; ring }
      map_add' := fun M₁ M₂ => by ext N; simp; ring
      map_smul' := fun c M => by ext N; simp; ring }
    2
    (fun M N => by
      have hM0 : |M (basis2 0) 0| ≤ ‖M‖ := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le (M (basis2 0)) 0).trans (by simpa using M.le_opNorm (basis2 0))
      have hM1 : |M (basis2 0) 1| ≤ ‖M‖ := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le (M (basis2 0)) 1).trans (by simpa using M.le_opNorm (basis2 0))
      have hN0 : |N (basis2 1) 0| ≤ ‖N‖ := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le (N (basis2 1)) 0).trans (by simpa using N.le_opNorm (basis2 1))
      have hN1 : |N (basis2 1) 1| ≤ ‖N‖ := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le (N (basis2 1)) 1).trans (by simpa using N.le_opNorm (basis2 1))
      change |M (basis2 0) 0 * N (basis2 1) 1 - M (basis2 0) 1 * N (basis2 1) 0| ≤ 2 * ‖M‖ * ‖N‖
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      calc
        |M (basis2 0) 0| * |N (basis2 1) 1| + |M (basis2 0) 1| * |N (basis2 1) 0|
          ≤ ‖M‖ * ‖N‖ + ‖M‖ * ‖N‖ := add_le_add
              (mul_le_mul hM0 hN1 (abs_nonneg _) (norm_nonneg M))
              (mul_le_mul hM1 hN0 (abs_nonneg _) (norm_nonneg M))
        _ = 2 * ‖M‖ * ‖N‖ := by ring)

@[simp] lemma det2Bilin_self (M : Transverse →L[ℝ] Transverse) : det2Bilin M M = det2 M := rfl

/-- `ContinuousLinearMap.det` on `Transverse` equals `det2`. -/
lemma det_eq_det2 (M : Transverse →L[ℝ] Transverse) : M.det = det2 M := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hDet : M.det = (LinearMap.toMatrix b b M.toLinearMap).det :=
    (LinearMap.det_toMatrix b M.toLinearMap).symm
  rw [hDet, Matrix.det_fin_two]
  have hEntry (i j : Fin 2) : LinearMap.toMatrix b b M.toLinearMap i j = M (basis2 j) i := by
    rw [LinearMap.toMatrix_apply]
    simp [b, basis2]
  simp_rw [hEntry, det2]
  ring

end GeometryAndLinearAlgebra

/-! ## Section 2: HolderData and LittleTop algebra combinators -/

section HolderAndLittleAlgebra

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma closedPatchJets_cast_holderBudget {U : Set E} {f : E → F} :
    ∀ {m n : ℕ} (h : m = n) (J : ClosedPatchJets U f m) {β B : ℝ},
      HolderBudget J β B → HolderBudget (h ▸ J) β B := by
  intro m n h J β B hJ
  subst h
  exact hJ

lemma closedPatchJets_cast_littleTop {U : Set E} {f : E → F} :
    ∀ {m n : ℕ} (h : m = n) (J : ClosedPatchJets U f m) {β : ℝ},
      LittleTop J β → LittleTop (h ▸ J) β := by
  intro m n h J β hL
  subst h
  exact hL

lemma value_eq_curryFin0 {U : Set E} {f : E → F} {k : ℕ}
    (J : ClosedPatchJets U f k) (x : E) :
    J.value x = (continuousMultilinearCurryFin0 ℝ E F) (J.jet 0 x) := by
  change J.jet 0 x Fin.elim0 = J.jet 0 x _
  exact congrArg (J.jet 0 x) (Subsingleton.elim _ _)

lemma closedPatchJets_jet_unique {U : Set E} {f g : E → F} {k : ℕ}
    (J₁ : ClosedPatchJets U f k) (J₂ : ClosedPatchJets U g k) (hfg : EqOn f g U)
    {j : ℕ} (hj : j ≤ k) {x : E} (hx : x ∈ closure U) :
    J₁.jet j x = J₂.jet j x := by
  have hOnU : EqOn (J₁.jet j) (J₂.jet j) U := fun y hy => by
    rw [J₁.agree j hj hy, J₂.agree j hj hy]
    exact iteratedFDerivWithin_congr hfg hy j
  exact hOnU.of_subset_closure (J₁.continuous j hj) (J₂.continuous j hj) subset_closure Subset.rfl hx

lemma holderBudget_transfer {U : Set E} {f g : E → F} {k : ℕ}
    {J : ClosedPatchJets U f k} {hEq : EqOn f g U} {β B : ℝ}
    (hJ : HolderBudget J β B) : HolderBudget (J.transfer hEq) β B := by
  obtain ⟨M, H, hB, hSum⟩ := hJ
  exact ⟨M, H, ⟨hB.M_nonneg, hB.H_nonneg, hB.jet_le, hB.increment_le⟩, hSum⟩

lemma holderBudget_derivative {U : Set E} {f : E → F} {k : ℕ}
    {J : ClosedPatchJets U f (k + 1)} {β B : ℝ} (hJ : HolderBudget J β B) :
    HolderBudget J.derivative β B := by
  obtain ⟨M, H, hB, hSum⟩ := hJ
  refine ⟨fun m => M (m + 1), H, hB.derivative, ?_⟩
  rw [Finset.sum_range_succ'] at hSum
  linarith [hB.M_nonneg 0 (Nat.zero_le _)]

lemma holderData_congr {U : Set E} {f g : E → F} {k : ℕ} {β B : ℝ}
    (hfg : EqOn f g U) (hf : HolderData U f k β B) : HolderData U g k β B := by
  obtain ⟨J, hJ⟩ := hf
  exact ⟨J.transfer hfg, holderBudget_transfer hJ⟩

lemma holderData_mono {U : Set E} {f : E → F} {k : ℕ} {β B₁ B₂ : ℝ}
    (h : HolderData U f k β B₁) (hB : B₁ ≤ B₂) : HolderData U f k β B₂ := by
  obtain ⟨J, hJ⟩ := h
  exact ⟨J, holderBudget_mono hJ hB⟩

lemma holderData_restrict {U V : Set E} {f : E → F} {k : ℕ} {β B : ℝ}
    (hV : IsOpen V) (hVU : V ⊆ U) (hf : HolderData U f k β B) : HolderData V f k β B := by
  obtain ⟨J, M, H, hB, hSum⟩ := hf
  exact ⟨J.restrict hV hVU, M, H, hB.restrict hV hVU, hSum⟩

lemma holderData_ofLe_convex {U : Set E} (hConv : Convex ℝ U) {f : E → F} {m k : ℕ}
    (hm : m ≤ k) {β B : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hf : HolderData U f k β B) :
    HolderData U f m β (4 * B) := by
  obtain ⟨J, hJ⟩ := hf
  exact ⟨closedPatchJetsOfLe J hm, holderBudget_ofLe_convex hConv J hβ₀ hβ₁ hJ hm⟩

lemma holderData_const {U : Set E} (hU : IsOpen U) (c : F) (k : ℕ) {β : ℝ} :
    HolderData U (fun _ => c) k β ‖c‖ :=
  ⟨closedPatchJetsConst hU c k, holderBudget_closedPatchJetsConst hU c k⟩

lemma holderData_zero {U : Set E} (hU : IsOpen U) (k : ℕ) {β : ℝ} :
    HolderData U (0 : E → F) k β 0 := by
  have h : HolderData U (fun _ : E => (0 : F)) k β 0 := by
    simpa only [norm_zero] using holderData_const hU (0 : F) k (β := β)
  exact holderData_congr (fun _ _ => rfl) h

lemma holderData_add {U : Set E} {f g : E → F} {k : ℕ} {β Bf Bg : ℝ}
    (hf : HolderData U f k β Bf) (hg : HolderData U g k β Bg) :
    HolderData U (f + g) k β (Bf + Bg) := by
  obtain ⟨Jf, hJf⟩ := hf
  obtain ⟨Jg, hJg⟩ := hg
  exact ⟨closedPatchJetsAdd Jf Jg, holderBudget_closedPatchJetsAdd hJf hJg⟩

lemma holderData_compCLM {F₁ F₂ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {U : Set E} (L : F₁ →L[ℝ] F₂)
    {f : E → F₁} {k : ℕ} {β B : ℝ} (hf : HolderData U f k β B) :
    HolderData U (fun x => L (f x)) k β (‖L‖ * B) := by
  obtain ⟨Jf, hJf⟩ := hf
  exact ⟨closedPatchJetsCompCLM L Jf, holderBudget_closedPatchJetsCompCLM L hJf⟩

lemma holderData_sub {U : Set E} {f g : E → F} {k : ℕ} {β Bf Bg : ℝ}
    (hf : HolderData U f k β Bf) (hg : HolderData U g k β Bg) :
    HolderData U (f - g) k β (Bf + Bg) := by
  let negL : F →L[ℝ] F := (-1 : ℝ) • ContinuousLinearMap.id ℝ F
  have hNegNorm : ‖negL‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simp [negL]
  have hNeg : HolderData U (-g) k β Bg := by
    have := holderData_compCLM negL hg
    have hBg0 : 0 ≤ Bg := holderBudget_nonneg hg.choose_spec
    exact holderData_mono (holderData_congr (fun x _ => by simp [negL]) this)
      (by simpa [one_mul] using mul_le_mul_of_nonneg_right hNegNorm hBg0)
  exact holderData_congr (fun x _ => (sub_eq_add_neg (f x) (g x)).symm) (holderData_add hf hNeg)

lemma holderData_fderivWithin {U : Set E} {f : E → F} {k : ℕ} {β B : ℝ}
    (hf : HolderData U f (k + 1) β B) :
    HolderData U (fderivWithin ℝ f U) k β B := by
  obtain ⟨J, hJ⟩ := hf
  exact ⟨J.derivative, holderBudget_derivative hJ⟩

/-- Pointwise bound on `‖f x‖` from `HolderData U f k β B`. -/
lemma norm_le_of_holderData {U : Set E} {f : E → F} {k : ℕ} {β B : ℝ}
    (hf : HolderData U f k β B) {x : E} (hx : x ∈ U) : ‖f x‖ ≤ B := by
  obtain ⟨J, M, H, hBound, hSum⟩ := hf
  have hM0 : M 0 ≤ B := by
    have hSum0 : M 0 ≤ ∑ j ∈ Finset.range (k + 1), M j :=
      Finset.single_le_sum
        (fun j hj => hBound.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        (Finset.mem_range.mpr (Nat.zero_lt_succ k))
    linarith [hBound.H_nonneg]
  rw [← J.value_eq hx, value_eq_curryFin0 J x, LinearIsometryEquiv.norm_map]
  exact (hBound.jet_le 0 (Nat.zero_le _) x (subset_closure hx)).trans hM0

/-- Pointwise bound on `‖J.jet m x‖` from `HolderBudget J β B`. -/
lemma norm_jet_le_of_holderBudget {U : Set E} {f : E → F} {k : ℕ}
    {J : ClosedPatchJets U f k} {β B : ℝ} (hJ : HolderBudget J β B)
    {m : ℕ} (hm : m ≤ k) {x : E} (hx : x ∈ closure U) : ‖J.jet m x‖ ≤ B := by
  obtain ⟨M, H, hBound, hSum⟩ := hJ
  have hMm : M m ≤ B := by
    have hSm : M m ≤ ∑ j ∈ Finset.range (k + 1), M j :=
      Finset.single_le_sum
        (fun j hj => hBound.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    linarith [hBound.H_nonneg]
  exact (hBound.jet_le m hm x hx).trans hMm

/-- Pointwise bound on `‖iteratedFDerivWithin ℝ m f U x‖` for `m ≤ k` from `HolderData`. -/
lemma norm_iteratedFDerivWithin_le_of_holderData {U : Set E} {f : E → F} {k : ℕ} {β B : ℝ}
    (hf : HolderData U f k β B) {m : ℕ} (hm : m ≤ k) {x : E} (hx : x ∈ U) :
    ‖iteratedFDerivWithin ℝ m f U x‖ ≤ B := by
  obtain ⟨J, hJ⟩ := hf
  rw [← J.agree m hm hx]
  exact norm_jet_le_of_holderBudget hJ hm (subset_closure hx)

/-- `HolderBudget` of order `0` from continuous boundary extension, bound `M₀`, and `L`-Lipschitz on `closure U`. -/
lemma holderBudget_zero_of_lipschitz {U : Set E} (hU : IsOpen U) {f f₀ : E → F}
    (hCont : ContinuousOn f₀ (closure U)) (hEq : EqOn f₀ f U)
    {β M₀ L D : ℝ} (_hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hM₀ : 0 ≤ M₀) (hL : 0 ≤ L) (_hD : 0 ≤ D)
    (hBd : ∀ x ∈ closure U, ‖f₀ x‖ ≤ M₀)
    (hDiam : ∀ x ∈ closure U, ∀ y ∈ closure U, dist x y ≤ D)
    (hLip : ∀ x ∈ closure U, ∀ y ∈ closure U, ‖f₀ x - f₀ y‖ ≤ L * dist x y) :
    HolderBudget (closedPatchJetsZero hU hCont hEq) β (M₀ + L * D ^ (1 - β)) := by
  refine ⟨fun _ => M₀, L * D ^ (1 - β), ⟨fun _ _ => hM₀, by positivity, ?_, ?_⟩, ?_⟩
  · intro j hj x hx
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    change ‖(continuousMultilinearCurryFin0 ℝ E F).symm (f₀ x)‖ ≤ M₀
    rw [LinearIsometryEquiv.norm_map]
    exact hBd x hx
  · intro x hx y hy hxy
    change ‖(continuousMultilinearCurryFin0 ℝ E F).symm (f₀ x) -
        (continuousMultilinearCurryFin0 ℝ E F).symm (f₀ y)‖ ≤ L * D ^ (1 - β) * dist x y ^ β
    rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
    have hd_pos : 0 < dist x y := dist_pos.mpr hxy
    have hPow : dist x y ^ (1 - β) ≤ D ^ (1 - β) :=
      Real.rpow_le_rpow dist_nonneg (hDiam x hx y hy) (sub_nonneg.mpr hβ₁)
    have hSplit : dist x y = dist x y ^ (1 - β) * dist x y ^ β := by
      rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
    calc
      ‖f₀ x - f₀ y‖ ≤ L * dist x y := hLip x hx y hy
      _ = L * dist x y ^ (1 - β) * dist x y ^ β := by
          conv_lhs => rw [hSplit]
          ring
      _ ≤ L * D ^ (1 - β) * dist x y ^ β :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hL)
            (Real.rpow_nonneg dist_nonneg _)
  · simp [Finset.range_one]

/-- `HolderBudget` of order `0` from `β`-Hölder directly on `closure U`. -/
lemma holderBudget_zero_of_holder {U : Set E} (hU : IsOpen U) {f f₀ : E → F}
    (hCont : ContinuousOn f₀ (closure U)) (hEq : EqOn f₀ f U)
    {β M₀ H₀ : ℝ} (hM₀ : 0 ≤ M₀) (hH₀ : 0 ≤ H₀)
    (hBd : ∀ x ∈ closure U, ‖f₀ x‖ ≤ M₀)
    (hHold : ∀ x ∈ closure U, ∀ y ∈ closure U, ‖f₀ x - f₀ y‖ ≤ H₀ * dist x y ^ β) :
    HolderBudget (closedPatchJetsZero hU hCont hEq) β (M₀ + H₀) := by
  refine ⟨fun _ => M₀, H₀, ⟨fun _ _ => hM₀, hH₀, ?_, ?_⟩, ?_⟩
  · intro j hj x hx
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    change ‖(continuousMultilinearCurryFin0 ℝ E F).symm (f₀ x)‖ ≤ M₀
    rw [LinearIsometryEquiv.norm_map]
    exact hBd x hx
  · intro x hx y hy _
    change ‖(continuousMultilinearCurryFin0 ℝ E F).symm (f₀ x) -
        (continuousMultilinearCurryFin0 ℝ E F).symm (f₀ y)‖ ≤ H₀ * dist x y ^ β
    rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
    exact hHold x hx y hy
  · simp [Finset.range_one]

/-! ### Little Hölder (`LittleTop` and `LittleData`) algebra -/

lemma littleTop_congr {U : Set E} {f g : E → F} {k : ℕ} {β : ℝ}
    (J₁ : ClosedPatchJets U f k) (J₂ : ClosedPatchJets U g k)
    (hfg : EqOn f g U) (hL : LittleTop J₁ β) : LittleTop J₂ β := by
  intro ε hε
  obtain ⟨δ, hδ, hMod⟩ := hL ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  rw [← closedPatchJets_jet_unique J₁ J₂ hfg le_rfl hx,
    ← closedPatchJets_jet_unique J₁ J₂ hfg le_rfl hy]
  exact hMod x hx y hy hxy

lemma littleTop_restrict {U V : Set E} {f : E → F} {k : ℕ} {β : ℝ}
    (J : ClosedPatchJets U f k) (hL : LittleTop J β)
    (hV : IsOpen V) (hVU : V ⊆ U) : LittleTop (J.restrict hV hVU) β := by
  intro ε hε
  obtain ⟨δ, hδ, hMod⟩ := hL ε hε
  exact ⟨δ, hδ, fun x hx y hy hxy =>
    hMod x (closure_mono hVU hx) y (closure_mono hVU hy) hxy⟩

lemma littleData_restrict {U V : Set E} {f : E → F} {k : ℕ} {β : ℝ}
    (hV : IsOpen V) (hVU : V ⊆ U) (hf : LittleData U f k β) : LittleData V f k β := by
  obtain ⟨J, hJ⟩ := hf
  exact ⟨J.restrict hV hVU, littleTop_restrict J hJ hV hVU⟩

lemma littleData_congr {U : Set E} {f g : E → F} {k : ℕ} {β : ℝ}
    (hfg : EqOn f g U) (hf : LittleData U f k β) : LittleData U g k β := by
  obtain ⟨J, hJ⟩ := hf
  exact ⟨J.transfer hfg, littleTop_congr J (J.transfer hfg) hfg hJ⟩

lemma littleTop_iff_derivative {U : Set E} {f : E → F} {k : ℕ} {β : ℝ}
    (J : ClosedPatchJets U f (k + 1)) : LittleTop J β ↔ LittleTop J.derivative β := by
  constructor
  · intro hL ε hε
    obtain ⟨δ, hδ, hMod⟩ := hL ε hε
    refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
    change ‖continuousMultilinearCurryRightEquiv' ℝ k E F (J.jet (k + 1) x) -
        continuousMultilinearCurryRightEquiv' ℝ k E F (J.jet (k + 1) y)‖ ≤ ε * dist x y ^ β
    rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
    exact hMod x hx y hy hxy
  · intro hL ε hε
    obtain ⟨δ, hδ, hMod⟩ := hL ε hε
    refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
    have hEq := hMod x hx y hy hxy
    change ‖continuousMultilinearCurryRightEquiv' ℝ k E F (J.jet (k + 1) x) -
        continuousMultilinearCurryRightEquiv' ℝ k E F (J.jet (k + 1) y)‖ ≤ _ at hEq
    rwa [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map] at hEq

lemma littleTop_closedPatchJetsOfFDeriv {U : Set E} {f f₀ : E → F} {f' : E → E →L[ℝ] F} {k : ℕ}
    (hCont : ContinuousOn f₀ (closure U)) (hEq₀ : EqOn f₀ f U)
    (hDeriv : ∀ x ∈ U, HasFDerivWithinAt f (f' x) U x)
    {J' : ClosedPatchJets U f' k} {β : ℝ} (hL' : LittleTop J' β) :
    LittleTop (closedPatchJetsOfFDeriv hCont hEq₀ hDeriv J') β := by
  rw [littleTop_iff_derivative]
  refine littleTop_congr J' (closedPatchJetsOfFDeriv hCont hEq₀ hDeriv J').derivative ?_ hL'
  intro x hx
  exact ((hDeriv x hx).fderivWithin (J'.isOpen.uniqueDiffOn x hx)).symm

lemma littleTop_of_lt_convex {U : Set E} (hConv : Convex ℝ U) {f : E → F} {k : ℕ}
    (J : ClosedPatchJets U f k) {β B : ℝ} (_hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hJ : HolderBudget J β B) {m : ℕ} (hm : m < k) :
    LittleTop (closedPatchJetsOfLe J hm.le) β := by
  obtain ⟨M, _, hBound, _⟩ := hJ
  have hMnn : 0 ≤ M (m + 1) := hBound.M_nonneg (m + 1) hm
  have hExp : 0 < 1 - β := sub_pos.mpr hβ₁
  intro ε hε
  let δ : ℝ := (ε / (M (m + 1) + 1)) ^ (1 - β)⁻¹
  refine ⟨δ, Real.rpow_pos_of_pos (div_pos hε (by linarith)) _, fun x hx y hy hxy => ?_⟩
  change ‖J.jet m x - J.jet m y‖ ≤ ε * dist x y ^ β
  rcases eq_or_ne x y with rfl | hne
  · rw [sub_self, norm_zero]
    exact mul_nonneg hε.le (Real.rpow_nonneg dist_nonneg _)
  · have hDistPos : 0 < dist x y := dist_pos.mpr hne
    have hLip : ‖J.jet m x - J.jet m y‖ ≤ M (m + 1) * dist x y :=
      norm_jet_sub_le_lipschitz_of_convex hConv J hBound hm hx hy
    have hPowLe : dist x y ^ (1 - β) ≤ δ ^ (1 - β) :=
      Real.rpow_le_rpow dist_nonneg hxy.le hExp.le
    have hDeltaPow : δ ^ (1 - β) = ε / (M (m + 1) + 1) := by
      dsimp [δ]
      rw [← Real.rpow_mul (div_pos hε (by linarith)).le, inv_mul_cancel₀ hExp.ne', Real.rpow_one]
    have hSplit : dist x y = dist x y ^ (1 - β) * dist x y ^ β := by
      rw [← Real.rpow_add hDistPos, sub_add_cancel, Real.rpow_one]
    have hCoeff : M (m + 1) * dist x y ^ (1 - β) ≤ ε :=
      calc
        M (m + 1) * dist x y ^ (1 - β)
            ≤ M (m + 1) * (ε / (M (m + 1) + 1)) :=
              mul_le_mul_of_nonneg_left (hPowLe.trans_eq hDeltaPow) hMnn
        _ = (M (m + 1) / (M (m + 1) + 1)) * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right
              ((div_le_one (by linarith)).mpr (by linarith)) hε.le
        _ = ε := one_mul ε
    calc
      ‖J.jet m x - J.jet m y‖ ≤ M (m + 1) * dist x y := hLip
      _ = (M (m + 1) * dist x y ^ (1 - β)) * dist x y ^ β := by
          conv_lhs => rw [hSplit]
          ring
      _ ≤ ε * dist x y ^ β := mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg dist_nonneg _)

lemma littleTop_of_le_convex {U : Set E} (hConv : Convex ℝ U) {f : E → F} {k : ℕ}
    (J : ClosedPatchJets U f k) {β B : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hJ : HolderBudget J β B) (hL : LittleTop J β) {m : ℕ} (hm : m ≤ k) :
    LittleTop (closedPatchJetsOfLe J hm) β := by
  rcases lt_or_eq_of_le hm with hlt | rfl
  · exact littleTop_of_lt_convex hConv J hβ₀ hβ₁ hJ hlt
  · exact hL

lemma littleTop_zero_of_lipschitz {U : Set E} (hU : IsOpen U) {f f₀ : E → F}
    (hCont : ContinuousOn f₀ (closure U)) (hEq : EqOn f₀ f U)
    {β L : ℝ} (hβ₁ : β < 1) (hL : 0 ≤ L)
    (hLip : ∀ x ∈ closure U, ∀ y ∈ closure U, ‖f₀ x - f₀ y‖ ≤ L * dist x y) :
    LittleTop (closedPatchJetsZero hU hCont hEq) β := by
  have hExp : 0 < 1 - β := sub_pos.mpr hβ₁
  intro ε hε
  let δ : ℝ := (ε / (L + 1)) ^ (1 - β)⁻¹
  refine ⟨δ, Real.rpow_pos_of_pos (div_pos hε (by linarith)) _, fun x hx y hy hxy => ?_⟩
  change ‖(continuousMultilinearCurryFin0 ℝ E F).symm (f₀ x) -
      (continuousMultilinearCurryFin0 ℝ E F).symm (f₀ y)‖ ≤ ε * dist x y ^ β
  rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
  rcases eq_or_ne x y with rfl | hne
  · rw [sub_self, norm_zero]
    exact mul_nonneg hε.le (Real.rpow_nonneg dist_nonneg _)
  · have hDistPos : 0 < dist x y := dist_pos.mpr hne
    have hPowLe : dist x y ^ (1 - β) ≤ δ ^ (1 - β) :=
      Real.rpow_le_rpow dist_nonneg hxy.le hExp.le
    have hDeltaPow : δ ^ (1 - β) = ε / (L + 1) := by
      dsimp [δ]
      rw [← Real.rpow_mul (div_pos hε (by linarith)).le, inv_mul_cancel₀ hExp.ne', Real.rpow_one]
    have hSplit : dist x y = dist x y ^ (1 - β) * dist x y ^ β := by
      rw [← Real.rpow_add hDistPos, sub_add_cancel, Real.rpow_one]
    have hCoeff : L * dist x y ^ (1 - β) ≤ ε :=
      calc
        L * dist x y ^ (1 - β) ≤ L * (ε / (L + 1)) :=
          mul_le_mul_of_nonneg_left (hPowLe.trans_eq hDeltaPow) hL
        _ = (L / (L + 1)) * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) hε.le
        _ = ε := one_mul ε
    calc
      ‖f₀ x - f₀ y‖ ≤ L * dist x y := hLip x hx y hy
      _ = (L * dist x y ^ (1 - β)) * dist x y ^ β := by conv_lhs => rw [hSplit]; ring
      _ ≤ ε * dist x y ^ β := mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg dist_nonneg _)

lemma littleTop_closedPatchJetsConst {U : Set E} (hU : IsOpen U) (c : F) (k : ℕ) {β : ℝ} :
    LittleTop (closedPatchJetsConst hU c k) β := by
  intro ε hε
  refine ⟨1, zero_lt_one, fun x _ y _ _ => ?_⟩
  cases k <;> simp [closedPatchJetsConst, mul_nonneg hε.le (Real.rpow_nonneg dist_nonneg _)]

lemma littleData_const {U : Set E} (hU : IsOpen U) (c : F) (k : ℕ) {β : ℝ} :
    LittleData U (fun _ => c) k β :=
  ⟨closedPatchJetsConst hU c k, littleTop_closedPatchJetsConst hU c k⟩

lemma littleTop_closedPatchJetsCompCLM {F₁ F₂ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (L : F₁ →L[ℝ] F₂) {U : Set E} {f : E → F₁}
    {k : ℕ} {J : ClosedPatchJets U f k} {β : ℝ} (hL : LittleTop J β) :
    LittleTop (closedPatchJetsCompCLM L J) β := by
  intro ε hε
  obtain ⟨δ, hδ, hMod⟩ := hL (ε / (‖L‖ + 1)) (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  let compMap := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => E) F₁ F₂ L
  change ‖compMap (J.jet k x) - compMap (J.jet k y)‖ ≤ ε * dist x y ^ β
  rw [← compMap.map_sub]
  have h1 := L.norm_compContinuousMultilinearMap_le (J.jet k x - J.jet k y)
  have h2 := mul_le_mul_of_nonneg_left (hMod x hx y hy hxy) (norm_nonneg L)
  have h3 : ‖L‖ * (ε / (‖L‖ + 1)) ≤ ε :=
    calc
      ‖L‖ * (ε / (‖L‖ + 1)) = (‖L‖ / (‖L‖ + 1)) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right
            ((div_le_one (by positivity)).mpr (by linarith [norm_nonneg L])) hε.le
      _ = ε := one_mul ε
  exact h1.trans (h2.trans (by
    calc
      ‖L‖ * (ε / (‖L‖ + 1) * dist x y ^ β) = (‖L‖ * (ε / (‖L‖ + 1))) * dist x y ^ β := by ring
      _ ≤ ε * dist x y ^ β := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg dist_nonneg _)))

lemma littleData_compCLM {F₁ F₂ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (L : F₁ →L[ℝ] F₂) {U : Set E} {f : E → F₁}
    {k : ℕ} {β : ℝ} (hf : LittleData U f k β) : LittleData U (fun x => L (f x)) k β := by
  obtain ⟨J, hJ⟩ := hf
  exact ⟨closedPatchJetsCompCLM L J, littleTop_closedPatchJetsCompCLM L hJ⟩

lemma littleTop_closedPatchJetsAdd {U : Set E} {f g : E → F} {k : ℕ}
    {Jf : ClosedPatchJets U f k} {Jg : ClosedPatchJets U g k} {β : ℝ}
    (hLf : LittleTop Jf β) (hLg : LittleTop Jg β) :
    LittleTop (closedPatchJetsAdd Jf Jg) β := by
  intro ε hε
  obtain ⟨δf, hδf, hModf⟩ := hLf (ε / 2) (half_pos hε)
  obtain ⟨δg, hδg, hModg⟩ := hLg (ε / 2) (half_pos hε)
  refine ⟨min δf δg, lt_min hδf hδg, fun x hx y hy hxy => ?_⟩
  change ‖(Jf.jet k x + Jg.jet k x) - (Jf.jet k y + Jg.jet k y)‖ ≤ ε * dist x y ^ β
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans
    ((add_le_add (hModf x hx y hy (hxy.trans_le (min_le_left _ _)))
      (hModg x hx y hy (hxy.trans_le (min_le_right _ _)))).trans_eq (by ring))

lemma littleData_add {U : Set E} {f g : E → F} {k : ℕ} {β : ℝ}
    (hf : LittleData U f k β) (hg : LittleData U g k β) : LittleData U (f + g) k β := by
  obtain ⟨Jf, hJf⟩ := hf
  obtain ⟨Jg, hJg⟩ := hg
  exact ⟨closedPatchJetsAdd Jf Jg, littleTop_closedPatchJetsAdd hJf hJg⟩

lemma littleData_sub {U : Set E} {f g : E → F} {k : ℕ} {β : ℝ}
    (hf : LittleData U f k β) (hg : LittleData U g k β) : LittleData U (f - g) k β := by
  let negL : F →L[ℝ] F := (-1 : ℝ) • ContinuousLinearMap.id ℝ F
  have hNeg : LittleData U (-g) k β :=
    littleData_congr (fun x _ => by simp [negL]) (littleData_compCLM negL hg)
  exact littleData_congr (fun x _ => (sub_eq_add_neg (f x) (g x)).symm) (littleData_add hf hNeg)

lemma littleTop_bilinear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ k : ℕ, ∀ {U₁ U₂ W : Type}
      [NormedAddCommGroup U₁] [NormedSpace ℝ U₁]
      [NormedAddCommGroup U₂] [NormedSpace ℝ U₂]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      (B : U₁ →L[ℝ] U₂ →L[ℝ] W) (Bnorm : ℝ), 0 ≤ Bnorm →
      (∀ u v, ‖B u v‖ ≤ Bnorm * ‖u‖ * ‖v‖) →
      ∀ {U : Set E}, Convex ℝ U → ∀ {f : E → U₁} {g : E → U₂}
      (Jf : ClosedPatchJets U f k) (Jg : ClosedPatchJets U g k)
      (J : ClosedPatchJets U (fun x => B (f x) (g x)) k)
      {β Bf Bg : ℝ}, 0 ≤ β → β < 1 →
      HolderBudget Jf β Bf → HolderBudget Jg β Bg →
      LittleTop Jf β → LittleTop Jg β → LittleTop J β := by
  intro k
  induction k with
  | zero =>
    intro U₁ U₂ W _ _ _ _ _ _ B Bnorm hBnorm0 hBnorm U _hConv f g Jf Jg J β Bf Bg
      _hβ₀ _hβ₁ hJf hJg hLf hLg
    have hCont : ContinuousOn (fun x => B (Jf.value x) (Jg.value x)) (closure U) :=
      B.continuous₂.comp_continuousOn
        ((closedPatchJets_value_continuousOn Jf).prodMk (closedPatchJets_value_continuousOn Jg))
    have hEq₀ : EqOn (fun x => B (Jf.value x) (Jg.value x)) (fun x => B (f x) (g x)) U :=
      fun x hx => by dsimp only; rw [Jf.value_eq hx, Jg.value_eq hx]
    let J₀ := closedPatchJetsZero Jf.isOpen hCont hEq₀
    refine littleTop_congr J₀ J (fun _ _ => rfl) ?_
    have hBf0 : 0 ≤ Bf := holderBudget_nonneg hJf
    have hBg0 : 0 ≤ Bg := holderBudget_nonneg hJg
    intro ε hε
    let scale := Bnorm * (Bf + Bg) + 1
    have hScale : 0 < scale := by positivity
    obtain ⟨δf, hδf, hModf⟩ := hLf (ε / (2 * scale)) (div_pos hε (by positivity))
    obtain ⟨δg, hδg, hModg⟩ := hLg (ε / (2 * scale)) (div_pos hε (by positivity))
    refine ⟨min δf δg, lt_min hδf hδg, fun x hx y hy hxy => ?_⟩
    change ‖(continuousMultilinearCurryFin0 ℝ E W).symm (B (Jf.value x) (Jg.value x)) -
      (continuousMultilinearCurryFin0 ℝ E W).symm (B (Jf.value y) (Jg.value y))‖ ≤ ε * dist x y ^ β
    rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
    have hSub : B (Jf.value x) (Jg.value x) - B (Jf.value y) (Jg.value y) =
        B (Jf.value x - Jf.value y) (Jg.value x) + B (Jf.value y) (Jg.value x - Jg.value y) := by
      simp [map_sub, sub_apply]
    have hfx : ‖Jf.value x‖ ≤ Bf := by
      rw [value_eq_curryFin0 Jf x, LinearIsometryEquiv.norm_map]
      exact norm_jet_le_of_holderBudget hJf (Nat.zero_le _) hx
    have hfy : ‖Jf.value y‖ ≤ Bf := by
      rw [value_eq_curryFin0 Jf y, LinearIsometryEquiv.norm_map]
      exact norm_jet_le_of_holderBudget hJf (Nat.zero_le _) hy
    have hgx : ‖Jg.value x‖ ≤ Bg := by
      rw [value_eq_curryFin0 Jg x, LinearIsometryEquiv.norm_map]
      exact norm_jet_le_of_holderBudget hJg (Nat.zero_le _) hx
    have hDx : ‖Jf.value x - Jf.value y‖ ≤ (ε / (2 * scale)) * dist x y ^ β := by
      rw [value_eq_curryFin0 Jf x, value_eq_curryFin0 Jf y, ← map_sub,
        LinearIsometryEquiv.norm_map]
      exact hModf x hx y hy (hxy.trans_le (min_le_left _ _))
    have hDg : ‖Jg.value x - Jg.value y‖ ≤ (ε / (2 * scale)) * dist x y ^ β := by
      rw [value_eq_curryFin0 Jg x, value_eq_curryFin0 Jg y, ← map_sub,
        LinearIsometryEquiv.norm_map]
      exact hModg x hx y hy (hxy.trans_le (min_le_right _ _))
    have hdPow : 0 ≤ dist x y ^ β := Real.rpow_nonneg dist_nonneg _
    rw [hSub]
    calc
      ‖B (Jf.value x - Jf.value y) (Jg.value x) + B (Jf.value y) (Jg.value x - Jg.value y)‖
        ≤ Bnorm * ‖Jf.value x - Jf.value y‖ * ‖Jg.value x‖ +
            Bnorm * ‖Jf.value y‖ * ‖Jg.value x - Jg.value y‖ :=
          (norm_add_le _ _).trans (add_le_add (hBnorm _ _) (hBnorm _ _))
      _ ≤ Bnorm * ((ε / (2 * scale)) * dist x y ^ β) * Bg +
            Bnorm * Bf * ((ε / (2 * scale)) * dist x y ^ β) :=
          add_le_add
            (mul_le_mul (mul_le_mul_of_nonneg_left hDx hBnorm0) hgx (norm_nonneg _)
              (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_left hfy hBnorm0) hDg (norm_nonneg _)
              (by positivity))
      _ = ((Bnorm * (Bf + Bg)) / (2 * scale)) * (ε * dist x y ^ β) := by ring
      _ ≤ 1 * (ε * dist x y ^ β) := by
          refine mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr ?_)
            (mul_nonneg hε.le hdPow)
          linarith [show 0 ≤ Bnorm * (Bf + Bg) by positivity]
      _ = ε * dist x y ^ β := one_mul _
  | succ k ih =>
    intro U₁ U₂ W _ _ _ _ _ _ B Bnorm hBnorm0 hBnorm U hConv f g Jf Jg J β Bf Bg
      hβ₀ hβ₁ hJf hJg hLf hLg
    have hBf0 : 0 ≤ Bf := holderBudget_nonneg hJf
    have hBg0 : 0 ≤ Bg := holderBudget_nonneg hJg
    have hJf_le : HolderBudget (closedPatchJetsOfLe Jf (Nat.le_succ k)) β (4 * Bf) :=
      holderBudget_ofLe_convex hConv Jf hβ₀ hβ₁.le hJf (Nat.le_succ k)
    have hJg_le : HolderBudget (closedPatchJetsOfLe Jg (Nat.le_succ k)) β (4 * Bg) :=
      holderBudget_ofLe_convex hConv Jg hβ₀ hβ₁.le hJg (Nat.le_succ k)
    have hLf_le : LittleTop (closedPatchJetsOfLe Jf (Nat.le_succ k)) β :=
      littleTop_of_lt_convex hConv Jf hβ₀ hβ₁ hJf (Nat.lt_succ_self k)
    have hLg_le : LittleTop (closedPatchJetsOfLe Jg (Nat.le_succ k)) β :=
      littleTop_of_lt_convex hConv Jg hβ₀ hβ₁ hJg (Nat.lt_succ_self k)
    have hJfD := holderBudget_derivative hJf
    have hJgD := holderBudget_derivative hJg
    have hLfD : LittleTop Jf.derivative β := (littleTop_iff_derivative Jf).mp hLf
    have hLgD : LittleTop Jg.derivative β := (littleTop_iff_derivative Jg).mp hLg
    let B₁ : (E →L[ℝ] U₁) →L[ℝ] U₂ →L[ℝ] (E →L[ℝ] W) :=
      LinearMap.mkContinuous₂
        { toFun := fun L₁ =>
            { toFun := fun v₂ => (B.flip v₂).comp L₁
              map_add' := fun v₂ w₂ => by ext z; simp
              map_smul' := fun c v₂ => by ext z; simp }
          map_add' := fun L₁ L₂ => by ext v₂ z; simp
          map_smul' := fun c L₁ => by ext v₂ z; simp }
        Bnorm
        (fun L₁ v₂ => by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
          calc
            ‖B (L₁ z) v₂‖ ≤ Bnorm * ‖L₁ z‖ * ‖v₂‖ := hBnorm (L₁ z) v₂
            _ ≤ Bnorm * (‖L₁‖ * ‖z‖) * ‖v₂‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (L₁.le_opNorm z) hBnorm0) (norm_nonneg v₂)
            _ = (Bnorm * ‖L₁‖ * ‖v₂‖) * ‖z‖ := by ring)
    let B₂ : U₁ →L[ℝ] (E →L[ℝ] U₂) →L[ℝ] (E →L[ℝ] W) :=
      LinearMap.mkContinuous₂
        { toFun := fun v₁ =>
            { toFun := fun L₂ => (B v₁).comp L₂
              map_add' := fun L₂ L₃ => by ext z; simp
              map_smul' := fun c L₂ => by ext z; simp }
          map_add' := fun v₁ w₁ => by ext L₂ z; simp
          map_smul' := fun c v₁ => by ext L₂ z; simp }
        Bnorm
        (fun v₁ L₂ => by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
          calc
            ‖B v₁ (L₂ z)‖ ≤ Bnorm * ‖v₁‖ * ‖L₂ z‖ := hBnorm v₁ (L₂ z)
            _ ≤ Bnorm * ‖v₁‖ * (‖L₂‖ * ‖z‖) :=
                mul_le_mul_of_nonneg_left (L₂.le_opNorm z) (by positivity)
            _ = (Bnorm * ‖v₁‖ * ‖L₂‖) * ‖z‖ := by ring)
    have hB₁_norm : ∀ L₁ v₂, ‖B₁ L₁ v₂‖ ≤ Bnorm * ‖L₁‖ * ‖v₂‖ := fun L₁ v₂ =>
      (B₁.le_opNorm₂ L₁ v₂).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (LinearMap.mkContinuous₂_norm_le _ hBnorm0 _) (norm_nonneg _)) (norm_nonneg _))
    have hB₂_norm : ∀ v₁ L₂, ‖B₂ v₁ L₂‖ ≤ Bnorm * ‖v₁‖ * ‖L₂‖ := fun v₁ L₂ =>
      (B₂.le_opNorm₂ v₁ L₂).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (LinearMap.mkContinuous₂_norm_le _ hBnorm0 _) (norm_nonneg _)) (norm_nonneg _))
    obtain ⟨_, _, hBil⟩ := exists_closedPatchJets_bilinear (E := E) k
    obtain ⟨J₁, hJ₁⟩ := hBil B₁ Bnorm hBnorm0 hB₁_norm
      hConv Jf.derivative (closedPatchJetsOfLe Jg (Nat.le_succ k)) hβ₀ hβ₁.le hJfD hJg_le
    obtain ⟨J₂, hJ₂⟩ := hBil B₂ Bnorm hBnorm0 hB₂_norm
      hConv (closedPatchJetsOfLe Jf (Nat.le_succ k)) Jg.derivative hβ₀ hβ₁.le hJf_le hJgD
    have hL₁ := ih B₁ Bnorm hBnorm0 hB₁_norm
      hConv Jf.derivative (closedPatchJetsOfLe Jg (Nat.le_succ k)) J₁ hβ₀ hβ₁ hJfD hJg_le
      hLfD hLg_le
    have hL₂ := ih B₂ Bnorm hBnorm0 hB₂_norm
      hConv (closedPatchJetsOfLe Jf (Nat.le_succ k)) Jg.derivative J₂ hβ₀ hβ₁ hJf_le hJgD
      hLf_le hLgD
    have hEqDer : EqOn (fun x => B₁ (fderivWithin ℝ f U x) (g x) + B₂ (f x) (fderivWithin ℝ g U x))
        (fderivWithin ℝ (fun x => B (f x) (g x)) U) U := fun x hx => by
      have hfD := ((Jf.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))).differentiableOn
        one_ne_zero x hx).hasFDerivWithinAt
      have hgD := ((Jg.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))).differentiableOn
        one_ne_zero x hx).hasFDerivWithinAt
      have hBderiv := (B.isBoundedBilinearMap.hasFDerivAt (f x, g x)).comp_hasFDerivWithinAt x
        (hfD.prodMk hgD)
      change HasFDerivWithinAt (fun x => B (f x) (g x)) _ U x at hBderiv
      rw [hBderiv.fderivWithin (Jf.isOpen.uniqueDiffOn x hx)]
      ext v
      simp [B₁, B₂]
      abel
    rw [littleTop_iff_derivative]
    exact littleTop_congr (closedPatchJetsAdd J₁ J₂) J.derivative hEqDer
      (littleTop_closedPatchJetsAdd hL₁ hL₂)

lemma littleTop_comp {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ k : ℕ, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
      {U : Set E} {W : Set V}, Convex ℝ U →
      ∀ {φ : E → V} {g : V → W_sp}, MapsTo φ U W →
      ∀ (Jφ : ClosedPatchJets U φ (max 1 k)) (Jg : ClosedPatchJets W g k)
      (J : ClosedPatchJets U (fun x => g (φ x)) k)
      {β Kφ Bg : ℝ}, 0 ≤ β → β < 1 →
      HolderBudget Jφ β Kφ → HolderBudget Jg β Bg →
      LittleTop Jφ β → LittleTop Jg β → LittleTop J β := by
  intro k
  induction k with
  | zero =>
    intro W_sp _ _ U W hConvU φ g hMap Jφ Jg J β Kφ Bg hβ₀ hβ₁ hJφ hJg _hLφ hLg
    have hContφ : ContinuousOn Jφ.value (closure U) := closedPatchJets_value_continuousOn Jφ
    have hImage : MapsTo Jφ.value (closure U) (closure W) := by
      intro x hx
      have hMem := hContφ.image_closure (mem_image_of_mem Jφ.value hx)
      have hEqImg : Jφ.value '' U = φ '' U := by
        ext y
        simp only [mem_image]
        exact ⟨fun ⟨a, ha, hay⟩ => ⟨a, ha, (Jφ.value_eq ha).symm.trans hay⟩,
          fun ⟨a, ha, hay⟩ => ⟨a, ha, (Jφ.value_eq ha).trans hay⟩⟩
      rw [hEqImg] at hMem
      exact closure_mono hMap.image_subset hMem
    have hCont : ContinuousOn (fun x => Jg.value (Jφ.value x)) (closure U) :=
      (closedPatchJets_value_continuousOn Jg).comp hContφ hImage
    have hEq0 : EqOn (fun x => Jg.value (Jφ.value x)) (fun x => g (φ x)) U := fun x hx => by
      dsimp only; rw [Jφ.value_eq hx, Jg.value_eq (hMap hx)]
    let J₀ := closedPatchJetsZero Jφ.isOpen hCont hEq0
    refine littleTop_congr J₀ J (fun _ _ => rfl) ?_
    have hKφ0 : 0 ≤ Kφ := holderBudget_nonneg hJφ
    intro ε hε
    let scale := Kφ ^ β + 1
    have hScale : 0 < scale := by positivity
    obtain ⟨δg, hδg, hModg⟩ := hLg (ε / scale) (div_pos hε hScale)
    refine ⟨δg / (Kφ + 1), div_pos hδg (by linarith), fun x hx y hy hxy => ?_⟩
    change ‖(continuousMultilinearCurryFin0 ℝ E W_sp).symm (Jg.value (Jφ.value x)) -
      (continuousMultilinearCurryFin0 ℝ E W_sp).symm (Jg.value (Jφ.value y))‖ ≤ ε * dist x y ^ β
    rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
    have hLip : dist (Jφ.value x) (Jφ.value y) ≤ Kφ * dist x y := by
      rw [dist_eq_norm]
      exact norm_value_sub_le_lipschitz_of_convex hConvU Jφ hJφ (le_max_left 1 0) hx hy
    have hDistG : dist (Jφ.value x) (Jφ.value y) < δg :=
      calc
        dist (Jφ.value x) (Jφ.value y) ≤ Kφ * dist x y := hLip
        _ ≤ Kφ * (δg / (Kφ + 1)) := mul_le_mul_of_nonneg_left hxy.le hKφ0
        _ < (Kφ + 1) * (δg / (Kφ + 1)) :=
            mul_lt_mul_of_pos_right (lt_add_one Kφ) (div_pos hδg (by linarith))
        _ = δg := mul_div_cancel₀ δg (by linarith)
    have hMod : ‖Jg.value (Jφ.value x) - Jg.value (Jφ.value y)‖ ≤
        (ε / scale) * dist (Jφ.value x) (Jφ.value y) ^ β := by
      have hSub : Jg.value (Jφ.value x) - Jg.value (Jφ.value y) =
          (continuousMultilinearCurryFin0 ℝ V W_sp)
            (Jg.jet 0 (Jφ.value x) - Jg.jet 0 (Jφ.value y)) := by
        rw [value_eq_curryFin0 Jg, value_eq_curryFin0 Jg, ← map_sub]
      rw [hSub, LinearIsometryEquiv.norm_map]
      exact hModg (Jφ.value x) (hImage hx) (Jφ.value y) (hImage hy) hDistG
    have hPow : dist (Jφ.value x) (Jφ.value y) ^ β ≤ Kφ ^ β * dist x y ^ β :=
      (Real.rpow_le_rpow dist_nonneg hLip hβ₀).trans_eq (Real.mul_rpow hKφ0 dist_nonneg)
    calc
      ‖Jg.value (Jφ.value x) - Jg.value (Jφ.value y)‖
          ≤ (ε / scale) * dist (Jφ.value x) (Jφ.value y) ^ β := hMod
      _ ≤ (ε / scale) * (Kφ ^ β * dist x y ^ β) :=
          mul_le_mul_of_nonneg_left hPow (by positivity)
      _ = ((Kφ ^ β) / scale) * ε * dist x y ^ β := by ring
      _ ≤ 1 * ε * dist x y ^ β :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ((div_le_one hScale).mpr (by linarith)) hε.le)
            (Real.rpow_nonneg dist_nonneg _)
      _ = ε * dist x y ^ β := by ring
  | succ k ih =>
    intro W_sp _ _ U W hConvU φ g hMap Jφ Jg J β Kφ Bg hβ₀ hβ₁ hJφ hJg hLφ hLg
    have hβle : β ≤ 1 := hβ₁.le
    have hMaxEq : max 1 (k + 1) = k + 1 := max_eq_right (Nat.succ_pos k)
    let Jφ_succ : ClosedPatchJets U φ (k + 1) := hMaxEq ▸ Jφ
    have hJφ_succ : HolderBudget Jφ_succ β Kφ := closedPatchJets_cast_holderBudget hMaxEq Jφ hJφ
    have hLφ_succ : LittleTop Jφ_succ β := closedPatchJets_cast_littleTop hMaxEq Jφ hLφ
    have hKφ0 : 0 ≤ Kφ := holderBudget_nonneg hJφ_succ
    let JφD := Jφ_succ.derivative
    have hJφD : HolderBudget JφD β Kφ := holderBudget_derivative hJφ_succ
    have hLφD : LittleTop JφD β := (littleTop_iff_derivative Jφ_succ).mp hLφ_succ
    let JgD := Jg.derivative
    have hJgD : HolderBudget JgD β Bg := holderBudget_derivative hJg
    have hLgD : LittleTop JgD β := (littleTop_iff_derivative Jg).mp hLg
    let Jφ_m : ClosedPatchJets U φ (max 1 k) :=
      closedPatchJetsOfLe Jφ (max_le_max_left 1 (Nat.le_succ k))
    have hJφ_m : HolderBudget Jφ_m β (4 * Kφ) :=
      holderBudget_ofLe_convex hConvU Jφ hβ₀ hβle hJφ _
    have hLφ_m : LittleTop Jφ_m β :=
      littleTop_of_le_convex hConvU Jφ hβ₀ hβ₁ hJφ hLφ _
    obtain ⟨C_c, _, hCompC⟩ := exists_closedPatchJets_comp (E := E) (V := V) k β (4 * Kφ)
      hβ₀ hβle (by positivity)
    obtain ⟨JgComp, hJgComp⟩ := hCompC hConvU hMap Jφ_m JgD hJφ_m hJgD
    have hLgComp : LittleTop JgComp β :=
      ih hConvU hMap Jφ_m JgD JgComp hβ₀ hβ₁ hJφ_m hJgD hLφ_m hLgD
    let compB : (V →L[ℝ] W_sp) →L[ℝ] (E →L[ℝ] V) →L[ℝ] (E →L[ℝ] W_sp) :=
      ContinuousLinearMap.compL ℝ E V W_sp
    have hCompNorm : ∀ A B, ‖compB A B‖ ≤ 1 * ‖A‖ * ‖B‖ := fun A B => by
      change ‖A.comp B‖ ≤ 1 * ‖A‖ * ‖B‖
      simpa only [one_mul] using ContinuousLinearMap.opNorm_comp_le A B
    obtain ⟨_, _, hBil⟩ := exists_closedPatchJets_bilinear (E := E) k
    obtain ⟨Jprod, _⟩ := hBil compB 1 zero_le_one hCompNorm
      hConvU JgComp JφD hβ₀ hβle hJgComp hJφD
    have hLprod : LittleTop Jprod β :=
      littleTop_bilinear k compB 1 zero_le_one hCompNorm hConvU JgComp JφD Jprod
        hβ₀ hβ₁ hJgComp hJφD hLgComp hLφD
    have hEqDer : EqOn (fun x => compB (fderivWithin ℝ g W (φ x)) (fderivWithin ℝ φ U x))
        (fderivWithin ℝ (fun x => g (φ x)) U) U := fun x hx => by
      have hφDiff : HasFDerivWithinAt φ (fderivWithin ℝ φ U x) U x :=
        ((Jφ_succ.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))).differentiableOn
          one_ne_zero x hx).hasFDerivWithinAt
      have hgDiff : HasFDerivWithinAt g (fderivWithin ℝ g W (φ x)) W (φ x) :=
        ((Jg.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))).differentiableOn
          one_ne_zero (φ x) (hMap hx)).hasFDerivWithinAt
      exact ((hgDiff.comp x hφDiff hMap).fderivWithin (Jφ.isOpen.uniqueDiffOn x hx)).symm
    rw [littleTop_iff_derivative]
    exact littleTop_congr Jprod J.derivative hEqDer hLprod

lemma littleTop_inv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ k : ℕ, ∀ {U : Set E}, Convex ℝ U → ∀ {p : E → ℝ} (Jp : ClosedPatchJets U p k)
      (J : ClosedPatchJets U (fun x => (p x)⁻¹) k) {β c₀ Bp : ℝ},
      0 ≤ β → β < 1 → 0 < c₀ → (∀ x ∈ closure U, c₀ ≤ Jp.value x) →
      HolderBudget Jp β Bp → LittleTop Jp β → LittleTop J β := by
  intro k
  induction k with
  | zero =>
    intro U _hConv p Jp J β c₀ Bp _hβ₀ _hβ₁ hc₀ hc₀_bd _hJp hLp
    have hPos : ∀ x ∈ closure U, Jp.value x ≠ 0 := fun x hx => (hc₀.trans_le (hc₀_bd x hx)).ne'
    have hCont : ContinuousOn (fun x => (Jp.value x)⁻¹) (closure U) :=
      (closedPatchJets_value_continuousOn Jp).inv₀ hPos
    have hEq0 : EqOn (fun x => (Jp.value x)⁻¹) (fun x => (p x)⁻¹) U := fun x hx => by
      dsimp only; rw [Jp.value_eq hx]
    let J₀ := closedPatchJetsZero Jp.isOpen hCont hEq0
    refine littleTop_congr J₀ J (fun _ _ => rfl) ?_
    intro ε hε
    obtain ⟨δ, hδ, hMod⟩ := hLp (c₀ ^ 2 * ε) (mul_pos (sq_pos_of_pos hc₀) hε)
    refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
    change ‖(continuousMultilinearCurryFin0 ℝ E ℝ).symm ((Jp.value x)⁻¹) -
      (continuousMultilinearCurryFin0 ℝ E ℝ).symm ((Jp.value y)⁻¹)‖ ≤ ε * dist x y ^ β
    rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs,
      inv_sub_inv (hPos x hx) (hPos y hy), abs_div, abs_mul,
      abs_of_pos (hc₀.trans_le (hc₀_bd x hx)), abs_of_pos (hc₀.trans_le (hc₀_bd y hy))]
    have hSub : |Jp.value y - Jp.value x| ≤ c₀ ^ 2 * ε * dist x y ^ β := by
      have h0 := hMod y hy x hx (by rwa [dist_comm])
      rw [← (continuousMultilinearCurryFin0 ℝ E ℝ).norm_map, map_sub,
        ← value_eq_curryFin0 Jp y, ← value_eq_curryFin0 Jp x, Real.norm_eq_abs, dist_comm] at h0
      exact h0
    have hDen : c₀ ^ 2 ≤ Jp.value x * Jp.value y :=
      calc
        c₀ ^ 2 = c₀ * c₀ := by ring
        _ ≤ Jp.value x * Jp.value y :=
            mul_le_mul (hc₀_bd x hx) (hc₀_bd y hy) hc₀.le (hc₀.le.trans (hc₀_bd x hx))
    calc
      |Jp.value y - Jp.value x| / (Jp.value x * Jp.value y)
          ≤ (c₀ ^ 2 * ε * dist x y ^ β) / (c₀ ^ 2) :=
            div_le_div₀ (by positivity) hSub (sq_pos_of_pos hc₀) hDen
      _ = ε * dist x y ^ β := by field_simp [hc₀.ne']
  | succ k ih =>
    intro U hConv p Jp J β c₀ Bp hβ₀ hβ₁ hc₀ hc₀_bd hJp hLp
    have hβle : β ≤ 1 := hβ₁.le
    have hBp0 : 0 ≤ Bp := holderBudget_nonneg hJp
    let Jp_le := closedPatchJetsOfLe Jp (Nat.le_succ k)
    have hJp_le : HolderBudget Jp_le β (4 * Bp) :=
      holderBudget_ofLe_convex hConv Jp hβ₀ hβle hJp (Nat.le_succ k)
    have hLp_le : LittleTop Jp_le β :=
      littleTop_of_lt_convex hConv Jp hβ₀ hβ₁ hJp (Nat.lt_succ_self k)
    have hc₀_le : ∀ x ∈ closure U, c₀ ≤ Jp_le.value x := hc₀_bd
    obtain ⟨Binv, _, hInv⟩ := exists_closedPatchJets_inv (E := E) k β c₀ (4 * Bp)
      hβ₀ hβle hc₀ (by positivity)
    obtain ⟨Jinv, hJinv⟩ := hInv hConv Jp_le hc₀_le hJp_le
    have hLinv : LittleTop Jinv β :=
      ih hConv Jp_le Jinv hβ₀ hβ₁ hc₀ hc₀_le hJp_le hLp_le
    let B₂ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
    have hB₂_norm : ∀ a b : ℝ, ‖B₂ a b‖ ≤ 1 * ‖a‖ * ‖b‖ := fun a b => by simp [B₂]
    let Bsmul : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearMap.lsmul ℝ ℝ
    have hBsmul_norm : ∀ a : ℝ, ∀ L : E →L[ℝ] ℝ, ‖Bsmul a L‖ ≤ 1 * ‖a‖ * ‖L‖ := fun a L => by
      change ‖a • L‖ ≤ 1 * ‖a‖ * ‖L‖
      rw [one_mul, norm_smul]
    obtain ⟨C_bil, _, hBil⟩ := exists_closedPatchJets_bilinear (E := E) k
    obtain ⟨Jsq, hJsq⟩ := hBil B₂ 1 zero_le_one hB₂_norm hConv Jinv Jinv hβ₀ hβle hJinv hJinv
    have hLsq : LittleTop Jsq β :=
      littleTop_bilinear k B₂ 1 zero_le_one hB₂_norm hConv Jinv Jinv Jsq
        hβ₀ hβ₁ hJinv hJinv hLinv hLinv
    let negId : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ
    let JnegSq := closedPatchJetsCompCLM negId Jsq
    have hJnegSq := holderBudget_closedPatchJetsCompCLM negId hJsq
    have hLnegSq : LittleTop JnegSq β := littleTop_closedPatchJetsCompCLM negId hLsq
    have hJpD : HolderBudget Jp.derivative β Bp := holderBudget_derivative hJp
    have hLpD : LittleTop Jp.derivative β := (littleTop_iff_derivative Jp).mp hLp
    obtain ⟨J', _⟩ := hBil Bsmul 1 zero_le_one hBsmul_norm
      hConv JnegSq Jp.derivative hβ₀ hβle hJnegSq hJpD
    have hL' : LittleTop J' β :=
      littleTop_bilinear k Bsmul 1 zero_le_one hBsmul_norm hConv JnegSq Jp.derivative J'
        hβ₀ hβ₁ hJnegSq hJpD hLnegSq hLpD
    have hEqDer : EqOn (fun x => Bsmul (-((p x)⁻¹ * (p x)⁻¹)) (fderivWithin ℝ p U x))
        (fderivWithin ℝ (fun y => (p y)⁻¹) U) U := fun x hx => by
      have hpx := ((Jp.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))).differentiableOn
        one_ne_zero x hx).hasFDerivWithinAt
      have hp_ne : p x ≠ 0 := by
        rw [← Jp.value_eq hx]
        exact (hc₀.trans_le (hc₀_bd x (subset_closure hx))).ne'
      have hComp : HasFDerivWithinAt (fun y => (p y)⁻¹) (-(p x ^ 2)⁻¹ • fderivWithin ℝ p U x) U x :=
        (hasDerivAt_inv hp_ne).comp_hasFDerivWithinAt x hpx
      rw [hComp.fderivWithin (Jp.isOpen.uniqueDiffOn x hx)]
      ext v
      simp [Bsmul, sq, mul_inv_rev]
    rw [littleTop_iff_derivative]
    exact littleTop_congr J' J.derivative hEqDer hL'

lemma littleTop_sqrt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ k : ℕ, ∀ {U : Set E}, Convex ℝ U → ∀ {p : E → ℝ} (Jp : ClosedPatchJets U p k)
      (J : ClosedPatchJets U (fun x => Real.sqrt (p x)) k) {β c₀ Bp : ℝ},
      0 ≤ β → β < 1 → 0 < c₀ → (∀ x ∈ closure U, c₀ ≤ Jp.value x) →
      HolderBudget Jp β Bp → LittleTop Jp β → LittleTop J β := by
  intro k
  induction k with
  | zero =>
    intro U _hConv p Jp J β c₀ Bp _hβ₀ _hβ₁ hc₀ hc₀_bd _hJp hLp
    have hCont : ContinuousOn (fun x => Real.sqrt (Jp.value x)) (closure U) :=
      Real.continuous_sqrt.continuousOn.comp (closedPatchJets_value_continuousOn Jp)
        (fun _ _ => mem_univ _)
    have hEq0 : EqOn (fun x => Real.sqrt (Jp.value x)) (fun x => Real.sqrt (p x)) U := fun x hx => by
      dsimp only; rw [Jp.value_eq hx]
    let J₀ := closedPatchJetsZero Jp.isOpen hCont hEq0
    refine littleTop_congr J₀ J (fun _ _ => rfl) ?_
    have hDenPos : 0 < 2 * Real.sqrt c₀ := by positivity
    intro ε hε
    obtain ⟨δ, hδ, hMod⟩ := hLp ((2 * Real.sqrt c₀) * ε) (mul_pos hDenPos hε)
    refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
    change ‖(continuousMultilinearCurryFin0 ℝ E ℝ).symm (Real.sqrt (Jp.value x)) -
      (continuousMultilinearCurryFin0 ℝ E ℝ).symm (Real.sqrt (Jp.value y))‖ ≤ ε * dist x y ^ β
    rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
    have hpx : c₀ ≤ Jp.value x := hc₀_bd x hx
    have hpy : c₀ ≤ Jp.value y := hc₀_bd y hy
    have hSqPos : 0 < Real.sqrt (Jp.value x) + Real.sqrt (Jp.value y) := by
      have hSqX : 0 < Real.sqrt (Jp.value x) := Real.sqrt_pos.mpr (hc₀.trans_le hpx)
      have hSqY : 0 ≤ Real.sqrt (Jp.value y) := Real.sqrt_nonneg _
      linarith
    have hDenLe : 2 * Real.sqrt c₀ ≤ Real.sqrt (Jp.value x) + Real.sqrt (Jp.value y) := by
      linarith [Real.sqrt_le_sqrt hpx, Real.sqrt_le_sqrt hpy]
    have hSqrtId : |Real.sqrt (Jp.value x) - Real.sqrt (Jp.value y)| *
        (Real.sqrt (Jp.value x) + Real.sqrt (Jp.value y)) = |Jp.value x - Jp.value y| := by
      rw [← abs_of_pos hSqPos, ← abs_mul]
      congr 1
      have hSqX : Real.sqrt (Jp.value x) ^ 2 = Jp.value x := Real.sq_sqrt (hc₀.le.trans hpx)
      have hSqY : Real.sqrt (Jp.value y) ^ 2 = Jp.value y := Real.sq_sqrt (hc₀.le.trans hpy)
      nlinarith
    have hSub : |Jp.value x - Jp.value y| ≤ (2 * Real.sqrt c₀) * ε * dist x y ^ β := by
      have h0 := hMod x hx y hy hxy
      rw [← (continuousMultilinearCurryFin0 ℝ E ℝ).norm_map, map_sub,
        ← value_eq_curryFin0 Jp x, ← value_eq_curryFin0 Jp y, Real.norm_eq_abs] at h0
      exact h0
    calc
      |Real.sqrt (Jp.value x) - Real.sqrt (Jp.value y)|
          = |Jp.value x - Jp.value y| / (Real.sqrt (Jp.value x) + Real.sqrt (Jp.value y)) := by
              field_simp [hSqPos.ne']
              exact hSqrtId
      _ ≤ ((2 * Real.sqrt c₀) * ε * dist x y ^ β) / (2 * Real.sqrt c₀) :=
            div_le_div₀ (by positivity) hSub hDenPos hDenLe
      _ = ε * dist x y ^ β := by field_simp [hDenPos.ne']
  | succ k ih =>
    intro U hConv p Jp J β c₀ Bp hβ₀ hβ₁ hc₀ hc₀_bd hJp hLp
    have hβle : β ≤ 1 := hβ₁.le
    have hBp0 : 0 ≤ Bp := holderBudget_nonneg hJp
    let Jp_le := closedPatchJetsOfLe Jp (Nat.le_succ k)
    have hJp_le : HolderBudget Jp_le β (4 * Bp) :=
      holderBudget_ofLe_convex hConv Jp hβ₀ hβle hJp (Nat.le_succ k)
    have hLp_le : LittleTop Jp_le β :=
      littleTop_of_lt_convex hConv Jp hβ₀ hβ₁ hJp (Nat.lt_succ_self k)
    have hc₀_le : ∀ x ∈ closure U, c₀ ≤ Jp_le.value x := hc₀_bd
    obtain ⟨Bsq_k, _, hSqK⟩ := exists_closedPatchJets_sqrt (E := E) k β c₀ (4 * Bp)
      hβ₀ hβle hc₀ (by positivity)
    obtain ⟨Jsq, hJsq⟩ := hSqK hConv Jp_le hc₀_le hJp_le
    have hLsq : LittleTop Jsq β :=
      ih hConv Jp_le Jsq hβ₀ hβ₁ hc₀ hc₀_le hJp_le hLp_le
    have hSqPos : ∀ x ∈ closure U, Real.sqrt c₀ ≤ Jsq.value x := fun x hx => by
      have hContSq : ContinuousOn (fun y => Real.sqrt (Jp_le.value y)) (closure U) :=
        Real.continuous_sqrt.continuousOn.comp (closedPatchJets_value_continuousOn Jp_le)
          (fun _ _ => mem_univ _)
      have hEqSq : EqOn Jsq.value (fun y => Real.sqrt (Jp_le.value y)) U := fun y hy => by
        dsimp only
        rw [Jsq.value_eq hy, Jp_le.value_eq hy]
      rw [hEqSq.of_subset_closure (closedPatchJets_value_continuousOn Jsq) hContSq
        subset_closure Subset.rfl hx]
      exact Real.sqrt_le_sqrt (hc₀_le x hx)
    obtain ⟨Binv, _, hInv⟩ := exists_closedPatchJets_inv (E := E) k β (Real.sqrt c₀) Bsq_k
      hβ₀ hβle (Real.sqrt_pos.mpr hc₀) (holderBudget_nonneg hJsq)
    obtain ⟨Jinv, hJinv⟩ := hInv hConv Jsq hSqPos hJsq
    have hLinv : LittleTop Jinv β :=
      littleTop_inv k hConv Jsq Jinv hβ₀ hβ₁ (Real.sqrt_pos.mpr hc₀) hSqPos hJsq hLsq
    let halfId : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let Jhalf := closedPatchJetsCompCLM halfId Jinv
    have hJhalf := holderBudget_closedPatchJetsCompCLM halfId hJinv
    have hLhalf : LittleTop Jhalf β := littleTop_closedPatchJetsCompCLM halfId hLinv
    let Bsmul : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearMap.lsmul ℝ ℝ
    have hBsmul_norm : ∀ a : ℝ, ∀ L : E →L[ℝ] ℝ, ‖Bsmul a L‖ ≤ 1 * ‖a‖ * ‖L‖ := fun a L => by
      change ‖a • L‖ ≤ 1 * ‖a‖ * ‖L‖
      rw [one_mul, norm_smul]
    have hJpD : HolderBudget Jp.derivative β Bp := holderBudget_derivative hJp
    have hLpD : LittleTop Jp.derivative β := (littleTop_iff_derivative Jp).mp hLp
    obtain ⟨_, _, hBil⟩ := exists_closedPatchJets_bilinear (E := E) k
    obtain ⟨J', _⟩ := hBil Bsmul 1 zero_le_one hBsmul_norm
      hConv Jhalf Jp.derivative hβ₀ hβle hJhalf hJpD
    have hL' : LittleTop J' β :=
      littleTop_bilinear k Bsmul 1 zero_le_one hBsmul_norm hConv Jhalf Jp.derivative J'
        hβ₀ hβ₁ hJhalf hJpD hLhalf hLpD
    have hEqDer : EqOn (fun x => Bsmul ((1 / 2 : ℝ) * (Real.sqrt (p x))⁻¹) (fderivWithin ℝ p U x))
        (fderivWithin ℝ (fun y => Real.sqrt (p y)) U) U := fun x hx => by
      have hpx := ((Jp.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))).differentiableOn
        one_ne_zero x hx).hasFDerivWithinAt
      have hp_ne : p x ≠ 0 := by
        rw [← Jp.value_eq hx]
        exact (hc₀.trans_le (hc₀_bd x (subset_closure hx))).ne'
      have hComp : HasFDerivWithinAt (fun y => Real.sqrt (p y))
          ((1 / (2 * Real.sqrt (p x))) • fderivWithin ℝ p U x) U x :=
        (HasDerivAt.sqrt (hasDerivAt_id (p x)) hp_ne).comp_hasFDerivWithinAt x hpx
      rw [hComp.fderivWithin (Jp.isOpen.uniqueDiffOn x hx)]
      ext v
      simp [Bsmul, mul_comm, mul_assoc]
    rw [littleTop_iff_derivative]
    exact littleTop_congr J' J.derivative hEqDer hL'

lemma holderData_bilinear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    ∃ C ≥ 0, ∀ {U₁ U₂ W : Type}
      [NormedAddCommGroup U₁] [NormedSpace ℝ U₁]
      [NormedAddCommGroup U₂] [NormedSpace ℝ U₂]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      (B : U₁ →L[ℝ] U₂ →L[ℝ] W) (Bnorm : ℝ), 0 ≤ Bnorm →
      (∀ u v, ‖B u v‖ ≤ Bnorm * ‖u‖ * ‖v‖) →
      ∀ {U : Set E}, Convex ℝ U → ∀ {f : E → U₁} {g : E → U₂}
      {β Bf Bg : ℝ}, 0 ≤ β → β ≤ 1 →
      HolderData U f k β Bf → HolderData U g k β Bg →
      HolderData U (fun x => B (f x) (g x)) k β (C * Bnorm * Bf * Bg) := by
  obtain ⟨C, hC0, hBil⟩ := exists_closedPatchJets_bilinear (E := E) k
  refine ⟨C, hC0, fun {U₁ U₂ W} _ _ _ _ _ _ B Bnorm hBn0 hBn U hConv f g β Bf Bg hβ₀ hβ₁ hf hg => ?_⟩
  obtain ⟨Jf, hJf⟩ := hf
  obtain ⟨Jg, hJg⟩ := hg
  exact hBil B Bnorm hBn0 hBn hConv Jf Jg hβ₀ hβ₁ hJf hJg

lemma littleData_bilinear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {U₁ U₂ W : Type}
    [NormedAddCommGroup U₁] [NormedSpace ℝ U₁]
    [NormedAddCommGroup U₂] [NormedSpace ℝ U₂]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : U₁ →L[ℝ] U₂ →L[ℝ] W) (Bnorm : ℝ) (hBnorm0 : 0 ≤ Bnorm)
    (hBnorm : ∀ u v, ‖B u v‖ ≤ Bnorm * ‖u‖ * ‖v‖)
    {U : Set E} (hConv : Convex ℝ U) {f : E → U₁} {g : E → U₂}
    {β Bf Bg : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hfB : HolderData U f k β Bf) (hgB : HolderData U g k β Bg)
    (hfL : LittleData U f k β) (hgL : LittleData U g k β) :
    LittleData U (fun x => B (f x) (g x)) k β := by
  obtain ⟨Jf_b, hJf_b⟩ := hfB
  obtain ⟨Jg_b, hJg_b⟩ := hgB
  obtain ⟨Jf_l, hJf_l⟩ := hfL
  obtain ⟨Jg_l, hJg_l⟩ := hgL
  have hJf_bl := littleTop_congr Jf_l Jf_b (fun _ _ => rfl) hJf_l
  have hJg_bl := littleTop_congr Jg_l Jg_b (fun _ _ => rfl) hJg_l
  obtain ⟨_, _, hBil⟩ := exists_closedPatchJets_bilinear (E := E) k
  obtain ⟨J, _⟩ := hBil B Bnorm hBnorm0 hBnorm hConv Jf_b Jg_b hβ₀ hβ₁.le hJf_b hJg_b
  exact ⟨J, littleTop_bilinear k B Bnorm hBnorm0 hBnorm hConv Jf_b Jg_b J hβ₀ hβ₁
    hJf_b hJg_b hJf_bl hJg_bl⟩

lemma holderData_comp {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) (β Kφ : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hKφ : 0 ≤ Kφ) :
    ∃ C ≥ 0, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
      {U : Set E} {W : Set V}, Convex ℝ U →
      ∀ {φ : E → V} {g : V → W_sp}, MapsTo φ U W →
      HolderData U φ (max 1 k) β Kφ → ∀ {Bg : ℝ}, HolderData W g k β Bg →
      HolderData U (fun x => g (φ x)) k β (C * Bg) := by
  obtain ⟨C, hC0, hComp⟩ := exists_closedPatchJets_comp (E := E) (V := V) k β Kφ hβ₀ hβ₁ hKφ
  refine ⟨C, hC0, fun {W_sp} _ _ U W hConv φ g hMap hφ Bg hg => ?_⟩
  obtain ⟨Jφ, hJφ⟩ := hφ
  obtain ⟨Jg, hJg⟩ := hg
  exact hComp hConv hMap Jφ Jg hJφ hJg

lemma littleData_comp {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) {W_sp : Type}
    [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp] {U : Set E} {W : Set V}
    (hConvU : Convex ℝ U) {φ : E → V} {g : V → W_sp} (hMap : MapsTo φ U W)
    {β Kφ Bg : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hφB : HolderData U φ (max 1 k) β Kφ) (hgB : HolderData W g k β Bg)
    (hφL : LittleData U φ (max 1 k) β) (hgL : LittleData W g k β) :
    LittleData U (fun x => g (φ x)) k β := by
  obtain ⟨Jφ_b, hJφ_b⟩ := hφB
  obtain ⟨Jg_b, hJg_b⟩ := hgB
  obtain ⟨Jφ_l, hJφ_l⟩ := hφL
  obtain ⟨Jg_l, hJg_l⟩ := hgL
  have hLφ := littleTop_congr Jφ_l Jφ_b (fun _ _ => rfl) hJφ_l
  have hLg := littleTop_congr Jg_l Jg_b (fun _ _ => rfl) hJg_l
  have hKφ0 : 0 ≤ Kφ := holderBudget_nonneg hJφ_b
  obtain ⟨_, _, hComp⟩ := exists_closedPatchJets_comp (E := E) (V := V) k β Kφ hβ₀ hβ₁.le hKφ0
  obtain ⟨J, _⟩ := hComp hConvU hMap Jφ_b Jg_b hJφ_b hJg_b
  exact ⟨J, littleTop_comp k hConvU hMap Jφ_b Jg_b J hβ₀ hβ₁ hJφ_b hJg_b hLφ hLg⟩

end HolderAndLittleAlgebra

/-! ## Section 3: Smooth `C¹` test density for `WeakDerivative` and `LocalWeakSolution` -/

section SmoothTestDensity

private lemma exists_global_norm_bound_of_hasCompactSupport {G : Type*} [NormedAddCommGroup G]
    {g : Cartesian → G} (hg : HasCompactSupport g) (hcont : Continuous g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Cartesian, ‖g x‖ ≤ C := by
  obtain ⟨R₀, hR₀⟩ := hg.isCompact.isBounded.subset_ball (0 : Cartesian)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Cartesian) R₀).image_of_continuousOn
    hcont.continuousOn).isBounded.exists_norm_le
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ ball (0 : Cartesian) R₀
  · exact (hC (g x) ⟨x, ball_subset_closedBall hx, rfl⟩).trans (le_max_left _ _)
  · have hNot : x ∉ tsupport g := fun hm => hx (hR₀ hm)
    rw [image_eq_zero_of_notMem_tsupport hNot, norm_zero]
    exact le_max_right _ _

/-- Uniform `C¹` approximation of a compactly supported `C¹` test field `ψ` with
`tsupport ψ ⊆ T` (`T` open) by `ContDiff ℝ ∞` fields supported in one fixed compact subset of `T`. -/
lemma exists_smooth_c1_uniform_approx {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {T : Set Cartesian} (hT : IsOpen T)
    {ψ : Cartesian → F} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψT : tsupport ψ ⊆ T) :
    ∃ K_sub : Set Cartesian, IsCompact K_sub ∧ K_sub ⊆ T ∧
      ∀ ε > 0, ∃ φ : Cartesian → F, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        tsupport φ ⊆ K_sub ∧
        (∀ x : Cartesian, ‖φ x - ψ x‖ ≤ ε) ∧
        (∀ x : Cartesian, ‖fderiv ℝ φ x - fderiv ℝ ψ x‖ ≤ ε) := by
  obtain ⟨ρ, hρ, hMargin⟩ := hψc.exists_cthickening_subset_open hT hψT
  let K_sub := cthickening ρ (tsupport ψ)
  obtain ⟨R₀, hR₀⟩ := hψc.isCompact.isBounded.subset_ball (0 : Cartesian)
  have hK_sub_ball : K_sub ⊆ closedBall (0 : Cartesian) (R₀ + ρ) := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra hGt
    push Not at hGt
    let δgap : ℝ := (‖x‖ - (R₀ + ρ)) / 2
    have hGapPos : 0 < δgap := by dsimp [δgap]; linarith
    have hEdist : ENNReal.ofReal (ρ + δgap) ≤ infEDist x (tsupport ψ) := by
      refine le_infEDist.mpr fun y hy => ?_
      rw [edist_dist, dist_eq_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hyNorm : ‖y‖ < R₀ := mem_ball_zero_iff.mp (hR₀ hy)
      have htri := norm_le_norm_add_norm_sub' x y
      dsimp [δgap]
      linarith
    have hLt : ENNReal.ofReal ρ < ENNReal.ofReal (ρ + δgap) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    exact (mem_cthickening_iff.mp hx).not_gt (hLt.trans_le hEdist)
  have hK_compact : IsCompact K_sub :=
    (isCompact_closedBall (0 : Cartesian) (R₀ + ρ)).of_isClosed_subset isClosed_cthickening hK_sub_ball
  refine ⟨K_sub, hK_compact, hMargin, fun ε hε => ?_⟩
  have hUnifψ := hψc.uniformContinuous_of_continuous hψ.continuous
  have hUnifD := (hψc.fderiv ℝ).uniformContinuous_of_continuous (hψ.continuous_fderiv (by norm_num))
  obtain ⟨δ₁, hδ₁, hModψ⟩ := Metric.uniformContinuous_iff.mp hUnifψ ε hε
  obtain ⟨δ₂, hδ₂, hModD⟩ := Metric.uniformContinuous_iff.mp hUnifD ε hε
  let r := min ρ (min (δ₁ / 2) (δ₂ / 2))
  have hr : 0 < r := lt_min hρ (lt_min (half_pos hδ₁) (half_pos hδ₂))
  let bump : ContDiffBump (0 : Cartesian) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let K := bump.normed volume
  let φ : Cartesian → F := mollify volume K ψ
  have hKc : HasCompactSupport K := bump.hasCompactSupport_normed
  have hKcont : Continuous K := bump.continuous_normed
  have hKnonneg : ∀ t, 0 ≤ K t := bump.nonneg_normed
  have hKint1 : ∫ t : Cartesian, K t = 1 := bump.integral_normed
  have hKint : Integrable K volume := hKcont.integrable_of_hasCompactSupport hKc
  have hKsupp : tsupport K ⊆ closedBall (0 : Cartesian) r := by
    rw [bump.tsupport_normed_eq]
  have hψ_loc : LocallyIntegrable ψ volume := hψ.continuous.locallyIntegrable
  have hφ : ContDiff ℝ ∞ φ := contDiff_mollify volume bump.contDiff_normed hKc hψ_loc
  have hφc : HasCompactSupport φ :=
    hψc.convolution (ContinuousLinearMap.lsmul ℝ ℝ).flip hKc
  have hφK : tsupport φ ⊆ K_sub := by
    apply (closure_minimal _ isClosed_cthickening).trans Subset.rfl
    intro x hx
    have hsum : x ∈ support K + support ψ :=
      support_convolution_subset_swap (ContinuousLinearMap.lsmul ℝ ℝ).flip hx
    rcases Set.mem_add.mp hsum with ⟨y, hy, z, hz, rfl⟩
    apply mem_cthickening_of_dist_le _ _ _ _ (subset_tsupport ψ hz)
    have hyBall : y ∈ ball (0 : Cartesian) r := by
      simpa only [K, bump.support_normed_eq] using hy
    simpa only [dist_eq_norm, add_sub_cancel_right, sub_zero] using
      (mem_ball_zero_iff.mp hyBall).le.trans (min_le_left _ _)
  have hφEq (x : Cartesian) : φ x = ∫ t : Cartesian, K t • ψ (x - t) := by
    dsimp only [φ, mollify]
    simpa only [sub_sub_cancel] using
      (integral_sub_left_eq_self (fun y : Cartesian => K (x - y) • ψ y) volume x).symm
  have hDφEq (x : Cartesian) : fderiv ℝ φ x = ∫ t : Cartesian, K t • fderiv ℝ ψ (x - t) := by
    let Ff : Cartesian → Cartesian → F := fun z t => K t • ψ (z - t)
    let F' : Cartesian → Cartesian → (Cartesian →L[ℝ] F) := fun z t => K t • fderiv ℝ ψ (z - t)
    obtain ⟨M, _, hM⟩ := exists_global_norm_bound_of_hasCompactSupport (hψc.fderiv ℝ)
      (hψ.continuous_fderiv (by norm_num))
    have hF_meas : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (Ff z) volume := by
      refine Eventually.of_forall fun z => ?_
      exact hKcont.aestronglyMeasurable.smul
        (hψ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    have hF_int : Integrable (Ff x) volume := by
      obtain ⟨M₀, _, hM₀⟩ := exists_global_norm_bound_of_hasCompactSupport hψc hψ.continuous
      refine (hKint.mul_const M₀).mono' hF_meas.self_of_nhds (Eventually.of_forall fun t => ?_)
      rw [norm_smul, Real.norm_of_nonneg (hKnonneg t)]
      exact mul_le_mul_of_nonneg_left (hM₀ (x - t)) (hKnonneg t)
    have hF'_meas : AEStronglyMeasurable (F' x) volume :=
      hKcont.aestronglyMeasurable.smul
        ((hψ.continuous_fderiv (by norm_num)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    have hBound : ∀ᵐ t ∂volume, ∀ z ∈ ball x 1, ‖F' z t‖ ≤ K t * M := by
      refine Eventually.of_forall fun t z _ => ?_
      rw [norm_smul, Real.norm_of_nonneg (hKnonneg t)]
      exact mul_le_mul_of_nonneg_left (hM (z - t)) (hKnonneg t)
    have hDeriv : ∀ᵐ t ∂volume, ∀ z ∈ ball x 1, HasFDerivAt (fun w => Ff w t) (F' z t) z := by
      refine Eventually.of_forall fun t z _ => ?_
      have hSub : HasFDerivAt (fun w : Cartesian => w - t)
          (ContinuousLinearMap.id ℝ Cartesian) z := (hasFDerivAt_id z).sub_const t
      have h0 : HasFDerivAt (ψ ∘ fun w : Cartesian => w - t)
          ((fderiv ℝ ψ (z - t)).comp (ContinuousLinearMap.id ℝ Cartesian)) z :=
        (hψ.differentiable (by norm_num) (z - t)).hasFDerivAt.comp z hSub
      have h1 : HasFDerivAt (fun w : Cartesian => ψ (w - t)) (fderiv ℝ ψ (z - t)) z :=
        (h0.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_fderiv
          (ContinuousLinearMap.comp_id _)
      exact (h1.const_smul (K t)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have hHasFD := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x zero_lt_one)
      hF_meas hF_int hF'_meas hBound (hKint.mul_const M) hDeriv
    have hFunEq : (fun z => ∫ t : Cartesian, Ff z t) = φ := by
      funext z; exact (hφEq z).symm
    rw [hFunEq] at hHasFD
    exact hHasFD.fderiv
  have hUnifErrψ (x : Cartesian) : ‖φ x - ψ x‖ ≤ ε := by
    have hInt : Integrable (fun t : Cartesian => K t • (ψ (x - t) - ψ x)) volume := by
      obtain ⟨M₀, _, hM₀⟩ := exists_global_norm_bound_of_hasCompactSupport hψc hψ.continuous
      refine (hKint.mul_const (2 * M₀)).mono'
        (hKcont.aestronglyMeasurable.smul
          (((hψ.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const).aestronglyMeasurable))
        (Eventually.of_forall fun t => ?_)
      rw [norm_smul, Real.norm_of_nonneg (hKnonneg t)]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (hKnonneg t)
      linarith [hM₀ (x - t), hM₀ x]
    have hIntSub : φ x - ψ x = ∫ t : Cartesian, K t • (ψ (x - t) - ψ x) := by
      have hInt1 : Integrable (fun t : Cartesian => K t • ψ (x - t)) volume := by
        obtain ⟨M₀, _, hM₀⟩ := exists_global_norm_bound_of_hasCompactSupport hψc hψ.continuous
        refine (hKint.mul_const M₀).mono'
          (hKcont.aestronglyMeasurable.smul
            (hψ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun t => ?_)
        rw [norm_smul, Real.norm_of_nonneg (hKnonneg t)]
        exact mul_le_mul_of_nonneg_left (hM₀ (x - t)) (hKnonneg t)
      calc
        φ x - ψ x = (∫ t : Cartesian, K t • ψ (x - t)) - (∫ t : Cartesian, K t • ψ x) := by
          rw [hφEq x, integral_smul_const, hKint1, one_smul]
        _ = ∫ t : Cartesian, (K t • ψ (x - t) - K t • ψ x) :=
          (integral_sub hInt1 (hKint.smul_const (ψ x))).symm
        _ = ∫ t : Cartesian, K t • (ψ (x - t) - ψ x) := by simp_rw [smul_sub]
    rw [hIntSub]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      ∫ t : Cartesian, ‖K t • (ψ (x - t) - ψ x)‖
        ≤ ∫ t : Cartesian, K t * ε := by
            refine integral_mono hInt.norm (hKint.mul_const ε) fun t => ?_
            by_cases ht : t ∈ closedBall (0 : Cartesian) r
            · rw [norm_smul, Real.norm_of_nonneg (hKnonneg t)]
              have ht1 : dist (x - t) x < δ₁ := by
                rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
                have hnr : ‖t‖ ≤ r := mem_closedBall_zero_iff.mp ht
                exact hnr.trans_lt ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁)))
              exact mul_le_mul_of_nonneg_left
                (by simpa only [dist_eq_norm] using (hModψ ht1).le) (hKnonneg t)
            · have hKt : K t = 0 := image_eq_zero_of_notMem_tsupport fun hm => ht (hKsupp hm)
              simp [hKt]
      _ = ε := by rw [integral_mul_const, hKint1, one_mul]
  have hUnifErrD (x : Cartesian) : ‖fderiv ℝ φ x - fderiv ℝ ψ x‖ ≤ ε := by
    have hInt : Integrable (fun t : Cartesian => K t • (fderiv ℝ ψ (x - t) - fderiv ℝ ψ x)) volume := by
      obtain ⟨M, _, hM⟩ := exists_global_norm_bound_of_hasCompactSupport (hψc.fderiv ℝ)
        (hψ.continuous_fderiv (by norm_num))
      refine (hKint.mul_const (2 * M)).mono'
        (hKcont.aestronglyMeasurable.smul
          ((((hψ.continuous_fderiv (by norm_num)).comp (continuous_const.sub continuous_id)).sub
            continuous_const).aestronglyMeasurable))
        (Eventually.of_forall fun t => ?_)
      rw [norm_smul, Real.norm_of_nonneg (hKnonneg t)]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (hKnonneg t)
      linarith [hM (x - t), hM x]
    have hIntSub : fderiv ℝ φ x - fderiv ℝ ψ x =
        ∫ t : Cartesian, K t • (fderiv ℝ ψ (x - t) - fderiv ℝ ψ x) := by
      have hInt1 : Integrable (fun t : Cartesian => K t • fderiv ℝ ψ (x - t)) volume := by
        obtain ⟨M, _, hM⟩ := exists_global_norm_bound_of_hasCompactSupport (hψc.fderiv ℝ)
          (hψ.continuous_fderiv (by norm_num))
        refine (hKint.mul_const M).mono'
          (hKcont.aestronglyMeasurable.smul
            ((hψ.continuous_fderiv (by norm_num)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun t => ?_)
        rw [norm_smul, Real.norm_of_nonneg (hKnonneg t)]
        exact mul_le_mul_of_nonneg_left (hM (x - t)) (hKnonneg t)
      calc
        fderiv ℝ φ x - fderiv ℝ ψ x
            = (∫ t : Cartesian, K t • fderiv ℝ ψ (x - t)) - (∫ t : Cartesian, K t • fderiv ℝ ψ x) := by
                rw [hDφEq x, integral_smul_const, hKint1, one_smul]
        _ = ∫ t : Cartesian, (K t • fderiv ℝ ψ (x - t) - K t • fderiv ℝ ψ x) :=
              (integral_sub hInt1 (hKint.smul_const (fderiv ℝ ψ x))).symm
        _ = ∫ t : Cartesian, K t • (fderiv ℝ ψ (x - t) - fderiv ℝ ψ x) := by simp_rw [smul_sub]
    rw [hIntSub]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      ∫ t : Cartesian, ‖K t • (fderiv ℝ ψ (x - t) - fderiv ℝ ψ x)‖
        ≤ ∫ t : Cartesian, K t * ε := by
            refine integral_mono hInt.norm (hKint.mul_const ε) fun t => ?_
            by_cases ht : t ∈ closedBall (0 : Cartesian) r
            · rw [norm_smul, Real.norm_of_nonneg (hKnonneg t)]
              have ht2 : dist (x - t) x < δ₂ := by
                rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
                have hnr : ‖t‖ ≤ r := mem_closedBall_zero_iff.mp ht
                exact hnr.trans_lt ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₂)))
              exact mul_le_mul_of_nonneg_left
                (by simpa only [dist_eq_norm] using (hModD ht2).le) (hKnonneg t)
            · have hKt : K t = 0 := image_eq_zero_of_notMem_tsupport fun hm => ht (hKsupp hm)
              simp [hKt]
      _ = ε := by rw [integral_mul_const, hKint1, one_mul]
  exact ⟨φ, hφ, hφc, hφK, hUnifErrψ, hUnifErrD⟩

private lemma indicator_memLp_two_of_isCompact {K : Set Cartesian} (hK : IsCompact K)
    (ν : Measure Cartesian) (hν : ν ≤ volume) :
    MemLp (K.indicator fun _ => (1 : ℝ)) 2 ν := by
  refine ⟨aestronglyMeasurable_const.indicator hK.measurableSet, ?_⟩
  refine (eLpNorm_mono_measure _ hν).trans_lt ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  have hEq : (fun x : Cartesian => ‖K.indicator (fun _ => (1 : ℝ)) x‖ₑ ^ (2 : ℝ)) =
      K.indicator fun _ => (1 : ℝ≥0∞) := by
    funext x
    by_cases hx : x ∈ K <;> simp [hx]
  rw [hEq, lintegral_indicator hK.measurableSet]
  simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hK.measure_lt_top.ne

/-- `WeakDerivative` on an open set `Q` extends from `ContDiff ℝ ∞` tests to
all `ContDiff ℝ 1` compactly supported scalar tests whenever `u, G ∈ L²(Q)`. -/
lemma weakDerivative_c1_test {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Q : Set Cartesian} (hQ : IsOpen Q) {u : Cartesian → F} {G : Cartesian → Cartesian →L[ℝ] F}
    (hu : MemLp u 2 (volume.restrict Q)) (hG : MemLp G 2 (volume.restrict Q))
    (hWeak : WeakDerivative volume Q u G) (e : Cartesian)
    {φ : Cartesian → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφQ : tsupport φ ⊆ Q) :
    (∫ y in Q, fderiv ℝ φ y e • u y) = -(∫ y in Q, φ y • G y e) := by
  obtain ⟨K_sub, hK_comp, hK_Q, hApprox⟩ := exists_smooth_c1_uniform_approx hQ hφ hφc hφQ
  have hSec : ∀ n : ℕ, ∃ χ : Cartesian → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ K_sub ∧
      (∀ x : Cartesian, |χ x - φ x| ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ x : Cartesian, ‖fderiv ℝ χ x - fderiv ℝ φ x‖ ≤ 1 / ((n : ℝ) + 1)) := fun n =>
    hApprox (1 / ((n : ℝ) + 1)) (by positivity)
  choose χ hχ_cd hχ_cs hχ_K hχ_0 hχ_1 using hSec
  have hEq_n (n : ℕ) : (∫ y in Q, fderiv ℝ (χ n) y e • u y) = -(∫ y in Q, χ n y • G y e) :=
    hWeak e (χ n) (hχ_cd n) (hχ_cs n) ((hχ_K n).trans hK_Q)
  let ν := volume.restrict Q
  have hK_mem : MemLp (K_sub.indicator fun _ => (1 : ℝ)) 2 ν :=
    indicator_memLp_two_of_isCompact hK_comp ν Measure.restrict_le_self
  have huInt : Integrable (fun y => K_sub.indicator (fun _ => (1 : ℝ)) y * ‖u y‖) ν :=
    MemLp.integrable_mul hK_mem hu.norm
  have hGe : MemLp (fun y => G y e) 2 ν :=
    (ContinuousLinearMap.apply ℝ F e).comp_memLp' hG
  have hGInt : Integrable (fun y => K_sub.indicator (fun _ => (1 : ℝ)) y * ‖G y e‖) ν :=
    MemLp.integrable_mul hK_mem hGe.norm
  obtain ⟨M₀, _, hM₀⟩ := exists_global_norm_bound_of_hasCompactSupport hφc hφ.continuous
  obtain ⟨M₁, _, hM₁⟩ := exists_global_norm_bound_of_hasCompactSupport (hφc.fderiv ℝ)
    (hφ.continuous_fderiv (by norm_num))
  let C₀ := M₀ + 1
  let C₁ := (M₁ + 1) * ‖e‖
  have hLHS_tend : Tendsto (fun n : ℕ => ∫ y in Q, fderiv ℝ (χ n) y e • u y)
      atTop (𝓝 (∫ y in Q, fderiv ℝ φ y e • u y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => C₁ * (K_sub.indicator (fun _ => (1 : ℝ)) y * ‖u y‖))
      ?_ (huInt.const_mul C₁) ?_ ?_
    · intro n
      exact (((hχ_cd n).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable.smul
        hu.aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ K_sub
      · rw [Set.indicator_of_mem hy, one_mul, norm_smul, Real.norm_eq_abs]
        have hF1 : ‖fderiv ℝ (χ n) y‖ ≤ M₁ + 1 := by
          have hTri := norm_add_le (fderiv ℝ (χ n) y - fderiv ℝ φ y) (fderiv ℝ φ y)
          rw [sub_add_cancel] at hTri
          have hStep : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          linarith [hχ_1 n y, hM₁ y]
        have hApp : |fderiv ℝ (χ n) y e| ≤ C₁ := by
          rw [← Real.norm_eq_abs]
          exact ((fderiv ℝ (χ n) y).le_opNorm e).trans (mul_le_mul_of_nonneg_right hF1 (norm_nonneg e))
        exact mul_le_mul_of_nonneg_right hApp (norm_nonneg _)
      · have hNot : y ∉ tsupport (χ n) := fun hm => hy (hχ_K n hm)
        rw [fderiv_of_notMem_tsupport ℝ hNot, zero_apply, zero_smul, norm_zero,
          Set.indicator_of_notMem hy, zero_mul, mul_zero]
    · refine Eventually.of_forall fun y => ?_
      have hConv : Tendsto (fun n : ℕ => fderiv ℝ (χ n) y e) atTop (𝓝 (fderiv ℝ φ y e)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
          (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)).mul_const ‖e‖)
        rw [← sub_apply]
        exact ((fderiv ℝ (χ n) y - fderiv ℝ φ y).le_opNorm e).trans
          (mul_le_mul_of_nonneg_right (by simpa only [one_div] using hχ_1 n y) (norm_nonneg e))
      exact hConv.smul_const (u y)
  have hRHS_tend : Tendsto (fun n : ℕ => -(∫ y in Q, χ n y • G y e))
      atTop (𝓝 (-(∫ y in Q, φ y • G y e))) := by
    refine Filter.Tendsto.neg ?_
    refine tendsto_integral_of_dominated_convergence (fun y => C₀ * (K_sub.indicator (fun _ => (1 : ℝ)) y * ‖G y e‖))
      ?_ (hGInt.const_mul C₀) ?_ ?_
    · intro n
      exact (hχ_cd n).continuous.aestronglyMeasurable.smul hGe.aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ K_sub
      · rw [Set.indicator_of_mem hy, one_mul, norm_smul, Real.norm_eq_abs]
        have hF0 : |χ n y| ≤ C₀ := by
          have hTri := abs_add_le (χ n y - φ y) (φ y)
          rw [sub_add_cancel] at hTri
          have hStep : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          have hMy : |φ y| ≤ M₀ := by simpa only [Real.norm_eq_abs] using hM₀ y
          have hC0def : C₀ = M₀ + 1 := rfl
          linarith [hχ_0 n y]
        exact mul_le_mul_of_nonneg_right hF0 (norm_nonneg _)
      · have hNot : y ∉ tsupport (χ n) := fun hm => hy (hχ_K n hm)
        rw [image_eq_zero_of_notMem_tsupport hNot, zero_smul, norm_zero,
          Set.indicator_of_notMem hy, zero_mul, mul_zero]
    · refine Eventually.of_forall fun y => ?_
      have hConv : Tendsto (fun n : ℕ => χ n y) atTop (𝓝 (φ y)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by simpa only [Real.norm_eq_abs] using hχ_0 n y)
          tendsto_one_div_add_atTop_nhds_zero_nat
      exact hConv.smul_const (G y e)
  have hEqFun : (fun n : ℕ => ∫ y in Q, fderiv ℝ (χ n) y e • u y) =
      fun n : ℕ => -(∫ y in Q, χ n y • G y e) := funext hEq_n
  rw [hEqFun] at hLHS_tend
  exact tendsto_nhds_unique hLHS_tend hRHS_tend

/-- `LocalWeakSolution.momentum` on a `BoundaryChart` extends from `ContDiff ℝ ∞` tests to
all `ContDiff ℝ 1` compactly supported vector tests whenever `stress η p G + Φ ∈ L²`, `f ∈ L¹_{loc}`,
and `b` is integrable on `wallPatch`. -/
lemma localWeakSolution_momentum_c1_test {η : ℝ} {U : Set Cartesian} {c : Cartesian} {R : ℝ}
    {j : ℕ} {β K : ℝ} (hj : 1 ≤ j) (χ : BoundaryChart U c R j β K) {T : Set Cartesian} (hT : IsOpen T)
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    {b : Cartesian → Cartesian}
    (hWeak : LocalWeakSolution η (U ∩ ball c R) T χ.wallPairing u G p f Φ d b)
    (hΦ : MemLp Φ 2 (volume.restrict (U ∩ ball c R)))
    (hf_int : ∀ K_sub : Set Cartesian, IsCompact K_sub → K_sub ⊆ T →
      IntegrableOn f (U ∩ ball c R ∩ K_sub) volume)
    (hb_meas : AEStronglyMeasurable (b ∘ χ.graphPoint) (volume.restrict χ.wallPatch))
    (hb_int : IntegrableOn (fun w => ‖b (χ.graphPoint w)‖ * χ.areaDensity w) χ.wallPatch volume)
    {ψ : Cartesian → Cartesian} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψT : tsupport ψ ⊆ T) :
    (∫ x in U ∩ ball c R, frobeniusPairing (stress η (p x) (G x) + Φ x) (fderiv ℝ ψ x)) =
      (∫ x in U ∩ ball c R, ⟪f x, ψ x⟫_ℝ) + χ.wallPairing b ψ := by
  let Q := U ∩ ball c R
  let ν := volume.restrict Q
  obtain ⟨K_sub, hK_comp, hK_T, hApprox⟩ := exists_smooth_c1_uniform_approx hT hψ hψc hψT
  have hSec : ∀ n : ℕ, ∃ φ : Cartesian → Cartesian, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ K_sub ∧
      (∀ x : Cartesian, ‖φ x - ψ x‖ ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ x : Cartesian, ‖fderiv ℝ φ x - fderiv ℝ ψ x‖ ≤ 1 / ((n : ℝ) + 1)) := fun n =>
    hApprox (1 / ((n : ℝ) + 1)) (by positivity)
  choose φ hφ_cd hφ_cs hφ_K hφ_0 hφ_1 using hSec
  have hEq_n (n : ℕ) :
      (∫ x in Q, frobeniusPairing (stress η (p x) (G x) + Φ x) (fderiv ℝ (φ n) x)) =
        (∫ x in Q, ⟪f x, φ n x⟫_ℝ) + χ.wallPairing b (φ n) :=
    hWeak.momentum (φ n) (hφ_cd n) (hφ_cs n) ((hφ_K n).trans hK_T)
  let S : Cartesian → Tensor := fun x => stress η (p x) (G x) + Φ x
  have hS_mem : MemLp S 2 ν := by
    let idL : ℝ →L[ℝ] Tensor :=
      (-1 : ℝ) • ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ Cartesian))
    let adjL : Tensor →L[ℝ] Tensor :=
      LinearMap.mkContinuous
        { toFun := ContinuousLinearMap.adjoint
          map_add' := fun A B => map_add ContinuousLinearMap.adjoint A B
          map_smul' := fun c A => by
            ext x
            refine ext_inner_right ℝ fun y => by
              simp [smul_apply] }
        1
        (fun A => by simp)
    let strL : Tensor →L[ℝ] Tensor :=
      (2 * η) • ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ Tensor + adjL))
    have h1m : AEStronglyMeasurable (fun x => idL (p x)) ν :=
      idL.continuous.comp_aestronglyMeasurable hWeak.pressure_memLp.aestronglyMeasurable
    have h2m : AEStronglyMeasurable (fun x => strL (G x)) ν :=
      strL.continuous.comp_aestronglyMeasurable hWeak.gradient_memLp.aestronglyMeasurable
    have hStressM : AEStronglyMeasurable (fun x => stress η (p x) (G x)) ν := by
      have hEq : (fun x => idL (p x) + strL (G x)) = fun x => stress η (p x) (G x) := by
        funext x; ext v; simp [idL, strL, adjL, stress, strain]
      rw [← hEq]
      exact h1m.add h2m
    have hSm : AEStronglyMeasurable S ν := hStressM.add hΦ.aestronglyMeasurable
    have hR_mem : MemLp (fun x => ‖idL‖ * ‖p x‖ + (‖strL‖ * ‖G x‖ + ‖Φ x‖)) 2 ν :=
      (hWeak.pressure_memLp.norm.const_mul ‖idL‖).add
        ((hWeak.gradient_memLp.norm.const_mul ‖strL‖).add hΦ.norm)
    refine hR_mem.mono hSm (Eventually.of_forall fun x => ?_)
    have hEqx : stress η (p x) (G x) = idL (p x) + strL (G x) := by
      ext v; simp [idL, strL, adjL, stress, strain]
    dsimp only [S]
    rw [hEqx, Real.norm_of_nonneg (by positivity)]
    linarith [norm_add_le (idL (p x)) (strL (G x)),
      norm_add_le (idL (p x) + strL (G x)) (Φ x),
      idL.le_opNorm (p x), strL.le_opNorm (G x)]
  have hK_mem : MemLp (K_sub.indicator fun _ => (1 : ℝ)) 2 ν :=
    indicator_memLp_two_of_isCompact hK_comp ν Measure.restrict_le_self
  have hSInt : Integrable (fun x => K_sub.indicator (fun _ => (1 : ℝ)) x * ‖S x‖) ν :=
    MemLp.integrable_mul hK_mem hS_mem.norm
  have hfInt : Integrable (fun x => K_sub.indicator (fun _ => (1 : ℝ)) x * ‖f x‖) ν := by
    have hfOn := hf_int K_sub hK_comp hK_T
    have hEqInd : (fun x => K_sub.indicator (fun _ => (1 : ℝ)) x * ‖f x‖) =
        K_sub.indicator (fun x => ‖f x‖) := by
      funext x
      by_cases hx : x ∈ K_sub <;> simp [hx]
    rw [hEqInd, integrable_indicator_iff hK_comp.measurableSet]
    dsimp only [ν]
    unfold IntegrableOn
    rw [Measure.restrict_restrict hK_comp.measurableSet, inter_comm]
    exact hfOn.norm
  obtain ⟨M₀, _, hM₀⟩ := exists_global_norm_bound_of_hasCompactSupport hψc hψ.continuous
  obtain ⟨M₁, _, hM₁⟩ := exists_global_norm_bound_of_hasCompactSupport (hψc.fderiv ℝ)
    (hψ.continuous_fderiv (by norm_num))
  let C₀ := M₀ + 1
  let C₁ := 3 * (M₁ + 1)
  have hFrobMeas : ∀ {ψ' : Cartesian → Cartesian}, ContDiff ℝ 1 ψ' →
      AEStronglyMeasurable (fun x => frobeniusPairing (S x) (fderiv ℝ ψ' x)) ν := by
    intro ψ' hψ'
    have hD_meas : AEStronglyMeasurable (fderiv ℝ ψ') ν :=
      (hψ'.continuous_fderiv (by norm_num)).aestronglyMeasurable
    have hTerm_meas (i : Fin 3) :
        AEStronglyMeasurable (fun x => ⟪S x (basis3 i), fderiv ℝ ψ' x (basis3 i)⟫_ℝ) ν := by
      have h1 : AEStronglyMeasurable (fun x => S x (basis3 i)) ν :=
        (ContinuousLinearMap.apply ℝ Cartesian (basis3 i)).continuous.comp_aestronglyMeasurable
          hS_mem.aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun x => fderiv ℝ ψ' x (basis3 i)) ν :=
        (ContinuousLinearMap.apply ℝ Cartesian (basis3 i)).continuous.comp_aestronglyMeasurable
          hD_meas
      exact continuous_inner.comp_aestronglyMeasurable (h1.prodMk h2)
    exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ => hTerm_meas i
  have hLHS_tend : Tendsto (fun n : ℕ => ∫ x in Q, frobeniusPairing (S x) (fderiv ℝ (φ n) x))
      atTop (𝓝 (∫ x in Q, frobeniusPairing (S x) (fderiv ℝ ψ x))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => C₁ * (K_sub.indicator (fun _ => (1 : ℝ)) x * ‖S x‖))
      (fun n => hFrobMeas ((hφ_cd n).of_le (by simp))) (hSInt.const_mul C₁) ?_ ?_
    · intro n
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ K_sub
      · rw [Set.indicator_of_mem hx, one_mul, Real.norm_eq_abs]
        have hF1 : ‖fderiv ℝ (φ n) x‖ ≤ M₁ + 1 := by
          have hTri := norm_add_le (fderiv ℝ (φ n) x - fderiv ℝ ψ x) (fderiv ℝ ψ x)
          rw [sub_add_cancel] at hTri
          have hStep : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          linarith [hφ_1 n x, hM₁ x]
        calc
          |frobeniusPairing (S x) (fderiv ℝ (φ n) x)|
              ≤ 3 * ‖S x‖ * ‖fderiv ℝ (φ n) x‖ := norm_frobeniusPairing_le _ _
          _ ≤ 3 * ‖S x‖ * (M₁ + 1) := by gcongr
          _ = C₁ * ‖S x‖ := by ring
      · have hNot : x ∉ tsupport (φ n) := fun hm => hx (hφ_K n hm)
        rw [fderiv_of_notMem_tsupport ℝ hNot]
        simp [frobeniusPairing, hx]
    · refine Eventually.of_forall fun x => ?_
      have hLimD : Tendsto (fun n : ℕ => fderiv ℝ (φ n) x) atTop (𝓝 (fderiv ℝ ψ x)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hφ_1 n x)
          tendsto_one_div_add_atTop_nhds_zero_nat
      have hTerm (i : Fin 3) :
          Tendsto (fun n : ℕ => ⟪S x (basis3 i), fderiv ℝ (φ n) x (basis3 i)⟫_ℝ)
            atTop (𝓝 ⟪S x (basis3 i), fderiv ℝ ψ x (basis3 i)⟫_ℝ) :=
        (tendsto_const_nhds.inner
          (((ContinuousLinearMap.apply ℝ Cartesian (basis3 i)).continuous.tendsto _).comp hLimD))
      exact tendsto_finsetSum Finset.univ fun i _ => hTerm i
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Q ∩ K_sub)) :=
    (hf_int K_sub hK_comp hK_T).aestronglyMeasurable
  have hRHS_vol_tend : Tendsto (fun n : ℕ => ∫ x in Q, ⟪f x, φ n x⟫_ℝ)
      atTop (𝓝 (∫ x in Q, ⟪f x, ψ x⟫_ℝ)) := by
    have hIntOn : ∀ n, AEStronglyMeasurable (fun x => ⟪f x, φ n x⟫_ℝ) ν := fun n => by
      have hSub : IntegrableOn (fun x => ⟪f x, φ n x⟫_ℝ) (Q ∩ K_sub) volume := by
        refine (hf_int K_sub hK_comp hK_T).norm.const_mul C₀ |>.mono' ?_ ?_
        · exact continuous_inner.comp_aestronglyMeasurable
            (hf_meas.prodMk (hφ_cd n).continuous.aestronglyMeasurable)
        · refine Eventually.of_forall fun x => ?_
          rw [Real.norm_eq_abs]
          refine (abs_real_inner_le_norm _ _).trans ?_
          have hF0 : ‖φ n x‖ ≤ C₀ := by
            have hTri := norm_add_le (φ n x - ψ x) (ψ x)
            rw [sub_add_cancel] at hTri
            have hStep : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
            have hC0def : C₀ = M₀ + 1 := rfl
            linarith [hφ_0 n x, hM₀ x]
          exact mul_le_mul_of_nonneg_left hF0 (norm_nonneg _) |>.trans_eq (mul_comm _ _)
      have hZeroOut : ∀ x, x ∉ K_sub → ⟪f x, φ n x⟫_ℝ = 0 := fun x hx => by
        have hNot : x ∉ tsupport (φ n) := fun hm => hx (hφ_K n hm)
        rw [image_eq_zero_of_notMem_tsupport hNot, inner_zero_right]
      have hInd : (fun x => ⟪f x, φ n x⟫_ℝ) = K_sub.indicator (fun x => ⟪f x, φ n x⟫_ℝ) := by
        funext x
        by_cases hx : x ∈ K_sub
        · simp [hx]
        · simp [hx, hZeroOut x hx]
      rw [hInd]
      have hSub_ν : IntegrableOn (fun x => ⟪f x, φ n x⟫_ℝ) K_sub ν := by
        dsimp only [ν]
        unfold IntegrableOn
        rw [Measure.restrict_restrict hK_comp.measurableSet, inter_comm]
        exact hSub
      exact ((integrable_indicator_iff hK_comp.measurableSet).mpr hSub_ν).aestronglyMeasurable
    refine tendsto_integral_of_dominated_convergence
      (fun x => C₀ * (K_sub.indicator (fun _ => (1 : ℝ)) x * ‖f x‖))
      hIntOn (hfInt.const_mul C₀) ?_ ?_
    · intro n
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ K_sub
      · rw [Set.indicator_of_mem hx, one_mul, Real.norm_eq_abs]
        have hF0 : ‖φ n x‖ ≤ C₀ := by
          have hTri := norm_add_le (φ n x - ψ x) (ψ x)
          rw [sub_add_cancel] at hTri
          have hStep : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          have hC0def : C₀ = M₀ + 1 := rfl
          linarith [hφ_0 n x, hM₀ x]
        exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left hF0 (norm_nonneg _)).trans_eq (mul_comm _ _))
      · have hNot : x ∉ tsupport (φ n) := fun hm => hx (hφ_K n hm)
        rw [image_eq_zero_of_notMem_tsupport hNot, inner_zero_right, norm_zero,
          Set.indicator_of_notMem hx, zero_mul, mul_zero]
    · refine Eventually.of_forall fun x => ?_
      have hLim : Tendsto (fun n : ℕ => φ n x) atTop (𝓝 (ψ x)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hφ_0 n x)
          tendsto_one_div_add_atTop_nhds_zero_nat
      exact tendsto_const_nhds.inner hLim
  have hRHS_wall_tend : Tendsto (fun n : ℕ => χ.wallPairing b (φ n))
      atTop (𝓝 (χ.wallPairing b ψ)) := by
    have hContA : ContinuousOn χ.a (ball (0 : Transverse) R) :=
      χ.jets.contDiffOn.continuousOn
    have hContG : ContinuousOn χ.graphPoint (ball (0 : Transverse) R) := by
      refine continuousOn_const.add (χ.e.symm.continuous.comp_continuousOn ?_)
      have hPair : ContinuousOn (fun w : Transverse => (![w 0, w 1, χ.a w] : Fin 3 → ℝ))
          (ball (0 : Transverse) R) := by
        rw [continuousOn_pi]
        intro i
        fin_cases i
        · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).continuousOn
        · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).continuousOn
        · exact hContA
      exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous).comp_continuousOn hPair
    have hContDa : ContinuousOn (fderiv ℝ χ.a) (ball (0 : Transverse) R) := by
      have hC1 : ContDiffOn ℝ (1 : ℕ) χ.a (ball (0 : Transverse) R) :=
        χ.jets.contDiffOn.of_le (by exact_mod_cast hj)
      have hW : ContinuousOn (fderivWithin ℝ χ.a (ball (0 : Transverse) R)) (ball (0 : Transverse) R) :=
        hC1.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn le_rfl
      refine hW.congr fun w hw => ?_
      exact ((fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffOn w hw)
        ((hC1.differentiableOn one_ne_zero w hw).differentiableAt (isOpen_ball.mem_nhds hw)))).symm
    have hContDens : ContinuousOn χ.areaDensity (ball (0 : Transverse) R) := by
      refine ContinuousOn.sqrt (continuousOn_const.add ((hContDa.norm).pow 2))
    have hWallSub : χ.wallPatch ⊆ ball (0 : Transverse) R := fun _ hw => hw.1
    have hWallOpen : IsOpen χ.wallPatch := by
      rw [isOpen_iff_mem_nhds]
      intro w hw
      have h1 : ball (0 : Transverse) R ∈ 𝓝 w := isOpen_ball.mem_nhds hw.1
      have h2 : χ.graphPoint ⁻¹' ball c R ∈ 𝓝 w :=
        (hContG.continuousAt h1).preimage_mem_nhds (isOpen_ball.mem_nhds hw.2)
      exact Filter.inter_mem h1 h2
    have hWallMeas : MeasurableSet χ.wallPatch := hWallOpen.measurableSet
    unfold BoundaryChart.wallPairing
    refine tendsto_integral_of_dominated_convergence
      (fun w => C₀ * (‖b (χ.graphPoint w)‖ * χ.areaDensity w))
      ?_ (hb_int.const_mul C₀) ?_ ?_
    · intro n
      have hPhiG : AEStronglyMeasurable (fun w => φ n (χ.graphPoint w))
          (volume.restrict χ.wallPatch) :=
        ((hφ_cd n).continuous.comp_continuousOn (hContG.mono hWallSub)).aestronglyMeasurable
          hWallMeas
      have hDensMeas : AEStronglyMeasurable χ.areaDensity (volume.restrict χ.wallPatch) :=
        (hContDens.mono hWallSub).aestronglyMeasurable hWallMeas
      exact (continuous_inner.comp_aestronglyMeasurable (hb_meas.prodMk hPhiG)).mul hDensMeas
    · intro n
      refine Eventually.of_forall fun w => ?_
      have hDensNN : 0 ≤ χ.areaDensity w := Real.sqrt_nonneg _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hDensNN]
      have hF0 : ‖φ n (χ.graphPoint w)‖ ≤ C₀ := by
        have hTri := norm_add_le (φ n (χ.graphPoint w) - ψ (χ.graphPoint w)) (ψ (χ.graphPoint w))
        rw [sub_add_cancel] at hTri
        have hStep : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        have hC0def : C₀ = M₀ + 1 := rfl
        linarith [hφ_0 n (χ.graphPoint w), hM₀ (χ.graphPoint w)]
      calc
        |⟪b (χ.graphPoint w), φ n (χ.graphPoint w)⟫_ℝ| * χ.areaDensity w
            ≤ (‖b (χ.graphPoint w)‖ * C₀) * χ.areaDensity w :=
              mul_le_mul_of_nonneg_right
                ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hF0 (norm_nonneg _)))
                (Real.sqrt_nonneg _)
        _ = C₀ * (‖b (χ.graphPoint w)‖ * χ.areaDensity w) := by ring
    · refine Eventually.of_forall fun w => ?_
      have hLim : Tendsto (fun n : ℕ => φ n (χ.graphPoint w)) atTop (𝓝 (ψ (χ.graphPoint w))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hφ_0 n _)
          tendsto_one_div_add_atTop_nhds_zero_nat
      exact (tendsto_const_nhds.inner hLim).mul_const _
  have hRHS_tend := hRHS_vol_tend.add hRHS_wall_tend
  have hEqFun : (fun n : ℕ => ∫ x in Q, frobeniusPairing (S x) (fderiv ℝ (φ n) x)) =
      fun n : ℕ => (∫ x in Q, ⟪f x, φ n x⟫_ℝ) + χ.wallPairing b (φ n) := funext hEq_n
  rw [hEqFun] at hLHS_tend
  exact tendsto_nhds_unique hLHS_tend hRHS_tend

end SmoothTestDensity

/-! ## Section 4: Tangent-plane rotation and BoundaryChart re-graphing -/

section TangentRotation

/-- Any continuous linear functional on `Transverse` is represented by its Riesz vector
`grad := m e₀ • e₀ + m e₁ • e₁`, with `‖m‖ ^ 2 = (m e₀) ^ 2 + (m e₁) ^ 2`. -/
lemma riesz_transverse (m : Transverse →L[ℝ] ℝ) :
    let grad : Transverse := WithLp.toLp 2 ![m (basis2 0), m (basis2 1)]
    (∀ v : Transverse, m v = ⟪grad, v⟫_ℝ) ∧
      ‖m‖ ^ 2 = (m (basis2 0)) ^ 2 + (m (basis2 1)) ^ 2 := by
  let grad : Transverse := WithLp.toLp 2 ![m (basis2 0), m (basis2 1)]
  have hRep : ∀ v : Transverse, m v = ⟪grad, v⟫_ℝ := by
    intro v
    have hv : v = v 0 • basis2 0 + v 1 • basis2 1 := expand_transverse v
    conv_lhs => rw [hv, map_add, map_smul, map_smul]
    simp [grad, PiLp.inner_apply, Fin.sum_univ_two]
  have hGradSq : ‖grad‖ ^ 2 = (m (basis2 0)) ^ 2 + (m (basis2 1)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl
  have hLe : ‖m‖ ≤ ‖grad‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg grad) fun v => ?_
    rw [hRep v, Real.norm_eq_abs]
    exact abs_real_inner_le_norm grad v
  have hGe : ‖grad‖ ≤ ‖m‖ := by
    by_cases hg : grad = 0
    · simp [hg]
    · have hPos : 0 < ‖grad‖ := norm_pos_iff.mpr hg
      have hApp := m.le_opNorm grad
      rw [hRep grad, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)] at hApp
      nlinarith
  have hEq : ‖m‖ = ‖grad‖ := le_antisymm hLe hGe
  refine ⟨hRep, ?_⟩
  rw [hEq, hGradSq]

/-- Householder reflection across unit vector `u` (fixing `u` and negating `u⊥`), which is
self-inverse (`R.symm = R`) and linear isometric on `Cartesian`. -/
def householderRefl (u : Cartesian) (hu : ‖u‖ = 1) : Cartesian ≃ₗᵢ[ℝ] Cartesian where
  toFun x := (2 * ⟪x, u⟫_ℝ) • u - x
  map_add' x y := by
    simp only [inner_add_left, mul_add, add_smul]
    abel
  map_smul' c x := by
    simp only [real_inner_smul_left, RingHom.id_apply, smul_sub, smul_smul]
    module
  invFun x := (2 * ⟪x, u⟫_ℝ) • u - x
  left_inv x := by
    have hInn : ⟪(2 * ⟪x, u⟫_ℝ) • u - x, u⟫_ℝ = ⟪x, u⟫_ℝ := by
      simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow,
        mul_one]
      ring
    dsimp only
    rw [hInn]
    module
  right_inv x := by
    have hInn : ⟪(2 * ⟪x, u⟫_ℝ) • u - x, u⟫_ℝ = ⟪x, u⟫_ℝ := by
      simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow,
        mul_one]
      ring
    dsimp only
    rw [hInn]
    module
  norm_map' x := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg x)]
    congr 1
    calc
      ‖(2 * ⟪x, u⟫_ℝ) • u - x‖ ^ 2
        = ⟪(2 * ⟪x, u⟫_ℝ) • u - x, (2 * ⟪x, u⟫_ℝ) • u - x⟫_ℝ :=
          (real_inner_self_eq_norm_sq _).symm
      _ = ⟪x, x⟫_ℝ := by
          simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
            real_inner_comm x u]
          rw [real_inner_self_eq_norm_sq u, hu]
          ring
      _ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x

@[simp] lemma householderRefl_apply (u : Cartesian) (hu : ‖u‖ = 1) (x : Cartesian) :
    householderRefl u hu x = (2 * ⟪x, u⟫_ℝ) • u - x := rfl

lemma householderRefl_unit_map {ν : Cartesian} (hν : ‖ν‖ = 1) (hPos : 0 < 1 + ⟪ν, basis3 2⟫_ℝ) :
    let u := (‖ν + basis3 2‖⁻¹) • (ν + basis3 2)
    ∃ hu : ‖u‖ = 1, householderRefl u hu ν = basis3 2 ∧ householderRefl u hu (basis3 2) = ν := by
  let w : Cartesian := ν + basis3 2
  have hwSq : ‖w‖ ^ 2 = 2 * (1 + ⟪ν, basis3 2⟫_ℝ) := by
    dsimp only [w]
    rw [← real_inner_self_eq_norm_sq]
    have hb2 : ‖basis3 2‖ = 1 := norm_basis3 2
    simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, hν, hb2,
      one_pow, real_inner_comm (basis3 2) ν]
    ring
  have hwPos : 0 < ‖w‖ := by
    have : 0 < ‖w‖ ^ 2 := by rw [hwSq]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg w) (by simpa using this)
  let u : Cartesian := (‖w‖⁻¹) • w
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwPos.le), inv_mul_cancel₀ hwPos.ne']
  refine ⟨hu, ?_, ?_⟩
  · have hNu : ⟪ν, u⟫_ℝ = ‖w‖ / 2 := by
      have hNw : ⟪ν, w⟫_ℝ = 1 + ⟪ν, basis3 2⟫_ℝ := by
        dsimp only [w]
        rw [inner_add_right, real_inner_self_eq_norm_sq, hν, one_pow]
      dsimp only [u]
      rw [real_inner_smul_right, hNw]
      have hSq : ‖w‖ * ‖w‖ = 2 * (1 + ⟪ν, basis3 2⟫_ℝ) := by simpa [sq] using hwSq
      field_simp [hwPos.ne']
      linarith
    have hMap : householderRefl u hu ν = basis3 2 := by
      rw [householderRefl_apply, hNu]
      dsimp only [u, w]
      rw [smul_smul]
      have hCoeff : 2 * (‖w‖ / 2) * ‖w‖⁻¹ = 1 := by field_simp [hwPos.ne']
      rw [hCoeff, one_smul]
      abel
    exact hMap
  · have hMap : householderRefl u hu ν = basis3 2 := by
      have hNu : ⟪ν, u⟫_ℝ = ‖w‖ / 2 := by
        have hNw : ⟪ν, w⟫_ℝ = 1 + ⟪ν, basis3 2⟫_ℝ := by
          dsimp only [w]
          rw [inner_add_right, real_inner_self_eq_norm_sq, hν, one_pow]
        dsimp only [u]
        rw [real_inner_smul_right, hNw]
        have hSq : ‖w‖ * ‖w‖ = 2 * (1 + ⟪ν, basis3 2⟫_ℝ) := by simpa [sq] using hwSq
        field_simp [hwPos.ne']
        linarith
      rw [householderRefl_apply, hNu]
      dsimp only [u, w]
      rw [smul_smul]
      have hCoeff : 2 * (‖w‖ / 2) * ‖w‖⁻¹ = 1 := by field_simp [hwPos.ne']
      rw [hCoeff, one_smul]
      abel
    calc
      householderRefl u hu (basis3 2) = householderRefl u hu (householderRefl u hu ν) := by
        rw [hMap]
      _ = ν := (householderRefl u hu).left_inv ν

/-- Lagrange / Gram determinant surface-area identity: if an isometry `R` transforms the graph
tangent map `dh ↦ toFlatPlane dh (m dh)` into `dh ↦ toFlatPlane (M dh) (gt (M dh))` (`M` invertible),
then `1 + ‖m‖^2 = (det2 M)^2 * (1 + ‖gt‖^2)` and hence `√(1 + ‖m‖^2) * |det2 M|⁻¹ = √(1 + ‖gt‖^2)`. -/
lemma surface_area_jacobian_identity (R : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (m gt : Transverse →L[ℝ] ℝ) (M : Transverse →L[ℝ] Transverse)
    (hConj : ∀ dh : Transverse, R (toFlatPlane dh (m dh)) = toFlatPlane (M dh) (gt (M dh)))
    (hDet : det2 M ≠ 0) :
    Real.sqrt (1 + ‖m‖ ^ 2) * |det2 M|⁻¹ = Real.sqrt (1 + ‖gt‖ ^ 2) := by
  have hm_sq : ‖m‖ ^ 2 = (m (basis2 0)) ^ 2 + (m (basis2 1)) ^ 2 := (riesz_transverse m).2
  have hgt_sq : ‖gt‖ ^ 2 = (gt (basis2 0)) ^ 2 + (gt (basis2 1)) ^ 2 := (riesz_transverse gt).2
  have hgt_exp (u : Transverse) : gt u = gt (basis2 0) * u 0 + gt (basis2 1) * u 1 := by
    have hu := expand_transverse u
    conv_lhs => rw [hu, map_add, map_smul, map_smul]
    ring
  have h00 : ⟪toFlatPlane (basis2 0) (m (basis2 0)), toFlatPlane (basis2 0) (m (basis2 0))⟫_ℝ =
      ⟪toFlatPlane (M (basis2 0)) (gt (M (basis2 0))),
        toFlatPlane (M (basis2 0)) (gt (M (basis2 0)))⟫_ℝ := by
    rw [← hConj (basis2 0), R.inner_map_map]
  have h11 : ⟪toFlatPlane (basis2 1) (m (basis2 1)), toFlatPlane (basis2 1) (m (basis2 1))⟫_ℝ =
      ⟪toFlatPlane (M (basis2 1)) (gt (M (basis2 1))),
        toFlatPlane (M (basis2 1)) (gt (M (basis2 1)))⟫_ℝ := by
    rw [← hConj (basis2 1), R.inner_map_map]
  have h01 : ⟪toFlatPlane (basis2 0) (m (basis2 0)), toFlatPlane (basis2 1) (m (basis2 1))⟫_ℝ =
      ⟪toFlatPlane (M (basis2 0)) (gt (M (basis2 0))),
        toFlatPlane (M (basis2 1)) (gt (M (basis2 1)))⟫_ℝ := by
    rw [← hConj (basis2 0), ← hConj (basis2 1), R.inner_map_map]
  have hInnFlat (u v : Transverse) (a b : ℝ) :
      ⟪toFlatPlane u a, toFlatPlane v b⟫_ℝ = u 0 * v 0 + u 1 * v 1 + a * b := by
    simp [toFlatPlane, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  rw [hInnFlat, hInnFlat, hgt_exp (M (basis2 0))] at h00
  rw [hInnFlat, hInnFlat, hgt_exp (M (basis2 1))] at h11
  rw [hInnFlat, hInnFlat, hgt_exp (M (basis2 0)), hgt_exp (M (basis2 1))] at h01
  simp only [basis2_apply] at h00 h11 h01
  norm_num at h00 h11 h01
  have hIdSq : 1 + ‖m‖ ^ 2 = (det2 M) ^ 2 * (1 + ‖gt‖ ^ 2) := by
    rw [hm_sq, hgt_sq]
    unfold det2
    calc
      1 + (m (basis2 0) ^ 2 + m (basis2 1) ^ 2)
        = (1 + m (basis2 0) * m (basis2 0)) * (1 + m (basis2 1) * m (basis2 1)) -
            (m (basis2 0) * m (basis2 1)) ^ 2 := by ring
      _ = (((M (basis2 0) 0 * M (basis2 0) 0 + M (basis2 0) 1 * M (basis2 0) 1) +
            (gt (basis2 0) * M (basis2 0) 0 + gt (basis2 1) * M (basis2 0) 1) *
              (gt (basis2 0) * M (basis2 0) 0 + gt (basis2 1) * M (basis2 0) 1)) *
          ((M (basis2 1) 0 * M (basis2 1) 0 + M (basis2 1) 1 * M (basis2 1) 1) +
            (gt (basis2 0) * M (basis2 1) 0 + gt (basis2 1) * M (basis2 1) 1) *
              (gt (basis2 0) * M (basis2 1) 0 + gt (basis2 1) * M (basis2 1) 1)) -
          ((M (basis2 0) 0 * M (basis2 1) 0 + M (basis2 0) 1 * M (basis2 1) 1) +
            (gt (basis2 0) * M (basis2 0) 0 + gt (basis2 1) * M (basis2 0) 1) *
              (gt (basis2 0) * M (basis2 1) 0 + gt (basis2 1) * M (basis2 1) 1)) ^ 2) := by
          rw [h00, h11, h01]
      _ = (M (basis2 0) 0 * M (basis2 1) 1 - M (basis2 0) 1 * M (basis2 1) 0) ^ 2 *
            (1 + (gt (basis2 0) ^ 2 + gt (basis2 1) ^ 2)) := by ring
  have hDetAbs : 0 < |det2 M| := abs_pos.mpr hDet
  rw [hIdSq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  field_simp [hDetAbs.ne']

/-- Relate `fderivWithin` to the 1st jet `continuousMultilinearCurryFin1`. -/
lemma fderivWithin_eq_curryFin1 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (f : E → F) {x : E}
    (hx : UniqueDiffWithinAt ℝ U x) :
    fderivWithin ℝ f U x =
      continuousMultilinearCurryFin1 ℝ E F (iteratedFDerivWithin ℝ 1 f U x) := by
  ext v
  rw [continuousMultilinearCurryFin1_apply, iteratedFDerivWithin_one_apply hx]
  simp

lemma norm_fderiv_le_of_holderBudget {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {j : ℕ}
    (hj : 1 ≤ j) (J : ClosedPatchJets U f j) {β B : ℝ} (hJ : HolderBudget J β B)
    {x : E} (hx : x ∈ U) : ‖fderiv ℝ f x‖ ≤ B := by
  have hEq : fderiv ℝ f x = fderivWithin ℝ f U x :=
    (fderivWithin_eq_fderiv (J.isOpen.uniqueDiffOn x hx)
      (((J.contDiffOn.of_le (by exact_mod_cast hj)).differentiableOn one_ne_zero x hx).differentiableAt
        (J.isOpen.mem_nhds hx))).symm
  rw [hEq, fderivWithin_eq_curryFin1 f (J.isOpen.uniqueDiffOn x hx), LinearIsometryEquiv.norm_map,
    ← J.agree 1 hj hx]
  exact norm_jet_le_of_holderBudget hJ hj (subset_closure hx)

lemma norm_fderiv_sub_le_of_holderBudget {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hConv : Convex ℝ U) {f : E → F}
    {j : ℕ} (hj : 2 ≤ j) (J : ClosedPatchJets U f j) {β B : ℝ} (hJ : HolderBudget J β B)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ B * dist x y := by
  have hDiff (z : E) (hz : z ∈ U) : DifferentiableAt ℝ f z :=
    ((J.contDiffOn.of_le (by exact_mod_cast (show 1 ≤ j by omega))).differentiableOn
      one_ne_zero z hz).differentiableAt (J.isOpen.mem_nhds hz)
  rw [← fderivWithin_eq_fderiv (J.isOpen.uniqueDiffOn x hx) (hDiff x hx),
    ← fderivWithin_eq_fderiv (J.isOpen.uniqueDiffOn y hy) (hDiff y hy),
    fderivWithin_eq_curryFin1 f (J.isOpen.uniqueDiffOn x hx),
    fderivWithin_eq_curryFin1 f (J.isOpen.uniqueDiffOn y hy),
    ← map_sub, LinearIsometryEquiv.norm_map,
    ← J.agree 1 (by omega) hx, ← J.agree 1 (by omega) hy]
  obtain ⟨M, _, hBound, hSum⟩ := hJ
  have hLip := norm_jet_sub_le_lipschitz_of_convex hConv J hBound (show 1 < j by omega)
    (subset_closure hx) (subset_closure hy)
  have hM2 : M 2 ≤ B := by
    have hS : M 2 ≤ ∑ m ∈ Finset.range (j + 1), M m :=
      Finset.single_le_sum (fun m hm => hBound.M_nonneg m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
        (Finset.mem_range.mpr (by omega))
    linarith [hBound.H_nonneg]
  exact hLip.trans (mul_le_mul_of_nonneg_right hM2 dist_nonneg)

/-- Any `ContDiffOn ℝ (m + n)` function on a `UniqueDiffOn` set has `ContDiffOn ℝ n` `m`-th
`iteratedFDerivWithin`. -/
lemma contDiffOn_iteratedFDerivWithin {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : UniqueDiffOn ℝ U) {f : E → F} :
    ∀ (m n : ℕ), ContDiffOn ℝ (m + n : ℕ) f U →
      ContDiffOn ℝ (n : ℕ) (iteratedFDerivWithin ℝ m f U) U := by
  intro m
  induction m with
  | zero =>
    intro n hf
    have hEq : iteratedFDerivWithin ℝ 0 f U =
        (continuousMultilinearCurryFin0 ℝ E F).symm ∘ f := by
      ext x v
      simp [iteratedFDerivWithin_zero_apply]
    rw [hEq]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
      (by simpa using hf)
  | succ m ih =>
    intro n hf
    have hmn : ContDiffOn ℝ (m + (n + 1) : ℕ) f U := by
      convert hf using 2
      omega
    have hm1 := ih (n + 1) hmn
    have hfd : ContDiffOn ℝ (n : ℕ) (fderivWithin ℝ (iteratedFDerivWithin ℝ m f U) U) U := by
      have hSucc : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) (iteratedFDerivWithin ℝ m f U) U := by
        simpa [Nat.cast_add, Nat.cast_one] using hm1
      exact ((contDiffOn_succ_iff_fderivWithin hU).mp hSucc).2.2
    rw [iteratedFDerivWithin_succ_eq_comp_left]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ => E) F).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hfd

/-- `iteratedFDerivWithin` of a translation `fun x => f (w₀ + x)` on an open ball equals the
translated `iteratedFDerivWithin`. -/
lemma iteratedFDerivWithin_shift_ball {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {R r₀ : ℝ} {w₀ : E}
    (hw₀ : ∀ h ∈ ball (0 : E) r₀, w₀ + h ∈ ball (0 : E) R) {f : E → F} :
    ∀ {k : ℕ}, ContDiffOn ℝ k f (ball (0 : E) R) → ∀ {h : E}, h ∈ ball (0 : E) r₀ →
      iteratedFDerivWithin ℝ k (fun x => f (w₀ + x)) (ball (0 : E) r₀) h =
        iteratedFDerivWithin ℝ k f (ball (0 : E) R) (w₀ + h) := by
  intro k
  induction k with
  | zero =>
    intro _ h _
    ext
    simp [iteratedFDerivWithin_zero_apply]
  | succ k ih =>
    intro hk h hh
    have hC_k : ContDiffOn ℝ k f (ball (0 : E) R) := hk.of_le (by exact_mod_cast Nat.le_succ k)
    have hEq_k : EqOn (iteratedFDerivWithin ℝ k (fun x => f (w₀ + x)) (ball (0 : E) r₀))
        (fun x => iteratedFDerivWithin ℝ k f (ball (0 : E) R) (w₀ + x)) (ball (0 : E) r₀) :=
      fun x hx => ih hC_k hx
    have hC1 : ContDiffOn ℝ (1 : ℕ) (iteratedFDerivWithin ℝ k f (ball (0 : E) R)) (ball (0 : E) R) :=
      contDiffOn_iteratedFDerivWithin isOpen_ball.uniqueDiffOn k 1 (by
        convert hk using 2)
    have hDiffAt : DifferentiableAt ℝ (iteratedFDerivWithin ℝ k f (ball (0 : E) R)) (w₀ + h) :=
      ((hC1.differentiableOn one_ne_zero) (w₀ + h) (hw₀ h hh)).differentiableAt
        (isOpen_ball.mem_nhds (hw₀ h hh))
    have hHas : HasFDerivWithinAt
        (fun x => iteratedFDerivWithin ℝ k f (ball (0 : E) R) (w₀ + x))
        (fderiv ℝ (iteratedFDerivWithin ℝ k f (ball (0 : E) R)) (w₀ + h)) (ball (0 : E) r₀) h := by
      have hComp := hDiffAt.hasFDerivAt.comp h ((hasFDerivAt_id h).const_add w₀)
      rw [ContinuousLinearMap.comp_id] at hComp
      exact hComp.hasFDerivWithinAt
    rw [iteratedFDerivWithin_succ_eq_comp_left, iteratedFDerivWithin_succ_eq_comp_left]
    simp only [Function.comp_apply]
    congr 1
    rw [fderivWithin_congr hEq_k (ih hC_k hh),
      hHas.fderivWithin (isOpen_ball.uniqueDiffOn h hh),
      fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffOn (w₀ + h) (hw₀ h hh)) hDiffAt]

lemma holderBudget_closedPatchJetsOfFDeriv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f f₀ : E → F} {f' : E → E →L[ℝ] F}
    {k : ℕ} (hCont : ContinuousOn f₀ (closure U)) (hEq₀ : EqOn f₀ f U)
    (hDeriv : ∀ x ∈ U, HasFDerivWithinAt f (f' x) U x)
    {J' : ClosedPatchJets U f' k} {β B' M₀ : ℝ}
    (hJ' : HolderBudget J' β B') (hM₀ : 0 ≤ M₀) (hBd : ∀ x ∈ closure U, ‖f₀ x‖ ≤ M₀) :
    HolderBudget (closedPatchJetsOfFDeriv hCont hEq₀ hDeriv J') β (M₀ + B') := by
  obtain ⟨M', H', hBound', hSum'⟩ := hJ'
  let M : ℕ → ℝ := fun j =>
    match j with
    | 0 => M₀
    | m + 1 => M' m
  refine ⟨M, H', holderBound_closedPatchJetsOfFDeriv hCont hEq₀ hDeriv hBound' hM₀ hBd, ?_⟩
  rw [Finset.sum_range_succ']
  dsimp only [M]
  linarith

lemma holderData_ofFDeriv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f f₀ : E → F} {f' : E → E →L[ℝ] F}
    {k : ℕ} (hCont : ContinuousOn f₀ (closure U)) (hEq₀ : EqOn f₀ f U)
    (hDeriv : ∀ x ∈ U, HasFDerivWithinAt f (f' x) U x)
    {β B' M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hBd : ∀ x ∈ closure U, ‖f₀ x‖ ≤ M₀)
    (hf' : HolderData U f' k β B') : HolderData U f (k + 1) β (M₀ + B') := by
  obtain ⟨J', hJ'⟩ := hf'
  exact ⟨closedPatchJetsOfFDeriv hCont hEq₀ hDeriv J',
    holderBudget_closedPatchJetsOfFDeriv hCont hEq₀ hDeriv hJ' hM₀ hBd⟩

lemma littleData_ofFDeriv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f f₀ : E → F} {f' : E → E →L[ℝ] F}
    {k : ℕ} (hCont : ContinuousOn f₀ (closure U)) (hEq₀ : EqOn f₀ f U)
    (hDeriv : ∀ x ∈ U, HasFDerivWithinAt f (f' x) U x)
    {β : ℝ} (hf' : LittleData U f' k β) : LittleData U f (k + 1) β := by
  obtain ⟨J', hL'⟩ := hf'
  exact ⟨closedPatchJetsOfFDeriv hCont hEq₀ hDeriv J',
    littleTop_closedPatchJetsOfFDeriv hCont hEq₀ hDeriv hL'⟩

private lemma closedPatchJets_lower_on_closure {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {p : E → ℝ} {k : ℕ} (Jp : ClosedPatchJets U p k) {c₀ : ℝ}
    (hc₀ : ∀ x ∈ U, c₀ ≤ p x) : ∀ x ∈ closure U, c₀ ≤ Jp.value x := by
  intro x hx
  have hxIm : Jp.value x ∈ closure (Jp.value '' U) :=
    (closedPatchJets_value_continuousOn Jp).image_closure ⟨x, hx, rfl⟩
  have hSub : closure (Jp.value '' U) ⊆ Set.Ici c₀ := by
    refine isClosed_Ici.closure_subset_iff.mpr ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [Jp.value_eq hy]
    exact hc₀ y hy
  exact hSub hxIm

lemma holderData_inv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (β c₀ Bp : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hc₀ : 0 < c₀) (hBp : 0 ≤ Bp) :
    ∃ Binv ≥ 0, ∀ {U : Set E}, Convex ℝ U → ∀ {p : E → ℝ},
      (∀ x ∈ U, c₀ ≤ p x) → HolderData U p k β Bp →
      HolderData U (fun x => (p x)⁻¹) k β Binv := by
  obtain ⟨Binv, hBinv, hInv⟩ := exists_closedPatchJets_inv (E := E) k β c₀ Bp hβ₀ hβ₁ hc₀ hBp
  refine ⟨Binv, hBinv, fun {U} hConv p hp hJp => ?_⟩
  obtain ⟨Jp, hBpJ⟩ := hJp
  exact hInv hConv Jp (closedPatchJets_lower_on_closure Jp hp) hBpJ

lemma littleData_inv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {U : Set E} (hConv : Convex ℝ U) {p : E → ℝ}
    {β c₀ Bp : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hc₀ : 0 < c₀)
    (hp : ∀ x ∈ U, c₀ ≤ p x) (hpB : HolderData U p k β Bp) (hpL : LittleData U p k β) :
    LittleData U (fun x => (p x)⁻¹) k β := by
  obtain ⟨Jp_b, hJp_b⟩ := hpB
  obtain ⟨Jp_l, hJp_l⟩ := hpL
  have hLp : LittleTop Jp_b β := littleTop_congr Jp_l Jp_b (fun _ _ => rfl) hJp_l
  have hc₀_bd := closedPatchJets_lower_on_closure Jp_b hp
  have hBp0 : 0 ≤ Bp := holderBudget_nonneg hJp_b
  obtain ⟨_, _, hInv⟩ := exists_closedPatchJets_inv (E := E) k β c₀ Bp hβ₀ hβ₁.le hc₀ hBp0
  obtain ⟨Jinv, _⟩ := hInv hConv Jp_b hc₀_bd hJp_b
  exact ⟨Jinv, littleTop_inv k hConv Jp_b Jinv hβ₀ hβ₁ hc₀ hc₀_bd hJp_b hLp⟩

lemma holderData_sqrt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (β c₀ Bp : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hc₀ : 0 < c₀) (hBp : 0 ≤ Bp) :
    ∃ Bsq ≥ 0, ∀ {U : Set E}, Convex ℝ U → ∀ {p : E → ℝ},
      (∀ x ∈ U, c₀ ≤ p x) → HolderData U p k β Bp →
      HolderData U (fun x => Real.sqrt (p x)) k β Bsq := by
  obtain ⟨Bsq, hBsq, hSq⟩ := exists_closedPatchJets_sqrt (E := E) k β c₀ Bp hβ₀ hβ₁ hc₀ hBp
  refine ⟨Bsq, hBsq, fun {U} hConv p hp hJp => ?_⟩
  obtain ⟨Jp, hBpJ⟩ := hJp
  exact hSq hConv Jp (closedPatchJets_lower_on_closure Jp hp) hBpJ

lemma littleData_sqrt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {U : Set E} (hConv : Convex ℝ U) {p : E → ℝ}
    {β c₀ Bp : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hc₀ : 0 < c₀)
    (hp : ∀ x ∈ U, c₀ ≤ p x) (hpB : HolderData U p k β Bp) (hpL : LittleData U p k β) :
    LittleData U (fun x => Real.sqrt (p x)) k β := by
  obtain ⟨Jp_b, hJp_b⟩ := hpB
  obtain ⟨Jp_l, hJp_l⟩ := hpL
  have hLp : LittleTop Jp_b β := littleTop_congr Jp_l Jp_b (fun _ _ => rfl) hJp_l
  have hc₀_bd := closedPatchJets_lower_on_closure Jp_b hp
  have hBp0 : 0 ≤ Bp := holderBudget_nonneg hJp_b
  obtain ⟨_, _, hSq⟩ := exists_closedPatchJets_sqrt (E := E) k β c₀ Bp hβ₀ hβ₁.le hc₀ hBp0
  obtain ⟨Jsq, _⟩ := hSq hConv Jp_b hc₀_bd hJp_b
  exact ⟨Jsq, littleTop_sqrt k hConv Jp_b Jsq hβ₀ hβ₁ hc₀ hc₀_bd hJp_b hLp⟩

/-- Translate a `ClosedPatchJets (ball 0 R) f j` centered at `w₀` onto `ball 0 r₀` when
`closure (ball 0 r₀) + w₀ ⊆ ball 0 R`. -/
def closedPatchJetsShift {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {R r₀ : ℝ} {w₀ : E} {f : E → F} {j : ℕ}
    (J : ClosedPatchJets (ball (0 : E) R) f j)
    (hw₀ : ∀ h ∈ closure (ball (0 : E) r₀), w₀ + h ∈ ball (0 : E) R) :
    ClosedPatchJets (ball (0 : E) r₀) (fun h => f (w₀ + h)) j where
  isOpen := isOpen_ball
  contDiffOn := J.contDiffOn.comp (contDiff_const.add contDiff_id).contDiffOn
    (fun h hh => hw₀ h (subset_closure hh))
  jet m h := J.jet m (w₀ + h)
  continuous m hm := (J.continuous m hm).comp (continuous_const.add continuous_id).continuousOn
    (fun h hh => subset_closure (hw₀ h hh))
  agree m hm h hh := by
    dsimp only
    rw [J.agree m hm (hw₀ h (subset_closure hh))]
    exact (iteratedFDerivWithin_shift_ball (fun x hx => hw₀ x (subset_closure hx))
      (J.contDiffOn.of_le (by exact_mod_cast hm)) hh).symm

lemma holderBudget_shift {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {R r₀ : ℝ} {w₀ : E} {f : E → F} {j : ℕ}
    (J : ClosedPatchJets (ball (0 : E) R) f j)
    (hw₀ : ∀ h ∈ closure (ball (0 : E) r₀), w₀ + h ∈ ball (0 : E) R)
    {β B : ℝ} (hJ : HolderBudget J β B) :
    HolderBudget (closedPatchJetsShift J hw₀) β B := by
  obtain ⟨M, H, hB, hSum⟩ := hJ
  refine ⟨M, H, ⟨hB.M_nonneg, hB.H_nonneg, ?_, ?_⟩, hSum⟩
  · intro m hm x hx
    exact hB.jet_le m hm (w₀ + x) (subset_closure (hw₀ x hx))
  · intro x hx y hy hxy
    have hDist : dist (w₀ + x) (w₀ + y) = dist x y := by simp [dist_eq_norm]
    have hNe : w₀ + x ≠ w₀ + y := fun h => hxy (add_left_cancel h)
    simpa [closedPatchJetsShift, hDist] using
      hB.increment_le (w₀ + x) (subset_closure (hw₀ x hx)) (w₀ + y) (subset_closure (hw₀ y hy)) hNe

lemma littleTop_shift {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {R r₀ : ℝ} {w₀ : E} {f : E → F} {j : ℕ}
    (J : ClosedPatchJets (ball (0 : E) R) f j)
    (hw₀ : ∀ h ∈ closure (ball (0 : E) r₀), w₀ + h ∈ ball (0 : E) R)
    {β : ℝ} (hL : LittleTop J β) :
    LittleTop (closedPatchJetsShift J hw₀) β := by
  intro ε hε
  obtain ⟨δ, hδ, hMod⟩ := hL ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  have hDist : dist (w₀ + x) (w₀ + y) = dist x y := by simp [dist_eq_norm]
  simpa [closedPatchJetsShift, hDist] using
    hMod (w₀ + x) (subset_closure (hw₀ x hx)) (w₀ + y) (subset_closure (hw₀ y hy))
      (by simpa [hDist] using hxy)

/-- Rotated tangent-plane graph representation of a `BoundaryChart` centered at `p₀ = χ.graphPoint w₀`. -/
structure TangentGraph {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) where
  p₀ : Cartesian
  p₀_eq : p₀ = χ.graphPoint w₀
  e_rot : Cartesian ≃ₗᵢ[ℝ] Cartesian
  a_tan : Transverse → ℝ
  r_tan : ℝ
  r_tan_pos : 0 < r_tan
  K_tan : ℝ
  K_tan_nonneg : 0 ≤ K_tan
  r_dom : ℝ
  r_dom_pos : 0 < r_dom
  r_dom_le_tan : r_dom ≤ r_tan
  jets : ClosedPatchJets (ball (0 : Transverse) r_tan) a_tan j
  budget : HolderBudget jets β K_tan
  little_of : LittleTop χ.jets β → LittleTop jets β
  a_zero : a_tan 0 = 0
  fderiv_zero : fderiv ℝ a_tan 0 = 0
  dom_ball_sub : ball p₀ r_dom ⊆ ball c R
  domain_eq : ∀ x ∈ ball p₀ r_dom,
    x ∈ U ↔ a_tan (horizontal (e_rot (x - p₀))) < (e_rot (x - p₀)) 2
  wallMap : Transverse → Transverse
  wall_contDiffOn : ContDiffOn ℝ j wallMap (ball (0 : Transverse) r_tan)
  wall_holder : ∃ B_wall ≥ 0, HolderData (ball (0 : Transverse) r_tan) wallMap j β B_wall
  wall_little : LittleTop χ.jets β → LittleData (ball (0 : Transverse) r_tan) wallMap j β
  wall_maps_patch : ∀ z' ∈ ball (0 : Transverse) r_tan,
    χ.graphPoint (wallMap z') ∈ ball p₀ r_dom → wallMap z' ∈ χ.wallPatch
  wall_graph_eq : ∀ z' ∈ ball (0 : Transverse) r_tan,
    χ.graphPoint (wallMap z') = p₀ + e_rot.symm (toFlatPlane z' (a_tan z'))
  wall_injOn : InjOn wallMap (ball (0 : Transverse) r_tan)
  wall_preimage_ball : ∀ w ∈ χ.wallPatch, χ.graphPoint w ∈ ball p₀ r_dom →
    ∃ z' ∈ ball (0 : Transverse) r_dom, wallMap z' = w
  wall_area : ∀ z' ∈ ball (0 : Transverse) r_tan,
    χ.areaDensity (wallMap z') * |det2 (fderiv ℝ wallMap z')| =
      Real.sqrt (1 + ‖fderiv ℝ a_tan z'‖ ^ 2)

/-- Change of variables rewriting `χ.wallPairing b ψ` in rotated tangent-graph coordinates for
tests supported in `ball T.p₀ T.r_dom`. -/
lemma wallPairing_eq_tangentGraph {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    {χ : BoundaryChart U c R j β K} {w₀ : Transverse} (hj : 1 ≤ j) (T : TangentGraph χ w₀)
    (b ψ : Cartesian → Cartesian) (hSupp : tsupport ψ ⊆ ball T.p₀ T.r_dom) :
    χ.wallPairing b ψ =
      ∫ z' in ball (0 : Transverse) T.r_tan,
        ⟪b (T.p₀ + T.e_rot.symm (toFlatPlane z' (T.a_tan z'))),
          ψ (T.p₀ + T.e_rot.symm (toFlatPlane z' (T.a_tan z')))⟫_ℝ *
          Real.sqrt (1 + ‖fderiv ℝ T.a_tan z'‖ ^ 2) := by
  let S : Set Transverse :=
    {z' ∈ ball (0 : Transverse) T.r_tan | χ.graphPoint (T.wallMap z') ∈ ball T.p₀ T.r_dom}
  have hS_open : IsOpen S := by
    have hContG : ContinuousOn (fun z' => T.p₀ + T.e_rot.symm (toFlatPlane z' (T.a_tan z')))
        (ball (0 : Transverse) T.r_tan) := by
      have hContFlat : ContinuousOn (fun z' => toFlatPlane z' (T.a_tan z'))
          (ball (0 : Transverse) T.r_tan) :=
        (toFlatPlaneCLM.continuous.comp_continuousOn
          (continuousOn_id.prodMk T.jets.contDiffOn.continuousOn)).congr
          (fun _ _ => by simp only [Function.comp_apply, id_eq, toFlatPlaneCLM_apply])
      exact continuousOn_const.add (T.e_rot.symm.continuous.comp_continuousOn hContFlat)
    rw [isOpen_iff_mem_nhds]
    intro z' hz'
    have hContAt : ContinuousAt (fun u => T.p₀ + T.e_rot.symm (toFlatPlane u (T.a_tan u))) z' :=
      (hContG z' hz'.1).continuousAt (isOpen_ball.mem_nhds hz'.1)
    have hzMem : T.p₀ + T.e_rot.symm (toFlatPlane z' (T.a_tan z')) ∈ ball T.p₀ T.r_dom := by
      rw [← T.wall_graph_eq z' hz'.1]
      exact hz'.2
    have hPre := hContAt.preimage_mem_nhds (isOpen_ball.mem_nhds hzMem)
    have hBoth := Filter.inter_mem (isOpen_ball.mem_nhds hz'.1) hPre
    filter_upwards [hBoth] with u hu
    refine ⟨hu.1, ?_⟩
    rw [T.wall_graph_eq u hu.1]
    exact hu.2
  have hContGraph : ContinuousOn χ.graphPoint (ball (0 : Transverse) R) := by
    have hContFlat : ContinuousOn (fun w : Transverse => !₂[w 0, w 1, χ.a w])
        (ball (0 : Transverse) R) :=
      (toFlatPlaneCLM.continuous.comp_continuousOn
        (continuousOn_id.prodMk χ.jets.contDiffOn.continuousOn)).congr (fun w _ => by
          ext i; fin_cases i <;> simp [toFlatPlaneCLM])
    exact continuousOn_const.add (χ.e.symm.continuous.comp_continuousOn hContFlat)
  have hWallOpen : IsOpen χ.wallPatch := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    have hContAt : ContinuousAt χ.graphPoint w :=
      (hContGraph w hw.1).continuousAt (isOpen_ball.mem_nhds hw.1)
    exact Filter.inter_mem (isOpen_ball.mem_nhds hw.1) (hContAt.preimage_mem_nhds (isOpen_ball.mem_nhds hw.2))
  have hImEq : T.wallMap '' S = {w ∈ χ.wallPatch | χ.graphPoint w ∈ ball T.p₀ T.r_dom} := by
    ext w
    constructor
    · rintro ⟨z', hzS, rfl⟩
      exact ⟨T.wall_maps_patch z' hzS.1 hzS.2, hzS.2⟩
    · rintro ⟨hwP, hwDom⟩
      obtain ⟨z', hzDom, rfl⟩ := T.wall_preimage_ball w hwP hwDom
      exact ⟨z', ⟨Metric.ball_subset_ball T.r_dom_le_tan hzDom, hwDom⟩, rfl⟩
  have hImOpen : IsOpen (T.wallMap '' S) := by
    rw [hImEq, isOpen_iff_mem_nhds]
    intro w hw
    have hContAt : ContinuousAt χ.graphPoint w :=
      (hContGraph w hw.1.1).continuousAt (isOpen_ball.mem_nhds hw.1.1)
    exact Filter.inter_mem (hWallOpen.mem_nhds hw.1) (hContAt.preimage_mem_nhds (isOpen_ball.mem_nhds hw.2))
  have hPsiZero : ∀ x : Cartesian, x ∉ ball T.p₀ T.r_dom → ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun hxT => hx (hSupp hxT))
  let F : Transverse → ℝ := fun w => ⟪b (χ.graphPoint w), ψ (χ.graphPoint w)⟫_ℝ * χ.areaDensity w
  have hIndEq : χ.wallPatch.indicator F = (T.wallMap '' S).indicator F := by
    ext w
    by_cases hwIm : w ∈ T.wallMap '' S
    · have hwP : w ∈ χ.wallPatch := by rw [hImEq] at hwIm; exact hwIm.1
      simp [Set.indicator_of_mem hwP, Set.indicator_of_mem hwIm]
    · rw [Set.indicator_of_notMem hwIm]
      by_cases hwP : w ∈ χ.wallPatch
      · have hNotDom : χ.graphPoint w ∉ ball T.p₀ T.r_dom := fun h => hwIm (hImEq ▸ ⟨hwP, h⟩)
        rw [Set.indicator_of_mem hwP]
        dsimp only [F]
        rw [hPsiZero (χ.graphPoint w) hNotDom, inner_zero_right, zero_mul]
      · rw [Set.indicator_of_notMem hwP]
  have hJac : ∫ w in T.wallMap '' S, F w =
      ∫ z' in S, |(fderiv ℝ T.wallMap z').det| * F (T.wallMap z') := by
    refine MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul MeasureTheory.volume
      hS_open.measurableSet (fun z' hz' => ?_) (T.wall_injOn.mono (fun _ hz => hz.1)) F
    have hDiffAt : DifferentiableAt ℝ T.wallMap z' :=
      ((T.wall_contDiffOn.of_le (by exact_mod_cast hj)).differentiableOn one_ne_zero z'
        hz'.1).differentiableAt (isOpen_ball.mem_nhds hz'.1)
    exact hDiffAt.hasFDerivAt.hasFDerivWithinAt
  have hRewrite : ∀ z' ∈ S, |(fderiv ℝ T.wallMap z').det| * F (T.wallMap z') =
      ⟪b (T.p₀ + T.e_rot.symm (toFlatPlane z' (T.a_tan z'))),
        ψ (T.p₀ + T.e_rot.symm (toFlatPlane z' (T.a_tan z')))⟫_ℝ *
        Real.sqrt (1 + ‖fderiv ℝ T.a_tan z'‖ ^ 2) := by
    intro z' hz'
    dsimp only [F]
    rw [det_eq_det2, T.wall_graph_eq z' hz'.1]
    calc
      |det2 (fderiv ℝ T.wallMap z')| *
          (⟪b (T.p₀ + T.e_rot.symm (toFlatPlane z' (T.a_tan z'))),
              ψ (T.p₀ + T.e_rot.symm (toFlatPlane z' (T.a_tan z')))⟫_ℝ *
            χ.areaDensity (T.wallMap z'))
        = ⟪b (T.p₀ + T.e_rot.symm (toFlatPlane z' (T.a_tan z'))),
              ψ (T.p₀ + T.e_rot.symm (toFlatPlane z' (T.a_tan z')))⟫_ℝ *
            (χ.areaDensity (T.wallMap z') * |det2 (fderiv ℝ T.wallMap z')|) := by ring
      _ = ⟪b (T.p₀ + T.e_rot.symm (toFlatPlane z' (T.a_tan z'))),
              ψ (T.p₀ + T.e_rot.symm (toFlatPlane z' (T.a_tan z')))⟫_ℝ *
            Real.sqrt (1 + ‖fderiv ℝ T.a_tan z'‖ ^ 2) := by rw [T.wall_area z' hz'.1]
  let G : Transverse → ℝ := fun z' =>
    ⟪b (T.p₀ + T.e_rot.symm (toFlatPlane z' (T.a_tan z'))),
      ψ (T.p₀ + T.e_rot.symm (toFlatPlane z' (T.a_tan z')))⟫_ℝ *
      Real.sqrt (1 + ‖fderiv ℝ T.a_tan z'‖ ^ 2)
  have hIndS : S.indicator G = (ball (0 : Transverse) T.r_tan).indicator G := by
    ext z'
    by_cases hzS : z' ∈ S
    · simp [Set.indicator_of_mem hzS, Set.indicator_of_mem hzS.1]
    · rw [Set.indicator_of_notMem hzS]
      by_cases hzBall : z' ∈ ball (0 : Transverse) T.r_tan
      · have hNotDom : T.p₀ + T.e_rot.symm (toFlatPlane z' (T.a_tan z')) ∉ ball T.p₀ T.r_dom := by
          rw [← T.wall_graph_eq z' hzBall]
          exact fun h => hzS ⟨hzBall, h⟩
        rw [Set.indicator_of_mem hzBall]
        dsimp only [G]
        rw [hPsiZero _ hNotDom, inner_zero_right, zero_mul]
      · rw [Set.indicator_of_notMem hzBall]
  calc
    χ.wallPairing b ψ = ∫ w, χ.wallPatch.indicator F w :=
        (MeasureTheory.integral_indicator hWallOpen.measurableSet).symm
    _ = ∫ w, (T.wallMap '' S).indicator F w := by rw [hIndEq]
    _ = ∫ w in T.wallMap '' S, F w := MeasureTheory.integral_indicator hImOpen.measurableSet
    _ = ∫ z' in S, |(fderiv ℝ T.wallMap z').det| * F (T.wallMap z') := hJac
    _ = ∫ z' in S, G z' := MeasureTheory.setIntegral_congr_fun hS_open.measurableSet hRewrite
    _ = ∫ z', S.indicator G z' := (MeasureTheory.integral_indicator hS_open.measurableSet).symm
    _ = ∫ z', (ball (0 : Transverse) T.r_tan).indicator G z' := by rw [hIndS]
    _ = ∫ z' in ball (0 : Transverse) T.r_tan, G z' :=
        MeasureTheory.integral_indicator measurableSet_ball

section TangentConstruction

private def tanM₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) : Transverse →L[ℝ] ℝ :=
  fderiv ℝ χ.a w₀

private def tanN₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) : Cartesian :=
  let m := tanM₀ χ w₀
  toFlatPlane (-WithLp.toLp 2 ![m (basis2 0), m (basis2 1)]) 1

private def tanNu₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) : Cartesian :=
  (Real.sqrt (1 + ‖tanM₀ χ w₀‖ ^ 2))⁻¹ • tanN₀ χ w₀

private lemma tanN₀_norm_sq {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) :
    ‖tanN₀ χ w₀‖ ^ 2 = 1 + ‖tanM₀ χ w₀‖ ^ 2 := by
  have hm := (riesz_transverse (tanM₀ χ w₀)).2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [tanN₀, toFlatPlane, hm]
  ring

private lemma tanNu₀_unit {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) : ‖tanNu₀ χ w₀‖ = 1 := by
  have hDenPos : 0 < Real.sqrt (1 + ‖tanM₀ χ w₀‖ ^ 2) := by positivity
  have hN : ‖tanN₀ χ w₀‖ = Real.sqrt (1 + ‖tanM₀ χ w₀‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), tanN₀_norm_sq]
  dsimp only [tanNu₀]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hDenPos.le), hN, inv_mul_cancel₀ hDenPos.ne']

private lemma tanNu₀_inner_pos {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) :
    0 < 1 + ⟪tanNu₀ χ w₀, basis3 2⟫_ℝ := by
  have hDenPos : 0 < Real.sqrt (1 + ‖tanM₀ χ w₀‖ ^ 2) := by positivity
  have hInn : ⟪tanNu₀ χ w₀, basis3 2⟫_ℝ = (Real.sqrt (1 + ‖tanM₀ χ w₀‖ ^ 2))⁻¹ := by
    dsimp only [tanNu₀, tanN₀]
    rw [real_inner_smul_left]
    have hB : ⟪toFlatPlane (-WithLp.toLp 2 ![tanM₀ χ w₀ (basis2 0), tanM₀ χ w₀ (basis2 1)]) 1,
        basis3 2⟫_ℝ = 1 := by
      simp [toFlatPlane, basis3, PiLp.inner_apply]
    rw [hB, mul_one]
  rw [hInn]
  positivity

private lemma tanNu₀_orthog {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) (dh : Transverse) :
    ⟪tanNu₀ χ w₀, toFlatPlane dh (tanM₀ χ w₀ dh)⟫_ℝ = 0 := by
  dsimp only [tanNu₀, tanN₀]
  rw [real_inner_smul_left]
  have hm := (riesz_transverse (tanM₀ χ w₀)).1 dh
  have hZero : ⟪toFlatPlane (-WithLp.toLp 2 ![tanM₀ χ w₀ (basis2 0), tanM₀ χ w₀ (basis2 1)]) 1,
      toFlatPlane dh (tanM₀ χ w₀ dh)⟫_ℝ = 0 := by
    simp only [toFlatPlane, PiLp.inner_apply, Fin.sum_univ_three, Fin.isValue]
    have hExp : ⟪WithLp.toLp 2 ![tanM₀ χ w₀ (basis2 0), tanM₀ χ w₀ (basis2 1)], dh⟫_ℝ =
        dh 0 * tanM₀ χ w₀ (basis2 0) + dh 1 * tanM₀ χ w₀ (basis2 1) := by
      simp [PiLp.inner_apply, Fin.sum_univ_two]
    rw [hm, hExp]
    simp [RCLike.inner_apply]
    ring
  rw [hZero, mul_zero]

private lemma tanNu₀_slope {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) :
    (tanNu₀ χ w₀) 2 - tanM₀ χ w₀ (horizontal (tanNu₀ χ w₀)) =
      Real.sqrt (1 + ‖tanM₀ χ w₀‖ ^ 2) := by
  let d := Real.sqrt (1 + ‖tanM₀ χ w₀‖ ^ 2)
  have hdPos : 0 < d := by positivity
  have hm := (riesz_transverse (tanM₀ χ w₀)).2
  have hm1 := (riesz_transverse (tanM₀ χ w₀)).1 (horizontal (tanNu₀ χ w₀))
  have h2 : (tanNu₀ χ w₀) 2 = d⁻¹ := by
    simp [tanNu₀, tanN₀, toFlatPlane, d]
  have hHor : tanM₀ χ w₀ (horizontal (tanNu₀ χ w₀)) = -d⁻¹ * ‖tanM₀ χ w₀‖ ^ 2 := by
    rw [hm1, hm]
    simp [tanNu₀, tanN₀, horizontal, toFlatPlane, PiLp.inner_apply, Fin.sum_univ_two, d]
    ring
  rw [h2, hHor]
  have hdSq : d * d = 1 + ‖tanM₀ χ w₀‖ ^ 2 := Real.mul_self_sqrt (by positivity)
  field_simp [hdPos.ne']
  linarith [hdSq]

private lemma tanNu₀_refl_norm {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) :
    ‖(‖tanNu₀ χ w₀ + basis3 2‖⁻¹) • (tanNu₀ χ w₀ + basis3 2)‖ = 1 :=
  (householderRefl_unit_map (tanNu₀_unit χ w₀) (tanNu₀_inner_pos χ w₀)).1

private def tanR₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) : Cartesian ≃ₗᵢ[ℝ] Cartesian :=
  householderRefl ((‖tanNu₀ χ w₀ + basis3 2‖⁻¹) • (tanNu₀ χ w₀ + basis3 2))
    (tanNu₀_refl_norm χ w₀)

private lemma tanR₀_symm_eq {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) :
    (tanR₀ χ w₀).symm = tanR₀ χ w₀ := rfl

private lemma tanR₀_nu₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) :
    tanR₀ χ w₀ (tanNu₀ χ w₀) = basis3 2 :=
  (householderRefl_unit_map (tanNu₀_unit χ w₀) (tanNu₀_inner_pos χ w₀)).2.1

private lemma tanR₀_basis2 {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) :
    tanR₀ χ w₀ (basis3 2) = tanNu₀ χ w₀ :=
  (householderRefl_unit_map (tanNu₀_unit χ w₀) (tanNu₀_inner_pos χ w₀)).2.2

private def tanDeltaBall {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) : ℝ :=
  min (R - ‖w₀‖) (R - ‖χ.graphPoint w₀ - c‖)

private lemma tanDeltaBall_pos {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch) :
    0 < tanDeltaBall χ w₀ := by
  have hw1 : ‖w₀‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw₀.1
  have hw2 : ‖χ.graphPoint w₀ - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hw₀.2
  exact lt_min (sub_pos.mpr hw1) (sub_pos.mpr hw2)

private lemma tan_add_mem_ball {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) {w₀ h : Transverse} (hh : ‖h‖ < tanDeltaBall χ w₀) :
    w₀ + h ∈ ball (0 : Transverse) R := by
  have hh1 : ‖h‖ < R - ‖w₀‖ := lt_of_lt_of_le hh (min_le_left _ _)
  rw [Metric.mem_ball, dist_zero_right]
  calc
    ‖w₀ + h‖ ≤ ‖w₀‖ + ‖h‖ := norm_add_le w₀ h
    _ < R := by linarith

private def tanPhi₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ h : Transverse) : Transverse :=
  horizontal (tanR₀ χ w₀ (toFlatPlane h (χ.a (w₀ + h) - χ.a w₀)))

private def tanPsi₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ h : Transverse) : ℝ :=
  (tanR₀ χ w₀ (toFlatPlane h (χ.a (w₀ + h) - χ.a w₀))) 2

private lemma tanPhi₀_zero {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) : tanPhi₀ χ w₀ 0 = 0 := by
  have hz : toFlatPlane (0 : Transverse) 0 = 0 := by ext i; fin_cases i <;> rfl
  rw [tanPhi₀, add_zero, sub_self, hz, map_zero]
  ext i; fin_cases i <;> rfl

private lemma tanPsi₀_zero {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) : tanPsi₀ χ w₀ 0 = 0 := by
  have hz : toFlatPlane (0 : Transverse) 0 = 0 := by ext i; fin_cases i <;> rfl
  simp [tanPsi₀, hz]

private def tanL₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) : Transverse →L[ℝ] Transverse :=
  horizontalCLM.comp ((tanR₀ χ w₀).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (toFlatPlaneCLM.comp ((ContinuousLinearMap.id ℝ Transverse).prod (tanM₀ χ w₀))))

private lemma tanL₀_apply {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ dh : Transverse) :
    tanL₀ χ w₀ dh = horizontal (tanR₀ χ w₀ (toFlatPlane dh (tanM₀ χ w₀ dh))) := by
  simp [tanL₀]

private lemma tanR₀_tangent_coord2 {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ dh : Transverse) :
    (tanR₀ χ w₀ (toFlatPlane dh (tanM₀ χ w₀ dh))) 2 = 0 := by
  have h2 : (tanR₀ χ w₀ (toFlatPlane dh (tanM₀ χ w₀ dh))) 2 =
      ⟪tanR₀ χ w₀ (toFlatPlane dh (tanM₀ χ w₀ dh)), basis3 2⟫_ℝ := by
    simp [basis3, PiLp.inner_apply]
  rw [h2, ← tanR₀_nu₀ χ w₀, (tanR₀ χ w₀).inner_map_map, real_inner_comm]
  exact tanNu₀_orthog χ w₀ dh

private lemma tanL₀_lift {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ dh : Transverse) :
    toFlatPlane (tanL₀ χ w₀ dh) 0 = tanR₀ χ w₀ (toFlatPlane dh (tanM₀ χ w₀ dh)) := by
  rw [tanL₀_apply]
  conv_rhs =>
    rw [eq_toFlatPlane_horizontal (tanR₀ χ w₀ (toFlatPlane dh (tanM₀ χ w₀ dh))),
      tanR₀_tangent_coord2]

private lemma tanL₀_coercive {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ dh : Transverse) :
    ‖dh‖ ≤ ‖tanL₀ χ w₀ dh‖ := by
  have h1 : ‖tanL₀ χ w₀ dh‖ = ‖toFlatPlane dh (tanM₀ χ w₀ dh)‖ := by
    rw [← norm_toFlatPlane_zero (tanL₀ χ w₀ dh), tanL₀_lift, (tanR₀ χ w₀).norm_map]
  rw [h1]
  have hSq : ‖dh‖ ^ 2 ≤ ‖toFlatPlane dh (tanM₀ χ w₀ dh)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_three]
    simp only [toFlatPlane, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    nlinarith [sq_nonneg (tanM₀ χ w₀ dh)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq

private def tanM₀Inv {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) : Transverse →L[ℝ] Transverse :=
  (det2 (tanL₀ χ w₀))⁻¹ • adj2 (tanL₀ χ w₀)

private lemma tanL₀_det_ge_one {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) : 1 ≤ |det2 (tanL₀ χ w₀)| := by
  have := abs_det2_ge_sq_of_coercive zero_lt_one (fun v => by simpa using tanL₀_coercive χ w₀ v)
  simpa using this

private lemma tanL₀_det_ne_zero {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) : det2 (tanL₀ χ w₀) ≠ 0 := by
  intro h0
  have h1 := tanL₀_det_ge_one χ w₀
  rw [h0, abs_zero] at h1
  linarith

private lemma tanL₀_comp_inv {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ z : Transverse) :
    tanL₀ χ w₀ (tanM₀Inv χ w₀ z) = z := by
  dsimp only [tanM₀Inv]
  rw [smul_apply, map_smul]
  have h := congrArg (fun L : Transverse →L[ℝ] Transverse => L z) (det2_comp_adj2 (tanL₀ χ w₀))
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply] at h
  rw [h, smul_smul, inv_mul_cancel₀ (tanL₀_det_ne_zero χ w₀), one_smul]

private lemma tanInv_comp_L₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ h : Transverse) :
    tanM₀Inv χ w₀ (tanL₀ χ w₀ h) = h := by
  dsimp only [tanM₀Inv]
  have h1 := congrArg (fun L : Transverse →L[ℝ] Transverse => L h) (adj2_comp_det2 (tanL₀ χ w₀))
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply] at h1
  rw [smul_apply, h1, smul_smul, inv_mul_cancel₀ (tanL₀_det_ne_zero χ w₀), one_smul]

private lemma norm_tanM₀Inv_le_one {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) : ‖tanM₀Inv χ w₀‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  calc
    ‖tanM₀Inv χ w₀ v‖ ≤ ‖tanL₀ χ w₀ (tanM₀Inv χ w₀ v)‖ := tanL₀_coercive χ w₀ _
    _ = ‖v‖ := by rw [tanL₀_comp_inv]
    _ = 1 * ‖v‖ := (one_mul _).symm

private def tanDPhi₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ h : Transverse) : Transverse →L[ℝ] Transverse :=
  horizontalCLM.comp ((tanR₀ χ w₀).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (toFlatPlaneCLM.comp ((ContinuousLinearMap.id ℝ Transverse).prod (fderiv ℝ χ.a (w₀ + h)))))

private lemma norm_horizontal_le (v : Cartesian) : ‖horizontal v‖ ≤ ‖v‖ := by
  simpa [horizontalCLM_apply] using
    (horizontalCLM.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) norm_horizontalCLM_le)

private lemma tanPhi₀_hasFDerivAt {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 1 ≤ j) {w₀ h : Transverse}
    (hh : w₀ + h ∈ ball (0 : Transverse) R) :
    HasFDerivAt (tanPhi₀ χ w₀) (tanDPhi₀ χ w₀ h) h := by
  have hDiffA : DifferentiableAt ℝ χ.a (w₀ + h) :=
    ((χ.jets.contDiffOn.of_le (by exact_mod_cast hj)).differentiableOn one_ne_zero (w₀ + h)
      hh).differentiableAt (isOpen_ball.mem_nhds hh)
  have hShift : HasFDerivAt (fun x => χ.a (w₀ + x) - χ.a w₀) (fderiv ℝ χ.a (w₀ + h)) h := by
    have h1 := hDiffA.hasFDerivAt.comp h ((hasFDerivAt_id h).const_add w₀)
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1.sub_const (χ.a w₀)
  have hPair : HasFDerivAt (fun x => (x, χ.a (w₀ + x) - χ.a w₀))
      ((ContinuousLinearMap.id ℝ Transverse).prod (fderiv ℝ χ.a (w₀ + h))) h :=
    (hasFDerivAt_id h).prodMk hShift
  have hFlat : HasFDerivAt (fun x => toFlatPlane x (χ.a (w₀ + x) - χ.a w₀))
      (toFlatPlaneCLM.comp ((ContinuousLinearMap.id ℝ Transverse).prod (fderiv ℝ χ.a (w₀ + h)))) h :=
    (toFlatPlaneCLM.hasFDerivAt.comp h hPair).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => by simp only [Function.comp_apply, toFlatPlaneCLM_apply])
  have hRot : HasFDerivAt (fun x => tanR₀ χ w₀ (toFlatPlane x (χ.a (w₀ + x) - χ.a w₀)))
      ((tanR₀ χ w₀).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (toFlatPlaneCLM.comp ((ContinuousLinearMap.id ℝ Transverse).prod (fderiv ℝ χ.a (w₀ + h))))) h :=
    ((tanR₀ χ w₀).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp h hFlat).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  exact (horizontalCLM.hasFDerivAt.comp h hRot).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => by simp only [Function.comp_apply, tanPhi₀, horizontalCLM_apply])

private lemma tanPsi₀_hasFDerivAt {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 1 ≤ j) {w₀ h : Transverse}
    (hh : w₀ + h ∈ ball (0 : Transverse) R) :
    HasFDerivAt (tanPsi₀ χ w₀)
      ((innerSL ℝ (basis3 2)).comp
        ((tanR₀ χ w₀).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (toFlatPlaneCLM.comp ((ContinuousLinearMap.id ℝ Transverse).prod (fderiv ℝ χ.a (w₀ + h)))))) h := by
  have hDiffA : DifferentiableAt ℝ χ.a (w₀ + h) :=
    ((χ.jets.contDiffOn.of_le (by exact_mod_cast hj)).differentiableOn one_ne_zero (w₀ + h)
      hh).differentiableAt (isOpen_ball.mem_nhds hh)
  have hShift : HasFDerivAt (fun x => χ.a (w₀ + x) - χ.a w₀) (fderiv ℝ χ.a (w₀ + h)) h := by
    have h1 := hDiffA.hasFDerivAt.comp h ((hasFDerivAt_id h).const_add w₀)
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1.sub_const (χ.a w₀)
  have hPair : HasFDerivAt (fun x => (x, χ.a (w₀ + x) - χ.a w₀))
      ((ContinuousLinearMap.id ℝ Transverse).prod (fderiv ℝ χ.a (w₀ + h))) h :=
    (hasFDerivAt_id h).prodMk hShift
  have hFlat : HasFDerivAt (fun x => toFlatPlane x (χ.a (w₀ + x) - χ.a w₀))
      (toFlatPlaneCLM.comp ((ContinuousLinearMap.id ℝ Transverse).prod (fderiv ℝ χ.a (w₀ + h)))) h :=
    (toFlatPlaneCLM.hasFDerivAt.comp h hPair).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => by simp only [Function.comp_apply, toFlatPlaneCLM_apply])
  have hRot : HasFDerivAt (fun x => tanR₀ χ w₀ (toFlatPlane x (χ.a (w₀ + x) - χ.a w₀)))
      ((tanR₀ χ w₀).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (toFlatPlaneCLM.comp ((ContinuousLinearMap.id ℝ Transverse).prod (fderiv ℝ χ.a (w₀ + h))))) h :=
    ((tanR₀ χ w₀).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp h hFlat).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  exact ((innerSL ℝ (basis3 2)).hasFDerivAt.comp h hRot).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by
      dsimp only [Function.comp_apply, tanPsi₀]
      change _ = ⟪basis3 2, _⟫_ℝ
      simp [basis3, PiLp.inner_apply])

private lemma tanDPhi₀_sub_tanL₀_norm {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {w₀ h : Transverse}
    (hw₀ : w₀ ∈ ball (0 : Transverse) R) (hh : w₀ + h ∈ ball (0 : Transverse) R) :
    ‖tanDPhi₀ χ w₀ h - tanL₀ χ w₀‖ ≤ K * ‖h‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (holderBudget_nonneg χ.budget) (norm_nonneg h)) fun dh => ?_
  let dv : ℝ := fderiv ℝ χ.a (w₀ + h) dh - tanM₀ χ w₀ dh
  have hVec : toFlatPlane dh (fderiv ℝ χ.a (w₀ + h) dh) - toFlatPlane dh (tanM₀ χ w₀ dh) =
      dv • basis3 2 := by
    ext i
    fin_cases i <;> simp [toFlatPlane, basis3, dv, PiLp.smul_apply, smul_eq_mul]
  have hDiffEq : (tanDPhi₀ χ w₀ h - tanL₀ χ w₀) dh = horizontal (tanR₀ χ w₀ (dv • basis3 2)) := by
    have h1 : (tanDPhi₀ χ w₀ h - tanL₀ χ w₀) dh =
        horizontalCLM ((tanR₀ χ w₀) (toFlatPlane dh (fderiv ℝ χ.a (w₀ + h) dh))) -
          horizontalCLM ((tanR₀ χ w₀) (toFlatPlane dh (tanM₀ χ w₀ dh))) := by
      simp only [sub_apply, tanDPhi₀, tanL₀, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
        toFlatPlaneCLM_apply]
    rw [h1, ← map_sub horizontalCLM, ← map_sub (tanR₀ χ w₀), hVec, horizontalCLM_apply]
  rw [hDiffEq]
  have hHor : ‖horizontal (tanR₀ χ w₀ (dv • basis3 2))‖ ≤ ‖tanR₀ χ w₀ (dv • basis3 2)‖ :=
    norm_horizontal_le _
  have hRot : ‖tanR₀ χ w₀ (dv • basis3 2)‖ = |dv| := by
    rw [(tanR₀ χ w₀).norm_map, norm_smul, norm_basis3 2, mul_one, Real.norm_eq_abs]
  have hFder : |dv| ≤ K * ‖h‖ * ‖dh‖ := by
    have hLip := norm_fderiv_sub_le_of_holderBudget (convex_ball (0 : Transverse) R) hj
      χ.jets χ.budget hh hw₀
    have hDist : dist (w₀ + h) w₀ = ‖h‖ := by simp [dist_eq_norm]
    rw [hDist] at hLip
    have hApp : |(fderiv ℝ χ.a (w₀ + h) - tanM₀ χ w₀) dh| ≤
        ‖fderiv ℝ χ.a (w₀ + h) - tanM₀ χ w₀‖ * ‖dh‖ :=
      (fderiv ℝ χ.a (w₀ + h) - tanM₀ χ w₀).le_opNorm dh
    exact hApp.trans (mul_le_mul_of_nonneg_right hLip (norm_nonneg dh))
  exact (hHor.trans_eq hRot).trans hFder

private def tanRhoC {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) : ℝ :=
  min (tanDeltaBall χ w₀ / 2) (1 / (4 * (K + 1)))

private lemma tanRhoC_pos {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch) :
    0 < tanRhoC χ w₀ := by
  have hδ := tanDeltaBall_pos χ hw₀
  have hK := holderBudget_nonneg χ.budget
  exact lt_min (by positivity) (by positivity)

private lemma tanRhoC_lt_delta {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch) :
    tanRhoC χ w₀ < tanDeltaBall χ w₀ :=
  lt_of_le_of_lt (min_le_left _ _) (half_lt_self (tanDeltaBall_pos χ hw₀))

private lemma K_mul_tanRhoC_le {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) :
    K * tanRhoC χ w₀ ≤ 1 / 4 := by
  have hK := holderBudget_nonneg χ.budget
  have hLe : tanRhoC χ w₀ ≤ 1 / (4 * (K + 1)) := min_le_right _ _
  calc
    K * tanRhoC χ w₀ ≤ K * (1 / (4 * (K + 1))) := mul_le_mul_of_nonneg_left hLe hK
    _ = (K / (K + 1)) * (1 / 4) := by field_simp
    _ ≤ 1 * (1 / 4) := mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) (by norm_num)
    _ = 1 / 4 := one_mul _

private def tanContrMap {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ z' h : Transverse) : Transverse :=
  h - tanM₀Inv χ w₀ (tanPhi₀ χ w₀ h - z')

private lemma tanContrMap_lip {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch)
    (z' : Transverse) :
    ∀ h₁ ∈ closedBall (0 : Transverse) (tanRhoC χ w₀),
      ∀ h₂ ∈ closedBall (0 : Transverse) (tanRhoC χ w₀),
        ‖tanContrMap χ w₀ z' h₁ - tanContrMap χ w₀ z' h₂‖ ≤ (1 / 4 : ℝ) * ‖h₁ - h₂‖ := by
  let ρ := tanRhoC χ w₀
  have hRhoDelta := tanRhoC_lt_delta χ hw₀
  have hDer : ∀ h ∈ closedBall (0 : Transverse) ρ,
      HasFDerivWithinAt (tanContrMap χ w₀ z')
        (ContinuousLinearMap.id ℝ Transverse - (tanM₀Inv χ w₀).comp (tanDPhi₀ χ w₀ h))
        (closedBall (0 : Transverse) ρ) h := by
    intro h hh
    have hhBall : w₀ + h ∈ ball (0 : Transverse) R := by
      have hNorm : ‖h‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hh
      exact tan_add_mem_ball χ (hNorm.trans_lt hRhoDelta)
    have hPhi := tanPhi₀_hasFDerivAt χ (by omega) hhBall
    have hSub : HasFDerivAt (fun x => tanPhi₀ χ w₀ x - z') (tanDPhi₀ χ w₀ h) h :=
      hPhi.sub_const z'
    have hComp := (tanM₀Inv χ w₀).hasFDerivAt.comp h hSub
    exact ((hasFDerivAt_id h).sub hComp).hasFDerivWithinAt
  have hBd : ∀ h ∈ closedBall (0 : Transverse) ρ,
      ‖ContinuousLinearMap.id ℝ Transverse - (tanM₀Inv χ w₀).comp (tanDPhi₀ χ w₀ h)‖ ≤ 1 / 4 := by
    intro h hh
    have hhNorm : ‖h‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hh
    have hhBall : w₀ + h ∈ ball (0 : Transverse) R :=
      tan_add_mem_ball χ (hhNorm.trans_lt hRhoDelta)
    have hEqOp : ContinuousLinearMap.id ℝ Transverse - (tanM₀Inv χ w₀).comp (tanDPhi₀ χ w₀ h) =
        (tanM₀Inv χ w₀).comp (tanL₀ χ w₀ - tanDPhi₀ χ w₀ h) := by
      ext v
      simp [tanInv_comp_L₀]
    rw [hEqOp]
    calc
      ‖(tanM₀Inv χ w₀).comp (tanL₀ χ w₀ - tanDPhi₀ χ w₀ h)‖
        ≤ ‖tanM₀Inv χ w₀‖ * ‖tanL₀ χ w₀ - tanDPhi₀ χ w₀ h‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖tanDPhi₀ χ w₀ h - tanL₀ χ w₀‖ := by
          rw [norm_sub_rev]
          exact mul_le_mul_of_nonneg_right (norm_tanM₀Inv_le_one χ w₀) (norm_nonneg _)
      _ ≤ K * ‖h‖ := by
          rw [one_mul]
          exact tanDPhi₀_sub_tanL₀_norm χ hj hw₀.1 hhBall
      _ ≤ K * ρ := mul_le_mul_of_nonneg_left hhNorm (holderBudget_nonneg χ.budget)
      _ ≤ 1 / 4 := K_mul_tanRhoC_le χ w₀
  intro h₁ hh₁ h₂ hh₂
  simpa [dist_eq_norm] using (convex_closedBall (0 : Transverse) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hDer hBd hh₂ hh₁

private lemma tanContrMap_maps {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch)
    {z' : Transverse} (hz' : z' ∈ closedBall (0 : Transverse) (tanRhoC χ w₀ / 2))
    {h : Transverse} (hh : h ∈ closedBall (0 : Transverse) (tanRhoC χ w₀)) :
    tanContrMap χ w₀ z' h ∈ closedBall (0 : Transverse) (tanRhoC χ w₀) := by
  let ρ := tanRhoC χ w₀
  have hρ := tanRhoC_pos χ hw₀
  have h0 : (0 : Transverse) ∈ closedBall (0 : Transverse) ρ := mem_closedBall_self hρ.le
  have hLip := tanContrMap_lip χ hj hw₀ z' h hh 0 h0
  rw [sub_zero] at hLip
  have hT0 : ‖tanContrMap χ w₀ z' 0‖ ≤ ρ / 2 := by
    have hEq : tanContrMap χ w₀ z' 0 = tanM₀Inv χ w₀ z' := by
      simp [tanContrMap, tanPhi₀_zero]
    rw [hEq]
    calc
      ‖tanM₀Inv χ w₀ z'‖ ≤ ‖tanM₀Inv χ w₀‖ * ‖z'‖ := (tanM₀Inv χ w₀).le_opNorm z'
      _ ≤ 1 * (ρ / 2) := mul_le_mul (norm_tanM₀Inv_le_one χ w₀)
          (by simpa [mem_closedBall, dist_zero_right] using hz') (norm_nonneg z') zero_le_one
      _ = ρ / 2 := one_mul _
  have hhNorm : ‖h‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hh
  rw [mem_closedBall, dist_zero_right]
  calc
    ‖tanContrMap χ w₀ z' h‖
      = ‖(tanContrMap χ w₀ z' h - tanContrMap χ w₀ z' 0) + tanContrMap χ w₀ z' 0‖ := by
          congr 1; abel
    _ ≤ ‖tanContrMap χ w₀ z' h - tanContrMap χ w₀ z' 0‖ + ‖tanContrMap χ w₀ z' 0‖ :=
        norm_add_le _ _
    _ ≤ (1 / 4 : ℝ) * ‖h‖ + ρ / 2 := add_le_add hLip hT0
    _ ≤ (1 / 4 : ℝ) * ρ + ρ / 2 := by linarith
    _ ≤ ρ := by linarith [hρ]

private lemma tanContrMap_contracting {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch)
    {z' : Transverse} (hz' : z' ∈ closedBall (0 : Transverse) (tanRhoC χ w₀ / 2)) :
    ContractingWith (1 / 4 : NNReal)
      (fun h : closedBall (0 : Transverse) (tanRhoC χ w₀) =>
        (⟨tanContrMap χ w₀ z' h.1, tanContrMap_maps χ hj hw₀ hz' h.2⟩ :
          closedBall (0 : Transverse) (tanRhoC χ w₀))) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have h14 : ((1 / 4 : NNReal) : ℝ) = 1 / 4 := by norm_num
  rw [h14]
  simpa [Subtype.dist_eq, dist_eq_norm] using tanContrMap_lip χ hj hw₀ z' x.1 x.2 y.1 y.2

open Classical in
private noncomputable def tanG₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch)
    (z' : Transverse) : Transverse :=
  if hz : z' ∈ closedBall (0 : Transverse) (tanRhoC χ w₀ / 2) then
    let ρ := tanRhoC χ w₀
    let S := closedBall (0 : Transverse) ρ
    let hNe : Nonempty S := ⟨⟨0, mem_closedBall_self (tanRhoC_pos χ hw₀).le⟩⟩
    (@ContractingWith.fixedPoint _ _ _ _ (tanContrMap_contracting χ hj hw₀ hz) hNe
      (@IsClosed.completeSpace_coe _ _ _ _ isClosed_closedBall)).1
  else 0

private lemma tanG₀_mem_closedBall {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch)
    {z' : Transverse} (hz : z' ∈ closedBall (0 : Transverse) (tanRhoC χ w₀ / 2)) :
    tanG₀ χ hj hw₀ z' ∈ closedBall (0 : Transverse) (tanRhoC χ w₀) := by
  simp only [tanG₀, hz, ↓reduceDIte]
  exact Subtype.coe_prop _

private lemma tanG₀_fixed {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch)
    {z' : Transverse} (hz : z' ∈ closedBall (0 : Transverse) (tanRhoC χ w₀ / 2)) :
    tanContrMap χ w₀ z' (tanG₀ χ hj hw₀ z') = tanG₀ χ hj hw₀ z' := by
  simp only [tanG₀, hz, ↓reduceDIte]
  have hPt := @ContractingWith.fixedPoint_isFixedPt _ _ _ _
    (tanContrMap_contracting χ hj hw₀ hz)
    ⟨⟨0, mem_closedBall_self (tanRhoC_pos χ hw₀).le⟩⟩
    (@IsClosed.completeSpace_coe _ _ _ _ isClosed_closedBall)
  exact congrArg Subtype.val hPt

private lemma tanG₀_phi_eq {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch)
    {z' : Transverse} (hz : z' ∈ closedBall (0 : Transverse) (tanRhoC χ w₀ / 2)) :
    tanPhi₀ χ w₀ (tanG₀ χ hj hw₀ z') = z' := by
  have hFix := tanG₀_fixed χ hj hw₀ hz
  have hM : tanM₀Inv χ w₀ (tanPhi₀ χ w₀ (tanG₀ χ hj hw₀ z') - z') = 0 := by
    have : tanG₀ χ hj hw₀ z' - tanM₀Inv χ w₀ (tanPhi₀ χ w₀ (tanG₀ χ hj hw₀ z') - z') =
        tanG₀ χ hj hw₀ z' := hFix
    exact sub_eq_self.mp this
  have hL := congrArg (tanL₀ χ w₀) hM
  rw [tanL₀_comp_inv, map_zero] at hL
  exact sub_eq_zero.mp hL

private lemma tanG₀_fixed_unique {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch)
    {z' h : Transverse} (hz : z' ∈ closedBall (0 : Transverse) (tanRhoC χ w₀ / 2))
    (hh : h ∈ closedBall (0 : Transverse) (tanRhoC χ w₀)) (hPhi : tanPhi₀ χ w₀ h = z') :
    h = tanG₀ χ hj hw₀ z' := by
  simp only [tanG₀, hz, ↓reduceDIte]
  have hFix : Function.IsFixedPt
      (fun x : closedBall (0 : Transverse) (tanRhoC χ w₀) =>
        (⟨tanContrMap χ w₀ z' x.1, tanContrMap_maps χ hj hw₀ hz x.2⟩ :
          closedBall (0 : Transverse) (tanRhoC χ w₀)))
      ⟨h, hh⟩ := by
    apply Subtype.ext
    change tanContrMap χ w₀ z' h = h
    simp [tanContrMap, hPhi]
  exact congrArg Subtype.val (@ContractingWith.fixedPoint_unique _ _ _ _
    (tanContrMap_contracting χ hj hw₀ hz)
    ⟨⟨0, mem_closedBall_self (tanRhoC_pos χ hw₀).le⟩⟩
    (@IsClosed.completeSpace_coe _ _ _ _ isClosed_closedBall) ⟨h, hh⟩ hFix)

private lemma tanG₀_norm_le {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch)
    {z' : Transverse} (hz : z' ∈ closedBall (0 : Transverse) (tanRhoC χ w₀ / 2)) :
    ‖tanG₀ χ hj hw₀ z'‖ ≤ (4 / 3 : ℝ) * ‖z'‖ := by
  have h0 : (0 : Transverse) ∈ closedBall (0 : Transverse) (tanRhoC χ w₀) :=
    mem_closedBall_self (tanRhoC_pos χ hw₀).le
  have hMem := tanG₀_mem_closedBall χ hj hw₀ hz
  have hLip := tanContrMap_lip χ hj hw₀ z' (tanG₀ χ hj hw₀ z') hMem 0 h0
  rw [tanG₀_fixed χ hj hw₀ hz, sub_zero] at hLip
  have hT0 : ‖tanContrMap χ w₀ z' 0‖ ≤ ‖z'‖ := by
    have : tanContrMap χ w₀ z' 0 = tanM₀Inv χ w₀ z' := by simp [tanContrMap, tanPhi₀_zero]
    rw [this]
    exact ((tanM₀Inv χ w₀).le_opNorm z').trans (mul_le_of_le_one_left (norm_nonneg z')
      (norm_tanM₀Inv_le_one χ w₀))
  have hTri : ‖tanG₀ χ hj hw₀ z'‖ ≤ ‖tanG₀ χ hj hw₀ z' - tanContrMap χ w₀ z' 0‖ + ‖tanContrMap χ w₀ z' 0‖ :=
    calc
      ‖tanG₀ χ hj hw₀ z'‖ = ‖(tanG₀ χ hj hw₀ z' - tanContrMap χ w₀ z' 0) + tanContrMap χ w₀ z' 0‖ := by
          congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have hLe : ‖tanG₀ χ hj hw₀ z'‖ ≤ (1 / 4 : ℝ) * ‖tanG₀ χ hj hw₀ z'‖ + ‖z'‖ :=
    hTri.trans (add_le_add hLip hT0)
  linarith

private lemma tanG₀_zero {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch) :
    tanG₀ χ hj hw₀ 0 = 0 := by
  have hz : (0 : Transverse) ∈ closedBall (0 : Transverse) (tanRhoC χ w₀ / 2) :=
    mem_closedBall_self (by have := tanRhoC_pos χ hw₀; positivity)
  have hNorm := tanG₀_norm_le χ hj hw₀ hz
  rw [norm_zero, mul_zero] at hNorm
  exact norm_eq_zero.mp (le_antisymm hNorm (norm_nonneg _))

private lemma tanG₀_lip {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch)
    {z₁ z₂ : Transverse} (hz₁ : z₁ ∈ closedBall (0 : Transverse) (tanRhoC χ w₀ / 2))
    (hz₂ : z₂ ∈ closedBall (0 : Transverse) (tanRhoC χ w₀ / 2)) :
    ‖tanG₀ χ hj hw₀ z₁ - tanG₀ χ hj hw₀ z₂‖ ≤ (4 / 3 : ℝ) * ‖z₁ - z₂‖ := by
  let g₁ := tanG₀ χ hj hw₀ z₁
  let g₂ := tanG₀ χ hj hw₀ z₂
  have hFix₁ := tanG₀_fixed χ hj hw₀ hz₁
  have hFix₂ := tanG₀_fixed χ hj hw₀ hz₂
  have hLip := tanContrMap_lip χ hj hw₀ z₁ g₁ (tanG₀_mem_closedBall χ hj hw₀ hz₁)
    g₂ (tanG₀_mem_closedBall χ hj hw₀ hz₂)
  have hShift : ‖tanContrMap χ w₀ z₁ g₂ - tanContrMap χ w₀ z₂ g₂‖ ≤ ‖z₁ - z₂‖ := by
    have hEq : tanContrMap χ w₀ z₁ g₂ - tanContrMap χ w₀ z₂ g₂ = tanM₀Inv χ w₀ (z₁ - z₂) := by
      simp [tanContrMap, map_sub]
    rw [hEq]
    exact ((tanM₀Inv χ w₀).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_tanM₀Inv_le_one χ w₀))
  have hTri : ‖g₁ - g₂‖ ≤ ‖tanContrMap χ w₀ z₁ g₁ - tanContrMap χ w₀ z₁ g₂‖ +
      ‖tanContrMap χ w₀ z₁ g₂ - tanContrMap χ w₀ z₂ g₂‖ := by
    calc
      ‖g₁ - g₂‖ = ‖tanContrMap χ w₀ z₁ g₁ - tanContrMap χ w₀ z₂ g₂‖ := by
          rw [hFix₁, hFix₂]
      _ ≤ ‖tanContrMap χ w₀ z₁ g₁ - tanContrMap χ w₀ z₁ g₂‖ +
          ‖tanContrMap χ w₀ z₁ g₂ - tanContrMap χ w₀ z₂ g₂‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hCombined : ‖g₁ - g₂‖ ≤ (1 / 4 : ℝ) * ‖g₁ - g₂‖ + ‖z₁ - z₂‖ :=
    hTri.trans (add_le_add hLip hShift)
  linarith

private def tanInvDPhi₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ h : Transverse) : Transverse →L[ℝ] Transverse :=
  (det2 (tanDPhi₀ χ w₀ h))⁻¹ • adj2 (tanDPhi₀ χ w₀ h)

private lemma tanDPhi₀_coercive {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch)
    {h : Transverse} (hh : h ∈ closedBall (0 : Transverse) (tanRhoC χ w₀)) (v : Transverse) :
    (3 / 4 : ℝ) * ‖v‖ ≤ ‖tanDPhi₀ χ w₀ h v‖ := by
  have hhNorm : ‖h‖ ≤ tanRhoC χ w₀ := by simpa [mem_closedBall, dist_zero_right] using hh
  have hhBall : w₀ + h ∈ ball (0 : Transverse) R :=
    tan_add_mem_ball χ (hhNorm.trans_lt (tanRhoC_lt_delta χ hw₀))
  have hDiff : ‖tanM₀Inv χ w₀ (tanDPhi₀ χ w₀ h v) - v‖ ≤ (1 / 4 : ℝ) * ‖v‖ := by
    have hEq : tanM₀Inv χ w₀ (tanDPhi₀ χ w₀ h v) - v =
        tanM₀Inv χ w₀ ((tanDPhi₀ χ w₀ h - tanL₀ χ w₀) v) := by
      simp [map_sub, tanInv_comp_L₀]
    rw [hEq]
    calc
      ‖tanM₀Inv χ w₀ ((tanDPhi₀ χ w₀ h - tanL₀ χ w₀) v)‖
        ≤ ‖tanM₀Inv χ w₀‖ * ‖(tanDPhi₀ χ w₀ h - tanL₀ χ w₀) v‖ := (tanM₀Inv χ w₀).le_opNorm _
      _ ≤ 1 * (‖tanDPhi₀ χ w₀ h - tanL₀ χ w₀‖ * ‖v‖) :=
          mul_le_mul (norm_tanM₀Inv_le_one χ w₀) ((tanDPhi₀ χ w₀ h - tanL₀ χ w₀).le_opNorm v)
            (norm_nonneg _) zero_le_one
      _ ≤ (K * ‖h‖) * ‖v‖ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right (tanDPhi₀_sub_tanL₀_norm χ hj hw₀.1 hhBall) (norm_nonneg v)
      _ ≤ (K * tanRhoC χ w₀) * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hhNorm (holderBudget_nonneg χ.budget)) (norm_nonneg v)
      _ ≤ (1 / 4 : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right (K_mul_tanRhoC_le χ w₀) (norm_nonneg v)
  have hTri : ‖v‖ ≤ ‖tanM₀Inv χ w₀ (tanDPhi₀ χ w₀ h v)‖ + ‖tanM₀Inv χ w₀ (tanDPhi₀ χ w₀ h v) - v‖ :=
    calc
      ‖v‖ = ‖tanM₀Inv χ w₀ (tanDPhi₀ χ w₀ h v) - (tanM₀Inv χ w₀ (tanDPhi₀ χ w₀ h v) - v)‖ := by
          congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  have hM : ‖tanM₀Inv χ w₀ (tanDPhi₀ χ w₀ h v)‖ ≤ ‖tanDPhi₀ χ w₀ h v‖ :=
    ((tanM₀Inv χ w₀).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_tanM₀Inv_le_one χ w₀))
  linarith

private lemma tanDPhi₀_abs_det_ge {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch)
    {h : Transverse} (hh : h ∈ closedBall (0 : Transverse) (tanRhoC χ w₀)) :
    (9 / 16 : ℝ) ≤ |det2 (tanDPhi₀ χ w₀ h)| := by
  have := abs_det2_ge_sq_of_coercive (by norm_num : (0 : ℝ) < 3 / 4)
    (tanDPhi₀_coercive χ hj hw₀ hh)
  norm_num at this ⊢
  exact this

private lemma tanDPhi₀_det_sign_lower {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch)
    {h : Transverse} (hh : h ∈ closedBall (0 : Transverse) (tanRhoC χ w₀)) :
    let s₀ : ℝ := if 0 < det2 (tanL₀ χ w₀) then 1 else -1
    (9 / 16 : ℝ) ≤ s₀ * det2 (tanDPhi₀ χ w₀ h) := by
  intro s₀
  let φ : ℝ → ℝ := fun t => s₀ * det2 (tanDPhi₀ χ w₀ (t • h))
  have hDetCont : ContinuousOn φ (Set.Icc 0 1) := by
    have hDCont : ContinuousOn (fun t : ℝ => tanDPhi₀ χ w₀ (t • h)) (Set.Icc 0 1) := by
      have hACont : ContinuousOn (fun t : ℝ => fderiv ℝ χ.a (w₀ + t • h)) (Set.Icc 0 1) := by
        have hContF : ContinuousOn (fderiv ℝ χ.a) (ball (0 : Transverse) R) := by
          have h1 : ContDiffOn ℝ (1 : ℕ) χ.a (ball (0 : Transverse) R) :=
            χ.jets.contDiffOn.of_le (by exact_mod_cast (by omega : 1 ≤ j))
          have h2 : ContDiffOn ℝ ((1 : ℕ) + 1 : WithTop ℕ∞) χ.a (ball (0 : Transverse) R) :=
            χ.jets.contDiffOn.of_le (by exact_mod_cast (by omega : 1 + 1 ≤ j))
          have hFdCont : ContinuousOn (fderivWithin ℝ χ.a (ball (0 : Transverse) R)) (ball (0 : Transverse) R) :=
            ((contDiffOn_succ_iff_fderivWithin isOpen_ball.uniqueDiffOn).mp h2).2.2.continuousOn
          exact hFdCont.congr (fun x hx => (fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffOn x hx)
            ((h1.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_ball.mem_nhds hx))).symm)
        refine hContF.comp ((continuous_const.add (continuous_id.smul continuous_const)).continuousOn)
          (fun t ht => ?_)
        have htMem : t • h ∈ closedBall (0 : Transverse) (tanRhoC χ w₀) := by
          rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
          have hhNorm : ‖h‖ ≤ tanRhoC χ w₀ := by simpa [mem_closedBall, dist_zero_right] using hh
          exact (mul_le_mul ht.2 hhNorm (norm_nonneg h) zero_le_one).trans_eq (one_mul _)
        have hhN : ‖t • h‖ ≤ tanRhoC χ w₀ := by simpa [mem_closedBall, dist_zero_right] using htMem
        exact tan_add_mem_ball χ (hhN.trans_lt (tanRhoC_lt_delta χ hw₀))
      let Lpost : (Transverse →L[ℝ] (Transverse × ℝ)) →L[ℝ] (Transverse →L[ℝ] Transverse) :=
        (ContinuousLinearMap.compL ℝ Transverse Cartesian Transverse
          (horizontalCLM.comp (tanR₀ χ w₀).toContinuousLinearEquiv.toContinuousLinearMap)).comp
          (ContinuousLinearMap.compL ℝ Transverse (Transverse × ℝ) Cartesian toFlatPlaneCLM)
      let Lconst : Transverse →L[ℝ] (Transverse × ℝ) :=
        (ContinuousLinearMap.inl ℝ Transverse ℝ).comp (ContinuousLinearMap.id ℝ Transverse)
      let Linr : (Transverse →L[ℝ] ℝ) →L[ℝ] (Transverse →L[ℝ] (Transverse × ℝ)) :=
        ContinuousLinearMap.compL ℝ Transverse ℝ (Transverse × ℝ)
          (ContinuousLinearMap.inr ℝ Transverse ℝ)
      have hProdCont : ContinuousOn
          (fun t : ℝ => Lconst + Linr (fderiv ℝ χ.a (w₀ + t • h))) (Set.Icc 0 1) :=
        continuousOn_const.add (Linr.continuous.comp_continuousOn hACont)
      have hEqFun : EqOn (fun t : ℝ => tanDPhi₀ χ w₀ (t • h))
          (fun t : ℝ => Lpost (Lconst + Linr (fderiv ℝ χ.a (w₀ + t • h)))) (Set.Icc 0 1) := by
        intro t _
        ext v i
        simp only [tanDPhi₀, Lpost, Lconst, Linr, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.compL_apply, add_apply,
          ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.prod_apply, toFlatPlaneCLM_apply,
          horizontalCLM_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          ContinuousLinearEquiv.coe_coe]
        rw [Prod.mk_add_mk, add_zero, zero_add, toFlatPlaneCLM_apply]
      exact (Lpost.continuous.comp_continuousOn hProdCont).congr hEqFun
    have hDetC : ContinuousOn (fun M : Transverse →L[ℝ] Transverse => det2 M) univ := by
      have : (fun M : Transverse →L[ℝ] Transverse => det2 M) = fun M => det2Bilin M M := rfl
      rw [this]
      exact (det2Bilin.continuous₂.comp (continuous_id.prodMk continuous_id)).continuousOn
    exact continuousOn_const.mul (hDetC.comp hDCont (fun _ _ => mem_univ _))
  have hPhi0 : 0 < φ 0 := by
    have h0 : tanDPhi₀ χ w₀ ((0 : ℝ) • h) = tanL₀ χ w₀ := by
      rw [zero_smul]
      ext v i
      simp [tanDPhi₀, tanL₀, tanM₀]
    change 0 < s₀ * det2 (tanDPhi₀ χ w₀ ((0 : ℝ) • h))
    rw [h0]
    dsimp only [s₀]
    split_ifs with hPos
    · simp only [one_mul]; exact hPos
    · have hNeg : det2 (tanL₀ χ w₀) < 0 := lt_of_le_of_ne (not_lt.mp hPos) (tanL₀_det_ne_zero χ w₀)
      linarith
  have hPhiNonzero : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ≠ 0 := by
    intro t ht hZero
    have htMem : t • h ∈ closedBall (0 : Transverse) (tanRhoC χ w₀) := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
      have hhNorm : ‖h‖ ≤ tanRhoC χ w₀ := by simpa [mem_closedBall, dist_zero_right] using hh
      exact (mul_le_mul ht.2 hhNorm (norm_nonneg h) zero_le_one).trans_eq (one_mul _)
    have hAbs := tanDPhi₀_abs_det_ge χ hj hw₀ htMem
    have hS0 : s₀ ≠ 0 := by dsimp only [s₀]; split_ifs <;> norm_num
    have hDet0 : det2 (tanDPhi₀ χ w₀ (t • h)) = 0 := (mul_eq_zero.mp hZero).resolve_left hS0
    rw [hDet0, abs_zero] at hAbs
    linarith
  have hPhi1Pos : 0 < φ 1 := by
    by_contra hLe
    have hNonpos : φ 1 ≤ 0 := not_lt.mp hLe
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hDetCont ⟨hNonpos, hPhi0.le⟩
    exact hPhiNonzero t ht ht0
  have hPhi1 : φ 1 = s₀ * det2 (tanDPhi₀ χ w₀ h) := by simp [φ]
  have hS_abs : |s₀| = 1 := by dsimp only [s₀]; split_ifs <;> norm_num
  have hEqAbs : |φ 1| = |det2 (tanDPhi₀ χ w₀ h)| := by
    dsimp only [φ]
    rw [one_smul, abs_mul, hS_abs, one_mul]
  rw [← hPhi1, ← abs_of_pos hPhi1Pos, hEqAbs]
  exact tanDPhi₀_abs_det_ge χ hj hw₀ hh

private lemma tanDPhi₀_comp_inv {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch)
    {h : Transverse} (hh : h ∈ closedBall (0 : Transverse) (tanRhoC χ w₀)) (v : Transverse) :
    tanDPhi₀ χ w₀ h (tanInvDPhi₀ χ w₀ h v) = v := by
  have hDetNe : det2 (tanDPhi₀ χ w₀ h) ≠ 0 := by
    intro h0
    have hAbs := tanDPhi₀_abs_det_ge χ hj hw₀ hh
    rw [h0, abs_zero] at hAbs
    linarith
  dsimp only [tanInvDPhi₀]
  rw [smul_apply, map_smul]
  have hEq := congrArg (fun L : Transverse →L[ℝ] Transverse => L v) (det2_comp_adj2 (tanDPhi₀ χ w₀ h))
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply] at hEq
  rw [hEq, smul_smul, inv_mul_cancel₀ hDetNe, one_smul]

private lemma tanInv_comp_DPhi₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch)
    {h : Transverse} (hh : h ∈ closedBall (0 : Transverse) (tanRhoC χ w₀)) (v : Transverse) :
    tanInvDPhi₀ χ w₀ h (tanDPhi₀ χ w₀ h v) = v := by
  have hDetNe : det2 (tanDPhi₀ χ w₀ h) ≠ 0 := by
    intro h0
    have hAbs := tanDPhi₀_abs_det_ge χ hj hw₀ hh
    rw [h0, abs_zero] at hAbs
    linarith
  dsimp only [tanInvDPhi₀]
  rw [smul_apply]
  have hEq := congrArg (fun L : Transverse →L[ℝ] Transverse => L v) (adj2_comp_det2 (tanDPhi₀ χ w₀ h))
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply] at hEq
  rw [hEq, smul_smul, inv_mul_cancel₀ hDetNe, one_smul]

private lemma norm_tanInvDPhi₀_le {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch)
    {h : Transverse} (hh : h ∈ closedBall (0 : Transverse) (tanRhoC χ w₀)) :
    ‖tanInvDPhi₀ χ w₀ h‖ ≤ 4 / 3 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  have hCoerc := tanDPhi₀_coercive χ hj hw₀ hh (tanInvDPhi₀ χ w₀ h v)
  rw [tanDPhi₀_comp_inv χ hj hw₀ hh v] at hCoerc
  linarith

private lemma inverse_hasFDerivAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ g : E → E) (DΦ invDΦ : E →L[ℝ] E) {z' h : E} (hh : g z' = h)
    {s : Set E} (hs : s ∈ nhds z') (hMap : ∀ y ∈ s, Φ (g y) = y)
    (L : ℝ) (hL : 0 ≤ L) (hLip : ∀ y ∈ s, ‖g y - h‖ ≤ L * ‖y - z'‖)
    (hPhiDiff : HasFDerivAt Φ DΦ h) (hInv : ∀ v, invDΦ (DΦ v) = v) :
    HasFDerivAt g invDΦ z' := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hIso := hPhiDiff.isLittleO
  refine Asymptotics.isLittleO_iff.mpr fun c0 hc0 => ?_
  let K : ℝ := ‖invDΦ‖ + 1
  have hK : 0 < K := by positivity
  let cPhi : ℝ := c0 / (K * (L + 1))
  have hcPhi : 0 < cPhi := by positivity
  obtain ⟨δ₁, hδ₁, hPhiMod⟩ := Metric.eventually_nhds_iff.mp (Asymptotics.isLittleO_iff.mp hIso hcPhi)
  obtain ⟨δ₂, hδ₂, hSub2⟩ := Metric.eventually_nhds_iff.mp hs
  let δ := min (δ₁ / (L + 1)) δ₂
  have hδ : 0 < δ := lt_min (by positivity) hδ₂
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun y hy => ?_⟩
  have hyNorm : ‖y‖ < δ := by simpa [dist_zero_right] using hy
  have hyMem : z' + y ∈ s := by
    apply hSub2
    simpa [dist_eq_norm] using lt_of_lt_of_le hyNorm (min_le_right _ _)
  have hgLip : ‖g (z' + y) - h‖ ≤ L * ‖y‖ := by
    simpa [add_sub_cancel_left] using hLip (z' + y) hyMem
  have hdyBall : dist (g (z' + y)) h < δ₁ := by
    rw [dist_eq_norm]
    have h1 : ‖y‖ < δ₁ / (L + 1) := lt_of_lt_of_le hyNorm (min_le_left _ _)
    calc
      ‖g (z' + y) - h‖ ≤ L * ‖y‖ := hgLip
      _ ≤ (L + 1) * ‖y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y)
      _ < (L + 1) * (δ₁ / (L + 1)) := by
          exact mul_lt_mul_of_pos_left h1 (by linarith)
      _ = δ₁ := by field_simp [(by linarith : L + 1 ≠ 0)]
  have hPhiEst := hPhiMod hdyBall
  have hPhiGy : Φ (g (z' + y)) = z' + y := hMap (z' + y) hyMem
  have hPhiH : Φ h = z' := by rw [← hh]; exact hMap z' (mem_of_mem_nhds hs)
  have hDiffPhi : ‖y - DΦ (g (z' + y) - h)‖ ≤ cPhi * ‖g (z' + y) - h‖ := by
    simpa [hPhiGy, hPhiH, add_sub_cancel_left] using hPhiEst
  have hIdentity : g (z' + y) - g z' - invDΦ y =
      -invDΦ (y - DΦ (g (z' + y) - h)) := by
    rw [hh, map_sub, hInv]
    abel
  have hBound : ‖invDΦ (y - DΦ (g (z' + y) - h))‖ ≤ K * ‖y - DΦ (g (z' + y) - h)‖ :=
    (invDΦ.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg invDΦ]) (norm_nonneg _))
  calc
    ‖g (z' + y) - g z' - invDΦ y‖ = ‖invDΦ (y - DΦ (g (z' + y) - h))‖ := by
        rw [hIdentity, norm_neg]
    _ ≤ K * (cPhi * ‖g (z' + y) - h‖) :=
        hBound.trans (mul_le_mul_of_nonneg_left hDiffPhi hK.le)
    _ ≤ K * (cPhi * (L * ‖y‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgLip hcPhi.le) hK.le
    _ ≤ K * (cPhi * ((L + 1) * ‖y‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y)) hcPhi.le) hK.le
    _ = c0 * ‖y‖ := by
        dsimp only [cPhi]
        have hKL : K * (L + 1) ≠ 0 := by positivity
        field_simp [hKL]

private lemma tanG₀_hasFDerivAt {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch)
    {z' : Transverse} (hz' : z' ∈ ball (0 : Transverse) (tanRhoC χ w₀ / 2)) :
    HasFDerivAt (tanG₀ χ hj hw₀) (tanInvDPhi₀ χ w₀ (tanG₀ χ hj hw₀ z')) z' := by
  have hzClosed : z' ∈ closedBall (0 : Transverse) (tanRhoC χ w₀ / 2) := ball_subset_closedBall hz'
  have hhClosed : tanG₀ χ hj hw₀ z' ∈ closedBall (0 : Transverse) (tanRhoC χ w₀) :=
    tanG₀_mem_closedBall χ hj hw₀ hzClosed
  have hhNorm : ‖tanG₀ χ hj hw₀ z'‖ ≤ tanRhoC χ w₀ := by
    simpa [mem_closedBall, dist_zero_right] using hhClosed
  have hhBall : w₀ + tanG₀ χ hj hw₀ z' ∈ ball (0 : Transverse) R :=
    tan_add_mem_ball χ (hhNorm.trans_lt (tanRhoC_lt_delta χ hw₀))
  refine inverse_hasFDerivAt (tanPhi₀ χ w₀) (tanG₀ χ hj hw₀)
    (tanDPhi₀ χ w₀ (tanG₀ χ hj hw₀ z')) (tanInvDPhi₀ χ w₀ (tanG₀ χ hj hw₀ z'))
    rfl (isOpen_ball.mem_nhds hz')
    (fun y hy => tanG₀_phi_eq χ hj hw₀ (ball_subset_closedBall hy))
    (4 / 3) (by norm_num)
    (fun y hy => tanG₀_lip χ hj hw₀ (ball_subset_closedBall hy) hzClosed)
    (tanPhi₀_hasFDerivAt χ (by omega) hhBall)
    (tanInv_comp_DPhi₀ χ hj hw₀ hhClosed)

private lemma holderData_clm_ball {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {r β : ℝ} (hr : 0 < r)
    (_hβ₀ : 0 ≤ β) {k : ℕ} (hk : 1 ≤ k) :
    HolderData (ball (0 : E) r) L k β (‖L‖ * r + ‖L‖) ∧ LittleData (ball (0 : E) r) L k β := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hCont : ContinuousOn L (closure (ball (0 : E) r)) := L.continuous.continuousOn
  have hEq : EqOn L L (ball (0 : E) r) := fun _ _ => rfl
  have hDeriv : ∀ x ∈ ball (0 : E) r, HasFDerivWithinAt L L (ball (0 : E) r) x :=
    fun x _ => L.hasFDerivAt.hasFDerivWithinAt
  let J' := closedPatchJetsConst (U := ball (0 : E) r) isOpen_ball L m
  have hJ' : HolderBudget J' β ‖L‖ :=
    holderBudget_closedPatchJetsConst isOpen_ball L m
  have hL' : LittleTop J' β := littleTop_closedPatchJetsConst isOpen_ball L m
  have hBd : ∀ x ∈ closure (ball (0 : E) r), ‖L x‖ ≤ ‖L‖ * r := by
    intro x hx
    have hxNorm : ‖x‖ ≤ r := by
      simpa [mem_closedBall, dist_zero_right] using
        (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hx
    exact (L.le_opNorm x).trans (mul_le_mul_of_nonneg_left hxNorm (norm_nonneg L))
  refine ⟨⟨closedPatchJetsOfFDeriv hCont hEq hDeriv J',
      holderBudget_closedPatchJetsOfFDeriv hCont hEq hDeriv hJ' (by positivity) hBd⟩,
    ⟨closedPatchJetsOfFDeriv hCont hEq hDeriv J',
      littleTop_closedPatchJetsOfFDeriv hCont hEq hDeriv hL'⟩⟩

private lemma tanPhiPsi_data {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) (hβ₀ : 0 ≤ β) (_hβ₁ : β < 1)
    {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch) :
    let r_g := (2 / 3 : ℝ) * tanRhoC χ w₀
    (∃ B_phi ≥ 0, HolderData (ball (0 : Transverse) r_g) (tanPhi₀ χ w₀) j β B_phi) ∧
    (LittleTop χ.jets β → LittleData (ball (0 : Transverse) r_g) (tanPhi₀ χ w₀) j β) ∧
    (∃ B_psi ≥ 0, HolderData (ball (0 : Transverse) r_g) (tanPsi₀ χ w₀) j β B_psi) ∧
    (LittleTop χ.jets β → LittleData (ball (0 : Transverse) r_g) (tanPsi₀ χ w₀) j β) := by
  intro r_g
  have hρ := tanRhoC_pos χ hw₀
  have hrg : 0 < r_g := by dsimp only [r_g]; positivity
  have hw_g : ∀ h ∈ closure (ball (0 : Transverse) r_g), w₀ + h ∈ ball (0 : Transverse) R := by
    intro h hh
    have hhC : h ∈ closedBall (0 : Transverse) r_g :=
      (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hh
    have hhN : ‖h‖ ≤ r_g := by simpa [mem_closedBall, dist_zero_right] using hhC
    have hhLt : ‖h‖ < tanRhoC χ w₀ := hhN.trans_lt (by dsimp only [r_g]; linarith)
    exact tan_add_mem_ball χ (hhLt.trans (tanRhoC_lt_delta χ hw₀))
  let J_sh := closedPatchJetsShift χ.jets hw_g
  have hH_sh : HolderBudget J_sh β K := holderBudget_shift χ.jets hw_g χ.budget
  have hH_c : HolderData (ball (0 : Transverse) r_g) (fun _ : Transverse => -χ.a w₀) j β ‖-χ.a w₀‖ :=
    ⟨closedPatchJetsConst isOpen_ball (-χ.a w₀) j,
      holderBudget_closedPatchJetsConst isOpen_ball (-χ.a w₀) j⟩
  have hL_c : LittleData (ball (0 : Transverse) r_g) (fun _ : Transverse => -χ.a w₀) j β :=
    ⟨closedPatchJetsConst isOpen_ball (-χ.a w₀) j,
      littleTop_closedPatchJetsConst isOpen_ball (-χ.a w₀) j⟩
  have hH_sub : HolderData (ball (0 : Transverse) r_g) (fun h => χ.a (w₀ + h) - χ.a w₀) j β
      (K + ‖-χ.a w₀‖) :=
    holderData_congr (fun _ _ => (sub_eq_add_neg _ _).symm)
      (holderData_add ⟨J_sh, hH_sh⟩ hH_c)
  have hL_sub : LittleTop χ.jets β →
      LittleData (ball (0 : Transverse) r_g) (fun h => χ.a (w₀ + h) - χ.a w₀) j β := fun hLχ =>
    littleData_congr (fun _ _ => (sub_eq_add_neg _ _).symm)
      (littleData_add ⟨J_sh, littleTop_shift χ.jets hw_g hLχ⟩ hL_c)
  let L_basePhi : Transverse →L[ℝ] Transverse :=
    horizontalCLM.comp ((tanR₀ χ w₀).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (toFlatPlaneCLM.comp (ContinuousLinearMap.inl ℝ Transverse ℝ)))
  let L_vertPhi : ℝ →L[ℝ] Transverse :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (horizontal (tanR₀ χ w₀ (basis3 2)))
  have hBasePhi := holderData_clm_ball L_basePhi hrg hβ₀ (by omega : 1 ≤ j)
  have hK : 0 ≤ K := holderBudget_nonneg χ.budget
  have hPhiEq : ∀ h : Transverse, tanPhi₀ χ w₀ h = L_basePhi h + L_vertPhi (χ.a (w₀ + h) - χ.a w₀) := by
    intro h
    have hVec : toFlatPlane h (χ.a (w₀ + h) - χ.a w₀) =
        toFlatPlane h 0 + (χ.a (w₀ + h) - χ.a w₀) • basis3 2 := toFlatPlane_eq_add_smul h _
    dsimp only [tanPhi₀, L_basePhi, L_vertPhi]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, toFlatPlaneCLM_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, horizontalCLM_apply]
    rw [hVec, map_add (tanR₀ χ w₀), map_smul (tanR₀ χ w₀), ← horizontalCLM_apply,
      ← horizontalCLM_apply, map_add horizontalCLM, map_smul horizontalCLM,
      horizontalCLM_apply, horizontalCLM_apply]
  let L_basePsi : Transverse →L[ℝ] ℝ :=
    (innerSL ℝ (basis3 2)).comp ((tanR₀ χ w₀).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (toFlatPlaneCLM.comp (ContinuousLinearMap.inl ℝ Transverse ℝ)))
  let L_vertPsi : ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight ((tanR₀ χ w₀ (basis3 2)) 2)
  have hBasePsi := holderData_clm_ball L_basePsi hrg hβ₀ (by omega : 1 ≤ j)
  have hPsiEq : ∀ h : Transverse, tanPsi₀ χ w₀ h = L_basePsi h + L_vertPsi (χ.a (w₀ + h) - χ.a w₀) := by
    intro h
    have hVec : toFlatPlane h (χ.a (w₀ + h) - χ.a w₀) =
        toFlatPlane h 0 + (χ.a (w₀ + h) - χ.a w₀) • basis3 2 := toFlatPlane_eq_add_smul h _
    dsimp only [tanPsi₀, L_basePsi, L_vertPsi]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, toFlatPlaneCLM_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    change (tanR₀ χ w₀ (toFlatPlane h (χ.a (w₀ + h) - χ.a w₀))) 2 =
      ⟪basis3 2, tanR₀ χ w₀ (toFlatPlane h 0)⟫_ℝ + (χ.a (w₀ + h) - χ.a w₀) * (tanR₀ χ w₀ (basis3 2)) 2
    have hB : ∀ v : Cartesian, ⟪basis3 2, v⟫_ℝ = v 2 := fun v => by simp [basis3, PiLp.inner_apply]
    rw [hB, hVec, map_add (tanR₀ χ w₀), map_smul (tanR₀ χ w₀), PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
  refine ⟨⟨_, by positivity, holderData_congr (fun h _ => (hPhiEq h).symm)
      (holderData_add hBasePhi.1 (holderData_compCLM L_vertPhi hH_sub))⟩,
    fun hLχ => littleData_congr (fun h _ => (hPhiEq h).symm)
      (littleData_add hBasePhi.2 (littleData_compCLM L_vertPhi (hL_sub hLχ))),
    ⟨_, by positivity, holderData_congr (fun h _ => (hPsiEq h).symm)
      (holderData_add hBasePsi.1 (holderData_compCLM L_vertPsi hH_sub))⟩,
    fun hLχ => littleData_congr (fun h _ => (hPsiEq h).symm)
      (littleData_add hBasePsi.2 (littleData_compCLM L_vertPsi (hL_sub hLχ)))⟩

private lemma tanInvDPhi₀_data {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch) :
    let r_g := (2 / 3 : ℝ) * tanRhoC χ w₀
    (∃ B_inv ≥ 0, HolderData (ball (0 : Transverse) r_g) (tanInvDPhi₀ χ w₀) (j - 1) β B_inv) ∧
    (LittleTop χ.jets β → LittleData (ball (0 : Transverse) r_g) (tanInvDPhi₀ χ w₀) (j - 1) β) := by
  intro r_g
  have hρ := tanRhoC_pos χ hw₀
  have hrg : 0 < r_g := by dsimp only [r_g]; positivity
  obtain ⟨⟨B_phi, hBphi0, hPhiH⟩, hPhiL, _, _⟩ := tanPhiPsi_data χ hj hβ₀ hβ₁ hw₀
  have hSubR : ∀ h ∈ ball (0 : Transverse) r_g, w₀ + h ∈ ball (0 : Transverse) R := by
    intro h hh
    have hhN : ‖h‖ < tanRhoC χ w₀ :=
      (by simpa [Metric.mem_ball, dist_zero_right] using hh : ‖h‖ < r_g).trans (by dsimp only [r_g]; linarith)
    exact tan_add_mem_ball χ (hhN.trans (tanRhoC_lt_delta χ hw₀))
  have hDPhiEq : EqOn (fderivWithin ℝ (tanPhi₀ χ w₀) (ball (0 : Transverse) r_g))
      (tanDPhi₀ χ w₀) (ball (0 : Transverse) r_g) := fun h hh =>
    (tanPhi₀_hasFDerivAt χ (by omega) (hSubR h hh)).hasFDerivWithinAt.fderivWithin
      (isOpen_ball.uniqueDiffOn h hh)
  have hJ_DPhi : HolderData (ball (0 : Transverse) r_g) (tanDPhi₀ χ w₀) (j - 1) β B_phi := by
    have hj1 : j = (j - 1) + 1 := by omega
    have hPhiH' : HolderData (ball (0 : Transverse) r_g) (tanPhi₀ χ w₀) ((j - 1) + 1) β B_phi := by
      simpa only [← hj1] using hPhiH
    exact holderData_congr hDPhiEq (holderData_fderivWithin hPhiH')
  have hL_DPhi : LittleTop χ.jets β → LittleData (ball (0 : Transverse) r_g) (tanDPhi₀ χ w₀) (j - 1) β := by
    intro hLχ
    have hj1 : j = (j - 1) + 1 := by omega
    obtain ⟨J_phi', hL_phi''⟩ :
        LittleData (ball (0 : Transverse) r_g) (tanPhi₀ χ w₀) ((j - 1) + 1) β := by
      rw [← hj1]
      exact hPhiL hLχ
    exact littleData_congr hDPhiEq
      ⟨J_phi'.derivative, (littleTop_iff_derivative J_phi').mp hL_phi''⟩
  let s₀ : ℝ := if 0 < det2 (tanL₀ χ w₀) then 1 else -1
  have hS0Sq : s₀ * s₀ = 1 := by dsimp only [s₀]; split_ifs <;> norm_num
  let det_s : Transverse → ℝ := fun h => s₀ * det2Bilin (tanDPhi₀ χ w₀ h) (tanDPhi₀ χ w₀ h)
  have hDetNorm : ∀ M N : Transverse →L[ℝ] Transverse, ‖det2Bilin M N‖ ≤ 2 * ‖M‖ * ‖N‖ := by
    intro M N
    have hM0 : |M (basis2 0) 0| ≤ ‖M‖ := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (M (basis2 0)) 0).trans (by simpa using M.le_opNorm (basis2 0))
    have hM1 : |M (basis2 0) 1| ≤ ‖M‖ := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (M (basis2 0)) 1).trans (by simpa using M.le_opNorm (basis2 0))
    have hN0 : |N (basis2 1) 0| ≤ ‖N‖ := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (N (basis2 1)) 0).trans (by simpa using N.le_opNorm (basis2 1))
    have hN1 : |N (basis2 1) 1| ≤ ‖N‖ := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (N (basis2 1)) 1).trans (by simpa using N.le_opNorm (basis2 1))
    change |M (basis2 0) 0 * N (basis2 1) 1 - M (basis2 0) 1 * N (basis2 1) 0| ≤ 2 * ‖M‖ * ‖N‖
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc
      |M (basis2 0) 0| * |N (basis2 1) 1| + |M (basis2 0) 1| * |N (basis2 1) 0|
        ≤ ‖M‖ * ‖N‖ + ‖M‖ * ‖N‖ := add_le_add
            (mul_le_mul hM0 hN1 (abs_nonneg _) (norm_nonneg M))
            (mul_le_mul hM1 hN0 (abs_nonneg _) (norm_nonneg M))
      _ = 2 * ‖M‖ * ‖N‖ := by ring
  obtain ⟨C_bil, hCbil0, hBil⟩ := holderData_bilinear (E := Transverse) (j - 1)
  have hDet2_H : HolderData (ball (0 : Transverse) r_g)
      (fun h => det2Bilin (tanDPhi₀ χ w₀ h) (tanDPhi₀ χ w₀ h)) (j - 1) β
      (C_bil * 2 * B_phi * B_phi) :=
    hBil det2Bilin 2 zero_le_two hDetNorm (convex_ball (0 : Transverse) r_g)
      hβ₀ hβ₁.le hJ_DPhi hJ_DPhi
  have hDet2_L : LittleTop χ.jets β → LittleData (ball (0 : Transverse) r_g)
      (fun h => det2Bilin (tanDPhi₀ χ w₀ h) (tanDPhi₀ χ w₀ h)) (j - 1) β := fun hLχ =>
    littleData_bilinear (j - 1) det2Bilin 2 zero_le_two hDetNorm
      (convex_ball (0 : Transverse) r_g) hβ₀ hβ₁ hJ_DPhi hJ_DPhi (hL_DPhi hLχ) (hL_DPhi hLχ)
  let sScale : ℝ →L[ℝ] ℝ := s₀ • ContinuousLinearMap.id ℝ ℝ
  have hDetS_H := holderData_compCLM sScale hDet2_H
  have hDetS_L : LittleTop χ.jets β → LittleData (ball (0 : Transverse) r_g) det_s (j - 1) β :=
    fun hLχ => littleData_compCLM sScale (hDet2_L hLχ)
  have hDetS_lower : ∀ h ∈ ball (0 : Transverse) r_g, (9 / 16 : ℝ) ≤ det_s h := by
    intro h hh
    have hhC : h ∈ closedBall (0 : Transverse) (tanRhoC χ w₀) := by
      rw [mem_closedBall, dist_zero_right]
      have hhN : ‖h‖ < r_g := by simpa [Metric.mem_ball, dist_zero_right] using hh
      dsimp only [r_g] at hhN
      linarith
    exact tanDPhi₀_det_sign_lower χ hj hw₀ hhC
  let B_detS := ‖sScale‖ * (C_bil * 2 * B_phi * B_phi)
  have hBdetS0 : 0 ≤ B_detS := by positivity
  obtain ⟨B_invS, hBinvS0, hInvFun⟩ := holderData_inv (E := Transverse) (j - 1) β (9 / 16) B_detS
    hβ₀ hβ₁.le (by norm_num) hBdetS0
  have hRecip_H : HolderData (ball (0 : Transverse) r_g) (fun h => (det_s h)⁻¹) (j - 1) β B_invS :=
    hInvFun (convex_ball (0 : Transverse) r_g) hDetS_lower hDetS_H
  have hRecip_L : LittleTop χ.jets β →
      LittleData (ball (0 : Transverse) r_g) (fun h => (det_s h)⁻¹) (j - 1) β := fun hLχ =>
    littleData_inv (j - 1) (convex_ball (0 : Transverse) r_g) hβ₀ hβ₁ (by norm_num)
      hDetS_lower hDetS_H (hDetS_L hLχ)
  let adjS : (Transverse →L[ℝ] Transverse) →L[ℝ] (Transverse →L[ℝ] Transverse) := s₀ • adj2CLM
  have hAdj_H := holderData_compCLM adjS hJ_DPhi
  have hAdj_L : LittleTop χ.jets β →
      LittleData (ball (0 : Transverse) r_g) (fun h => adjS (tanDPhi₀ χ w₀ h)) (j - 1) β :=
    fun hLχ => littleData_compCLM adjS (hL_DPhi hLχ)
  let Bsmul : ℝ →L[ℝ] (Transverse →L[ℝ] Transverse) →L[ℝ] (Transverse →L[ℝ] Transverse) :=
    ContinuousLinearMap.lsmul ℝ ℝ
  have hBsmul_norm : ∀ a : ℝ, ∀ M : Transverse →L[ℝ] Transverse, ‖Bsmul a M‖ ≤ 1 * ‖a‖ * ‖M‖ :=
    fun a M => by change ‖a • M‖ ≤ _; rw [one_mul, norm_smul]
  have hInvEq : ∀ h : Transverse, tanInvDPhi₀ χ w₀ h = Bsmul ((det_s h)⁻¹) (adjS (tanDPhi₀ χ w₀ h)) := by
    intro h
    dsimp only [tanInvDPhi₀, Bsmul, adjS, det_s, det2Bilin_self]
    change (det2 (tanDPhi₀ χ w₀ h))⁻¹ • adj2 (tanDPhi₀ χ w₀ h) =
      (s₀ * det2 (tanDPhi₀ χ w₀ h))⁻¹ • (s₀ • adj2 (tanDPhi₀ χ w₀ h))
    rw [mul_inv_rev, smul_smul]
    congr 1
    calc
      (det2 (tanDPhi₀ χ w₀ h))⁻¹ = (s₀ * s₀) * (det2 (tanDPhi₀ χ w₀ h))⁻¹ := by rw [hS0Sq, one_mul]
      _ = (det2 (tanDPhi₀ χ w₀ h))⁻¹ * s₀⁻¹ * s₀ := by
          have hsInv : s₀⁻¹ = s₀ := by dsimp only [s₀]; split_ifs <;> norm_num
          rw [hsInv]
          ring
  refine ⟨⟨_, by positivity, holderData_congr (fun h _ => (hInvEq h).symm)
      (hBil Bsmul 1 zero_le_one hBsmul_norm (convex_ball (0 : Transverse) r_g) hβ₀ hβ₁.le
        hRecip_H hAdj_H)⟩,
    fun hLχ => littleData_congr (fun h _ => (hInvEq h).symm)
      (littleData_bilinear (j - 1) Bsmul 1 zero_le_one hBsmul_norm (convex_ball (0 : Transverse) r_g)
        hβ₀ hβ₁ hRecip_H hAdj_H (hRecip_L hLχ) (hAdj_L hLχ))⟩

private lemma tanG₀_data {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch) :
    ∀ m ≤ j,
      (∃ Bm ≥ 0, HolderData (ball (0 : Transverse) (tanRhoC χ w₀ / 3)) (tanG₀ χ hj hw₀) m β Bm) ∧
      (LittleTop χ.jets β → LittleData (ball (0 : Transverse) (tanRhoC χ w₀ / 3)) (tanG₀ χ hj hw₀) m β) := by
  let ρ := tanRhoC χ w₀
  have hρ := tanRhoC_pos χ hw₀
  let r_tan := ρ / 3
  let r_g := (2 / 3 : ℝ) * ρ
  let U_tan := ball (0 : Transverse) r_tan
  let U_g := ball (0 : Transverse) r_g
  have hr_tan : 0 < r_tan := by dsimp only [r_tan]; positivity
  have hSubHalf : ∀ z' ∈ closure U_tan, z' ∈ closedBall (0 : Transverse) (ρ / 2) := by
    intro z' hz'
    have hzC : z' ∈ closedBall (0 : Transverse) r_tan :=
      (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hz'
    rw [mem_closedBall, dist_zero_right] at hzC ⊢
    dsimp only [r_tan] at hzC
    linarith
  have hMapsG : ∀ z' ∈ closure U_tan, tanG₀ χ hj hw₀ z' ∈ U_g := by
    intro z' hz'
    have hzC : z' ∈ closedBall (0 : Transverse) r_tan :=
      (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hz'
    have hzNorm : ‖z'‖ ≤ r_tan := by simpa [mem_closedBall, dist_zero_right] using hzC
    have hNorm := (tanG₀_norm_le χ hj hw₀ (hSubHalf z' hz')).trans
      (mul_le_mul_of_nonneg_left hzNorm (by norm_num))
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [r_tan, r_g] at hNorm ⊢
    linarith
  have hContG : ContinuousOn (tanG₀ χ hj hw₀) (closure U_tan) := by
    rw [Metric.continuousOn_iff]
    intro z' hz' ε hε
    refine ⟨ε / 2, by positivity, fun y hy hDist => ?_⟩
    rw [dist_eq_norm] at hDist ⊢
    exact (tanG₀_lip χ hj hw₀ (hSubHalf y hy) (hSubHalf z' hz')).trans_lt (by linarith)
  have hDerivG : ∀ z' ∈ U_tan,
      HasFDerivWithinAt (tanG₀ χ hj hw₀) (tanInvDPhi₀ χ w₀ (tanG₀ χ hj hw₀ z')) U_tan z' := by
    intro z' hz'
    have hzHalf : z' ∈ ball (0 : Transverse) (ρ / 2) := by
      have hzN : ‖z'‖ < r_tan := by simpa [U_tan, Metric.mem_ball, dist_zero_right] using hz'
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [r_tan] at hzN
      linarith
    exact (tanG₀_hasFDerivAt χ hj hw₀ hzHalf).hasFDerivWithinAt
  have hBdG : ∀ z' ∈ closure U_tan, ‖tanG₀ χ hj hw₀ z'‖ ≤ (4 / 3 : ℝ) * r_tan := by
    intro z' hz'
    have hzC : z' ∈ closedBall (0 : Transverse) r_tan :=
      (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hz'
    have hzNorm : ‖z'‖ ≤ r_tan := by simpa [mem_closedBall, dist_zero_right] using hzC
    exact (tanG₀_norm_le χ hj hw₀ (hSubHalf z' hz')).trans (mul_le_mul_of_nonneg_left hzNorm (by norm_num))
  obtain ⟨⟨B_inv, hBinv0, hInvH⟩, hInvL⟩ := tanInvDPhi₀_data χ hj hβ₀ hβ₁ hw₀
  have hF'_0 :
      (∃ B0 ≥ 0, HolderData U_tan (fun z' => tanInvDPhi₀ χ w₀ (tanG₀ χ hj hw₀ z')) 0 β B0) ∧
      (LittleTop χ.jets β → LittleData U_tan (fun z' => tanInvDPhi₀ χ w₀ (tanG₀ χ hj hw₀ z')) 0 β) := by
    obtain ⟨J_inv, hJ_inv⟩ := hInvH
    have hInvLip : ∀ h₁ ∈ U_g, ∀ h₂ ∈ U_g,
        ‖tanInvDPhi₀ χ w₀ h₁ - tanInvDPhi₀ χ w₀ h₂‖ ≤ B_inv * dist h₁ h₂ := by
      intro h₁ hh₁ h₂ hh₂
      rw [← J_inv.value_eq hh₁, ← J_inv.value_eq hh₂]
      exact norm_value_sub_le_lipschitz_of_convex (convex_ball (0 : Transverse) r_g) J_inv hJ_inv
        (by omega : 1 ≤ j - 1) (subset_closure hh₁) (subset_closure hh₂)
    have hF'Lip : ∀ z₁ ∈ closure U_tan, ∀ z₂ ∈ closure U_tan,
        ‖tanInvDPhi₀ χ w₀ (tanG₀ χ hj hw₀ z₁) - tanInvDPhi₀ χ w₀ (tanG₀ χ hj hw₀ z₂)‖ ≤
          (B_inv * (4 / 3)) * dist z₁ z₂ := by
      intro z₁ hz₁ z₂ hz₂
      calc
        ‖tanInvDPhi₀ χ w₀ (tanG₀ χ hj hw₀ z₁) - tanInvDPhi₀ χ w₀ (tanG₀ χ hj hw₀ z₂)‖
          ≤ B_inv * dist (tanG₀ χ hj hw₀ z₁) (tanG₀ χ hj hw₀ z₂) :=
            hInvLip _ (hMapsG z₁ hz₁) _ (hMapsG z₂ hz₂)
        _ ≤ B_inv * ((4 / 3 : ℝ) * dist z₁ z₂) := by
            rw [dist_eq_norm, dist_eq_norm]
            exact mul_le_mul_of_nonneg_left
              (tanG₀_lip χ hj hw₀ (hSubHalf z₁ hz₁) (hSubHalf z₂ hz₂)) hBinv0
        _ = (B_inv * (4 / 3)) * dist z₁ z₂ := by ring
    have hF'Cont : ContinuousOn (fun z' => tanInvDPhi₀ χ w₀ (tanG₀ χ hj hw₀ z')) (closure U_tan) := by
      rw [Metric.continuousOn_iff]
      intro z' hz' ε hε
      refine ⟨ε / (B_inv * (4 / 3) + 1), by positivity, fun y hy hDist => ?_⟩
      rw [dist_eq_norm]
      by_cases hBz : B_inv * (4 / 3) = 0
      · have h0 := hF'Lip y hy z' hz'
        rw [hBz, zero_mul] at h0
        exact h0.trans_lt hε
      · have hPos : 0 < B_inv * (4 / 3) := lt_of_le_of_ne (by positivity) (Ne.symm hBz)
        calc
          ‖tanInvDPhi₀ χ w₀ (tanG₀ χ hj hw₀ y) - tanInvDPhi₀ χ w₀ (tanG₀ χ hj hw₀ z')‖
            ≤ (B_inv * (4 / 3)) * dist y z' := hF'Lip y hy z' hz'
          _ < (B_inv * (4 / 3)) * (ε / (B_inv * (4 / 3) + 1)) := mul_lt_mul_of_pos_left hDist hPos
          _ ≤ ε := by
              have h1 : B_inv * (4 / 3) / (B_inv * (4 / 3) + 1) ≤ 1 :=
                (div_le_one (by positivity)).mpr (by linarith)
              calc
                (B_inv * (4 / 3)) * (ε / (B_inv * (4 / 3) + 1))
                  = (B_inv * (4 / 3) / (B_inv * (4 / 3) + 1)) * ε := by ring
                _ ≤ 1 * ε := mul_le_mul_of_nonneg_right h1 hε.le
                _ = ε := one_mul ε
    have hF'Bd : ∀ z' ∈ closure U_tan, ‖tanInvDPhi₀ χ w₀ (tanG₀ χ hj hw₀ z')‖ ≤ 4 / 3 := by
      intro z' hz'
      have hgU := hMapsG z' hz'
      have hgN : ‖tanG₀ χ hj hw₀ z'‖ < r_g := by
        simpa [U_g, Metric.mem_ball, dist_zero_right] using hgU
      have hgC : tanG₀ χ hj hw₀ z' ∈ closedBall (0 : Transverse) ρ := by
        rw [mem_closedBall, dist_zero_right]
        dsimp only [r_g] at hgN
        linarith
      exact norm_tanInvDPhi₀_le χ hj hw₀ hgC
    have hDiam : ∀ x ∈ closure U_tan, ∀ y ∈ closure U_tan, dist x y ≤ 2 * r_tan := by
      intro x hx y hy
      have hxC : ‖x‖ ≤ r_tan := by
        simpa [mem_closedBall, dist_zero_right] using
          (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hx
      have hyC : ‖y‖ ≤ r_tan := by
        simpa [mem_closedBall, dist_zero_right] using
          (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hy
      calc
        dist x y = ‖x - y‖ := dist_eq_norm x y
        _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ 2 * r_tan := by linarith
    refine ⟨⟨_, by positivity, ⟨closedPatchJetsZero isOpen_ball hF'Cont (fun _ _ => rfl),
        holderBudget_zero_of_lipschitz isOpen_ball hF'Cont (fun _ _ => rfl)
          hβ₀ hβ₁.le (by norm_num) (by positivity) (by positivity) hF'Bd hDiam hF'Lip⟩⟩,
      fun _ => ⟨closedPatchJetsZero isOpen_ball hF'Cont (fun _ _ => rfl),
        littleTop_zero_of_lipschitz isOpen_ball hF'Cont (fun _ _ => rfl) hβ₁ (by positivity) hF'Lip⟩⟩
  intro m
  induction m with
  | zero =>
    intro _
    have hLipG : ∀ x ∈ closure U_tan, ∀ y ∈ closure U_tan,
        ‖tanG₀ χ hj hw₀ x - tanG₀ χ hj hw₀ y‖ ≤ (4 / 3 : ℝ) * dist x y := by
      intro x hx y hy
      rw [dist_eq_norm]
      exact tanG₀_lip χ hj hw₀ (hSubHalf x hx) (hSubHalf y hy)
    have hDiam : ∀ x ∈ closure U_tan, ∀ y ∈ closure U_tan, dist x y ≤ 2 * r_tan := by
      intro x hx y hy
      have hxC : ‖x‖ ≤ r_tan := by
        simpa [mem_closedBall, dist_zero_right] using
          (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hx
      have hyC : ‖y‖ ≤ r_tan := by
        simpa [mem_closedBall, dist_zero_right] using
          (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hy
      calc
        dist x y = ‖x - y‖ := dist_eq_norm x y
        _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ 2 * r_tan := by linarith
    refine ⟨⟨_, by positivity, ⟨closedPatchJetsZero isOpen_ball hContG (fun _ _ => rfl),
        holderBudget_zero_of_lipschitz isOpen_ball hContG (fun _ _ => rfl)
          hβ₀ hβ₁.le (by positivity) (by norm_num) (by positivity) hBdG hDiam hLipG⟩⟩,
      fun _ => ⟨closedPatchJetsZero isOpen_ball hContG (fun _ _ => rfl),
        littleTop_zero_of_lipschitz isOpen_ball hContG (fun _ _ => rfl) hβ₁ (by norm_num) hLipG⟩⟩
  | succ m ih =>
    intro hm
    by_cases hm0 : m = 0
    · subst hm0
      obtain ⟨⟨B0, hB0, hH0⟩, hL0⟩ := hF'_0
      refine ⟨⟨(4 / 3) * r_tan + B0, by positivity,
          holderData_ofFDeriv hContG (fun _ _ => rfl) hDerivG (by positivity) hBdG hH0⟩,
        fun hLχ => littleData_ofFDeriv hContG (fun _ _ => rfl) hDerivG (hL0 hLχ)⟩
    · have hmPos : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hmLe : m ≤ j := by omega
      obtain ⟨⟨Bm, hBm0, hGmH⟩, hGmL⟩ := ih hmLe
      have hMax : max 1 m = m := max_eq_right hmPos
      have hGmH_max : HolderData U_tan (tanG₀ χ hj hw₀) (max 1 m) β Bm := by rwa [hMax]
      have hGmL_max : LittleTop χ.jets β → LittleData U_tan (tanG₀ χ hj hw₀) (max 1 m) β := by
        simpa [hMax] using hGmL
      have hInv_mH : HolderData U_g (tanInvDPhi₀ χ w₀) m β (4 * B_inv) :=
        holderData_ofLe_convex (convex_ball (0 : Transverse) r_g) (by omega : m ≤ j - 1) hβ₀ hβ₁.le hInvH
      have hInv_mL : LittleTop χ.jets β → LittleData U_g (tanInvDPhi₀ χ w₀) m β := fun hLχ => by
        obtain ⟨J_ib, hJ_ib⟩ := hInvH
        obtain ⟨J_il, hJ_il⟩ := hInvL hLχ
        have hLil := littleTop_congr J_il J_ib (fun _ _ => rfl) hJ_il
        exact ⟨closedPatchJetsOfLe J_ib (by omega : m ≤ j - 1),
          littleTop_of_le_convex (convex_ball (0 : Transverse) r_g) J_ib hβ₀ hβ₁ hJ_ib hLil
            (by omega : m ≤ j - 1)⟩
      obtain ⟨C_cmp, _, hCmp⟩ := holderData_comp (E := Transverse) (V := Transverse) m β Bm hβ₀ hβ₁.le hBm0
      have hMapU : MapsTo (tanG₀ χ hj hw₀) U_tan U_g := fun z' hz' => hMapsG z' (subset_closure hz')
      have hF'H : HolderData U_tan (fun z' => tanInvDPhi₀ χ w₀ (tanG₀ χ hj hw₀ z')) m β (C_cmp * (4 * B_inv)) :=
        hCmp (convex_ball (0 : Transverse) r_tan) hMapU hGmH_max hInv_mH
      have hF'L : LittleTop χ.jets β →
          LittleData U_tan (fun z' => tanInvDPhi₀ χ w₀ (tanG₀ χ hj hw₀ z')) m β := fun hLχ =>
        littleData_comp m (convex_ball (0 : Transverse) r_tan) hMapU hβ₀ hβ₁
          hGmH_max hInv_mH (hGmL_max hLχ) (hInv_mL hLχ)
      refine ⟨⟨(4 / 3) * r_tan + C_cmp * (4 * B_inv), by positivity,
          holderData_ofFDeriv hContG (fun _ _ => rfl) hDerivG (by positivity) hBdG hF'H⟩,
        fun hLχ => littleData_ofFDeriv hContG (fun _ _ => rfl) hDerivG (hF'L hLχ)⟩

private lemma det2_smul_adj2 (M : Transverse →L[ℝ] Transverse) (c : ℝ) :
    det2 (c • adj2 M) = c ^ 2 * det2 M := by
  simp [det2, adj2, basis2]
  ring

private def tanA₀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch)
    (z' : Transverse) : ℝ :=
  tanPsi₀ χ w₀ (tanG₀ χ hj hw₀ z')

private lemma tanA₀_zero {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch) :
    tanA₀ χ hj hw₀ 0 = 0 := by
  dsimp only [tanA₀]
  rw [tanG₀_zero χ hj hw₀, tanPsi₀_zero]

private lemma tanA₀_fderiv_zero {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch) :
    fderiv ℝ (tanA₀ χ hj hw₀) 0 = 0 := by
  have hPsi0 : HasFDerivAt (tanPsi₀ χ w₀) (0 : Transverse →L[ℝ] ℝ) 0 := by
    have hW0 : w₀ + (0 : Transverse) ∈ ball (0 : Transverse) R := by simpa using hw₀.1
    have hDeriv := tanPsi₀_hasFDerivAt χ (by omega) hW0
    rw [add_zero] at hDeriv
    refine hDeriv.congr_fderiv ?_
    ext dh
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, toFlatPlaneCLM_apply, zero_apply]
    change ⟪basis3 2, tanR₀ χ w₀ (toFlatPlane dh (fderiv ℝ χ.a w₀ dh))⟫_ℝ = 0
    have hB : ∀ v : Cartesian, ⟪basis3 2, v⟫_ℝ = v 2 := fun v => by simp [basis3, PiLp.inner_apply]
    rw [hB]
    exact tanR₀_tangent_coord2 χ w₀ dh
  have hPsiG : HasFDerivAt (tanPsi₀ χ w₀) (0 : Transverse →L[ℝ] ℝ) (tanG₀ χ hj hw₀ 0) := by
    rw [tanG₀_zero χ hj hw₀]
    exact hPsi0
  have hG := tanG₀_hasFDerivAt χ hj hw₀
    (Metric.mem_ball_self (by have := tanRhoC_pos χ hw₀; positivity))
  have hComp : HasFDerivAt (tanA₀ χ hj hw₀)
      ((0 : Transverse →L[ℝ] ℝ).comp (tanInvDPhi₀ χ w₀ (tanG₀ χ hj hw₀ 0))) 0 :=
    hPsiG.comp 0 hG
  rw [hComp.fderiv]
  exact ContinuousLinearMap.zero_comp _

private def tanFDef {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (w₀ : Transverse) (y : Cartesian) : ℝ :=
  let z₀ := toFlatPlane w₀ (χ.a w₀)
  (z₀ + tanR₀ χ w₀ y) 2 - χ.a (horizontal (z₀ + tanR₀ χ w₀ y))

private lemma tanFDef_slope_lower {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) (hj : 2 ≤ j) {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch)
    {r_dom : ℝ} (hr₁ : 2 * r_dom ≤ tanDeltaBall χ w₀) (hr₂ : 2 * K * r_dom ≤ 1 / 2)
    {z' : Transverse} {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂)
    (hy₁ : ‖toFlatPlane z' t₁‖ < 2 * r_dom) (hy₂ : ‖toFlatPlane z' t₂‖ < 2 * r_dom) :
    (1 / 2 : ℝ) * (t₂ - t₁) ≤ tanFDef χ w₀ (toFlatPlane z' t₂) - tanFDef χ w₀ (toFlatPlane z' t₁) := by
  let z₀ := toFlatPlane w₀ (χ.a w₀)
  let c_nu := horizontal (tanNu₀ χ w₀)
  let rem : ℝ → ℝ := fun t =>
    χ.a (horizontal (z₀ + tanR₀ χ w₀ (toFlatPlane z' t))) - t * tanM₀ χ w₀ c_nu
  have hBall : ∀ t ∈ Set.Icc t₁ t₂, ‖toFlatPlane z' t‖ < 2 * r_dom := by
    intro t ht
    have hAbsT : |t| ≤ max |t₁| |t₂| := by
      rcases le_total 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0]
        exact ht.2.trans ((le_abs_self t₂).trans (le_max_right _ _))
      · rw [abs_of_nonpos ht0]
        exact (neg_le_neg ht.1).trans ((neg_le_abs t₁).trans (le_max_left _ _))
    have hSqLe : ‖toFlatPlane z' t‖ ^ 2 ≤ max (‖toFlatPlane z' t₁‖ ^ 2) (‖toFlatPlane z' t₂‖ ^ 2) := by
      have hNormSq (s : ℝ) : ‖toFlatPlane z' s‖ ^ 2 = z' 0 ^ 2 + z' 1 ^ 2 + s ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp [toFlatPlane]
      rw [hNormSq t, hNormSq t₁, hNormSq t₂]
      have htSq : t ^ 2 ≤ max (t₁ ^ 2) (t₂ ^ 2) := by
        rw [← sq_abs t, ← sq_abs t₁, ← sq_abs t₂]
        rcases le_max_iff.mp hAbsT with h | h
        · exact le_max_of_le_left ((sq_le_sq₀ (abs_nonneg t) (abs_nonneg t₁)).mpr h)
        · exact le_max_of_le_right ((sq_le_sq₀ (abs_nonneg t) (abs_nonneg t₂)).mpr h)
      rcases le_max_iff.mp htSq with h | h <;>
        [exact le_max_of_le_left (by linarith); exact le_max_of_le_right (by linarith)]
    have h2rPos : 0 ≤ 2 * r_dom := (norm_nonneg _).trans hy₁.le
    have hSqLt : ‖toFlatPlane z' t‖ ^ 2 < (2 * r_dom) ^ 2 := by
      rcases le_max_iff.mp hSqLe with h | h
      · exact h.trans_lt ((sq_lt_sq₀ (norm_nonneg _) h2rPos).mpr hy₁)
      · exact h.trans_lt ((sq_lt_sq₀ (norm_nonneg _) h2rPos).mpr hy₂)
    exact (sq_lt_sq₀ (norm_nonneg _) h2rPos).mp hSqLt
  have hDiffRem : ∀ t ∈ Set.Icc t₁ t₂,
      HasFDerivWithinAt rem
        ((fderiv ℝ χ.a (horizontal (z₀ + tanR₀ χ w₀ (toFlatPlane z' t))) c_nu - tanM₀ χ w₀ c_nu) •
          ContinuousLinearMap.id ℝ ℝ)
        (Set.Icc t₁ t₂) t := by
    intro t ht
    have hyBall := hBall t ht
    have hwMem : horizontal (z₀ + tanR₀ χ w₀ (toFlatPlane z' t)) ∈ ball (0 : Transverse) R := by
      have hEq : horizontal (z₀ + tanR₀ χ w₀ (toFlatPlane z' t)) =
          w₀ + horizontal (tanR₀ χ w₀ (toFlatPlane z' t)) := by
        ext i; fin_cases i <;> simp [z₀, toFlatPlane, horizontal]
      rw [hEq]
      refine tan_add_mem_ball χ ?_
      exact ((norm_horizontal_le _).trans_eq ((tanR₀ χ w₀).norm_map _)).trans_lt (hyBall.trans_le hr₁)
    have hDiffA : DifferentiableAt ℝ χ.a (horizontal (z₀ + tanR₀ χ w₀ (toFlatPlane z' t))) :=
      ((χ.jets.contDiffOn.of_le (by exact_mod_cast (by omega : 1 ≤ j))).differentiableOn
        one_ne_zero _ hwMem).differentiableAt (isOpen_ball.mem_nhds hwMem)
    let L_dir : ℝ →L[ℝ] Transverse := (ContinuousLinearMap.id ℝ ℝ).smulRight c_nu
    have hLine : HasFDerivAt (fun s : ℝ => horizontal (z₀ + tanR₀ χ w₀ (toFlatPlane z' s))) L_dir t := by
      have hAff : ∀ s : ℝ, horizontal (z₀ + tanR₀ χ w₀ (toFlatPlane z' s)) =
          horizontal (z₀ + tanR₀ χ w₀ (toFlatPlane z' 0)) + s • c_nu := by
        intro s
        have hV : toFlatPlane z' s = toFlatPlane z' 0 + s • basis3 2 := toFlatPlane_eq_add_smul z' s
        rw [hV, map_add (tanR₀ χ w₀), map_smul (tanR₀ χ w₀), tanR₀_basis2]
        ext i; fin_cases i <;> simp [horizontal, c_nu, PiLp.smul_apply, smul_eq_mul] <;> ring
      have hAffFn : (fun s : ℝ => horizontal (z₀ + tanR₀ χ w₀ (toFlatPlane z' s))) =
          fun s : ℝ => horizontal (z₀ + tanR₀ χ w₀ (toFlatPlane z' 0)) + L_dir s := by
        ext s i; rw [hAff s]; simp [L_dir]
      rw [hAffFn]
      exact ((hasFDerivAt_const (horizontal (z₀ + tanR₀ χ w₀ (toFlatPlane z' 0))) t).add
        L_dir.hasFDerivAt).congr_fderiv (zero_add L_dir)
    have hComp : HasFDerivAt (fun s : ℝ => χ.a (horizontal (z₀ + tanR₀ χ w₀ (toFlatPlane z' s))))
        ((fderiv ℝ χ.a (horizontal (z₀ + tanR₀ χ w₀ (toFlatPlane z' t)))).comp L_dir) t :=
      hDiffA.hasFDerivAt.comp t hLine
    have hLin : HasFDerivAt (fun s : ℝ => s * tanM₀ χ w₀ c_nu)
        ((tanM₀ χ w₀ c_nu) • ContinuousLinearMap.id ℝ ℝ) t :=
      ((hasFDerivAt_id t).const_smul (tanM₀ χ w₀ c_nu)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => mul_comm _ _)
    have hSub := (hComp.sub hLin).hasFDerivWithinAt (s := Set.Icc t₁ t₂)
    refine hSub.congr_fderiv ?_
    ext
    simp [L_dir]
  have hBdRem : ∀ t ∈ Set.Icc t₁ t₂,
      ‖((fderiv ℝ χ.a (horizontal (z₀ + tanR₀ χ w₀ (toFlatPlane z' t))) c_nu - tanM₀ χ w₀ c_nu) •
        ContinuousLinearMap.id ℝ ℝ)‖ ≤ 1 / 2 := by
    intro t ht
    have hyBall := hBall t ht
    have hEqW : horizontal (z₀ + tanR₀ χ w₀ (toFlatPlane z' t)) =
        w₀ + horizontal (tanR₀ χ w₀ (toFlatPlane z' t)) := by
      ext i; fin_cases i <;> simp [z₀, toFlatPlane, horizontal]
    have hwMem : horizontal (z₀ + tanR₀ χ w₀ (toFlatPlane z' t)) ∈ ball (0 : Transverse) R := by
      rw [hEqW]
      exact tan_add_mem_ball χ (((norm_horizontal_le _).trans_eq ((tanR₀ χ w₀).norm_map _)).trans_lt
        (hyBall.trans_le hr₁))
    have hLip := norm_fderiv_sub_le_of_holderBudget (convex_ball (0 : Transverse) R) hj
      χ.jets χ.budget hwMem hw₀.1
    have hDist : dist (horizontal (z₀ + tanR₀ χ w₀ (toFlatPlane z' t))) w₀ ≤ ‖toFlatPlane z' t‖ := by
      rw [hEqW]
      simpa [dist_eq_norm] using (norm_horizontal_le _).trans_eq ((tanR₀ χ w₀).norm_map _)
    have hcNu : ‖c_nu‖ ≤ 1 := (norm_horizontal_le _).trans_eq (tanNu₀_unit χ w₀)
    have hScal : |fderiv ℝ χ.a (horizontal (z₀ + tanR₀ χ w₀ (toFlatPlane z' t))) c_nu - tanM₀ χ w₀ c_nu| ≤
        1 / 2 := by
      have h1 : |(fderiv ℝ χ.a (horizontal (z₀ + tanR₀ χ w₀ (toFlatPlane z' t))) - tanM₀ χ w₀) c_nu| ≤
          ‖fderiv ℝ χ.a (horizontal (z₀ + tanR₀ χ w₀ (toFlatPlane z' t))) - tanM₀ χ w₀‖ * ‖c_nu‖ :=
        (fderiv ℝ χ.a (horizontal (z₀ + tanR₀ χ w₀ (toFlatPlane z' t))) - tanM₀ χ w₀).le_opNorm c_nu
      have hK := holderBudget_nonneg χ.budget
      have h2r0 : 0 ≤ 2 * r_dom := (norm_nonneg _).trans hy₁.le
      calc
        |fderiv ℝ χ.a (horizontal (z₀ + tanR₀ χ w₀ (toFlatPlane z' t))) c_nu - tanM₀ χ w₀ c_nu|
          ≤ K * dist (horizontal (z₀ + tanR₀ χ w₀ (toFlatPlane z' t))) w₀ * ‖c_nu‖ :=
            h1.trans (mul_le_mul_of_nonneg_right hLip (norm_nonneg c_nu))
        _ ≤ K * (2 * r_dom) * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hDist.trans hyBall.le) hK) hcNu
              (norm_nonneg c_nu) (by positivity)
        _ = 2 * K * r_dom := by ring
        _ ≤ 1 / 2 := hr₂
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
    exact hScal
  have hRemMVT : |rem t₂ - rem t₁| ≤ (1 / 2 : ℝ) * (t₂ - t₁) := by
    have hM := (convex_Icc t₁ t₂).norm_image_sub_le_of_norm_hasFDerivWithin_le hDiffRem hBdRem
      (Set.left_mem_Icc.mpr ht₁₂) (Set.right_mem_Icc.mpr ht₁₂)
    simpa [Real.norm_eq_abs, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₁₂)] using hM
  have hDecomp (t : ℝ) : tanFDef χ w₀ (toFlatPlane z' t) =
      (z₀ + tanR₀ χ w₀ (toFlatPlane z' 0)) 2 + t * Real.sqrt (1 + ‖tanM₀ χ w₀‖ ^ 2) - rem t := by
    have hV : toFlatPlane z' t = toFlatPlane z' 0 + t • basis3 2 := toFlatPlane_eq_add_smul z' t
    dsimp only [tanFDef, rem]
    have hSlope := tanNu₀_slope χ w₀
    have hCoord : (z₀ + tanR₀ χ w₀ (toFlatPlane z' t)) 2 =
        (z₀ + tanR₀ χ w₀ (toFlatPlane z' 0)) 2 + t * (tanNu₀ χ w₀) 2 := by
      rw [hV, map_add (tanR₀ χ w₀), map_smul (tanR₀ χ w₀), tanR₀_basis2]
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hCoord, ← hSlope]
    ring
  rw [hDecomp t₂, hDecomp t₁]
  have hSqrtGe : 1 ≤ Real.sqrt (1 + ‖tanM₀ χ w₀‖ ^ 2) := by
    have : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    conv_lhs => rw [this]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖tanM₀ χ w₀‖])
  have hRemLe : rem t₂ - rem t₁ ≤ (1 / 2 : ℝ) * (t₂ - t₁) := (le_abs_self _).trans hRemMVT
  nlinarith

/-- Construct a rotated tangent-plane `TangentGraph` around any boundary patch point
`p₀ = χ.graphPoint w₀`. -/
noncomputable def TangentGraph.ofBoundaryChart {U : Set Cartesian} {c : Cartesian} {R : ℝ}
    {j : ℕ} {β K : ℝ} (χ : BoundaryChart U c R j β K) (_hR : 0 < R) (hj : 2 ≤ j)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {w₀ : Transverse} (hw₀ : w₀ ∈ χ.wallPatch) :
    TangentGraph χ w₀ := by
  let ρ := tanRhoC χ w₀
  let r_tan := ρ / 3
  let r_g := (2 / 3 : ℝ) * ρ
  have hρ := tanRhoC_pos χ hw₀
  have hr_tan : 0 < r_tan := by dsimp only [r_tan]; positivity
  have hrg : 0 < r_g := by dsimp only [r_g]; positivity
  have hGData := tanG₀_data χ hj hβ₀ hβ₁ hw₀ j (le_refl j)
  let B_g := Classical.choose hGData.1
  have hBgSpec := Classical.choose_spec hGData.1
  have hBg0 : 0 ≤ B_g := hBgSpec.1
  have hGH : HolderData (ball (0 : Transverse) r_tan) (tanG₀ χ hj hw₀) j β B_g := hBgSpec.2
  have hGL := hGData.2
  have hPP := tanPhiPsi_data χ hj hβ₀ hβ₁ hw₀
  let B_psi := Classical.choose hPP.2.2.1
  have hBpsiSpec := Classical.choose_spec hPP.2.2.1
  have hBpsi0 : 0 ≤ B_psi := hBpsiSpec.1
  have hPsiH : HolderData (ball (0 : Transverse) r_g) (tanPsi₀ χ w₀) j β B_psi := hBpsiSpec.2
  have hPsiL := hPP.2.2.2
  have hMax : max 1 j = j := max_eq_right (by omega)
  have hGH_max : HolderData (ball (0 : Transverse) r_tan) (tanG₀ χ hj hw₀) (max 1 j) β B_g := by
    rwa [hMax]
  have hGL_max : LittleTop χ.jets β →
      LittleData (ball (0 : Transverse) r_tan) (tanG₀ χ hj hw₀) (max 1 j) β := by
    simpa [hMax] using hGL
  have hMapsU : MapsTo (tanG₀ χ hj hw₀) (ball (0 : Transverse) r_tan) (ball (0 : Transverse) r_g) := by
    intro z' hz'
    have hzC : z' ∈ closedBall (0 : Transverse) (ρ / 2) := by
      have hzN : ‖z'‖ < r_tan := by simpa [r_tan, Metric.mem_ball, dist_zero_right] using hz'
      rw [mem_closedBall, dist_zero_right]
      dsimp only [r_tan] at hzN
      linarith
    have hNorm := (tanG₀_norm_le χ hj hw₀ hzC).trans_lt
      (mul_lt_mul_of_pos_left (by simpa [r_tan, Metric.mem_ball, dist_zero_right] using hz' : ‖z'‖ < r_tan)
        (by norm_num))
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [r_tan, r_g] at hNorm ⊢
    linarith
  have hCmpAll := holderData_comp (E := Transverse) (V := Transverse) j β B_g hβ₀ hβ₁.le hBg0
  let C_cmp := Classical.choose hCmpAll
  have hCmpSpec := Classical.choose_spec hCmpAll
  have hCcmp0 : 0 ≤ C_cmp := hCmpSpec.1
  let K_tan := C_cmp * B_psi
  have hKtan0 : 0 ≤ K_tan := mul_nonneg hCcmp0 hBpsi0
  have hAH : HolderData (ball (0 : Transverse) r_tan) (tanA₀ χ hj hw₀) j β K_tan :=
    hCmpSpec.2 (convex_ball (0 : Transverse) r_tan) hMapsU hGH_max hPsiH
  have hAL : LittleTop χ.jets β →
      LittleData (ball (0 : Transverse) r_tan) (tanA₀ χ hj hw₀) j β := fun hLχ =>
    littleData_comp j (convex_ball (0 : Transverse) r_tan) hMapsU hβ₀ hβ₁ hGH_max hPsiH
      (hGL_max hLχ) (hPsiL hLχ)
  let J_a := Classical.choose hAH
  have hBudget_a : HolderBudget J_a β K_tan := Classical.choose_spec hAH
  have hLittle_a : LittleTop χ.jets β → LittleTop J_a β := fun hLχ => by
    let hL := hAL hLχ
    exact littleTop_congr (Classical.choose hL) J_a (fun _ _ => rfl) (Classical.choose_spec hL)
  have hK : 0 ≤ K := holderBudget_nonneg χ.budget
  have hδ := tanDeltaBall_pos χ hw₀
  let r_dom := min (r_tan / 2) (min (tanDeltaBall χ w₀ / 4)
    (min (1 / (4 * (K + 1))) (1 / (2 * (K_tan + 1)))))
  have hr_dom : 0 < r_dom :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hr_dom_tan : r_dom ≤ r_tan := (min_le_left _ _).trans (by linarith)
  have hr_dom_delta : 2 * r_dom ≤ tanDeltaBall χ w₀ := by
    have : r_dom ≤ tanDeltaBall χ w₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hr_dom_K : 2 * K * r_dom ≤ 1 / 2 := by
    have h1 : r_dom ≤ 1 / (4 * (K + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    calc
      2 * K * r_dom ≤ 2 * K * (1 / (4 * (K + 1))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (K / (K + 1)) * (1 / 2) := by field_simp; ring
      _ ≤ 1 * (1 / 2) := mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) (by norm_num)
      _ = 1 / 2 := one_mul _
  have hr_dom_Ktan : K_tan * r_dom ≤ 1 / 2 := by
    have h1 : r_dom ≤ 1 / (2 * (K_tan + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc
      K_tan * r_dom ≤ K_tan * (1 / (2 * (K_tan + 1))) := mul_le_mul_of_nonneg_left h1 hKtan0
      _ = (K_tan / (K_tan + 1)) * (1 / 2) := by field_simp
      _ ≤ 1 * (1 / 2) := mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) (by norm_num)
      _ = 1 / 2 := one_mul _
  have ha_lip_bound : ∀ z' ∈ ball (0 : Transverse) r_dom, |tanA₀ χ hj hw₀ z'| ≤ (1 / 2 : ℝ) * ‖z'‖ := by
    intro z' hz'
    have hDiffOn : ∀ u ∈ ball (0 : Transverse) r_dom,
        HasFDerivWithinAt (tanA₀ χ hj hw₀) (fderiv ℝ (tanA₀ χ hj hw₀) u) (ball (0 : Transverse) r_dom) u := by
      intro u hu
      have huTan := Metric.ball_subset_ball hr_dom_tan hu
      have hDiff : DifferentiableAt ℝ (tanA₀ χ hj hw₀) u :=
        ((J_a.contDiffOn.of_le (by exact_mod_cast (by omega : 1 ≤ j))).differentiableOn
          one_ne_zero u huTan).differentiableAt (isOpen_ball.mem_nhds huTan)
      exact hDiff.hasFDerivAt.hasFDerivWithinAt
    have hFderBd : ∀ u ∈ ball (0 : Transverse) r_dom, ‖fderiv ℝ (tanA₀ χ hj hw₀) u‖ ≤ 1 / 2 := by
      intro u hu
      have huTan := Metric.ball_subset_ball hr_dom_tan hu
      have h0Tan : (0 : Transverse) ∈ ball (0 : Transverse) r_tan := Metric.mem_ball_self hr_tan
      have hLip := norm_fderiv_sub_le_of_holderBudget (convex_ball (0 : Transverse) r_tan) hj
        J_a hBudget_a huTan h0Tan
      rw [tanA₀_fderiv_zero χ hj hw₀, sub_zero, dist_zero_right] at hLip
      have huN : ‖u‖ < r_dom := by simpa [Metric.mem_ball, dist_zero_right] using hu
      exact hLip.trans ((mul_le_mul_of_nonneg_left huN.le hKtan0).trans hr_dom_Ktan)
    have hMVT := (convex_ball (0 : Transverse) r_dom).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hDiffOn hFderBd (Metric.mem_ball_self hr_dom) hz'
    simpa [tanA₀_zero χ hj hw₀, sub_zero, Real.norm_eq_abs, dist_zero_right] using hMVT
  have ha_flat_ball : ∀ z' ∈ ball (0 : Transverse) r_dom,
      ‖toFlatPlane z' (tanA₀ χ hj hw₀ z')‖ < 2 * r_dom := by
    intro z' hz'
    have hzN : ‖z'‖ < r_dom := by simpa [Metric.mem_ball, dist_zero_right] using hz'
    have haN := ha_lip_bound z' hz'
    have hSq : ‖toFlatPlane z' (tanA₀ χ hj hw₀ z')‖ ^ 2 ≤ (5 / 4 : ℝ) * ‖z'‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have hz2 : ‖z'‖ ^ 2 = z' 0 ^ 2 + z' 1 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have ha2 : tanA₀ χ hj hw₀ z' ^ 2 ≤ (1 / 4 : ℝ) * ‖z'‖ ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (tanA₀ χ hj hw₀ z'), norm_nonneg z']
      simp [toFlatPlane]
      linarith
    have hSqLt : ‖toFlatPlane z' (tanA₀ χ hj hw₀ z')‖ ^ 2 < (2 * r_dom) ^ 2 := by
      have hzSq : ‖z'‖ ^ 2 < r_dom ^ 2 := (sq_lt_sq₀ (norm_nonneg z') hr_dom.le).mpr hzN
      nlinarith [sq_nonneg r_dom]
    exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hSqLt
  let p₀ := χ.graphPoint w₀
  let e_rot := χ.e.trans (tanR₀ χ w₀)
  have he_inv : ∀ y : Cartesian, e_rot.symm y = χ.e.symm (tanR₀ χ w₀ y) := fun _ => rfl
  have hGraphZ₀ : χ.e (p₀ - c) = toFlatPlane w₀ (χ.a w₀) := by
    dsimp only [p₀, BoundaryChart.graphPoint]
    rw [add_sub_cancel_left, χ.e.apply_symm_apply]
    ext i; fin_cases i <;> rfl
  have hR_idem : ∀ v : Cartesian, tanR₀ χ w₀ (tanR₀ χ w₀ v) = v := fun v => by
    conv_lhs => rw [← tanR₀_symm_eq χ w₀]
    exact (tanR₀ χ w₀).apply_symm_apply v
  have hFDef_rel : ∀ x : Cartesian,
      tanFDef χ w₀ (e_rot (x - p₀)) = (χ.e (x - c)) 2 - χ.a (horizontal (χ.e (x - c))) := by
    intro x
    dsimp only [tanFDef]
    have hSum : toFlatPlane w₀ (χ.a w₀) + tanR₀ χ w₀ (e_rot (x - p₀)) = χ.e (x - c) := by
      dsimp only [e_rot]
      rw [LinearIsometryEquiv.trans_apply, hR_idem, ← hGraphZ₀, ← map_add χ.e, sub_add_sub_cancel']
    rw [hSum]
  have hFDef_graph : ∀ z' ∈ ball (0 : Transverse) r_tan,
      tanFDef χ w₀ (toFlatPlane z' (tanA₀ χ hj hw₀ z')) = 0 ∧
      χ.graphPoint (w₀ + tanG₀ χ hj hw₀ z') = p₀ + e_rot.symm (toFlatPlane z' (tanA₀ χ hj hw₀ z')) := by
    intro z' hz'
    have hzHalf : z' ∈ closedBall (0 : Transverse) (ρ / 2) := by
      have hzN : ‖z'‖ < r_tan := by simpa [r_tan, Metric.mem_ball, dist_zero_right] using hz'
      rw [mem_closedBall, dist_zero_right]
      dsimp only [r_tan] at hzN
      linarith
    have hPhi := tanG₀_phi_eq χ hj hw₀ hzHalf
    have hVecRot : tanR₀ χ w₀ (toFlatPlane (tanG₀ χ hj hw₀ z') (χ.a (w₀ + tanG₀ χ hj hw₀ z') - χ.a w₀)) =
        toFlatPlane z' (tanA₀ χ hj hw₀ z') := by
      conv_lhs =>
        rw [eq_toFlatPlane_horizontal
          (tanR₀ χ w₀ (toFlatPlane (tanG₀ χ hj hw₀ z') (χ.a (w₀ + tanG₀ χ hj hw₀ z') - χ.a w₀)))]
      change toFlatPlane (tanPhi₀ χ w₀ (tanG₀ χ hj hw₀ z')) (tanA₀ χ hj hw₀ z') =
        toFlatPlane z' (tanA₀ χ hj hw₀ z')
      rw [hPhi]
    have hVecSymm : tanR₀ χ w₀ (toFlatPlane z' (tanA₀ χ hj hw₀ z')) =
        toFlatPlane (tanG₀ χ hj hw₀ z') (χ.a (w₀ + tanG₀ χ hj hw₀ z') - χ.a w₀) := by
      rw [← hVecRot, hR_idem]
    have hSum : toFlatPlane w₀ (χ.a w₀) + tanR₀ χ w₀ (toFlatPlane z' (tanA₀ χ hj hw₀ z')) =
        toFlatPlane (w₀ + tanG₀ χ hj hw₀ z') (χ.a (w₀ + tanG₀ χ hj hw₀ z')) := by
      rw [hVecSymm]
      ext i; fin_cases i <;> simp [toFlatPlane]
    refine ⟨?_, ?_⟩
    · dsimp only [tanFDef]
      rw [hSum]
      have hHor : horizontal (toFlatPlane (w₀ + tanG₀ χ hj hw₀ z') (χ.a (w₀ + tanG₀ χ hj hw₀ z'))) =
          w₀ + tanG₀ χ hj hw₀ z' := by ext i; fin_cases i <;> rfl
      rw [hHor]
      simp [toFlatPlane]
    · dsimp only [BoundaryChart.graphPoint]
      rw [he_inv]
      have hSub : toFlatPlane (w₀ + tanG₀ χ hj hw₀ z') (χ.a (w₀ + tanG₀ χ hj hw₀ z')) =
          !₂[(w₀ + tanG₀ χ hj hw₀ z') 0, (w₀ + tanG₀ χ hj hw₀ z') 1, χ.a (w₀ + tanG₀ χ hj hw₀ z')] := by
        ext i; fin_cases i <;> rfl
      rw [← hSub, ← hSum, map_add χ.e.symm, ← hGraphZ₀, χ.e.symm_apply_apply]
      abel
  refine
    { p₀ := p₀
      p₀_eq := rfl
      e_rot := e_rot
      a_tan := tanA₀ χ hj hw₀
      r_tan := r_tan
      r_tan_pos := hr_tan
      K_tan := K_tan
      K_tan_nonneg := hKtan0
      r_dom := r_dom
      r_dom_pos := hr_dom
      r_dom_le_tan := hr_dom_tan
      jets := J_a
      budget := hBudget_a
      little_of := hLittle_a
      a_zero := tanA₀_zero χ hj hw₀
      fderiv_zero := tanA₀_fderiv_zero χ hj hw₀
      dom_ball_sub := fun x hx => by
        have hxD : ‖x - p₀‖ < r_dom := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        have hP0C : ‖p₀ - c‖ < R := by simpa [p₀, Metric.mem_ball, dist_eq_norm] using hw₀.2
        have hxDelta : 2 * r_dom ≤ R - ‖p₀ - c‖ := hr_dom_delta.trans (min_le_right _ _)
        rw [Metric.mem_ball, dist_eq_norm]
        calc
          ‖x - c‖ = ‖(x - p₀) + (p₀ - c)‖ := by congr 1; abel
          _ ≤ ‖x - p₀‖ + ‖p₀ - c‖ := norm_add_le _ _
          _ < R := by linarith
      domain_eq := fun x hx => by
        have hxC : x ∈ ball c R := by
          have hxD : ‖x - p₀‖ < r_dom := by simpa [Metric.mem_ball, dist_eq_norm] using hx
          have hP0C : ‖p₀ - c‖ < R := by simpa [p₀, Metric.mem_ball, dist_eq_norm] using hw₀.2
          have hxDelta : 2 * r_dom ≤ R - ‖p₀ - c‖ := hr_dom_delta.trans (min_le_right _ _)
          rw [Metric.mem_ball, dist_eq_norm]
          calc
            ‖x - c‖ = ‖(x - p₀) + (p₀ - c)‖ := by congr 1; abel
            _ ≤ ‖x - p₀‖ + ‖p₀ - c‖ := norm_add_le _ _
            _ < R := by linarith
        have hDomEquiv : x ∈ U ↔ χ.a (horizontal (χ.e (x - c))) < (χ.e (x - c)) 2 := by
          have hMem : x ∈ U ∩ ball c R ↔ x ∈ U := ⟨fun h => h.1, fun h => ⟨h, hxC⟩⟩
          rw [← hMem, χ.domain]
          exact ⟨fun h => h.2, fun h => ⟨hxC, h⟩⟩
        rw [hDomEquiv, ← sub_pos, ← hFDef_rel x]
        let y := e_rot (x - p₀)
        let z' := horizontal y
        have hyNorm : ‖y‖ < r_dom := by
          dsimp only [y]; rw [e_rot.norm_map]; simpa [Metric.mem_ball, dist_eq_norm] using hx
        have hzBall : z' ∈ ball (0 : Transverse) r_dom := by
          rw [Metric.mem_ball, dist_zero_right]
          exact (norm_horizontal_le y).trans_lt hyNorm
        have hY_eq : y = toFlatPlane z' (y 2) := eq_toFlatPlane_horizontal y
        have hY_ball : ‖toFlatPlane z' (y 2)‖ < 2 * r_dom := by rw [← hY_eq]; linarith
        have hA_ball : ‖toFlatPlane z' (tanA₀ χ hj hw₀ z')‖ < 2 * r_dom := ha_flat_ball z' hzBall
        have hZero := (hFDef_graph z' (Metric.ball_subset_ball hr_dom_tan hzBall)).1
        change 0 < tanFDef χ w₀ y ↔ tanA₀ χ hj hw₀ z' < y 2
        conv_lhs => rw [hY_eq]
        constructor
        · intro hPos
          by_contra hLe
          have hSlope := tanFDef_slope_lower χ hj hw₀ hr_dom_delta hr_dom_K
            (not_lt.mp hLe) hY_ball hA_ball
          rw [hZero] at hSlope
          linarith
        · intro hLt
          have hSlope := tanFDef_slope_lower χ hj hw₀ hr_dom_delta hr_dom_K
            hLt.le hA_ball hY_ball
          rw [hZero] at hSlope
          linarith
      wallMap := fun z' => w₀ + tanG₀ χ hj hw₀ z'
      wall_contDiffOn := by
        have hG_cd : ContDiffOn ℝ j (tanG₀ χ hj hw₀) (ball (0 : Transverse) r_tan) :=
          (Classical.choose hGH).contDiffOn
        exact contDiffOn_const.add hG_cd
      wall_holder :=
        ⟨‖w₀‖ + B_g, by positivity,
          holderData_add (holderData_const isOpen_ball w₀ j) hGH⟩
      wall_little := fun hLχ =>
        littleData_add (littleData_const isOpen_ball w₀ j) (hGL hLχ)
      wall_maps_patch := fun z' hz' hxDom => by
        have hzC : z' ∈ closedBall (0 : Transverse) (ρ / 2) := by
          have hzN : ‖z'‖ < r_tan := by simpa [r_tan, Metric.mem_ball, dist_zero_right] using hz'
          rw [mem_closedBall, dist_zero_right]; dsimp only [r_tan] at hzN; linarith
        have hgN := (tanG₀_norm_le χ hj hw₀ hzC).trans_lt (mul_lt_mul_of_pos_left
          (by simpa [r_tan, Metric.mem_ball, dist_zero_right] using hz' : ‖z'‖ < r_tan) (by norm_num))
        have hgDelta : ‖tanG₀ χ hj hw₀ z'‖ < tanDeltaBall χ w₀ :=
          hgN.trans (lt_of_lt_of_le (by dsimp only [r_tan]; linarith) (tanRhoC_lt_delta χ hw₀).le)
        refine ⟨tan_add_mem_ball χ hgDelta, ?_⟩
        have hxD : ‖χ.graphPoint (w₀ + tanG₀ χ hj hw₀ z') - p₀‖ < r_dom := by
          simpa [Metric.mem_ball, dist_eq_norm] using hxDom
        have hP0C : ‖p₀ - c‖ < R := by simpa [p₀, Metric.mem_ball, dist_eq_norm] using hw₀.2
        have hxDelta : 2 * r_dom ≤ R - ‖p₀ - c‖ := hr_dom_delta.trans (min_le_right _ _)
        rw [Metric.mem_ball, dist_eq_norm]
        calc
          ‖χ.graphPoint (w₀ + tanG₀ χ hj hw₀ z') - c‖
            = ‖(χ.graphPoint (w₀ + tanG₀ χ hj hw₀ z') - p₀) + (p₀ - c)‖ := by congr 1; abel
          _ ≤ ‖χ.graphPoint (w₀ + tanG₀ χ hj hw₀ z') - p₀‖ + ‖p₀ - c‖ := norm_add_le _ _
          _ < R := by linarith
      wall_graph_eq := fun z' hz' => (hFDef_graph z' hz').2
      wall_injOn := fun z₁ hz₁ z₂ hz₂ hEq => by
        dsimp only at hEq
        have hG1 := (hFDef_graph z₁ hz₁).2
        have hG2 := (hFDef_graph z₂ hz₂).2
        rw [hEq] at hG1
        have h2 : e_rot.symm (toFlatPlane z₁ (tanA₀ χ hj hw₀ z₁)) =
            e_rot.symm (toFlatPlane z₂ (tanA₀ χ hj hw₀ z₂)) :=
          add_left_cancel (hG1.symm.trans hG2)
        have h3 := e_rot.symm.injective h2
        have hHor := congrArg horizontal h3
        have hHorEq (z : Transverse) (t : ℝ) : horizontal (toFlatPlane z t) = z := by
          ext i; fin_cases i <;> rfl
        rw [hHorEq, hHorEq] at hHor
        exact hHor
      wall_preimage_ball := fun w _hwPatch hwDom => by
        let x := χ.graphPoint w
        let y := e_rot (x - p₀)
        let z' := horizontal y
        have hyNorm : ‖y‖ < r_dom := by
          dsimp only [y]; rw [e_rot.norm_map]; simpa [x, Metric.mem_ball, dist_eq_norm] using hwDom
        have hzBall : z' ∈ ball (0 : Transverse) r_dom := by
          rw [Metric.mem_ball, dist_zero_right]
          exact (norm_horizontal_le y).trans_lt hyNorm
        have hF0 : tanFDef χ w₀ y = 0 := by
          rw [hFDef_rel x]
          have hSub : χ.e (x - c) = toFlatPlane w (χ.a w) := by
            dsimp only [x, BoundaryChart.graphPoint]
            rw [add_sub_cancel_left, χ.e.apply_symm_apply]
            ext i; fin_cases i <;> rfl
          rw [hSub]
          have hHor : horizontal (toFlatPlane w (χ.a w)) = w := by ext i; fin_cases i <;> rfl
          rw [hHor]
          simp [toFlatPlane]
        have hY_eq : y = toFlatPlane z' (y 2) := eq_toFlatPlane_horizontal y
        have hY_ball : ‖toFlatPlane z' (y 2)‖ < 2 * r_dom := by rw [← hY_eq]; linarith
        have hA_ball : ‖toFlatPlane z' (tanA₀ χ hj hw₀ z')‖ < 2 * r_dom := ha_flat_ball z' hzBall
        have hZero := (hFDef_graph z' (Metric.ball_subset_ball hr_dom_tan hzBall)).1
        have hCoord2 : y 2 = tanA₀ χ hj hw₀ z' := by
          rcases lt_trichotomy (y 2) (tanA₀ χ hj hw₀ z') with hLt | hEq | hGt
          · have hSl := tanFDef_slope_lower χ hj hw₀ hr_dom_delta hr_dom_K hLt.le hY_ball hA_ball
            rw [← hY_eq, hF0, hZero] at hSl
            linarith
          · exact hEq
          · have hSl := tanFDef_slope_lower χ hj hw₀ hr_dom_delta hr_dom_K hGt.le hA_ball hY_ball
            rw [← hY_eq, hF0, hZero] at hSl
            linarith
        have hEx : χ.e (x - c) = toFlatPlane w (χ.a w) := by
          dsimp only [x, BoundaryChart.graphPoint]
          rw [add_sub_cancel_left, χ.e.apply_symm_apply]
          ext i; fin_cases i <;> rfl
        have hSubEq : toFlatPlane (w - w₀) (χ.a (w₀ + (w - w₀)) - χ.a w₀) =
            χ.e (x - c) - χ.e (p₀ - c) := by
          rw [hEx, hGraphZ₀, add_sub_cancel]
          ext i; fin_cases i <;> simp [toFlatPlane]
        have hR_rel : tanR₀ χ w₀ (toFlatPlane (w - w₀) (χ.a (w₀ + (w - w₀)) - χ.a w₀)) = y := by
          dsimp only [y, e_rot]
          rw [hSubEq, LinearIsometryEquiv.trans_apply, ← map_sub χ.e, sub_sub_sub_cancel_right]
        have hPhiW : tanPhi₀ χ w₀ (w - w₀) = z' := by
          dsimp only [tanPhi₀]
          rw [hR_rel]
        have hwDiff : w - w₀ ∈ closedBall (0 : Transverse) ρ := by
          have hNormY : ‖toFlatPlane (w - w₀) (χ.a (w₀ + (w - w₀)) - χ.a w₀)‖ = ‖y‖ := by
            rw [hSubEq, ← map_sub χ.e, sub_sub_sub_cancel_right, χ.e.norm_map]
            dsimp only [y]; rw [e_rot.norm_map]
          have hwNorm : ‖w - w₀‖ ≤ ‖y‖ := by
            have hSq : ‖w - w₀‖ ^ 2 ≤ ‖toFlatPlane (w - w₀) (χ.a (w₀ + (w - w₀)) - χ.a w₀)‖ ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
              simp [toFlatPlane]; nlinarith [sq_nonneg (χ.a (w₀ + (w - w₀)) - χ.a w₀)]
            exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq).trans_eq hNormY
          rw [mem_closedBall, dist_zero_right]
          have hDomRho : r_dom ≤ ρ := hr_dom_tan.trans (by dsimp only [r_tan]; linarith)
          linarith
        have hzClosed : z' ∈ closedBall (0 : Transverse) (ρ / 2) := by
          have hzN : ‖z'‖ < r_dom := by simpa [Metric.mem_ball, dist_zero_right] using hzBall
          rw [mem_closedBall, dist_zero_right]
          have : r_dom ≤ ρ / 2 := hr_dom_tan.trans (by dsimp only [r_tan]; linarith)
          linarith
        have hUniq := tanG₀_fixed_unique χ hj hw₀ hzClosed hwDiff hPhiW
        refine ⟨z', hzBall, ?_⟩
        rw [← hUniq]
        abel
      wall_area := fun z' hz' => by
        have hzHalf : z' ∈ ball (0 : Transverse) (ρ / 2) := by
          have hzN : ‖z'‖ < r_tan := by simpa [r_tan, Metric.mem_ball, dist_zero_right] using hz'
          rw [Metric.mem_ball, dist_zero_right]; dsimp only [r_tan] at hzN; linarith
        have hzClosed : z' ∈ closedBall (0 : Transverse) (ρ / 2) := ball_subset_closedBall hzHalf
        have hgClosed := tanG₀_mem_closedBall χ hj hw₀ hzClosed
        have hGDer := tanG₀_hasFDerivAt χ hj hw₀ hzHalf
        have hWallDer : HasFDerivAt (fun u => w₀ + tanG₀ χ hj hw₀ u)
            (tanInvDPhi₀ χ w₀ (tanG₀ χ hj hw₀ z')) z' :=
          ((hasFDerivAt_const w₀ z').add hGDer).congr_fderiv (zero_add _)
        have hWallEq : fderiv ℝ (fun u => w₀ + tanG₀ χ hj hw₀ u) z' =
            tanInvDPhi₀ χ w₀ (tanG₀ χ hj hw₀ z') := hWallDer.fderiv
        have hgBall : w₀ + tanG₀ χ hj hw₀ z' ∈ ball (0 : Transverse) R := by
          have hgN : ‖tanG₀ χ hj hw₀ z'‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hgClosed
          exact tan_add_mem_ball χ (hgN.trans_lt (tanRhoC_lt_delta χ hw₀))
        have hPsiDer := tanPsi₀_hasFDerivAt χ (by omega) hgBall
        have hADer : HasFDerivAt (tanA₀ χ hj hw₀)
            ((fderiv ℝ (tanPsi₀ χ w₀) (tanG₀ χ hj hw₀ z')).comp
              (tanInvDPhi₀ χ w₀ (tanG₀ χ hj hw₀ z'))) z' := by
          rw [hPsiDer.fderiv]
          exact hPsiDer.comp z' hGDer
        let M := tanDPhi₀ χ w₀ (tanG₀ χ hj hw₀ z')
        have hDetMNe : det2 M ≠ 0 := by
          intro h0
          have hAbs := tanDPhi₀_abs_det_ge χ hj hw₀ hgClosed
          rw [h0, abs_zero] at hAbs
          linarith
        have hMInv : ∀ v : Transverse, tanInvDPhi₀ χ w₀ (tanG₀ χ hj hw₀ z') (M v) = v :=
          tanInv_comp_DPhi₀ χ hj hw₀ hgClosed
        have hConj : ∀ dh : Transverse,
            tanR₀ χ w₀ (toFlatPlane dh (fderiv ℝ χ.a (w₀ + tanG₀ χ hj hw₀ z') dh)) =
              toFlatPlane (M dh) (fderiv ℝ (tanA₀ χ hj hw₀) z' (M dh)) := by
          intro dh
          have hA_val : fderiv ℝ (tanA₀ χ hj hw₀) z' (M dh) =
              fderiv ℝ (tanPsi₀ χ w₀) (tanG₀ χ hj hw₀ z') dh := by
            rw [hADer.fderiv, ContinuousLinearMap.comp_apply, hMInv]
          rw [hA_val, hPsiDer.fderiv]
          have hCoord2 : ((innerSL ℝ (basis3 2)).comp
              ((tanR₀ χ w₀).toContinuousLinearEquiv.toContinuousLinearMap.comp
                (toFlatPlaneCLM.comp ((ContinuousLinearMap.id ℝ Transverse).prod
                  (fderiv ℝ χ.a (w₀ + tanG₀ χ hj hw₀ z')))))) dh =
              (tanR₀ χ w₀ (toFlatPlane dh (fderiv ℝ χ.a (w₀ + tanG₀ χ hj hw₀ z') dh))) 2 := by
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
              ContinuousLinearMap.id_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
              ContinuousLinearEquiv.coe_coe, toFlatPlaneCLM_apply]
            change ⟪basis3 2, _⟫_ℝ = _
            simp [basis3, PiLp.inner_apply]
          rw [hCoord2]
          exact eq_toFlatPlane_horizontal _
        have hSurf := surface_area_jacobian_identity (tanR₀ χ w₀)
          (fderiv ℝ χ.a (w₀ + tanG₀ χ hj hw₀ z')) (fderiv ℝ (tanA₀ χ hj hw₀) z') M hConj hDetMNe
        have hDetEq : |det2 (fderiv ℝ (fun u => w₀ + tanG₀ χ hj hw₀ u) z')| = |det2 M|⁻¹ := by
          rw [hWallEq]
          dsimp only [tanInvDPhi₀, M]
          rw [det2_smul_adj2]
          have : (det2 M)⁻¹ ^ 2 * det2 M = (det2 M)⁻¹ := by field_simp [hDetMNe]
          rw [this, abs_inv]
        dsimp only [BoundaryChart.areaDensity]
        rw [hDetEq]
        exact hSurf }

end TangentConstruction

end TangentRotation

/-! ## Section 5: Scaled flattening diffeomorphism and perturbation bounds -/

section ScaledFlattening

/-- Continuous linear map wrapping `ContinuousLinearMap.adjoint : Tensor →L[ℝ] Tensor`. -/
def adjointCLM : Tensor →L[ℝ] Tensor :=
  LinearMap.mkContinuous
    { toFun := ContinuousLinearMap.adjoint
      map_add' := fun A B => map_add ContinuousLinearMap.adjoint A B
      map_smul' := fun c A => by
        change ContinuousLinearMap.adjoint (c • A) = c • ContinuousLinearMap.adjoint A
        simp }
    1
    (fun A => by
      change ‖ContinuousLinearMap.adjoint A‖ ≤ 1 * ‖A‖
      rw [one_mul, LinearIsometryEquiv.norm_map])

@[simp] lemma adjointCLM_apply (A : Tensor) : adjointCLM A = ContinuousLinearMap.adjoint A := rfl

lemma norm_adjointCLM_le : ‖adjointCLM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Any linear isometry equivalence on `Cartesian` has determinant `±1`. -/
lemma linearIsometryEquiv_abs_det_eq_one (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) :
    |(e.toContinuousLinearMap).det| = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let Q : Matrix (Fin 3) (Fin 3) ℝ :=
    LinearMap.toMatrix b b (e.toContinuousLinearMap : Cartesian →ₗ[ℝ] Cartesian)
  have hDetQ : Q.det = (e.toContinuousLinearMap).det :=
    LinearMap.det_toMatrix b (e.toContinuousLinearMap : Cartesian →ₗ[ℝ] Cartesian)
  have hOrth : Q.transpose * Q = 1 := by
    ext i j
    change (∑ k : Fin 3, Q k i * Q k j) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
    have hEntry (r c : Fin 3) : Q r c = e (b c) r := by
      dsimp only [Q]
      rw [LinearMap.toMatrix_apply]
      change ((EuclideanSpace.basisFun (Fin 3) ℝ).repr (e (b c))).ofLp r = _
      exact EuclideanSpace.basisFun_repr (Fin 3) ℝ (e (b c)) r
    simp_rw [hEntry]
    have hInn : (∑ k : Fin 3, e (b i) k * e (b j) k) = ⟪e (b i), e (b j)⟫_ℝ := by
      simp only [PiLp.inner_apply, Real.inner_apply]
    rw [hInn, e.inner_map_map]
    have hBasis : ⟪b i, b j⟫_ℝ = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      change ⟪(EuclideanSpace.basisFun (Fin 3) ℝ) i, (EuclideanSpace.basisFun (Fin 3) ℝ) j⟫_ℝ = _
      rw [(orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal) i j,
        Matrix.one_apply]
    exact hBasis
  have hSq : (e.toContinuousLinearMap).det ^ 2 = 1 := by
    calc
      (e.toContinuousLinearMap).det ^ 2 = Q.det * Q.det := by rw [← hDetQ, sq]
      _ = Q.transpose.det * Q.det := by rw [Matrix.det_transpose]
      _ = (Q.transpose * Q).det := (Matrix.det_mul Q.transpose Q).symm
      _ = (1 : Matrix (Fin 3) (Fin 3) ℝ).det := by rw [hOrth]
      _ = 1 := Matrix.det_one
  have hCases := eq_or_eq_neg_of_sq_eq_sq (e.toContinuousLinearMap).det 1
    (by simpa [one_pow] using hSq)
  rcases hCases with h | h <;> [rw [h, abs_one]; rw [h, abs_neg, abs_one]]

/-- Any rank-one horizontal-to-vertical shear `v ↦ v + L(v') e₂` has determinant `1`. -/
lemma shear_det_eq_one (L : Transverse →L[ℝ] ℝ) :
    (ContinuousLinearMap.id ℝ Cartesian +
      (ContinuousLinearMap.smulRight L (basis3 2)).comp horizontalCLM).det = 1 := by
  let S : Tensor := ContinuousLinearMap.id ℝ Cartesian +
    (ContinuousLinearMap.smulRight L (basis3 2)).comp horizontalCLM
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let M : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix b b (S : Cartesian →ₗ[ℝ] Cartesian)
  have hDet : M.det = S.det := LinearMap.det_toMatrix b (S : Cartesian →ₗ[ℝ] Cartesian)
  have hEntry (r c : Fin 3) : M r c = S (basis3 c) r := by
    dsimp only [M]
    rw [LinearMap.toMatrix_apply]
    have hBc : b c = basis3 c := by
      change (EuclideanSpace.basisFun (Fin 3) ℝ) c = basis3 c
      rw [EuclideanSpace.basisFun_apply]
      rfl
    rw [hBc]
    change ((EuclideanSpace.basisFun (Fin 3) ℝ).repr (S (basis3 c))).ofLp r = _
    exact EuclideanSpace.basisFun_repr (Fin 3) ℝ (S (basis3 c)) r
  have hVal (r c : Fin 3) :
      S (basis3 c) r = basis3 c r + L (horizontal (basis3 c)) * basis3 2 r := by
    dsimp only [S]
    simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, horizontalCLM_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
  have h00 : M 0 0 = 1 := by rw [hEntry, hVal]; simp [basis3_apply]
  have h01 : M 0 1 = 0 := by rw [hEntry, hVal]; simp [basis3_apply]
  have h02 : M 0 2 = 0 := by rw [hEntry, hVal]; simp [basis3_apply]
  have h10 : M 1 0 = 0 := by rw [hEntry, hVal]; simp [basis3_apply]
  have h11 : M 1 1 = 1 := by rw [hEntry, hVal]; simp [basis3_apply]
  have h12 : M 1 2 = 0 := by rw [hEntry, hVal]; simp [basis3_apply]
  have h22 : M 2 2 = 1 := by
    rw [hEntry, hVal, horizontal_basis3_two, map_zero, zero_mul, add_zero]
    simp [basis3_apply]
  rw [← hDet, Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h22]
  ring

/-- Higher-order Fréchet derivatives under radial scaling `y ↦ f (s • y)` on open balls. -/
lemma iteratedFDerivWithin_smul_ball {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s r₀ r₁ : ℝ}
    (hr₀ : 0 < r₀) (_hr₁ : 0 < r₁) (hs : |s| * r₁ ≤ r₀) {n : ℕ}
    (hf : ContDiffOn ℝ n f (ball (0 : E) r₀)) :
    ∀ m ≤ n, ∀ x ∈ ball (0 : E) r₁,
      iteratedFDerivWithin ℝ m (fun y => f (s • y)) (ball (0 : E) r₁) x =
        (s ^ m) • iteratedFDerivWithin ℝ m f (ball (0 : E) r₀) (s • x) := by
  have hMap : ∀ x ∈ ball (0 : E) r₁, s • x ∈ ball (0 : E) r₀ := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs]
    rcases eq_or_lt_of_le (abs_nonneg s) with hs0 | hsPos
    · rw [← hs0, zero_mul]; exact hr₀
    · exact (mul_lt_mul_of_pos_left hx hsPos).trans_le hs
  have hMain : ∀ m ≤ n, ∀ x ∈ ball (0 : E) r₁,
      iteratedFDeriv ℝ m (fun y => f (s • y)) x = (s ^ m) • iteratedFDeriv ℝ m f (s • x) := by
    intro m
    induction m with
    | zero =>
      intro _ x _
      ext v
      simp [iteratedFDeriv_zero_apply]
    | succ m ih =>
      intro hm1 x hx
      have hSX := hMap x hx
      have hDiffW := hf.differentiableOn_iteratedFDerivWithin
        (by exact_mod_cast (by omega : m < n)) isOpen_ball.uniqueDiffOn (s • x) hSX
      have hDiffWAt : DifferentiableAt ℝ (iteratedFDerivWithin ℝ m f (ball (0 : E) r₀)) (s • x) :=
        hDiffW.differentiableAt (isOpen_ball.mem_nhds hSX)
      have hEv : iteratedFDeriv ℝ m f =ᶠ[𝓝 (s • x)]
          iteratedFDerivWithin ℝ m f (ball (0 : E) r₀) := by
        filter_upwards [isOpen_ball.mem_nhds hSX] with y hy
        exact (iteratedFDerivWithin_of_isOpen m isOpen_ball hy).symm
      have hDiffAt : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) (s • x) :=
        hDiffWAt.congr_of_eventuallyEq hEv
      have hChain := (hDiffAt.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul s)).const_smul (s ^ m)
      have hEqG : iteratedFDeriv ℝ m (fun y => f (s • y)) =ᶠ[𝓝 x]
          fun y => (s ^ m) • iteratedFDeriv ℝ m f (s • y) := by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        exact ih (Nat.le_of_succ_le hm1) y hy
      have hFder := (hChain.congr_of_eventuallyEq hEqG).fderiv
      ext v
      rw [iteratedFDeriv_succ_apply_left, hFder]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        iteratedFDeriv_succ_apply_left, map_smul]
      rw [smul_smul, mul_comm (s ^ m) s, ← pow_succ']
  intro m hm x hx
  rw [iteratedFDerivWithin_of_isOpen m isOpen_ball hx,
    iteratedFDerivWithin_of_isOpen m isOpen_ball (hMap x hx)]
  exact hMain m hm x hx

/-- `ClosedPatchJets` pullback under scaling `y ↦ f (s • y)` onto `ball 0 r₁`. -/
def closedPatchJetsSmul {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s r₀ r₁ : ℝ} {j : ℕ}
    (J : ClosedPatchJets (ball (0 : E) r₀) f j) (hr₁ : 0 < r₁)
    (hCl : ∀ y ∈ closure (ball (0 : E) r₁), s • y ∈ closure (ball (0 : E) r₀))
    (hs : ∀ y ∈ ball (0 : E) r₁, s • y ∈ ball (0 : E) r₀)
    (hBound : |s| * r₁ ≤ r₀) (hr₀ : 0 < r₀) :
    ClosedPatchJets (ball (0 : E) r₁) (fun y => f (s • y)) j where
  isOpen := isOpen_ball
  contDiffOn := J.contDiffOn.comp ((contDiff_id.const_smul s).contDiffOn) (fun y hy => hs y hy)
  jet m y := (s ^ m) • J.jet m (s • y)
  continuous m hm :=
    (continuousOn_const : ContinuousOn (fun _ : E => s ^ m) (closure (ball (0 : E) r₁))).smul
      ((J.continuous m hm).comp (continuous_const.smul continuous_id).continuousOn hCl)
  agree m hm y hy := by
    dsimp only
    rw [J.agree m hm (hs y hy)]
    exact (iteratedFDerivWithin_smul_ball hr₀ hr₁ hBound J.contDiffOn m hm y hy).symm

lemma littleTop_smul {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s r₀ r₁ : ℝ} {j : ℕ}
    (J : ClosedPatchJets (ball (0 : E) r₀) f j) (hr₁ : 0 < r₁)
    (hCl : ∀ y ∈ closure (ball (0 : E) r₁), s • y ∈ closure (ball (0 : E) r₀))
    (hs : ∀ y ∈ ball (0 : E) r₁, s • y ∈ ball (0 : E) r₀)
    (hBound : |s| * r₁ ≤ r₀) (hr₀ : 0 < r₀) {β : ℝ} (_hβ₀ : 0 ≤ β) (hL : LittleTop J β) :
    LittleTop (closedPatchJetsSmul J hr₁ hCl hs hBound hr₀) β := by
  intro ε hε
  let sc : ℝ := |s| ^ j * |s| ^ β + 1
  have hScPos : 0 < sc := by positivity
  obtain ⟨δ, hδ, hMod⟩ := hL (ε / sc) (div_pos hε hScPos)
  refine ⟨δ / (|s| + 1), div_pos hδ (by positivity), fun x hx y hy hxy => ?_⟩
  change ‖(s ^ j) • J.jet j (s • x) - (s ^ j) • J.jet j (s • y)‖ ≤ ε * dist x y ^ β
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_pow]
  have hDist : dist (s • x) (s • y) = |s| * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
  have hDistLt : dist (s • x) (s • y) < δ := by
    rw [hDist]
    calc
      |s| * dist x y ≤ |s| * (δ / (|s| + 1)) := mul_le_mul_of_nonneg_left hxy.le (abs_nonneg s)
      _ = (|s| / (|s| + 1)) * δ := by ring
      _ < 1 * δ := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (by linarith [abs_nonneg s])) hδ
      _ = δ := one_mul δ
  have hModXY := hMod (s • x) (hCl x hx) (s • y) (hCl y hy) hDistLt
  rw [hDist, Real.mul_rpow (abs_nonneg s) dist_nonneg] at hModXY
  calc
    |s| ^ j * ‖J.jet j (s • x) - J.jet j (s • y)‖
      ≤ |s| ^ j * (ε / sc * (|s| ^ β * dist x y ^ β)) :=
          mul_le_mul_of_nonneg_left hModXY (by positivity)
    _ = ((|s| ^ j * |s| ^ β) / sc) * (ε * dist x y ^ β) := by ring
    _ ≤ 1 * (ε * dist x y ^ β) :=
          mul_le_mul_of_nonneg_right ((div_le_one hScPos).mpr (by dsimp only [sc]; linarith))
            (mul_nonneg hε.le (Real.rpow_nonneg dist_nonneg _))
    _ = ε * dist x y ^ β := one_mul _

/-- Higher-order Fréchet derivatives under precomposition with a continuous linear map `L`. -/
lemma iteratedFDerivWithin_compLinear_ball {G E F : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : G →L[ℝ] E) {f : E → F} {r₀ r₁ : ℝ}
    (hL : ∀ x ∈ ball (0 : G) r₁, L x ∈ ball (0 : E) r₀) {n : ℕ}
    (hf : ContDiffOn ℝ n f (ball (0 : E) r₀)) :
    ∀ m ≤ n, ∀ x ∈ ball (0 : G) r₁,
      iteratedFDerivWithin ℝ m (fun y => f (L y)) (ball (0 : G) r₁) x =
        (iteratedFDerivWithin ℝ m f (ball (0 : E) r₀) (L x)).compContinuousLinearMap (fun _ => L) := by
  have hMain : ∀ m ≤ n, ∀ x ∈ ball (0 : G) r₁,
      iteratedFDeriv ℝ m (fun y => f (L y)) x =
        (iteratedFDeriv ℝ m f (L x)).compContinuousLinearMap (fun _ => L) := by
    intro m
    induction m with
    | zero =>
      intro _ x _
      ext v
      simp [iteratedFDeriv_zero_apply]
    | succ m ih =>
      intro hm1 x hx
      have hLX := hL x hx
      have hDiffW := hf.differentiableOn_iteratedFDerivWithin
        (by exact_mod_cast (by omega : m < n)) isOpen_ball.uniqueDiffOn (L x) hLX
      have hDiffWAt : DifferentiableAt ℝ (iteratedFDerivWithin ℝ m f (ball (0 : E) r₀)) (L x) :=
        hDiffW.differentiableAt (isOpen_ball.mem_nhds hLX)
      have hEv : iteratedFDeriv ℝ m f =ᶠ[𝓝 (L x)]
          iteratedFDerivWithin ℝ m f (ball (0 : E) r₀) := by
        filter_upwards [isOpen_ball.mem_nhds hLX] with y hy
        exact (iteratedFDerivWithin_of_isOpen m isOpen_ball hy).symm
      have hDiffAt : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) (L x) :=
        hDiffWAt.congr_of_eventuallyEq hEv
      let compL : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin m => G) F :=
        LinearMap.mkContinuous
          { toFun := fun M => M.compContinuousLinearMap (fun _ => L)
            map_add' := fun M₁ M₂ => by ext v; simp
            map_smul' := fun c M => by ext v; simp }
          (‖L‖ ^ m)
          (fun M => by
            change ‖M.compContinuousLinearMap fun _ => L‖ ≤ ‖L‖ ^ m * ‖M‖; rw [mul_comm]; simpa only [Finset.prod_const, Finset.card_fin] using
              M.norm_compContinuousLinearMap_le (fun _ : Fin m => L))
      have hChain := compL.hasFDerivAt.comp x (hDiffAt.hasFDerivAt.comp x L.hasFDerivAt)
      have hEqG : iteratedFDeriv ℝ m (fun y => f (L y)) =ᶠ[𝓝 x]
          fun y => compL (iteratedFDeriv ℝ m f (L y)) := by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        exact ih (Nat.le_of_succ_le hm1) y hy
      have hFder := (hChain.congr_of_eventuallyEq hEqG).fderiv
      ext v
      rw [iteratedFDeriv_succ_apply_left, hFder]
      simp only [ContinuousLinearMap.comp_apply, iteratedFDeriv_succ_apply_left,
        ContinuousMultilinearMap.compContinuousLinearMap_apply]
      change ((fderiv ℝ (iteratedFDeriv ℝ m f) (L x) (L (v 0))) (fun i => L (Fin.tail v i))) =
        (fderiv ℝ (iteratedFDeriv ℝ m f) (L x) (L (v 0))) (fun i => L (Fin.tail v i))
      rfl
  intro m hm x hx
  rw [iteratedFDerivWithin_of_isOpen m isOpen_ball hx,
    iteratedFDerivWithin_of_isOpen m isOpen_ball (hL x hx)]
  exact hMain m hm x hx

/-- `ClosedPatchJets` pullback under precomposition with a linear contraction `L : G →L[ℝ] E`. -/
def closedPatchJetsCompLinear {G E F : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : G →L[ℝ] E) {f : E → F} {r₀ r₁ : ℝ} {j : ℕ}
    (J : ClosedPatchJets (ball (0 : E) r₀) f j)
    (hL : ∀ x ∈ ball (0 : G) r₁, L x ∈ ball (0 : E) r₀)
    (hCl : ∀ x ∈ closure (ball (0 : G) r₁), L x ∈ closure (ball (0 : E) r₀)) :
    ClosedPatchJets (ball (0 : G) r₁) (fun y => f (L y)) j where
  isOpen := isOpen_ball
  contDiffOn := J.contDiffOn.comp L.contDiff.contDiffOn (fun x hx => hL x hx)
  jet m x := (J.jet m (L x)).compContinuousLinearMap (fun _ => L)
  continuous m hm := by
    let compL : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin m => G) F :=
      LinearMap.mkContinuous
        { toFun := fun M => M.compContinuousLinearMap (fun _ => L)
          map_add' := fun M₁ M₂ => by ext v; simp
          map_smul' := fun c M => by ext v; simp }
        (‖L‖ ^ m)
        (fun M => by
          change ‖M.compContinuousLinearMap fun _ => L‖ ≤ ‖L‖ ^ m * ‖M‖; rw [mul_comm]; simpa only [Finset.prod_const, Finset.card_fin] using
            M.norm_compContinuousLinearMap_le (fun _ => L))
    exact compL.continuous.comp_continuousOn ((J.continuous m hm).comp L.continuous.continuousOn hCl)
  agree m hm x hx := by
    dsimp only
    rw [J.agree m hm (hL x hx)]
    exact (iteratedFDerivWithin_compLinear_ball L hL J.contDiffOn m hm x hx).symm

lemma holderData_compLinear {G E F : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : G →L[ℝ] E) (hLNorm : ‖L‖ ≤ 1) {f : E → F} {r₀ r₁ : ℝ} {j : ℕ} {β B : ℝ}
    (hβ₀ : 0 ≤ β)
    (hL : ∀ x ∈ ball (0 : G) r₁, L x ∈ ball (0 : E) r₀)
    (hCl : ∀ x ∈ closure (ball (0 : G) r₁), L x ∈ closure (ball (0 : E) r₀))
    (hf : HolderData (ball (0 : E) r₀) f j β B) :
    HolderData (ball (0 : G) r₁) (fun y => f (L y)) j β B := by
  obtain ⟨J, M, H, hBound, hSum⟩ := hf
  have hProdLe (m : ℕ) : (∏ _ : Fin m, ‖L‖) ≤ 1 := by
    rw [Finset.prod_const, Finset.card_fin]
    exact pow_le_one₀ (norm_nonneg L) hLNorm
  refine ⟨closedPatchJetsCompLinear L J hL hCl, M, H,
    ⟨hBound.M_nonneg, hBound.H_nonneg, ?_, ?_⟩, hSum⟩
  · intro m hm x hx
    dsimp only [closedPatchJetsCompLinear]
    calc
      ‖(J.jet m (L x)).compContinuousLinearMap (fun _ => L)‖
        ≤ ‖J.jet m (L x)‖ * ∏ _ : Fin m, ‖L‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ M m * 1 :=
          mul_le_mul (hBound.jet_le m hm (L x) (hCl x hx)) (hProdLe m) (by positivity) (hBound.M_nonneg m hm)
      _ = M m := mul_one _
  · intro x hx y hy hxy
    dsimp only [closedPatchJetsCompLinear]
    by_cases hLx : L x = L y
    · have hSub0 : (J.jet j (L x)).compContinuousLinearMap (fun _ => L) -
          (J.jet j (L y)).compContinuousLinearMap (fun _ => L) = 0 := by
        rw [hLx, sub_self]
      rw [hSub0, norm_zero]
      exact mul_nonneg hBound.H_nonneg (Real.rpow_nonneg dist_nonneg _)
    · have hSub : (J.jet j (L x)).compContinuousLinearMap (fun _ => L) -
          (J.jet j (L y)).compContinuousLinearMap (fun _ => L) =
          (J.jet j (L x) - J.jet j (L y)).compContinuousLinearMap (fun _ => L) := by
        ext v; simp
      rw [hSub]
      have hDistL : dist (L x) (L y) ≤ dist x y := by
        rw [dist_eq_norm, dist_eq_norm, ← L.map_sub]
        exact (L.le_opNorm (x - y)).trans (mul_le_of_le_one_left (norm_nonneg _) hLNorm)
      have hPow : dist (L x) (L y) ^ β ≤ dist x y ^ β :=
        Real.rpow_le_rpow dist_nonneg hDistL hβ₀
      calc
        ‖(J.jet j (L x) - J.jet j (L y)).compContinuousLinearMap (fun _ => L)‖
          ≤ ‖J.jet j (L x) - J.jet j (L y)‖ * ∏ _ : Fin j, ‖L‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ ≤ (H * dist (L x) (L y) ^ β) * 1 :=
            mul_le_mul (hBound.increment_le (L x) (hCl x hx) (L y) (hCl y hy) hLx) (hProdLe j)
              (by positivity) (mul_nonneg hBound.H_nonneg (Real.rpow_nonneg dist_nonneg _))
        _ = H * dist (L x) (L y) ^ β := mul_one _
        _ ≤ H * dist x y ^ β := mul_le_mul_of_nonneg_left hPow hBound.H_nonneg

lemma littleData_compLinear {G E F : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : G →L[ℝ] E) (hLNorm : ‖L‖ ≤ 1) {f : E → F} {r₀ r₁ : ℝ} {j : ℕ} {β : ℝ}
    (hβ₀ : 0 ≤ β)
    (hL : ∀ x ∈ ball (0 : G) r₁, L x ∈ ball (0 : E) r₀)
    (hCl : ∀ x ∈ closure (ball (0 : G) r₁), L x ∈ closure (ball (0 : E) r₀))
    (hf : LittleData (ball (0 : E) r₀) f j β) :
    LittleData (ball (0 : G) r₁) (fun y => f (L y)) j β := by
  obtain ⟨J, hJ⟩ := hf
  have hProdLe : (∏ _ : Fin j, ‖L‖) ≤ 1 := by
    rw [Finset.prod_const, Finset.card_fin]
    exact pow_le_one₀ (norm_nonneg L) hLNorm
  refine ⟨closedPatchJetsCompLinear L J hL hCl, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hMod⟩ := hJ ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  dsimp only [closedPatchJetsCompLinear]
  have hDistL : dist (L x) (L y) ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← L.map_sub]
    exact (L.le_opNorm (x - y)).trans (mul_le_of_le_one_left (norm_nonneg _) hLNorm)
  have hSub : (J.jet j (L x)).compContinuousLinearMap (fun _ => L) -
      (J.jet j (L y)).compContinuousLinearMap (fun _ => L) =
      (J.jet j (L x) - J.jet j (L y)).compContinuousLinearMap (fun _ => L) := by
    ext v; simp
  rw [hSub]
  have hModL := hMod (L x) (hCl x hx) (L y) (hCl y hy) (hDistL.trans_lt hxy)
  have hPow : dist (L x) (L y) ^ β ≤ dist x y ^ β :=
    Real.rpow_le_rpow dist_nonneg hDistL hβ₀
  calc
    ‖(J.jet j (L x) - J.jet j (L y)).compContinuousLinearMap (fun _ => L)‖
      ≤ ‖J.jet j (L x) - J.jet j (L y)‖ * ∏ _ : Fin j, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ (ε * dist (L x) (L y) ^ β) * 1 :=
        mul_le_mul hModL hProdLe (by positivity) (mul_nonneg hε.le (Real.rpow_nonneg dist_nonneg _))
    _ = ε * dist (L x) (L y) ^ β := mul_one _
    _ ≤ ε * dist x y ^ β := mul_le_mul_of_nonneg_left hPow hε.le

/-- `HolderData` bound for the squared operator norm `w ↦ ‖L w‖ ^ 2` of a `Transverse →L[ℝ] ℝ`
valued map on a convex open set. -/
lemma holderData_norm_sq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {U : Set E} (hConv : Convex ℝ U) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    ∃ C_sq ≥ 0, ∀ {L : E → Transverse →L[ℝ] ℝ} {B' : ℝ}, 0 ≤ B' → HolderData U L k β B' →
      HolderData U (fun x => ‖L x‖ ^ 2) k β (C_sq * B' ^ 2) := by
  obtain ⟨C_bil, hCbil0, hBil⟩ := exists_closedPatchJets_bilinear (E := E) k
  refine ⟨2 * C_bil, by positivity, fun {L} {B'} _hB' hLB' => ?_⟩
  let mulB : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hMulNorm : ∀ a b : ℝ, ‖mulB a b‖ ≤ 1 * ‖a‖ * ‖b‖ := fun a b => by
    change ‖a * b‖ ≤ 1 * ‖a‖ * ‖b‖
    rw [one_mul, norm_mul]
  let ev0 : (Transverse →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basis2 0)
  let ev1 : (Transverse →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basis2 1)
  have hEvNorm (i : Fin 2) : ‖ContinuousLinearMap.apply ℝ ℝ (basis2 i)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M => ?_
    rw [one_mul, ContinuousLinearMap.apply_apply]
    exact (M.le_opNorm (basis2 i)).trans (by rw [norm_basis2, mul_one])
  have h0 : HolderData U (fun x => L x (basis2 0)) k β B' := by
    have hB0 : 0 ≤ B' := holderBudget_nonneg hLB'.choose_spec
    exact holderData_mono (holderData_compCLM ev0 hLB')
      (by simpa [one_mul] using mul_le_mul_of_nonneg_right (hEvNorm 0) hB0)
  have h1 : HolderData U (fun x => L x (basis2 1)) k β B' := by
    have hB0 : 0 ≤ B' := holderBudget_nonneg hLB'.choose_spec
    exact holderData_mono (holderData_compCLM ev1 hLB')
      (by simpa [one_mul] using mul_le_mul_of_nonneg_right (hEvNorm 1) hB0)
  rcases h0 with ⟨J0, hJ0⟩
  rcases h1 with ⟨J1, hJ1⟩
  have hSq0 := hBil mulB 1 zero_le_one hMulNorm hConv J0 J0 hβ₀ hβ₁ hJ0 hJ0
  have hSq1 := hBil mulB 1 zero_le_one hMulNorm hConv J1 J1 hβ₀ hβ₁ hJ1 hJ1
  have hSum := holderData_add hSq0 hSq1
  have hEq : EqOn (fun x => mulB (L x (basis2 0)) (L x (basis2 0)) +
      mulB (L x (basis2 1)) (L x (basis2 1))) (fun x => ‖L x‖ ^ 2) U := fun x _ => by
    change (L x (basis2 0)) * (L x (basis2 0)) + (L x (basis2 1)) * (L x (basis2 1)) = ‖L x‖ ^ 2
    rw [(riesz_transverse (L x)).2]
    ring
  have hBoundEq : C_bil * 1 * B' * B' + C_bil * 1 * B' * B' = 2 * C_bil * B' ^ 2 := by ring
  rw [hBoundEq] at hSum
  exact holderData_congr hEq hSum

lemma littleData_norm_sq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {U : Set E} (hConv : Convex ℝ U) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {L : E → Transverse →L[ℝ] ℝ} {B : ℝ} (hLB : HolderData U L k β B)
    (hLL : LittleData U L k β) :
    LittleData U (fun x => ‖L x‖ ^ 2) k β := by
  let mulB : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hMulNorm : ∀ a b : ℝ, ‖mulB a b‖ ≤ 1 * ‖a‖ * ‖b‖ := fun a b => by
    change ‖a * b‖ ≤ 1 * ‖a‖ * ‖b‖
    rw [one_mul, norm_mul]
  let ev0 : (Transverse →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basis2 0)
  let ev1 : (Transverse →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basis2 1)
  have h0B := holderData_compCLM ev0 hLB
  have h1B := holderData_compCLM ev1 hLB
  have h0L := littleData_compCLM ev0 hLL
  have h1L := littleData_compCLM ev1 hLL
  have hSq0 := littleData_bilinear k mulB 1 zero_le_one hMulNorm hConv hβ₀ hβ₁ h0B h0B h0L h0L
  have hSq1 := littleData_bilinear k mulB 1 zero_le_one hMulNorm hConv hβ₀ hβ₁ h1B h1B h1L h1L
  have hSum := littleData_add hSq0 hSq1
  have hEq : EqOn (fun x => mulB (L x (basis2 0)) (L x (basis2 0)) +
      mulB (L x (basis2 1)) (L x (basis2 1))) (fun x => ‖L x‖ ^ 2) U := fun x _ => by
    change (L x (basis2 0)) * (L x (basis2 0)) + (L x (basis2 1)) * (L x (basis2 1)) = ‖L x‖ ^ 2
    rw [(riesz_transverse (L x)).2]
    ring
  exact littleData_congr hEq hSum

/-- Scaled tangent gradient `w ↦ fderiv ℝ T.a_tan (lam • w)` has explicit `O(T.K_tan * lam)`
`HolderData` of order `k` on `ball 0 r_flat` whenever `max 2 (k + 1) ≤ j` and `0 < lam ≤ 1`. -/
lemma holderData_grad_scaled {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    {χ : BoundaryChart U c R j β K} {w₀ : Transverse} (T : TangentGraph χ w₀)
    {k : ℕ} (hk : max 2 (k + 1) ≤ j) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {lam r_flat : ℝ} (hLamPos : 0 < lam) (hLamLe : lam ≤ 1) (hrFlat : 0 < r_flat)
    (hDom : 2 * lam * r_flat ≤ T.r_dom) :
    HolderData (ball (0 : Transverse) r_flat) (fun w => fderiv ℝ T.a_tan (lam • w)) k β
      ((3 * r_flat + 2) * T.K_tan * lam) ∧
    (LittleTop χ.jets β →
      LittleData (ball (0 : Transverse) r_flat) (fun w => fderiv ℝ T.a_tan (lam • w)) k β) := by
  have hj2 : 2 ≤ j := le_trans (le_max_left 2 (k + 1)) hk
  have hk1 : k + 1 ≤ j := le_trans (le_max_right 2 (k + 1)) hk
  have hrScale : lam * r_flat < T.r_tan := by
    have : 0 < lam * r_flat := mul_pos hLamPos hrFlat
    linarith [T.r_dom_le_tan]
  have hMapBall : ∀ w ∈ ball (0 : Transverse) r_flat, lam • w ∈ ball (0 : Transverse) T.r_tan := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hLamPos]
    exact (mul_lt_mul_of_pos_left hw hLamPos).trans hrScale
  have hMapCl : ∀ w ∈ closure (ball (0 : Transverse) r_flat),
      lam • w ∈ ball (0 : Transverse) T.r_tan := by
    intro w hw
    have hwC : w ∈ closedBall (0 : Transverse) r_flat :=
      (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hw
    have hwN : ‖w‖ ≤ r_flat := by simpa [mem_closedBall, dist_zero_right] using hwC
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hLamPos]
    exact (mul_le_mul_of_nonneg_left hwN hLamPos.le).trans_lt hrScale
  have hMapClCl : ∀ w ∈ closure (ball (0 : Transverse) r_flat),
      lam • w ∈ closure (ball (0 : Transverse) T.r_tan) := fun w hw => subset_closure (hMapCl w hw)
  have hEqDeriv : EqOn (fderivWithin ℝ T.a_tan (ball (0 : Transverse) T.r_tan))
      (fderiv ℝ T.a_tan) (ball (0 : Transverse) T.r_tan) := fun w hw =>
    fderivWithin_of_isOpen isOpen_ball hw
  let J_lo := closedPatchJetsOfLe T.jets hk1
  let J_grad0 : ClosedPatchJets (ball (0 : Transverse) T.r_tan) (fderiv ℝ T.a_tan) k :=
    J_lo.derivative.transfer hEqDeriv
  let J_lam := closedPatchJetsSmul J_grad0 hrFlat hMapClCl hMapBall
    (by rw [abs_of_pos hLamPos]; exact hrScale.le) T.r_tan_pos
  obtain ⟨M_T, H_T, hBT, hSumT⟩ := T.budget
  have hMT_le (m : ℕ) (hm : m ≤ j) : M_T m ≤ T.K_tan := by
    have h1 := Finset.single_le_sum
      (fun i hi => hBT.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    linarith [hBT.H_nonneg]
  have hHT_le : H_T ≤ T.K_tan := by
    have h0 : 0 ≤ ∑ i ∈ Finset.range (j + 1), M_T i :=
      Finset.sum_nonneg fun i hi => hBT.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    linarith
  let M_lam : ℕ → ℝ := fun m => if m = 0 then r_flat * T.K_tan * lam else lam * M_T (m + 1)
  let H_lam : ℝ := (1 + 2 * r_flat) * T.K_tan * lam
  have hDistPow (w₁ w₂ : Transverse)
      (hw₁ : w₁ ∈ closure (ball (0 : Transverse) r_flat))
      (hw₂ : w₂ ∈ closure (ball (0 : Transverse) r_flat)) :
      dist w₁ w₂ ≤ (1 + 2 * r_flat) * dist w₁ w₂ ^ β := by
    have hw₁N : ‖w₁‖ ≤ r_flat := by
      have := (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hw₁
      simpa [mem_closedBall, dist_zero_right] using this
    have hw₂N : ‖w₂‖ ≤ r_flat := by
      have := (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hw₂
      simpa [mem_closedBall, dist_zero_right] using this
    have hDistBd : dist w₁ w₂ ≤ 2 * r_flat := by
      calc
        dist w₁ w₂ ≤ dist w₁ 0 + dist 0 w₂ := dist_triangle _ _ _
        _ = ‖w₁‖ + ‖w₂‖ := by simp [dist_zero_right, dist_zero_left]
        _ ≤ r_flat + r_flat := add_le_add hw₁N hw₂N
        _ = 2 * r_flat := by ring
    rcases eq_or_lt_of_le (dist_nonneg (x := w₁) (y := w₂)) with h0 | hPos
    · rw [← h0]; positivity
    · have hExpPos : 0 ≤ 1 - β := sub_nonneg.mpr hβ₁.le
      have hPow1B : dist w₁ w₂ ^ (1 - β) ≤ 1 + 2 * r_flat := by
        have h1 : dist w₁ w₂ ^ (1 - β) ≤ (2 * r_flat) ^ (1 - β) :=
          Real.rpow_le_rpow dist_nonneg hDistBd hExpPos
        rcases le_total (2 * r_flat) 1 with hLe1 | hGe1
        · exact h1.trans ((Real.rpow_le_one (by positivity) hLe1 hExpPos).trans (by linarith))
        · exact h1.trans ((Real.rpow_le_self_of_one_le hGe1 (sub_le_self 1 hβ₀)).trans (by linarith))
      have hSplit : dist w₁ w₂ = dist w₁ w₂ ^ (1 - β) * dist w₁ w₂ ^ β := by
        rw [← Real.rpow_add hPos, sub_add_cancel, Real.rpow_one]
      conv_lhs => rw [hSplit]
      exact mul_le_mul_of_nonneg_right hPow1B (Real.rpow_nonneg (dist_nonneg (x := w₁) (y := w₂)) β)
  have hPowLamGe (m : ℕ) (hm : 1 ≤ m) : lam ^ m ≤ lam := by
    calc
      lam ^ m ≤ lam ^ 1 := pow_le_pow_of_le_one hLamPos.le hLamLe hm
      _ = lam := pow_one lam
  have hHolder : HolderData (ball (0 : Transverse) r_flat) (fun w => fderiv ℝ T.a_tan (lam • w))
      k β ((3 * r_flat + 2) * T.K_tan * lam) := by
    refine ⟨J_lam, M_lam, H_lam,
      ⟨?_, mul_nonneg (mul_nonneg (by positivity) T.K_tan_nonneg) hLamPos.le, ?_, ?_⟩, ?_⟩
    · intro m hm
      dsimp only [M_lam]
      split_ifs
      · exact mul_nonneg (mul_nonneg hrFlat.le T.K_tan_nonneg) hLamPos.le
      · exact mul_nonneg hLamPos.le (hBT.M_nonneg (m + 1) (by omega))
    · intro m hm w hw
      have hWcl := hMapCl w hw
      rcases Nat.eq_zero_or_pos m with rfl | hmPos
      · have hEq0 : J_lam.jet 0 w =
            (continuousMultilinearCurryFin0 ℝ Transverse (Transverse →L[ℝ] ℝ)).symm
              (fderiv ℝ T.a_tan (lam • w)) := by
          dsimp only [J_lam, closedPatchJetsSmul]
          rw [pow_zero, one_smul]
          apply (continuousMultilinearCurryFin0 ℝ Transverse (Transverse →L[ℝ] ℝ)).injective
          rw [LinearIsometryEquiv.apply_symm_apply, ← value_eq_curryFin0 J_grad0 (lam • w),
            J_grad0.value_eq hWcl]
        rw [hEq0, LinearIsometryEquiv.norm_map]
        have hLip := norm_fderiv_sub_le_of_holderBudget (convex_ball (0 : Transverse) T.r_tan) hj2
          T.jets T.budget hWcl (Metric.mem_ball_self T.r_tan_pos)
        rw [T.fderiv_zero, sub_zero, dist_zero_right] at hLip
        have hwN : ‖w‖ ≤ r_flat := by
          have := (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hw
          simpa [mem_closedBall, dist_zero_right] using this
        have hLNorm : ‖lam • w‖ ≤ lam * r_flat := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hLamPos]
          exact mul_le_mul_of_nonneg_left hwN hLamPos.le
        have hBd : ‖fderiv ℝ T.a_tan (lam • w)‖ ≤ r_flat * T.K_tan * lam :=
          hLip.trans ((mul_le_mul_of_nonneg_left hLNorm T.K_tan_nonneg).trans (by linarith))
        simpa [M_lam] using hBd
      · have hNormEq : ‖J_lam.jet m w‖ = lam ^ m * ‖T.jets.jet (m + 1) (lam • w)‖ := by
          dsimp only [J_lam, closedPatchJetsSmul, J_grad0, ClosedPatchJets.transfer,
            J_lo, closedPatchJetsOfLe, ClosedPatchJets.derivative]
          rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos hLamPos,
            LinearIsometryEquiv.norm_map]
        have hPosM : m ≠ 0 := by omega
        simp only [M_lam, ite_eq_right_iff.mpr (fun h => absurd h hPosM)]
        rw [hNormEq]
        exact mul_le_mul (hPowLamGe m hmPos)
          (hBT.jet_le (m + 1) (by omega) (lam • w) (subset_closure hWcl))
          (norm_nonneg _) hLamPos.le
    · intro w₁ hw₁ w₂ hw₂ hNe
      have hW1cl := hMapCl w₁ hw₁
      have hW2cl := hMapCl w₂ hw₂
      rcases Nat.eq_zero_or_pos k with hk0 | hkPos
      · subst hk0
        have hEq1 : J_lam.jet 0 w₁ =
            (continuousMultilinearCurryFin0 ℝ Transverse (Transverse →L[ℝ] ℝ)).symm
              (fderiv ℝ T.a_tan (lam • w₁)) := by
          dsimp only [J_lam, closedPatchJetsSmul]
          rw [pow_zero, one_smul]
          apply (continuousMultilinearCurryFin0 ℝ Transverse (Transverse →L[ℝ] ℝ)).injective
          rw [LinearIsometryEquiv.apply_symm_apply, ← value_eq_curryFin0 J_grad0 (lam • w₁),
            J_grad0.value_eq hW1cl]
        have hEq2 : J_lam.jet 0 w₂ =
            (continuousMultilinearCurryFin0 ℝ Transverse (Transverse →L[ℝ] ℝ)).symm
              (fderiv ℝ T.a_tan (lam • w₂)) := by
          dsimp only [J_lam, closedPatchJetsSmul]
          rw [pow_zero, one_smul]
          apply (continuousMultilinearCurryFin0 ℝ Transverse (Transverse →L[ℝ] ℝ)).injective
          rw [LinearIsometryEquiv.apply_symm_apply, ← value_eq_curryFin0 J_grad0 (lam • w₂),
            J_grad0.value_eq hW2cl]
        rw [hEq1, hEq2, ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
        have hLip := norm_fderiv_sub_le_of_holderBudget (convex_ball (0 : Transverse) T.r_tan) hj2
          T.jets T.budget hW1cl hW2cl
        have hDist : dist (lam • w₁) (lam • w₂) = lam * dist w₁ w₂ := by
          rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hLamPos]
        rw [hDist] at hLip
        calc
          ‖fderiv ℝ T.a_tan (lam • w₁) - fderiv ℝ T.a_tan (lam • w₂)‖
            ≤ (T.K_tan * lam) * dist w₁ w₂ := by linarith
          _ ≤ (T.K_tan * lam) * ((1 + 2 * r_flat) * dist w₁ w₂ ^ β) :=
              mul_le_mul_of_nonneg_left (hDistPow w₁ w₂ hw₁ hw₂)
                (mul_nonneg T.K_tan_nonneg hLamPos.le)
          _ = H_lam * dist w₁ w₂ ^ β := by dsimp only [H_lam]; ring
      · have hNormSub : ‖J_lam.jet k w₁ - J_lam.jet k w₂‖ =
            lam ^ k * ‖T.jets.jet (k + 1) (lam • w₁) - T.jets.jet (k + 1) (lam • w₂)‖ := by
          dsimp only [J_lam, closedPatchJetsSmul, J_grad0, ClosedPatchJets.transfer,
            J_lo, closedPatchJetsOfLe, ClosedPatchJets.derivative]
          rw [← smul_sub, ← LinearIsometryEquiv.map_sub, norm_smul, Real.norm_eq_abs, abs_pow,
            abs_of_pos hLamPos, LinearIsometryEquiv.norm_map]
        rw [hNormSub]
        have hDist : dist (lam • w₁) (lam • w₂) = lam * dist w₁ w₂ := by
          rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hLamPos]
        rcases lt_or_eq_of_le hk1 with hk1Lt | hk1Eq
        · have hLip := norm_jet_sub_le_lipschitz_of_convex (convex_ball (0 : Transverse) T.r_tan)
            T.jets hBT (by omega : (k + 1) + 1 ≤ j) (subset_closure hW1cl) (subset_closure hW2cl)
          have hLip' : ‖T.jets.jet (k + 1) (lam • w₁) - T.jets.jet (k + 1) (lam • w₂)‖ ≤
              T.K_tan * (lam * dist w₁ w₂) := by
            rw [hDist] at hLip
            exact hLip.trans (mul_le_mul_of_nonneg_right (hMT_le (k + 2) (by omega)) (by positivity))
          calc
            lam ^ k * ‖T.jets.jet (k + 1) (lam • w₁) - T.jets.jet (k + 1) (lam • w₂)‖
              ≤ lam ^ k * (T.K_tan * (lam * dist w₁ w₂)) :=
                mul_le_mul_of_nonneg_left hLip' (by positivity)
            _ = (lam ^ (k + 1) * T.K_tan) * dist w₁ w₂ := by rw [pow_succ]; ring
            _ ≤ (lam * T.K_tan) * dist w₁ w₂ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (hPowLamGe (k + 1) (by omega)) T.K_tan_nonneg)
                  dist_nonneg
            _ ≤ (lam * T.K_tan) * ((1 + 2 * r_flat) * dist w₁ w₂ ^ β) :=
                mul_le_mul_of_nonneg_left (hDistPow w₁ w₂ hw₁ hw₂)
                  (mul_nonneg hLamPos.le T.K_tan_nonneg)
            _ = H_lam * dist w₁ w₂ ^ β := by dsimp only [H_lam]; ring
        · have hNeS : lam • w₁ ≠ lam • w₂ := fun h => hNe (smul_right_injective Transverse hLamPos.ne' h)
          have hInc := hBT.increment_le (lam • w₁) (subset_closure hW1cl) (lam • w₂)
            (subset_closure hW2cl) hNeS
          have hTopEq : T.jets.jet (k + 1) (lam • w₁) - T.jets.jet (k + 1) (lam • w₂) =
              hk1Eq ▸ (T.jets.jet j (lam • w₁) - T.jets.jet j (lam • w₂)) := by
            subst hk1Eq; rfl
          have hInc' : ‖T.jets.jet (k + 1) (lam • w₁) - T.jets.jet (k + 1) (lam • w₂)‖ ≤
              H_T * dist (lam • w₁) (lam • w₂) ^ β := by
            calc
              ‖T.jets.jet (k + 1) (lam • w₁) - T.jets.jet (k + 1) (lam • w₂)‖
                = ‖T.jets.jet j (lam • w₁) - T.jets.jet j (lam • w₂)‖ := by subst hk1Eq; rfl
              _ ≤ H_T * dist (lam • w₁) (lam • w₂) ^ β := hInc
          rw [hDist, Real.mul_rpow hLamPos.le dist_nonneg] at hInc'
          have hLamPow : lam ^ k * lam ^ β ≤ lam := by
            calc
              lam ^ k * lam ^ β ≤ lam * 1 :=
                  mul_le_mul (hPowLamGe k hkPos) (Real.rpow_le_one hLamPos.le hLamLe hβ₀)
                    (by positivity) hLamPos.le
              _ = lam := mul_one lam
          calc
            lam ^ k * ‖T.jets.jet (k + 1) (lam • w₁) - T.jets.jet (k + 1) (lam • w₂)‖
              ≤ lam ^ k * (H_T * (lam ^ β * dist w₁ w₂ ^ β)) :=
                mul_le_mul_of_nonneg_left hInc' (by positivity)
            _ = (lam ^ k * lam ^ β) * H_T * dist w₁ w₂ ^ β := by ring
            _ ≤ lam * T.K_tan * dist w₁ w₂ ^ β :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hLamPow hHT_le hBT.H_nonneg hLamPos.le)
                  (Real.rpow_nonneg dist_nonneg _)
            _ ≤ (1 + 2 * r_flat) * T.K_tan * lam * dist w₁ w₂ ^ β := by
                have hLe1 : lam * T.K_tan ≤ (1 + 2 * r_flat) * T.K_tan * lam := by
                  calc
                    lam * T.K_tan = 1 * (lam * T.K_tan) := (one_mul _).symm
                    _ ≤ (1 + 2 * r_flat) * (lam * T.K_tan) :=
                        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hLamPos.le T.K_tan_nonneg)
                    _ = (1 + 2 * r_flat) * T.K_tan * lam := by ring
                exact mul_le_mul_of_nonneg_right hLe1 (Real.rpow_nonneg dist_nonneg _)
    · rw [Finset.sum_range_succ']
      have hM0 : M_lam 0 = r_flat * T.K_tan * lam := rfl
      have hRest : (∑ m ∈ Finset.range k, M_lam (m + 1)) =
          lam * ∑ m ∈ Finset.range k, M_T (m + 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp [M_lam]
      have hSubSum : (∑ m ∈ Finset.range k, M_T (m + 2)) ≤ T.K_tan := by
        have hSub : (Finset.range k).image (fun m => m + 2) ⊆ Finset.range (j + 1) := by
          intro i hi
          rw [Finset.mem_image] at hi
          obtain ⟨m, hm, rfl⟩ := hi
          rw [Finset.mem_range] at hm ⊢
          omega
        have hImg := Finset.sum_image (f := M_T) (s := Finset.range k) (g := fun m => m + 2)
          (fun a _ b _ h => by dsimp only at h; omega)
        rw [← hImg]
        have hLeFull : ∑ x ∈ (Finset.range k).image (fun m => m + 2), M_T x ≤
            ∑ x ∈ Finset.range (j + 1), M_T x :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub fun i hi _ =>
            hBT.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        linarith [hBT.H_nonneg]
      rw [hM0, hRest]
      have hLamSum := mul_le_mul_of_nonneg_left hSubSum hLamPos.le
      dsimp only [H_lam]
      linarith
  have hLittle : LittleTop χ.jets β →
      LittleData (ball (0 : Transverse) r_flat) (fun w => fderiv ℝ T.a_tan (lam • w)) k β := by
    intro hLχ
    rcases Nat.eq_zero_or_pos k with hk0 | hkPos
    · subst hk0
      have hContG : ContinuousOn (fun w => fderiv ℝ T.a_tan (lam • w))
          (closure (ball (0 : Transverse) r_flat)) :=
        ((T.jets.contDiffOn.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn
          (by exact_mod_cast (by omega : 1 ≤ j))).congr (fun u hu =>
            (fderivWithin_of_isOpen isOpen_ball hu).symm)).comp
          ((continuous_const (y := lam)).smul
            (continuous_id : Continuous (fun w : Transverse => w))).continuousOn hMapCl
      refine ⟨closedPatchJetsZero isOpen_ball hContG (fun _ _ => rfl),
        littleTop_zero_of_lipschitz isOpen_ball hContG (fun _ _ => rfl) hβ₁
          (L := T.K_tan * lam) (mul_nonneg T.K_tan_nonneg hLamPos.le) ?_⟩
      intro w₁ hw₁ w₂ hw₂
      have hLip := norm_fderiv_sub_le_of_holderBudget (convex_ball (0 : Transverse) T.r_tan) hj2
        T.jets T.budget (hMapCl w₁ hw₁) (hMapCl w₂ hw₂)
      have hDist : dist (lam • w₁) (lam • w₂) = lam * dist w₁ w₂ := by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hLamPos]
      rw [hDist] at hLip
      linarith
    · have hLoL : LittleTop J_lo β :=
        littleTop_of_le_convex (convex_ball (0 : Transverse) T.r_tan) T.jets hβ₀ hβ₁ T.budget
          (T.little_of hLχ) hk1
      have hDerivL : LittleTop J_lo.derivative β := (littleTop_iff_derivative J_lo).mp hLoL
      have hGradL : LittleTop J_grad0 β :=
        littleTop_congr J_lo.derivative J_grad0 (fun w hw => hEqDeriv hw) hDerivL
      exact ⟨J_lam, littleTop_smul J_grad0 hrFlat hMapClCl hMapBall
        (by rw [abs_of_pos hLamPos]; exact hrScale.le) T.r_tan_pos hβ₀ hGradL⟩
  exact ⟨hHolder, hLittle⟩

lemma exists_area_sub_const (k : ℕ) {β r_flat : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hrFlat : 0 < r_flat) :
    ∃ C_area ≥ 0, ∀ {g : Transverse → Transverse →L[ℝ] ℝ} {B : ℝ},
      0 ≤ B → B ≤ (3 * r_flat + 2) / (2 * r_flat) →
      HolderData (ball (0 : Transverse) r_flat) g k β B →
      HolderData (ball (0 : Transverse) r_flat) (fun w => Real.sqrt (1 + ‖g w‖ ^ 2) - 1) k β
        (C_area * B) := by
  let B_max : ℝ := (3 * r_flat + 2) / (2 * r_flat)
  have hBmax0 : 0 ≤ B_max := by positivity
  obtain ⟨C_bil, hCbil0, hBil⟩ := exists_closedPatchJets_bilinear (E := Transverse) k
  obtain ⟨C_sq, hCsq0, hSqBd⟩ := holderData_norm_sq (E := Transverse) k
    (convex_ball (0 : Transverse) r_flat) hβ₀ hβ₁.le
  obtain ⟨B_sqrt, hBsqrt0, hSqrt⟩ := holderData_sqrt (E := Transverse) k
    β (1 : ℝ) (1 + C_sq * B_max ^ 2) hβ₀ hβ₁.le zero_lt_one (by positivity)
  obtain ⟨B_inv, hBinv0, hInv⟩ := holderData_inv (E := Transverse) k
    β (2 : ℝ) (1 + B_sqrt) hβ₀ hβ₁.le (by norm_num) (by positivity)
  refine ⟨C_bil * (C_sq * B_max) * B_inv, by positivity, fun {g} {B} hB0 hBLe hG => ?_⟩
  have hSqB : HolderData (ball (0 : Transverse) r_flat) (fun w => ‖g w‖ ^ 2) k β (C_sq * B ^ 2) :=
    hSqBd hB0 hG
  have hSqLin : HolderData (ball (0 : Transverse) r_flat) (fun w => ‖g w‖ ^ 2) k β
      ((C_sq * B_max) * B) :=
    holderData_mono hSqB (by
      have hSqLe : B ^ 2 ≤ B_max * B := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hBLe hB0
      calc
        C_sq * B ^ 2 ≤ C_sq * (B_max * B) := mul_le_mul_of_nonneg_left hSqLe hCsq0
        _ = (C_sq * B_max) * B := by ring)
  have hSqMax : HolderData (ball (0 : Transverse) r_flat) (fun w => ‖g w‖ ^ 2) k β
      (C_sq * B_max ^ 2) :=
    holderData_mono hSqB (mul_le_mul_of_nonneg_left (sq_le_sq₀ hB0 hBmax0 |>.mpr hBLe) hCsq0)
  have hP : HolderData (ball (0 : Transverse) r_flat) (fun w => 1 + ‖g w‖ ^ 2) k β
      (1 + C_sq * B_max ^ 2) :=
    holderData_congr (fun _ _ => rfl) (holderData_add
      (holderData_mono (holderData_const isOpen_ball (1 : ℝ) k) (le_of_eq norm_one)) hSqMax)
  have hPLower : ∀ w ∈ ball (0 : Transverse) r_flat, (1 : ℝ) ≤ 1 + ‖g w‖ ^ 2 := fun w _ =>
    by linarith [sq_nonneg ‖g w‖]
  have hSqrtP := hSqrt (convex_ball (0 : Transverse) r_flat) hPLower hP
  have hDenom : HolderData (ball (0 : Transverse) r_flat)
      (fun w => 1 + Real.sqrt (1 + ‖g w‖ ^ 2)) k β (1 + B_sqrt) :=
    holderData_congr (fun _ _ => rfl) (holderData_add
      (holderData_mono (holderData_const isOpen_ball (1 : ℝ) k) (le_of_eq norm_one)) hSqrtP)
  have hDenomLower : ∀ w ∈ ball (0 : Transverse) r_flat,
      (2 : ℝ) ≤ 1 + Real.sqrt (1 + ‖g w‖ ^ 2) := fun w hw => by
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + ‖g w‖ ^ 2) := by
      conv_lhs => rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (hPLower w hw)
    linarith
  have hDenomInv := hInv (convex_ball (0 : Transverse) r_flat) hDenomLower hDenom
  let mulB : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hMulNorm : ∀ a b : ℝ, ‖mulB a b‖ ≤ 1 * ‖a‖ * ‖b‖ := fun a b => by
    change ‖a * b‖ ≤ 1 * ‖a‖ * ‖b‖; rw [one_mul, norm_mul]
  rcases hSqLin with ⟨JsqL, hJsqL⟩
  rcases hDenomInv with ⟨Jinv, hJinv⟩
  have hProd := hBil mulB 1 zero_le_one hMulNorm (convex_ball (0 : Transverse) r_flat)
    JsqL Jinv hβ₀ hβ₁.le hJsqL hJinv
  have hEq : EqOn (fun w => mulB (‖g w‖ ^ 2) ((1 + Real.sqrt (1 + ‖g w‖ ^ 2))⁻¹))
      (fun w => Real.sqrt (1 + ‖g w‖ ^ 2) - 1) (ball (0 : Transverse) r_flat) := fun w hw => by
    change ‖g w‖ ^ 2 * (1 + Real.sqrt (1 + ‖g w‖ ^ 2))⁻¹ = Real.sqrt (1 + ‖g w‖ ^ 2) - 1
    have hPos : 0 < 1 + Real.sqrt (1 + ‖g w‖ ^ 2) := by linarith [hDenomLower w hw]
    have hSq : (Real.sqrt (1 + ‖g w‖ ^ 2) - 1) * (1 + Real.sqrt (1 + ‖g w‖ ^ 2)) = ‖g w‖ ^ 2 := by
      nlinarith [Real.mul_self_sqrt (show 0 ≤ 1 + ‖g w‖ ^ 2 by positivity)]
    rw [← div_eq_mul_inv]
    exact (eq_div_of_mul_eq hPos.ne' hSq).symm
  have hBdEq : C_bil * 1 * (C_sq * B_max * B) * B_inv = C_bil * (C_sq * B_max) * B_inv * B := by
    ring
  rw [hBdEq] at hProd
  exact holderData_congr hEq hProd

/-- Universal area-factor perturbation constant independent of `lam` and `T.K_tan`. -/
def areaSubConst (k : ℕ) (β r_flat : ℝ) : ℝ :=
  if h : 0 ≤ β ∧ β < 1 ∧ 0 < r_flat then
    Classical.choose (exists_area_sub_const k h.1 h.2.1 h.2.2) * (3 * r_flat + 2)
  else 0

lemma areaSubConst_nonneg (k : ℕ) (β r_flat : ℝ) : 0 ≤ areaSubConst k β r_flat := by
  dsimp only [areaSubConst]
  split_ifs with h
  · exact mul_nonneg (Classical.choose_spec (exists_area_sub_const k h.1 h.2.1 h.2.2)).1
      (by linarith [h.2.2])
  · exact le_rfl

/-- `C^{k+1, β}` estimate for the rescaled graph height `a_lam w = lam⁻¹ * T.a_tan (lam • w)`. -/
lemma holderData_a_lam {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    {χ : BoundaryChart U c R j β K} {w₀ : Transverse} (T : TangentGraph χ w₀)
    {k : ℕ} (hk : max 2 (k + 1) ≤ j) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {lam r_flat : ℝ} (hLamPos : 0 < lam) (hLamLe : lam ≤ 1) (hrFlat : 0 < r_flat)
    (hDom : 2 * lam * r_flat ≤ T.r_dom) (hLip : T.K_tan * lam * r_flat ≤ 1 / 2) :
    HolderData (ball (0 : Transverse) r_flat) (fun w => lam⁻¹ * T.a_tan (lam • w)) (k + 1) β
      (r_flat + (2 + 2 * r_flat) * T.K_tan) ∧
    (LittleTop χ.jets β →
      LittleData (ball (0 : Transverse) r_flat) (fun w => lam⁻¹ * T.a_tan (lam • w)) (k + 1) β) := by
  have hj2 : 2 ≤ j := le_trans (le_max_left 2 (k + 1)) hk
  have hk1 : k + 1 ≤ j := le_trans (le_max_right 2 (k + 1)) hk
  have hrScale : lam * r_flat < T.r_tan := by
    have : 0 < lam * r_flat := mul_pos hLamPos hrFlat
    linarith [T.r_dom_le_tan]
  have hMapBall : ∀ w ∈ ball (0 : Transverse) r_flat, lam • w ∈ ball (0 : Transverse) T.r_tan := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hLamPos]
    exact (mul_lt_mul_of_pos_left hw hLamPos).trans hrScale
  have hMapCl : ∀ w ∈ closure (ball (0 : Transverse) r_flat),
      lam • w ∈ ball (0 : Transverse) T.r_tan := by
    intro w hw
    have hwC : w ∈ closedBall (0 : Transverse) r_flat :=
      (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hw
    have hwN : ‖w‖ ≤ r_flat := by simpa [mem_closedBall, dist_zero_right] using hwC
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hLamPos]
    exact (mul_le_mul_of_nonneg_left hwN hLamPos.le).trans_lt hrScale
  have hMapClCl : ∀ w ∈ closure (ball (0 : Transverse) r_flat),
      lam • w ∈ closure (ball (0 : Transverse) T.r_tan) := fun w hw => subset_closure (hMapCl w hw)
  let J_smul := closedPatchJetsSmul (closedPatchJetsOfLe T.jets hk1) hrFlat hMapClCl hMapBall
    (by rw [abs_of_pos hLamPos]; exact hrScale.le) T.r_tan_pos
  let mulInv : ℝ →L[ℝ] ℝ := lam⁻¹ • ContinuousLinearMap.id ℝ ℝ
  let J_alam : ClosedPatchJets (ball (0 : Transverse) r_flat)
      (fun w => lam⁻¹ * T.a_tan (lam • w)) (k + 1) :=
    (closedPatchJetsCompCLM mulInv J_smul).transfer (fun _ _ => rfl)
  obtain ⟨M_T, H_T, hBT, hSumT⟩ := T.budget
  have hMT_le (m : ℕ) (hm : m ≤ j) : M_T m ≤ T.K_tan := by
    have h1 := Finset.single_le_sum
      (fun i hi => hBT.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    linarith [hBT.H_nonneg]
  have hHT_le : H_T ≤ T.K_tan := by
    have h0 : 0 ≤ ∑ i ∈ Finset.range (j + 1), M_T i :=
      Finset.sum_nonneg fun i hi => hBT.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    linarith
  have hALipCl : ∀ w ∈ closure (ball (0 : Transverse) r_flat),
      |lam⁻¹ * T.a_tan (lam • w)| ≤ (1 / 2 : ℝ) * ‖w‖ := by
    intro w hw
    have hLipCl : ∀ u ∈ closedBall (0 : Transverse) (lam * r_flat),
        ‖fderiv ℝ T.a_tan u‖ ≤ 1 / 2 := by
      intro u hu
      have huN : ‖u‖ ≤ lam * r_flat := by simpa [mem_closedBall, dist_zero_right] using hu
      have huBall : u ∈ ball (0 : Transverse) T.r_tan := by
        rw [Metric.mem_ball, dist_zero_right]
        exact huN.trans_lt hrScale
      have hLip0 := norm_fderiv_sub_le_of_holderBudget (convex_ball (0 : Transverse) T.r_tan) hj2
        T.jets T.budget huBall (Metric.mem_ball_self T.r_tan_pos)
      rw [T.fderiv_zero, sub_zero, dist_zero_right] at hLip0
      exact hLip0.trans ((mul_le_mul_of_nonneg_left huN T.K_tan_nonneg).trans (by linarith))
    have hDiffOnCl : ∀ u ∈ closedBall (0 : Transverse) (lam * r_flat),
        HasFDerivWithinAt T.a_tan (fderiv ℝ T.a_tan u)
          (closedBall (0 : Transverse) (lam * r_flat)) u := by
      intro u hu
      have huN : ‖u‖ ≤ lam * r_flat := by simpa [mem_closedBall, dist_zero_right] using hu
      have huBall : u ∈ ball (0 : Transverse) T.r_tan := by
        rw [Metric.mem_ball, dist_zero_right]
        exact huN.trans_lt hrScale
      have hDiffA : DifferentiableAt ℝ T.a_tan u :=
        ((T.jets.contDiffOn.of_le (by exact_mod_cast (by omega : 1 ≤ j))).differentiableOn
          one_ne_zero u huBall).differentiableAt (isOpen_ball.mem_nhds huBall)
      exact hDiffA.hasFDerivAt.hasFDerivWithinAt
    have h0Cl : (0 : Transverse) ∈ closedBall (0 : Transverse) (lam * r_flat) :=
      mem_closedBall_self (by positivity)
    have hwCl : lam • w ∈ closedBall (0 : Transverse) (lam * r_flat) := by
      have hwN : ‖w‖ ≤ r_flat := by
        have := (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hw
        simpa [mem_closedBall, dist_zero_right] using this
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hLamPos]
      exact mul_le_mul_of_nonneg_left hwN hLamPos.le
    have hMVT := (convex_closedBall (0 : Transverse) (lam * r_flat)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hDiffOnCl hLipCl h0Cl hwCl
    rw [T.a_zero, sub_zero, Real.norm_eq_abs, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_of_pos hLamPos] at hMVT
    rw [abs_mul, abs_of_pos (inv_pos.mpr hLamPos)]
    calc
      lam⁻¹ * |T.a_tan (lam • w)| ≤ lam⁻¹ * ((1 / 2 : ℝ) * (lam * ‖w‖)) :=
          mul_le_mul_of_nonneg_left hMVT (inv_nonneg.mpr hLamPos.le)
      _ = (1 / 2 : ℝ) * ‖w‖ := by field_simp [hLamPos.ne']
  have hDistPow (w₁ w₂ : Transverse)
      (hw₁ : w₁ ∈ closure (ball (0 : Transverse) r_flat))
      (hw₂ : w₂ ∈ closure (ball (0 : Transverse) r_flat)) :
      dist w₁ w₂ ≤ (1 + 2 * r_flat) * dist w₁ w₂ ^ β := by
    have hw₁N : ‖w₁‖ ≤ r_flat := by
      have := (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hw₁
      simpa [mem_closedBall, dist_zero_right] using this
    have hw₂N : ‖w₂‖ ≤ r_flat := by
      have := (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hw₂
      simpa [mem_closedBall, dist_zero_right] using this
    have hDistBd : dist w₁ w₂ ≤ 2 * r_flat := by
      calc
        dist w₁ w₂ ≤ dist w₁ 0 + dist 0 w₂ := dist_triangle _ _ _
        _ = ‖w₁‖ + ‖w₂‖ := by simp [dist_zero_right, dist_zero_left]
        _ ≤ r_flat + r_flat := add_le_add hw₁N hw₂N
        _ = 2 * r_flat := by ring
    rcases eq_or_lt_of_le (dist_nonneg (x := w₁) (y := w₂)) with h0 | hPos
    · rw [← h0]; positivity
    · have hExpPos : 0 ≤ 1 - β := sub_nonneg.mpr hβ₁.le
      have hPow1B : dist w₁ w₂ ^ (1 - β) ≤ 1 + 2 * r_flat := by
        have h1 : dist w₁ w₂ ^ (1 - β) ≤ (2 * r_flat) ^ (1 - β) :=
          Real.rpow_le_rpow dist_nonneg hDistBd hExpPos
        rcases le_total (2 * r_flat) 1 with hLe1 | hGe1
        · exact h1.trans ((Real.rpow_le_one (by positivity) hLe1 hExpPos).trans (by linarith))
        · exact h1.trans ((Real.rpow_le_self_of_one_le hGe1 (sub_le_self 1 hβ₀)).trans (by linarith))
      have hSplit : dist w₁ w₂ = dist w₁ w₂ ^ (1 - β) * dist w₁ w₂ ^ β := by
        rw [← Real.rpow_add hPos, sub_add_cancel, Real.rpow_one]
      conv_lhs => rw [hSplit]
      exact mul_le_mul_of_nonneg_right hPow1B (Real.rpow_nonneg (dist_nonneg (x := w₁) (y := w₂)) β)
  let M_a : ℕ → ℝ := fun m => if m = 0 then (1 / 2 : ℝ) * r_flat else M_T m
  let H_a : ℝ := (1 + 2 * r_flat) * T.K_tan
  have hHolderRaw : HolderData (ball (0 : Transverse) r_flat)
      (fun w => lam⁻¹ * T.a_tan (lam • w)) (k + 1) β
      ((1 / 2 : ℝ) * r_flat + (2 + 2 * r_flat) * T.K_tan) := by
    refine ⟨J_alam, M_a, H_a, ⟨?_, mul_nonneg (by positivity) T.K_tan_nonneg, ?_, ?_⟩, ?_⟩
    · intro m hm
      dsimp only [M_a]
      split_ifs
      · positivity
      · exact hBT.M_nonneg m (by omega)
    · intro m hm w hw
      rcases Nat.eq_zero_or_pos m with rfl | hmPos
      · have hW0 : ‖w‖ ≤ r_flat := by
          have := (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hw
          simpa [mem_closedBall, dist_zero_right] using this
        have hEq0 : J_alam.jet 0 w =
            (continuousMultilinearCurryFin0 ℝ Transverse ℝ).symm (lam⁻¹ * T.a_tan (lam • w)) := by
          have hJet0 : T.jets.jet 0 (lam • w) =
              (continuousMultilinearCurryFin0 ℝ Transverse ℝ).symm (T.a_tan (lam • w)) := by
            rw [← T.jets.value_eq (hMapCl w hw), value_eq_curryFin0]
            exact ((continuousMultilinearCurryFin0 ℝ Transverse ℝ).symm_apply_apply _).symm
          dsimp only [J_alam, ClosedPatchJets.transfer, closedPatchJetsCompCLM, J_smul,
            closedPatchJetsSmul, closedPatchJetsOfLe]
          ext v
          simp only [mulInv, ContinuousLinearMap.compContinuousMultilinearMap_coe, FunLike.coe_smul,
            ContinuousLinearMap.coe_id', Pi.smul_apply, id_eq, Function.comp_apply,
            smul_eq_mul]
          rw [hJet0, pow_zero, one_mul]
          simp
        rw [hEq0, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
        simpa [M_a] using (hALipCl w hw).trans (mul_le_mul_of_nonneg_left hW0 (by norm_num))
      · have hPosM : m ≠ 0 := by omega
        simp only [M_a, ite_eq_right_iff.mpr (fun h => absurd h hPosM)]
        have hNormJet : ‖J_alam.jet m w‖ = lam ^ (m - 1) * ‖T.jets.jet m (lam • w)‖ := by
          dsimp only [J_alam, ClosedPatchJets.transfer, closedPatchJetsCompCLM, J_smul,
            closedPatchJetsSmul, closedPatchJetsOfLe, mulInv]
          have hComp : ((lam⁻¹ • ContinuousLinearMap.id ℝ ℝ).compContinuousMultilinearMap
              ((lam ^ m) • T.jets.jet m (lam • w))) =
              (lam⁻¹ * lam ^ m) • T.jets.jet m (lam • w) := by
            ext v
            simp [smul_eq_mul]
            ring
          change ‖((lam⁻¹ • ContinuousLinearMap.id ℝ ℝ).compContinuousMultilinearMap
              ((lam ^ m) • T.jets.jet m (lam • w)))‖ = _
          rw [hComp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hLamPos.le)
            (pow_nonneg hLamPos.le _))]
          have hPowEq : lam⁻¹ * lam ^ m = lam ^ (m - 1) := by
            obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hPosM
            rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hLamPos.ne', one_mul]
            simp
          rw [hPowEq]
        rw [hNormJet]
        have hPowLe1 : lam ^ (m - 1) ≤ 1 := pow_le_one₀ hLamPos.le hLamLe
        calc
          lam ^ (m - 1) * ‖T.jets.jet m (lam • w)‖
            ≤ 1 * M_T m :=
              mul_le_mul hPowLe1 (hBT.jet_le m (by omega) (lam • w) (hMapClCl w hw))
                (norm_nonneg _) zero_le_one
          _ = M_T m := one_mul _
    · intro w₁ hw₁ w₂ hw₂ hNe
      have hNormSub : ‖J_alam.jet (k + 1) w₁ - J_alam.jet (k + 1) w₂‖ =
          lam ^ k * ‖T.jets.jet (k + 1) (lam • w₁) - T.jets.jet (k + 1) (lam • w₂)‖ := by
        dsimp only [J_alam, ClosedPatchJets.transfer, closedPatchJetsCompCLM, J_smul,
          closedPatchJetsSmul, closedPatchJetsOfLe, mulInv]
        have hEq (w : Transverse) :
            ((lam⁻¹ • ContinuousLinearMap.id ℝ ℝ).compContinuousMultilinearMap
              ((lam ^ (k + 1)) • T.jets.jet (k + 1) (lam • w))) =
              lam ^ k • T.jets.jet (k + 1) (lam • w) := by
          ext v
          simp only [smul_eq_mul, smul_apply, ContinuousLinearMap.compContinuousMultilinearMap_coe,
            FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply, id_eq,
            Function.comp_apply]
          have hCoef : lam⁻¹ * (lam ^ (k + 1) * (T.jets.jet (k + 1) (lam • w)) v) =
              lam ^ k * (T.jets.jet (k + 1) (lam • w)) v := by
            calc
              lam⁻¹ * (lam ^ (k + 1) * (T.jets.jet (k + 1) (lam • w)) v)
                = (lam⁻¹ * lam) * (lam ^ k * (T.jets.jet (k + 1) (lam • w)) v) := by
                    rw [pow_succ']; ring
              _ = lam ^ k * (T.jets.jet (k + 1) (lam • w)) v := by
                    rw [inv_mul_cancel₀ hLamPos.ne', one_mul]
          exact hCoef
        change ‖((lam⁻¹ • ContinuousLinearMap.id ℝ ℝ).compContinuousMultilinearMap
              ((lam ^ (k + 1)) • T.jets.jet (k + 1) (lam • w₁))) -
            ((lam⁻¹ • ContinuousLinearMap.id ℝ ℝ).compContinuousMultilinearMap
              ((lam ^ (k + 1)) • T.jets.jet (k + 1) (lam • w₂)))‖ = _
        have hSubEq : lam ^ k • T.jets.jet (k + 1) (lam • w₁) -
              lam ^ k • T.jets.jet (k + 1) (lam • w₂) =
            lam ^ k • (T.jets.jet (k + 1) (lam • w₁) - T.jets.jet (k + 1) (lam • w₂)) :=
          (smul_sub (lam ^ k) _ _).symm
        rw [hEq w₁, hEq w₂, hSubEq, norm_smul, Real.norm_eq_abs, abs_pow,
          abs_of_pos hLamPos]
      rw [hNormSub]
      have hDist : dist (lam • w₁) (lam • w₂) = lam * dist w₁ w₂ := by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hLamPos]
      rcases lt_or_eq_of_le hk1 with hk1Lt | hk1Eq
      · have hLip := norm_jet_sub_le_lipschitz_of_convex (convex_ball (0 : Transverse) T.r_tan)
          T.jets hBT (by omega : (k + 1) + 1 ≤ j) (hMapClCl w₁ hw₁) (hMapClCl w₂ hw₂)
        have hLip' : ‖T.jets.jet (k + 1) (lam • w₁) - T.jets.jet (k + 1) (lam • w₂)‖ ≤
            T.K_tan * (lam * dist w₁ w₂) := by
          rw [hDist] at hLip
          exact hLip.trans (mul_le_mul_of_nonneg_right (hMT_le (k + 2) (by omega)) (by positivity))
        have hPowLe1 : lam ^ (k + 1) ≤ 1 := pow_le_one₀ hLamPos.le hLamLe
        calc
          lam ^ k * ‖T.jets.jet (k + 1) (lam • w₁) - T.jets.jet (k + 1) (lam • w₂)‖
            ≤ lam ^ k * (T.K_tan * (lam * dist w₁ w₂)) :=
              mul_le_mul_of_nonneg_left hLip' (by positivity)
          _ = lam ^ (k + 1) * T.K_tan * dist w₁ w₂ := by rw [pow_succ]; ring
          _ ≤ 1 * T.K_tan * dist w₁ w₂ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hPowLe1 T.K_tan_nonneg) dist_nonneg
          _ ≤ T.K_tan * ((1 + 2 * r_flat) * dist w₁ w₂ ^ β) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left (hDistPow w₁ w₂ hw₁ hw₂) T.K_tan_nonneg
          _ = H_a * dist w₁ w₂ ^ β := by dsimp only [H_a]; ring
      · have hNeS : lam • w₁ ≠ lam • w₂ := fun h => hNe (smul_right_injective Transverse hLamPos.ne' h)
        have hInc := hBT.increment_le (lam • w₁) (hMapClCl w₁ hw₁) (lam • w₂)
          (hMapClCl w₂ hw₂) hNeS
        have hInc' : ‖T.jets.jet (k + 1) (lam • w₁) - T.jets.jet (k + 1) (lam • w₂)‖ ≤
            H_T * dist (lam • w₁) (lam • w₂) ^ β := by
          calc
            ‖T.jets.jet (k + 1) (lam • w₁) - T.jets.jet (k + 1) (lam • w₂)‖
              = ‖T.jets.jet j (lam • w₁) - T.jets.jet j (lam • w₂)‖ := by subst hk1Eq; rfl
            _ ≤ H_T * dist (lam • w₁) (lam • w₂) ^ β := hInc
        rw [hDist, Real.mul_rpow hLamPos.le dist_nonneg] at hInc'
        have hLamPow : lam ^ k * lam ^ β ≤ 1 :=
          mul_le_one₀ (pow_le_one₀ hLamPos.le hLamLe) (Real.rpow_nonneg hLamPos.le _)
            (Real.rpow_le_one hLamPos.le hLamLe hβ₀)
        calc
          lam ^ k * ‖T.jets.jet (k + 1) (lam • w₁) - T.jets.jet (k + 1) (lam • w₂)‖
            ≤ lam ^ k * (H_T * (lam ^ β * dist w₁ w₂ ^ β)) :=
              mul_le_mul_of_nonneg_left hInc' (by positivity)
          _ = (lam ^ k * lam ^ β) * H_T * dist w₁ w₂ ^ β := by ring
          _ ≤ 1 * T.K_tan * dist w₁ w₂ ^ β :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hLamPow hHT_le hBT.H_nonneg zero_le_one)
                (Real.rpow_nonneg dist_nonneg _)
          _ ≤ H_a * dist w₁ w₂ ^ β := by
              rw [one_mul]; dsimp only [H_a]
              exact mul_le_mul_of_nonneg_right (by nlinarith [hrFlat, T.K_tan_nonneg])
                (Real.rpow_nonneg dist_nonneg _)
    · rw [Finset.sum_range_succ']
      have hM0 : M_a 0 = (1 / 2 : ℝ) * r_flat := rfl
      have hRest : (∑ m ∈ Finset.range (k + 1), M_a (m + 1)) =
          ∑ m ∈ Finset.range (k + 1), M_T (m + 1) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        simp [M_a]
      have hSubSum : (∑ m ∈ Finset.range (k + 1), M_T (m + 1)) ≤ T.K_tan := by
        have hSub : (Finset.range (k + 1)).image (fun m => m + 1) ⊆ Finset.range (j + 1) := by
          intro i hi
          rw [Finset.mem_image] at hi
          obtain ⟨m, hm, rfl⟩ := hi
          rw [Finset.mem_range] at hm ⊢
          omega
        have hImg := Finset.sum_image (f := M_T) (s := Finset.range (k + 1)) (g := fun m => m + 1)
          (fun a _ b _ h => Nat.succ.inj h)
        rw [← hImg]
        have hLeFull : ∑ x ∈ (Finset.range (k + 1)).image (fun m => m + 1), M_T x ≤
            ∑ x ∈ Finset.range (j + 1), M_T x :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub fun i hi _ =>
            hBT.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        linarith [hBT.H_nonneg]
      rw [hM0, hRest]
      dsimp only [H_a]
      linarith
  have hHolder : HolderData (ball (0 : Transverse) r_flat) (fun w => lam⁻¹ * T.a_tan (lam • w))
      (k + 1) β (r_flat + (2 + 2 * r_flat) * T.K_tan) :=
    holderData_mono hHolderRaw (by linarith)
  have hLittle : LittleTop χ.jets β →
      LittleData (ball (0 : Transverse) r_flat) (fun w => lam⁻¹ * T.a_tan (lam • w)) (k + 1) β := by
    intro hLχ
    have hLoL : LittleTop (closedPatchJetsOfLe T.jets hk1) β :=
      littleTop_of_le_convex (convex_ball (0 : Transverse) T.r_tan) T.jets hβ₀ hβ₁ T.budget
        (T.little_of hLχ) hk1
    have hSmulL := littleTop_smul (closedPatchJetsOfLe T.jets hk1) hrFlat hMapClCl hMapBall
      (by rw [abs_of_pos hLamPos]; exact hrScale.le) T.r_tan_pos hβ₀ hLoL
    exact ⟨J_alam, littleTop_congr (closedPatchJetsCompCLM mulInv J_smul) J_alam (fun _ _ => rfl)
      (littleTop_closedPatchJetsCompCLM mulInv hSmulL)⟩
  exact ⟨hHolder, hLittle⟩

/-- `HolderData` and `LittleData` for the identity map on `ball 0 r`. -/
lemma holderData_id_ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (k : ℕ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    HolderData (ball (0 : E) r) (id : E → E) k β (4 * r + 4) ∧
    LittleData (ball (0 : E) r) (id : E → E) k β := by
  have hBdCl : ∀ x ∈ closure (ball (0 : E) r), ‖x‖ ≤ r := fun x hx => by
    have := (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hx
    simpa [mem_closedBall, dist_zero_right] using this
  have hIdDerH : ∀ m : ℕ, HolderData (ball (0 : E) r) (id : E → E) (m + 1) β (r + 1) := by
    intro m
    have hIdNorm : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
    exact holderData_mono
      (holderData_ofFDeriv continuousOn_id (fun _ _ => rfl)
        (fun x _ => (hasFDerivAt_id x).hasFDerivWithinAt) hr.le hBdCl
        (holderData_const isOpen_ball (ContinuousLinearMap.id ℝ E) m))
      (by linarith)
  have hIdDerL : ∀ m : ℕ, LittleData (ball (0 : E) r) (id : E → E) (m + 1) β := by
    intro m
    exact littleData_ofFDeriv continuousOn_id (fun _ _ => rfl)
      (fun x _ => (hasFDerivAt_id x).hasFDerivWithinAt)
      (littleData_const isOpen_ball (ContinuousLinearMap.id ℝ E) m)
  cases k with
  | zero =>
    have h1 := hIdDerH 0
    have hLe := holderData_ofLe_convex (convex_ball (0 : E) r) (Nat.zero_le 1) hβ₀ hβ₁.le h1
    obtain ⟨J1, hJ1⟩ := h1
    have hL0 : LittleData (ball (0 : E) r) (id : E → E) 0 β :=
      ⟨closedPatchJetsOfLe J1 (Nat.zero_le 1),
        littleTop_of_lt_convex (convex_ball (0 : E) r) J1 hβ₀ hβ₁ hJ1 Nat.zero_lt_one⟩
    exact ⟨holderData_mono hLe (by linarith), hL0⟩
  | succ m =>
    exact ⟨holderData_mono (hIdDerH m) (by linarith), hIdDerL m⟩

lemma iteratedFDeriv_sub_const_right {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {p₀ : E} {r : ℝ}
    (_hr : 0 < r) {n : ℕ} (hg : ContDiffOn ℝ n g (ball (0 : E) r)) :
    ∀ m ≤ n, ∀ x ∈ ball p₀ r,
      iteratedFDeriv ℝ m (fun y => g (y - p₀)) x = iteratedFDeriv ℝ m g (x - p₀) := by
  have hSubMem : ∀ x ∈ ball p₀ r, x - p₀ ∈ ball (0 : E) r := by
    intro x hx
    simpa [Metric.mem_ball, dist_eq_norm] using hx
  intro m
  induction m with
  | zero =>
    intro _ x _
    ext v
    simp [iteratedFDeriv_zero_apply]
  | succ m ih =>
    intro hm1 x hx
    have hXP := hSubMem x hx
    have hDiffW := hg.differentiableOn_iteratedFDerivWithin
      (by exact_mod_cast (by omega : m < n)) isOpen_ball.uniqueDiffOn (x - p₀) hXP
    have hDiffWAt : DifferentiableAt ℝ (iteratedFDerivWithin ℝ m g (ball (0 : E) r)) (x - p₀) :=
      hDiffW.differentiableAt (isOpen_ball.mem_nhds hXP)
    have hEv : iteratedFDeriv ℝ m g =ᶠ[𝓝 (x - p₀)]
        iteratedFDerivWithin ℝ m g (ball (0 : E) r) := by
      filter_upwards [isOpen_ball.mem_nhds hXP] with y hy
      exact (iteratedFDerivWithin_of_isOpen m isOpen_ball hy).symm
    have hDiffAt : DifferentiableAt ℝ (iteratedFDeriv ℝ m g) (x - p₀) :=
      hDiffWAt.congr_of_eventuallyEq hEv
    have hChain := hDiffAt.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p₀)
    have hEqG : iteratedFDeriv ℝ m (fun y => g (y - p₀)) =ᶠ[𝓝 x]
        fun y => iteratedFDeriv ℝ m g (y - p₀) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact ih (Nat.le_of_succ_le hm1) y hy
    have hFder := (hChain.congr_of_eventuallyEq hEqG).fderiv
    ext v
    rw [iteratedFDeriv_succ_apply_left, hFder]
    simp [iteratedFDeriv_succ_apply_left]

/-- Translate `ClosedPatchJets (ball 0 r) g k` to `ball p₀ r` via `x ↦ g (x - p₀)`. -/
def closedPatchJetsTranslateSub {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (p₀ : E) {r : ℝ} (hr : 0 < r) {k : ℕ}
    (J : ClosedPatchJets (ball (0 : E) r) g k) :
    ClosedPatchJets (ball p₀ r) (fun x => g (x - p₀)) k where
  isOpen := isOpen_ball
  contDiffOn := J.contDiffOn.comp (contDiff_id.sub contDiff_const).contDiffOn
    (fun x hx => by simpa [Metric.mem_ball, dist_eq_norm] using hx)
  jet m x := J.jet m (x - p₀)
  continuous m hm :=
    (J.continuous m hm).comp (continuous_id.sub continuous_const).continuousOn
      (fun x hx => by
        have hxC : x ∈ closedBall p₀ r :=
          (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hx
        have hxN : x - p₀ ∈ closedBall (0 : E) r := by
          simpa [mem_closedBall, dist_eq_norm] using hxC
        rwa [closure_ball (0 : E) hr.ne'])
  agree m hm x hx := by
    dsimp only
    have hx' : x - p₀ ∈ ball (0 : E) r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    rw [iteratedFDerivWithin_of_isOpen m isOpen_ball hx, J.agree m hm hx',
      iteratedFDerivWithin_of_isOpen m isOpen_ball hx']
    exact (iteratedFDeriv_sub_const_right hr J.contDiffOn m hm x hx).symm

lemma holderData_translateSub_ball {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (p₀ : E) {r : ℝ} (hr : 0 < r) {g : E → F}
    {k : ℕ} {β B : ℝ} (hg : HolderData (ball (0 : E) r) g k β B) :
    HolderData (ball p₀ r) (fun x => g (x - p₀)) k β B := by
  obtain ⟨J, M, H, hB, hSum⟩ := hg
  have hSubCl : ∀ x ∈ closure (ball p₀ r), x - p₀ ∈ closure (ball (0 : E) r) := fun x hx => by
    have hxC : x ∈ closedBall p₀ r :=
      (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hx
    have hxN : x - p₀ ∈ closedBall (0 : E) r := by simpa [mem_closedBall, dist_eq_norm] using hxC
    rwa [closure_ball (0 : E) hr.ne']
  refine ⟨closedPatchJetsTranslateSub p₀ hr J, M, H, ⟨hB.M_nonneg, hB.H_nonneg, ?_, ?_⟩, hSum⟩
  · intro m hm x hx
    exact hB.jet_le m hm (x - p₀) (hSubCl x hx)
  · intro x hx y hy hxy
    have hDist : dist (x - p₀) (y - p₀) = dist x y := by simp [dist_eq_norm]
    have hNe : x - p₀ ≠ y - p₀ := fun h => hxy (sub_left_inj.mp h)
    simpa [closedPatchJetsTranslateSub, hDist] using
      hB.increment_le (x - p₀) (hSubCl x hx) (y - p₀) (hSubCl y hy) hNe

lemma littleData_translateSub_ball {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (p₀ : E) {r : ℝ} (hr : 0 < r) {g : E → F}
    {k : ℕ} {β : ℝ} (hg : LittleData (ball (0 : E) r) g k β) :
    LittleData (ball p₀ r) (fun x => g (x - p₀)) k β := by
  obtain ⟨J, hJ⟩ := hg
  have hSubCl : ∀ x ∈ closure (ball p₀ r), x - p₀ ∈ closure (ball (0 : E) r) := fun x hx => by
    have hxC : x ∈ closedBall p₀ r :=
      (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hx
    have hxN : x - p₀ ∈ closedBall (0 : E) r := by simpa [mem_closedBall, dist_eq_norm] using hxC
    rwa [closure_ball (0 : E) hr.ne']
  refine ⟨closedPatchJetsTranslateSub p₀ hr J, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hMod⟩ := hJ ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  have hDist : dist (x - p₀) (y - p₀) = dist x y := by simp [dist_eq_norm]
  simpa [closedPatchJetsTranslateSub, hDist] using
    hMod (x - p₀) (hSubCl x hx) (y - p₀) (hSubCl y hy) (by simpa [hDist] using hxy)

/-- Scaled tangent-plane boundary flattening diffeomorphism and all geometric/analytic bounds
required by Lemma A.5. -/
structure ScaledFlattening {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    {χ : BoundaryChart U c R j β K} {w₀ : Transverse} (T : TangentGraph χ w₀)
    (k : ℕ) (lam r_flat : ℝ) where
  order_le : max 2 (k + 1) ≤ j
  beta_nonneg : 0 ≤ β
  beta_lt_one : β < 1
  lam_pos : 0 < lam
  lam_le : lam ≤ 1
  r_flat_pos : 0 < r_flat
  scale_dom : 2 * lam * r_flat ≤ T.r_dom
  scale_lip : T.K_tan * lam * r_flat ≤ 1 / 2
  a_lam : Transverse → ℝ
  theta : Cartesian → Cartesian
  theta_inv : Cartesian → Cartesian
  psi : Cartesian → Cartesian
  psi_inv : Cartesian → Cartesian
  M_fwd : Cartesian → Tensor
  J : Cartesian → Tensor
  area_lam : Transverse → ℝ
  a_lam_def : ∀ w, a_lam w = lam⁻¹ * T.a_tan (lam • w)
  theta_def : ∀ y, theta y = y + a_lam (horizontal y) • basis3 2
  theta_inv_def : ∀ z, theta_inv z = z - a_lam (horizontal z) • basis3 2
  psi_def : ∀ y, psi y = T.p₀ + T.e_rot.symm (lam • theta y)
  psi_inv_def : ∀ x, psi_inv x = theta_inv (lam⁻¹ • T.e_rot (x - T.p₀))
  M_fwd_def : ∀ y, M_fwd y = ContinuousLinearMap.id ℝ Cartesian +
    (ContinuousLinearMap.smulRight (fderiv ℝ T.a_tan (lam • horizontal y)) (basis3 2)).comp
      horizontalCLM
  J_def : ∀ y, J y = ContinuousLinearMap.id ℝ Cartesian -
    (ContinuousLinearMap.smulRight (fderiv ℝ T.a_tan (lam • horizontal y)) (basis3 2)).comp
      horizontalCLM
  area_lam_def : ∀ w, area_lam w = Real.sqrt (1 + ‖fderiv ℝ T.a_tan (lam • w)‖ ^ 2)
  theta_inv_comp : ∀ y, theta_inv (theta y) = y
  theta_comp_inv : ∀ z, theta (theta_inv z) = z
  psi_inv_comp : ∀ y, psi_inv (psi y) = y
  psi_comp_inv : ∀ x, psi (psi_inv x) = x
  M_fwd_comp_J : ∀ y, (M_fwd y).comp (J y) = ContinuousLinearMap.id ℝ Cartesian
  J_comp_M_fwd : ∀ y, (J y).comp (M_fwd y) = ContinuousLinearMap.id ℝ Cartesian
  M_fwd_det : ∀ y, (M_fwd y).det = 1
  J_det : ∀ y, (J y).det = 1
  a_lam_lip : ∀ w ∈ ball (0 : Transverse) r_flat, |a_lam w| ≤ (1 / 2 : ℝ) * ‖w‖
  psi_maps_ball : MapsTo psi (ball (0 : Cartesian) r_flat) (ball T.p₀ (2 * lam * r_flat))
  psi_maps_dom : MapsTo psi (ball (0 : Cartesian) r_flat) (ball c R)
  psi_mem_U_iff : ∀ y ∈ ball (0 : Cartesian) r_flat, psi y ∈ U ↔ y ∈ flatHalfSpace
  psi_maps_half : MapsTo psi (flatHalfSpace ∩ ball (0 : Cartesian) r_flat) (U ∩ ball c R)
  psi_inj : Function.Injective psi
  psi_inv_maps_ball : MapsTo psi_inv (ball T.p₀ (lam * r_flat / 4)) (ball (0 : Cartesian) (r_flat / 2))
  psi_inv_maps_half :
    MapsTo psi_inv (U ∩ ball T.p₀ (lam * r_flat / 4)) (flatHalfSpace ∩ ball (0 : Cartesian) (r_flat / 2))
  psi_inv_preimage_ball :
    ∀ x : Cartesian, psi_inv x ∈ ball (0 : Cartesian) r_flat → x ∈ ball T.p₀ (2 * lam * r_flat)
  psi_hasFDerivAt : ∀ y ∈ ball (0 : Cartesian) r_flat,
    HasFDerivAt psi ((lam • T.e_rot.symm.toContinuousLinearMap).comp (M_fwd y)) y
  psi_abs_det_fderiv : ∀ y ∈ ball (0 : Cartesian) r_flat, |(fderiv ℝ psi y).det| = lam ^ 3
  psi_inv_hasFDerivAt : ∀ x : Cartesian, psi_inv x ∈ ball (0 : Cartesian) r_flat →
    HasFDerivAt psi_inv ((lam⁻¹ • J (psi_inv x)).comp T.e_rot.toContinuousLinearMap) x
  psi_wall_eq : ∀ w : Transverse,
    psi (toFlatPlane w 0) = T.p₀ + T.e_rot.symm (toFlatPlane (lam • w) (T.a_tan (lam • w)))
  psi_inv_wall_eq : ∀ u : Transverse,
    psi_inv (T.p₀ + T.e_rot.symm (toFlatPlane u (T.a_tan u))) = toFlatPlane (lam⁻¹ • u) 0
  grad_a_holder :
    HolderData (ball (0 : Transverse) r_flat) (fun w => fderiv ℝ T.a_tan (lam • w)) k β
      ((3 * r_flat + 2) * T.K_tan * lam)
  grad_a_little : LittleTop χ.jets β →
    LittleData (ball (0 : Transverse) r_flat) (fun w => fderiv ℝ T.a_tan (lam • w)) k β
  M_fwd_sub_holder :
    HolderData (ball (0 : Cartesian) r_flat) (fun y => M_fwd y - ContinuousLinearMap.id ℝ Cartesian) k β
      ((3 * r_flat + 2) * T.K_tan * lam)
  M_fwd_sub_little : LittleTop χ.jets β →
    LittleData (ball (0 : Cartesian) r_flat) (fun y => M_fwd y - ContinuousLinearMap.id ℝ Cartesian) k β
  J_sub_holder :
    HolderData (ball (0 : Cartesian) r_flat) (fun y => J y - ContinuousLinearMap.id ℝ Cartesian) k β
      ((3 * r_flat + 2) * T.K_tan * lam)
  J_sub_little : LittleTop χ.jets β →
    LittleData (ball (0 : Cartesian) r_flat) (fun y => J y - ContinuousLinearMap.id ℝ Cartesian) k β
  J_adj_sub_holder :
    HolderData (ball (0 : Cartesian) r_flat)
      (fun y => ContinuousLinearMap.adjoint (J y) - ContinuousLinearMap.id ℝ Cartesian) k β
      ((3 * r_flat + 2) * T.K_tan * lam)
  J_adj_sub_little : LittleTop χ.jets β →
    LittleData (ball (0 : Cartesian) r_flat)
      (fun y => ContinuousLinearMap.adjoint (J y) - ContinuousLinearMap.id ℝ Cartesian) k β
  J_holder :
    HolderData (ball (0 : Cartesian) r_flat) J k β (1 + (3 * r_flat + 2) * T.K_tan * lam)
  J_little : LittleTop χ.jets β → LittleData (ball (0 : Cartesian) r_flat) J k β
  area_sub_holder :
    HolderData (ball (0 : Transverse) r_flat) (fun w => area_lam w - 1) k β
      (areaSubConst k β r_flat * (T.K_tan * lam))
  area_sub_little : LittleTop χ.jets β →
    LittleData (ball (0 : Transverse) r_flat) (fun w => area_lam w - 1) k β
  psi_holder : ∃ B_psi ≥ 0, HolderData (ball (0 : Cartesian) r_flat) psi (k + 1) β B_psi
  psi_little : LittleTop χ.jets β → LittleData (ball (0 : Cartesian) r_flat) psi (k + 1) β
  psi_inv_holder :
    ∃ B_inv ≥ 0, HolderData (ball T.p₀ (lam * r_flat / 4)) psi_inv (k + 1) β B_inv
  psi_inv_little : LittleTop χ.jets β →
    LittleData (ball T.p₀ (lam * r_flat / 4)) psi_inv (k + 1) β

/-- Construct the canonical `ScaledFlattening` from a `TangentGraph`. -/
def ScaledFlattening.ofTangentGraph {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ}
    {β K : ℝ} {χ : BoundaryChart U c R j β K} {w₀ : Transverse} (T : TangentGraph χ w₀)
    (k : ℕ) (hk : max 2 (k + 1) ≤ j) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {lam r_flat : ℝ} (hLamPos : 0 < lam) (hLamLe : lam ≤ 1) (hrFlat : 0 < r_flat)
    (hDom : 2 * lam * r_flat ≤ T.r_dom) (hLip : T.K_tan * lam * r_flat ≤ 1 / 2) :
    ScaledFlattening T k lam r_flat := by
  have hj2 : 2 ≤ j := le_trans (le_max_left 2 (k + 1)) hk
  have hk1 : k + 1 ≤ j := le_trans (le_max_right 2 (k + 1)) hk
  let a_lam : Transverse → ℝ := fun w => lam⁻¹ * T.a_tan (lam • w)
  let theta : Cartesian → Cartesian := fun y => y + a_lam (horizontal y) • basis3 2
  let theta_inv : Cartesian → Cartesian := fun z => z - a_lam (horizontal z) • basis3 2
  let psi : Cartesian → Cartesian := fun y => T.p₀ + T.e_rot.symm (lam • theta y)
  let psi_inv : Cartesian → Cartesian := fun x => theta_inv (lam⁻¹ • T.e_rot (x - T.p₀))
  let M_fwd : Cartesian → Tensor := fun y => ContinuousLinearMap.id ℝ Cartesian +
    (ContinuousLinearMap.smulRight (fderiv ℝ T.a_tan (lam • horizontal y)) (basis3 2)).comp
      horizontalCLM
  let J : Cartesian → Tensor := fun y => ContinuousLinearMap.id ℝ Cartesian -
    (ContinuousLinearMap.smulRight (fderiv ℝ T.a_tan (lam • horizontal y)) (basis3 2)).comp
      horizontalCLM
  let area_lam : Transverse → ℝ := fun w => Real.sqrt (1 + ‖fderiv ℝ T.a_tan (lam • w)‖ ^ 2)
  have hHor_add_smul (y : Cartesian) (s : ℝ) : horizontal (y + s • basis3 2) = horizontal y := by
    rw [← horizontalCLM_apply (y + s • basis3 2), ← horizontalCLM_apply y, map_add horizontalCLM,
      map_smul horizontalCLM,
      show horizontalCLM (basis3 2) = 0 from (horizontalCLM_apply (basis3 2)).trans horizontal_basis3_two,
      smul_zero, add_zero]
  have hHor_sub_smul (z : Cartesian) (s : ℝ) : horizontal (z - s • basis3 2) = horizontal z := by
    rw [sub_eq_add_neg, ← neg_smul]
    exact hHor_add_smul z (-s)
  have hThetaInv : ∀ y, theta_inv (theta y) = y := fun y => by
    dsimp only [theta_inv, theta]
    rw [hHor_add_smul, add_sub_cancel_right]
  have hThetaCompInv : ∀ z, theta (theta_inv z) = z := fun z => by
    dsimp only [theta, theta_inv]
    rw [hHor_sub_smul, sub_add_cancel]
  have hPsiInv : ∀ y, psi_inv (psi y) = y := fun y => by
    dsimp only [psi_inv, psi]
    rw [add_sub_cancel_left, T.e_rot.apply_symm_apply, smul_smul, inv_mul_cancel₀ hLamPos.ne',
      one_smul]
    exact hThetaInv y
  have hPsiCompInv : ∀ x, psi (psi_inv x) = x := fun x => by
    dsimp only [psi, psi_inv]
    rw [hThetaCompInv, smul_smul, mul_inv_cancel₀ hLamPos.ne', one_smul,
      T.e_rot.symm_apply_apply, add_sub_cancel]
  have hM_comp_J : ∀ y, (M_fwd y).comp (J y) = ContinuousLinearMap.id ℝ Cartesian := fun y => by
    ext v
    dsimp only [M_fwd, J]
    simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, horizontalCLM_apply]
    rw [hHor_sub_smul]
    abel
  have hJ_comp_M : ∀ y, (J y).comp (M_fwd y) = ContinuousLinearMap.id ℝ Cartesian := fun y => by
    ext v
    dsimp only [M_fwd, J]
    simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, horizontalCLM_apply]
    rw [hHor_add_smul]
    abel
  have hM_det : ∀ y, (M_fwd y).det = 1 := fun y =>
    shear_det_eq_one (fderiv ℝ T.a_tan (lam • horizontal y))
  have hJ_det : ∀ y, (J y).det = 1 := fun y => by
    have hEq : J y = ContinuousLinearMap.id ℝ Cartesian +
        (ContinuousLinearMap.smulRight (-fderiv ℝ T.a_tan (lam • horizontal y))
          (basis3 2)).comp horizontalCLM := by
      ext v; simp [J, sub_eq_add_neg]
    rw [hEq]
    exact shear_det_eq_one (-fderiv ℝ T.a_tan (lam • horizontal y))
  have hrScale : lam * r_flat < T.r_tan := by
    have : 0 < lam * r_flat := mul_pos hLamPos hrFlat
    linarith [T.r_dom_le_tan]
  have hW_tan : ∀ w ∈ ball (0 : Transverse) r_flat, lam • w ∈ ball (0 : Transverse) T.r_tan := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hLamPos]
    exact (mul_lt_mul_of_pos_left hw hLamPos).trans hrScale
  have hA_lip : ∀ w ∈ ball (0 : Transverse) r_flat, |a_lam w| ≤ (1 / 2 : ℝ) * ‖w‖ := by
    intro w hw
    have hDiffOn : ∀ u ∈ ball (0 : Transverse) r_flat,
        HasFDerivWithinAt a_lam (fderiv ℝ T.a_tan (lam • u)) (ball (0 : Transverse) r_flat) u := by
      intro u hu
      have hU := hW_tan u hu
      have hDiffA : DifferentiableAt ℝ T.a_tan (lam • u) :=
        ((T.jets.contDiffOn.of_le (by exact_mod_cast (by omega : 1 ≤ j))).differentiableOn
          one_ne_zero (lam • u) hU).differentiableAt (isOpen_ball.mem_nhds hU)
      refine ((hDiffA.hasFDerivAt.comp u ((hasFDerivAt_id u).const_smul lam)).const_smul
        lam⁻¹).hasFDerivWithinAt.congr_fderiv ?_
      ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        map_smul, smul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hLamPos.ne', one_mul]
    have hFderBd : ∀ u ∈ ball (0 : Transverse) r_flat,
        ‖fderiv ℝ T.a_tan (lam • u)‖ ≤ 1 / 2 := by
      intro u hu
      have hU := hW_tan u hu
      have hLip0 := norm_fderiv_sub_le_of_holderBudget (convex_ball (0 : Transverse) T.r_tan) hj2
        T.jets T.budget hU (Metric.mem_ball_self T.r_tan_pos)
      rw [T.fderiv_zero, sub_zero, dist_zero_right] at hLip0
      have huN : ‖u‖ < r_flat := by simpa [Metric.mem_ball, dist_zero_right] using hu
      have hUN : ‖lam • u‖ ≤ lam * r_flat := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hLamPos]
        exact mul_le_mul_of_nonneg_left huN.le hLamPos.le
      exact hLip0.trans ((mul_le_mul_of_nonneg_left hUN T.K_tan_nonneg).trans (by linarith))
    have hMVT := (convex_ball (0 : Transverse) r_flat).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hDiffOn hFderBd (Metric.mem_ball_self hrFlat) hw
    simpa [a_lam, T.a_zero, Real.norm_eq_abs, dist_zero_right] using hMVT
  have hPsiBall : MapsTo psi (ball (0 : Cartesian) r_flat) (ball T.p₀ (2 * lam * r_flat)) := by
    intro y hy
    have hyN : ‖y‖ < r_flat := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hwBall : horizontal y ∈ ball (0 : Transverse) r_flat := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (norm_horizontal_le y).trans_lt hyN
    have hAN := hA_lip (horizontal y) hwBall
    have hThetaN : ‖theta y‖ < 2 * r_flat := by
      calc
        ‖theta y‖ ≤ ‖y‖ + ‖a_lam (horizontal y) • basis3 2‖ := norm_add_le _ _
        _ = ‖y‖ + |a_lam (horizontal y)| * 1 := by
            rw [norm_smul, Real.norm_eq_abs, norm_basis3]
        _ ≤ ‖y‖ + (1 / 2 : ℝ) * ‖horizontal y‖ := by linarith
        _ ≤ ‖y‖ + (1 / 2 : ℝ) * ‖y‖ := by linarith [norm_horizontal_le y]
        _ < 2 * r_flat := by linarith
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp only [psi]
    rw [add_sub_cancel_left, T.e_rot.symm.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos hLamPos]
    calc
      lam * ‖theta y‖ < lam * (2 * r_flat) := mul_lt_mul_of_pos_left hThetaN hLamPos
      _ = 2 * lam * r_flat := by ring
  have hPsiDomBall : MapsTo psi (ball (0 : Cartesian) r_flat) (ball c R) := fun y hy =>
    T.dom_ball_sub (Metric.ball_subset_ball hDom (hPsiBall hy))
  have hPsiMemU : ∀ y ∈ ball (0 : Cartesian) r_flat, psi y ∈ U ↔ y ∈ flatHalfSpace := by
    intro y hy
    have hyDom : psi y ∈ ball T.p₀ T.r_dom := Metric.ball_subset_ball hDom (hPsiBall hy)
    rw [T.domain_eq (psi y) hyDom]
    have hDiff : T.e_rot (psi y - T.p₀) = lam • theta y := by
      dsimp only [psi]
      rw [add_sub_cancel_left, T.e_rot.apply_symm_apply]
    rw [hDiff]
    have hHor : horizontal (lam • theta y) = lam • horizontal y := by
      rw [← horizontalCLM_apply (lam • theta y), map_smul horizontalCLM, horizontalCLM_apply]
      dsimp only [theta]
      rw [hHor_add_smul]
    have hCoord2 : (lam • theta y) 2 = lam * y 2 + T.a_tan (lam • horizontal y) := by
      dsimp only [theta, a_lam]
      change lam * (y 2 + (lam⁻¹ * T.a_tan (lam • horizontal y)) * basis3 2 2) = _
      simp [basis3_apply]
      field_simp [hLamPos.ne']
    rw [hHor, hCoord2]
    change T.a_tan (lam • horizontal y) < lam * y 2 + T.a_tan (lam • horizontal y) ↔ 0 < y 2
    constructor
    · intro hLt
      have hMul : 0 < lam * y 2 := by linarith
      exact pos_of_mul_pos_right hMul hLamPos.le
    · intro hPos
      have hMul : 0 < lam * y 2 := mul_pos hLamPos hPos
      linarith
  have hPsiMapsHalf : MapsTo psi (flatHalfSpace ∩ ball (0 : Cartesian) r_flat) (U ∩ ball c R) :=
    fun y hy => ⟨(hPsiMemU y hy.2).mpr hy.1, hPsiDomBall hy.2⟩
  have hPsiInj : Function.Injective psi := fun y₁ y₂ hEq => by
    have h := congrArg psi_inv hEq
    rwa [hPsiInv y₁, hPsiInv y₂] at h
  have hPsiInvBall : MapsTo psi_inv (ball T.p₀ (lam * r_flat / 4))
      (ball (0 : Cartesian) (r_flat / 2)) := by
    intro x hx
    have hxN : ‖x - T.p₀‖ < lam * r_flat / 4 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    let z : Cartesian := lam⁻¹ • T.e_rot (x - T.p₀)
    have hzN : ‖z‖ < r_flat / 4 := by
      dsimp only [z]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hLamPos), T.e_rot.norm_map]
      calc
        lam⁻¹ * ‖x - T.p₀‖ < lam⁻¹ * (lam * r_flat / 4) :=
            mul_lt_mul_of_pos_left hxN (inv_pos.mpr hLamPos)
        _ = r_flat / 4 := by field_simp [hLamPos.ne']
    have hwBall : horizontal z ∈ ball (0 : Transverse) r_flat := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (norm_horizontal_le z).trans_lt (by linarith)
    have hAN := hA_lip (horizontal z) hwBall
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [psi_inv, theta_inv]
    change ‖z - a_lam (horizontal z) • basis3 2‖ < r_flat / 2
    have hB3 : ‖a_lam (horizontal z) • basis3 2‖ = |a_lam (horizontal z)| * 1 := by
      rw [norm_smul, Real.norm_eq_abs, norm_basis3]
    calc
      ‖z - a_lam (horizontal z) • basis3 2‖ ≤ ‖z‖ + ‖a_lam (horizontal z) • basis3 2‖ :=
          norm_sub_le _ _
      _ = ‖z‖ + |a_lam (horizontal z)| * 1 := by rw [hB3]
      _ ≤ ‖z‖ + (1 / 2 : ℝ) * ‖horizontal z‖ := by linarith
      _ ≤ ‖z‖ + (1 / 2 : ℝ) * ‖z‖ := by linarith [norm_horizontal_le z]
      _ < r_flat / 2 := by linarith
  have hPsiInvHalf : MapsTo psi_inv (U ∩ ball T.p₀ (lam * r_flat / 4))
      (flatHalfSpace ∩ ball (0 : Cartesian) (r_flat / 2)) := by
    intro x hx
    have hyB : psi_inv x ∈ ball (0 : Cartesian) (r_flat / 2) := hPsiInvBall hx.2
    have hyBig : psi_inv x ∈ ball (0 : Cartesian) r_flat :=
      Metric.ball_subset_ball (by linarith) hyB
    have hMem := hPsiMemU (psi_inv x) hyBig
    rw [hPsiCompInv x] at hMem
    exact ⟨hMem.mp hx.1, hyB⟩
  have hPsiInvPre : ∀ x : Cartesian,
      psi_inv x ∈ ball (0 : Cartesian) r_flat → x ∈ ball T.p₀ (2 * lam * r_flat) := by
    intro x hx
    rw [← hPsiCompInv x]
    exact hPsiBall hx
  have hPsiDer : ∀ y ∈ ball (0 : Cartesian) r_flat,
      HasFDerivAt psi ((lam • T.e_rot.symm.toContinuousLinearMap).comp (M_fwd y)) y := by
    intro y hy
    have hyN : ‖y‖ < r_flat := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hwBall : horizontal y ∈ ball (0 : Transverse) r_flat := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (norm_horizontal_le y).trans_lt hyN
    have hTanBall : lam • horizontal y ∈ ball (0 : Transverse) T.r_tan := hW_tan _ hwBall
    have hDiffA : DifferentiableAt ℝ T.a_tan (lam • horizontal y) :=
      ((T.jets.contDiffOn.of_le (by exact_mod_cast (by omega : 1 ≤ j))).differentiableOn
        one_ne_zero (lam • horizontal y) hTanBall).differentiableAt (isOpen_ball.mem_nhds hTanBall)
    have hLamHor : HasFDerivAt (fun v : Cartesian => lam • horizontal v)
        (lam • horizontalCLM) y :=
      ((horizontalCLM.hasFDerivAt).const_smul lam).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by simp [horizontalCLM_apply])
    have hALamDer : HasFDerivAt (fun v : Cartesian => a_lam (horizontal v))
        ((lam⁻¹ • (fderiv ℝ T.a_tan (lam • horizontal y)).comp (lam • horizontalCLM))) y :=
      (hDiffA.hasFDerivAt.comp y hLamHor).const_smul lam⁻¹
    have hSmulB : HasFDerivAt (fun v : Cartesian => a_lam (horizontal v) • basis3 2)
        (ContinuousLinearMap.smulRight
          (lam⁻¹ • (fderiv ℝ T.a_tan (lam • horizontal y)).comp (lam • horizontalCLM))
          (basis3 2)) y :=
      hALamDer.smul_const (basis3 2)
    have hThetaDer : HasFDerivAt theta (M_fwd y) y := by
      refine ((hasFDerivAt_id y).add hSmulB).congr_fderiv ?_
      ext v
      dsimp only [M_fwd]
      simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply, horizontalCLM_apply, map_smul, smul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hLamPos.ne', one_mul]
    have hLin : HasFDerivAt (fun z : Cartesian => T.p₀ + T.e_rot.symm (lam • z))
        (lam • T.e_rot.symm.toContinuousLinearMap) (theta y) := by
      have h1 := ((T.e_rot.symm.toContinuousLinearMap.hasFDerivAt).comp (theta y)
        ((hasFDerivAt_id (theta y)).const_smul lam)).const_add T.p₀
      refine h1.congr_fderiv ?_
      ext v
      simp
    exact hLin.comp y hThetaDer
  have hPsiAbsDet : ∀ y ∈ ball (0 : Cartesian) r_flat, |(fderiv ℝ psi y).det| = lam ^ 3 := by
    intro y hy
    rw [(hPsiDer y hy).fderiv]
    have hDetComp : ((lam • T.e_rot.symm.toContinuousLinearMap).comp (M_fwd y)).det =
        (lam • T.e_rot.symm.toContinuousLinearMap).det * (M_fwd y).det :=
      LinearMap.det_comp ((lam • T.e_rot.symm.toContinuousLinearMap) : Cartesian →ₗ[ℝ] Cartesian)
        ((M_fwd y) : Cartesian →ₗ[ℝ] Cartesian)
    have hDetSmul : (lam • T.e_rot.symm.toContinuousLinearMap).det =
        lam ^ 3 * (T.e_rot.symm.toContinuousLinearMap).det := by
      have hSm := LinearMap.det_smul lam (T.e_rot.symm.toContinuousLinearMap : Cartesian →ₗ[ℝ] Cartesian)
      have hRank : Module.finrank ℝ Cartesian = 3 := finrank_euclideanSpace_fin
      change LinearMap.det (lam • (T.e_rot.symm.toContinuousLinearMap : Cartesian →ₗ[ℝ] Cartesian)) = _
      rw [hSm, hRank]
    rw [hDetComp, hDetSmul, hM_det y, mul_one, abs_mul, abs_pow, abs_of_pos hLamPos,
      linearIsometryEquiv_abs_det_eq_one T.e_rot.symm, mul_one]
  have hPsiInvDer : ∀ x : Cartesian, psi_inv x ∈ ball (0 : Cartesian) r_flat →
      HasFDerivAt psi_inv ((lam⁻¹ • J (psi_inv x)).comp T.e_rot.toContinuousLinearMap) x := by
    intro x hx
    have hxN : ‖psi_inv x‖ < r_flat := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hHorEq : horizontal (lam⁻¹ • T.e_rot (x - T.p₀)) = horizontal (psi_inv x) := by
      dsimp only [psi_inv, theta_inv]
      rw [hHor_sub_smul]
    have hwBall : horizontal (lam⁻¹ • T.e_rot (x - T.p₀)) ∈ ball (0 : Transverse) r_flat := by
      rw [hHorEq, Metric.mem_ball, dist_zero_right]
      exact (norm_horizontal_le _).trans_lt hxN
    have hTanBall : lam • horizontal (lam⁻¹ • T.e_rot (x - T.p₀)) ∈ ball (0 : Transverse) T.r_tan :=
      hW_tan _ hwBall
    have hDiffA : DifferentiableAt ℝ T.a_tan (lam • horizontal (lam⁻¹ • T.e_rot (x - T.p₀))) :=
      ((T.jets.contDiffOn.of_le (by exact_mod_cast (by omega : 1 ≤ j))).differentiableOn
        one_ne_zero _ hTanBall).differentiableAt (isOpen_ball.mem_nhds hTanBall)
    have hLamHor : HasFDerivAt (fun v : Cartesian => lam • horizontal v)
        (lam • horizontalCLM) (lam⁻¹ • T.e_rot (x - T.p₀)) :=
      ((horizontalCLM.hasFDerivAt).const_smul lam).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => by simp [horizontalCLM_apply])
    have hALamDer := (hDiffA.hasFDerivAt.comp (lam⁻¹ • T.e_rot (x - T.p₀)) hLamHor).const_smul lam⁻¹
    have hSmulB := hALamDer.smul_const (basis3 2)
    have hThetaInvDer : HasFDerivAt theta_inv (J (psi_inv x)) (lam⁻¹ • T.e_rot (x - T.p₀)) := by
      refine ((hasFDerivAt_id _).sub hSmulB).congr_fderiv ?_
      ext v
      dsimp only [J]
      rw [hHorEq]
      simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply, horizontalCLM_apply, map_smul, smul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hLamPos.ne', one_mul]
    have hLin : HasFDerivAt (fun x' : Cartesian => lam⁻¹ • T.e_rot (x' - T.p₀))
        (lam⁻¹ • T.e_rot.toContinuousLinearMap) x := by
      have h1 := ((T.e_rot.toContinuousLinearMap.hasFDerivAt).comp x
        ((hasFDerivAt_id x).sub_const T.p₀)).const_smul lam⁻¹
      refine h1.congr_fderiv ?_
      ext v
      simp
    have hComp := hThetaInvDer.comp x hLin
    refine hComp.congr_fderiv ?_
    ext v
    simp [ContinuousLinearMap.comp_apply, smul_apply]
  have hWallEq : ∀ w : Transverse,
      psi (toFlatPlane w 0) = T.p₀ + T.e_rot.symm (toFlatPlane (lam • w) (T.a_tan (lam • w))) := by
    intro w
    dsimp only [psi, theta, a_lam]
    have hIn : lam • (toFlatPlane w 0 + (lam⁻¹ * T.a_tan (lam • horizontal (toFlatPlane w 0))) • basis3 2) =
        toFlatPlane (lam • w) (T.a_tan (lam • w)) := by
      rw [horizontal_toFlatPlane]
      ext i
      fin_cases i <;> simp [toFlatPlane, basis3_apply]
      field_simp [hLamPos.ne']
    rw [hIn]
  have hInvWallEq : ∀ u : Transverse,
      psi_inv (T.p₀ + T.e_rot.symm (toFlatPlane u (T.a_tan u))) = toFlatPlane (lam⁻¹ • u) 0 := by
    intro u
    have h1 := congrArg psi_inv (hWallEq (lam⁻¹ • u))
    have hSm : lam • (lam⁻¹ • u) = u := by
      rw [smul_smul, mul_inv_cancel₀ hLamPos.ne', one_smul]
    rw [hSm] at h1
    exact h1.symm.trans (hPsiInv (toFlatPlane (lam⁻¹ • u) 0))
  obtain ⟨hGradH, hGradL⟩ :=
    holderData_grad_scaled T hk hβ₀ hβ₁ hLamPos hLamLe hrFlat hDom
  have hHorBall : ∀ y ∈ ball (0 : Cartesian) r_flat, horizontal y ∈ ball (0 : Transverse) r_flat :=
    fun y hy => by
      rw [Metric.mem_ball, dist_zero_right] at hy ⊢
      exact (norm_horizontal_le y).trans_lt hy
  have hHorCl : ∀ y ∈ closure (ball (0 : Cartesian) r_flat),
      horizontal y ∈ closure (ball (0 : Transverse) r_flat) := fun y hy => by
    have hyC : y ∈ closedBall (0 : Cartesian) r_flat :=
      (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hy
    have hyN : ‖y‖ ≤ r_flat := by simpa [mem_closedBall, dist_zero_right] using hyC
    rw [closure_ball (0 : Transverse) hrFlat.ne', mem_closedBall, dist_zero_right]
    exact (norm_horizontal_le y).trans hyN
  have hHorBallCLM : ∀ y ∈ ball (0 : Cartesian) r_flat,
      horizontalCLM y ∈ ball (0 : Transverse) r_flat := fun y hy => by
    rw [horizontalCLM_apply]; exact hHorBall y hy
  have hHorClCLM : ∀ y ∈ closure (ball (0 : Cartesian) r_flat),
      horizontalCLM y ∈ closure (ball (0 : Transverse) r_flat) := fun y hy => by
    rw [horizontalCLM_apply]; exact hHorCl y hy
  have hHorNorm : ‖horizontalCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul, horizontalCLM_apply]; exact norm_horizontal_le v
  have hGradCartH : HolderData (ball (0 : Cartesian) r_flat)
      (fun y => fderiv ℝ T.a_tan (lam • horizontal y)) k β ((3 * r_flat + 2) * T.K_tan * lam) :=
    holderData_congr (fun y _ => by rw [horizontalCLM_apply])
      (holderData_compLinear horizontalCLM hHorNorm hβ₀ hHorBallCLM hHorClCLM hGradH)
  have hGradCartL : LittleTop χ.jets β → LittleData (ball (0 : Cartesian) r_flat)
      (fun y => fderiv ℝ T.a_tan (lam • horizontal y)) k β := fun hLχ =>
    littleData_congr (fun y _ => by rw [horizontalCLM_apply])
      (littleData_compLinear horizontalCLM hHorNorm hβ₀ hHorBallCLM hHorClCLM (hGradL hLχ))
  let shearOp : (Transverse →L[ℝ] ℝ) →L[ℝ] Tensor :=
    LinearMap.mkContinuous
      { toFun := fun L => (ContinuousLinearMap.smulRight L (basis3 2)).comp horizontalCLM
        map_add' := fun L₁ L₂ => by ext v; simp [add_smul]
        map_smul' := fun c L => by ext v; simp [smul_smul] }
      1
      (fun L => by
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun v => ?_
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
          horizontalCLM_apply, norm_smul, Real.norm_eq_abs, norm_basis3, mul_one]
        exact (L.le_opNorm (horizontal v)).trans
          (mul_le_mul_of_nonneg_left (norm_horizontal_le v) (norm_nonneg L)))
  have hShearNorm : ‖shearOp‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hMFwdSubH : HolderData (ball (0 : Cartesian) r_flat)
      (fun y => M_fwd y - ContinuousLinearMap.id ℝ Cartesian) k β
      ((3 * r_flat + 2) * T.K_tan * lam) := by
    have hC := holderData_compCLM shearOp hGradCartH
    have hBd : ‖shearOp‖ * ((3 * r_flat + 2) * T.K_tan * lam) ≤
        (3 * r_flat + 2) * T.K_tan * lam := by
      calc
        ‖shearOp‖ * ((3 * r_flat + 2) * T.K_tan * lam)
          ≤ 1 * ((3 * r_flat + 2) * T.K_tan * lam) :=
            mul_le_mul_of_nonneg_right hShearNorm
              (mul_nonneg (mul_nonneg (by positivity) T.K_tan_nonneg) hLamPos.le)
        _ = (3 * r_flat + 2) * T.K_tan * lam := one_mul _
    exact holderData_congr (fun y _ => by dsimp only [M_fwd, shearOp]; simp)
      (holderData_mono hC hBd)
  have hMFwdSubL : LittleTop χ.jets β → LittleData (ball (0 : Cartesian) r_flat)
      (fun y => M_fwd y - ContinuousLinearMap.id ℝ Cartesian) k β := fun hLχ =>
    littleData_congr (fun y _ => by dsimp only [M_fwd, shearOp]; simp)
      (littleData_compCLM shearOp (hGradCartL hLχ))
  have hJSubH : HolderData (ball (0 : Cartesian) r_flat)
      (fun y => J y - ContinuousLinearMap.id ℝ Cartesian) k β
      ((3 * r_flat + 2) * T.K_tan * lam) := by
    have hNeg : HolderData (ball (0 : Cartesian) r_flat)
        (fun y => -(M_fwd y - ContinuousLinearMap.id ℝ Cartesian)) k β
        (0 + (3 * r_flat + 2) * T.K_tan * lam) :=
      holderData_congr (fun y _ => zero_sub _)
        (holderData_sub (holderData_zero isOpen_ball k) hMFwdSubH)
    refine holderData_congr (fun y _ => ?_) (holderData_mono hNeg (le_of_eq (zero_add _)))
    dsimp only [J, M_fwd]
    abel
  have hJSubL : LittleTop χ.jets β → LittleData (ball (0 : Cartesian) r_flat)
      (fun y => J y - ContinuousLinearMap.id ℝ Cartesian) k β := fun hLχ =>
    littleData_congr (fun y _ => by
      change (0 : Tensor) - (M_fwd y - ContinuousLinearMap.id ℝ Cartesian) =
        J y - ContinuousLinearMap.id ℝ Cartesian
      dsimp only [J, M_fwd]
      abel)
      (littleData_sub (littleData_const isOpen_ball 0 k) (hMFwdSubL hLχ))
  have hJAdjSubH : HolderData (ball (0 : Cartesian) r_flat)
      (fun y => ContinuousLinearMap.adjoint (J y) - ContinuousLinearMap.id ℝ Cartesian) k β
      ((3 * r_flat + 2) * T.K_tan * lam) := by
    have hC := holderData_compCLM adjointCLM hJSubH
    have hBd : ‖adjointCLM‖ * ((3 * r_flat + 2) * T.K_tan * lam) ≤
        (3 * r_flat + 2) * T.K_tan * lam :=
      (mul_le_mul_of_nonneg_right norm_adjointCLM_le
        (mul_nonneg (mul_nonneg (by positivity) T.K_tan_nonneg) hLamPos.le)).trans_eq (one_mul _)
    exact holderData_congr (fun y _ => by
      change ContinuousLinearMap.adjoint (J y - ContinuousLinearMap.id ℝ Cartesian) =
        ContinuousLinearMap.adjoint (J y) - ContinuousLinearMap.id ℝ Cartesian
      rw [map_sub, ContinuousLinearMap.adjoint_id]) (holderData_mono hC hBd)
  have hJAdjSubL : LittleTop χ.jets β → LittleData (ball (0 : Cartesian) r_flat)
      (fun y => ContinuousLinearMap.adjoint (J y) - ContinuousLinearMap.id ℝ Cartesian) k β :=
    fun hLχ =>
    littleData_congr (fun y _ => by
      change ContinuousLinearMap.adjoint (J y - ContinuousLinearMap.id ℝ Cartesian) =
        ContinuousLinearMap.adjoint (J y) - ContinuousLinearMap.id ℝ Cartesian
      rw [map_sub, ContinuousLinearMap.adjoint_id])
      (littleData_compCLM adjointCLM (hJSubL hLχ))
  have hIdTensorNorm : ‖ContinuousLinearMap.id ℝ Cartesian‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  have hJH : HolderData (ball (0 : Cartesian) r_flat) J k β (1 + (3 * r_flat + 2) * T.K_tan * lam) := by
    have hIdC : HolderData (ball (0 : Cartesian) r_flat)
        (fun _ => ContinuousLinearMap.id ℝ Cartesian) k β 1 :=
      holderData_mono (holderData_const (E := Cartesian) isOpen_ball
        (ContinuousLinearMap.id ℝ Cartesian) k (β := β)) hIdTensorNorm
    exact holderData_congr (fun y _ => by simp) (holderData_add hIdC hJSubH)
  have hJL : LittleTop χ.jets β → LittleData (ball (0 : Cartesian) r_flat) J k β := fun hLχ =>
    littleData_congr (fun y _ => by simp)
      (littleData_add (littleData_const isOpen_ball (ContinuousLinearMap.id ℝ Cartesian) k) (hJSubL hLχ))
  have hAreaSubH : HolderData (ball (0 : Transverse) r_flat) (fun w => area_lam w - 1) k β
      (areaSubConst k β r_flat * (T.K_tan * lam)) := by
    have hCond : 0 ≤ β ∧ β < 1 ∧ 0 < r_flat := ⟨hβ₀, hβ₁, hrFlat⟩
    have hC := (Classical.choose_spec (exists_area_sub_const k hCond.1 hCond.2.1 hCond.2.2)).2
      (mul_nonneg (mul_nonneg (by positivity) T.K_tan_nonneg) hLamPos.le)
      (by
        have hKtl : T.K_tan * lam ≤ 1 / (2 * r_flat) := (le_div_iff₀ (by positivity)).mpr (by linarith)
        calc
          (3 * r_flat + 2) * T.K_tan * lam = (3 * r_flat + 2) * (T.K_tan * lam) := by ring
          _ ≤ (3 * r_flat + 2) * (1 / (2 * r_flat)) :=
              mul_le_mul_of_nonneg_left hKtl (by positivity)
          _ = (3 * r_flat + 2) / (2 * r_flat) := by ring)
      hGradH
    have hConstEq : Classical.choose (exists_area_sub_const k hCond.1 hCond.2.1 hCond.2.2) *
        ((3 * r_flat + 2) * T.K_tan * lam) = areaSubConst k β r_flat * (T.K_tan * lam) := by
      dsimp only [areaSubConst]
      split_ifs
      ring
    rw [hConstEq] at hC
    exact hC
  have hAreaSubL : LittleTop χ.jets β →
      LittleData (ball (0 : Transverse) r_flat) (fun w => area_lam w - 1) k β := by
    intro hLχ
    have hSqB : ∃ Bsq ≥ 0, HolderData (ball (0 : Transverse) r_flat)
        (fun w => ‖fderiv ℝ T.a_tan (lam • w)‖ ^ 2) k β Bsq := by
      obtain ⟨C_sq, hCsq0, hSqBd⟩ := holderData_norm_sq (E := Transverse) k
        (convex_ball (0 : Transverse) r_flat) hβ₀ hβ₁.le
      have hB_pos : 0 ≤ (3 * r_flat + 2) * T.K_tan * lam :=
        mul_nonneg (mul_nonneg (by positivity) T.K_tan_nonneg) hLamPos.le
      exact ⟨_, mul_nonneg hCsq0 (sq_nonneg _), hSqBd hB_pos hGradH⟩
    obtain ⟨Bsq, hBsq0, hSqH⟩ := hSqB
    have hSqL := littleData_norm_sq k (convex_ball (0 : Transverse) r_flat) hβ₀ hβ₁ hGradH
      (hGradL hLχ)
    have hPH : HolderData (ball (0 : Transverse) r_flat)
        (fun w => 1 + ‖fderiv ℝ T.a_tan (lam • w)‖ ^ 2) k β (1 + Bsq) :=
      holderData_congr (fun _ _ => rfl) (holderData_add
        (holderData_mono (holderData_const isOpen_ball (1 : ℝ) k) (le_of_eq norm_one)) hSqH)
    have hPL : LittleData (ball (0 : Transverse) r_flat)
        (fun w => 1 + ‖fderiv ℝ T.a_tan (lam • w)‖ ^ 2) k β :=
      littleData_congr (fun _ _ => rfl)
        (littleData_add (littleData_const isOpen_ball (1 : ℝ) k) hSqL)
    have hSqrtL := littleData_sqrt k (convex_ball (0 : Transverse) r_flat) hβ₀ hβ₁ zero_lt_one
      (fun w _ => by linarith [sq_nonneg ‖fderiv ℝ T.a_tan (lam • w)‖]) hPH hPL
    exact littleData_congr (fun _ _ => rfl)
      (littleData_sub hSqrtL (littleData_const isOpen_ball (1 : ℝ) k))
  obtain ⟨hALamH, hALamL⟩ :=
    holderData_a_lam T hk hβ₀ hβ₁ hLamPos hLamLe hrFlat hDom hLip
  obtain ⟨hIdH, hIdL⟩ := holderData_id_ball (E := Cartesian) hrFlat (k + 1) hβ₀ hβ₁
  have hPsiData : (∃ B_psi ≥ 0, HolderData (ball (0 : Cartesian) r_flat) psi (k + 1) β B_psi) ∧
      (LittleTop χ.jets β → LittleData (ball (0 : Cartesian) r_flat) psi (k + 1) β) := by
    let emb3 : ℝ →L[ℝ] Cartesian := (ContinuousLinearMap.id ℝ ℝ).smulRight (basis3 2)
    have hALamCartH := holderData_congr (fun y _ => by rw [horizontalCLM_apply])
      (holderData_compLinear horizontalCLM hHorNorm hβ₀ hHorBallCLM hHorClCLM hALamH)
    have hALamVertH := holderData_compCLM emb3 hALamCartH
    have hThetaH := holderData_add hIdH hALamVertH
    let linOut : Cartesian →L[ℝ] Cartesian := lam • T.e_rot.symm.toContinuousLinearMap
    have hPsiEq : ∀ y : Cartesian,
        ((fun _ : Cartesian => T.p₀) + fun x : Cartesian =>
          linOut (((id : Cartesian → Cartesian) +
            fun x => emb3 (lam⁻¹ * T.a_tan (lam • horizontal x))) x)) y =
          psi y := fun y => by
      dsimp only [Pi.add_apply, id_eq, linOut, emb3, psi, theta, a_lam]
      change T.p₀ + lam • T.e_rot.symm (y + (lam⁻¹ * T.a_tan (lam • horizontal y)) • basis3 2) =
        T.p₀ + T.e_rot.symm (lam • (y + (lam⁻¹ * T.a_tan (lam • horizontal y)) • basis3 2))
      rw [map_smul]
    have hOutH := holderData_compCLM linOut hThetaH
    have hPsiH := holderData_add (holderData_const isOpen_ball T.p₀ (k + 1)) hOutH
    refine ⟨⟨_, holderBudget_nonneg hPsiH.choose_spec, holderData_congr (fun y _ => hPsiEq y) hPsiH⟩, ?_⟩
    intro hLχ
    have hALamCartL := littleData_congr (fun y _ => by rw [horizontalCLM_apply])
      (littleData_compLinear horizontalCLM hHorNorm hβ₀ hHorBallCLM hHorClCLM (hALamL hLχ))
    have hALamVertL := littleData_compCLM emb3 hALamCartL
    have hThetaL := littleData_add hIdL hALamVertL
    exact littleData_congr (fun y _ => hPsiEq y)
      (littleData_add (littleData_const isOpen_ball T.p₀ (k + 1)) (littleData_compCLM linOut hThetaL))
  have hPsiInvData : (∃ B_inv ≥ 0,
      HolderData (ball T.p₀ (lam * r_flat / 4)) psi_inv (k + 1) β B_inv) ∧
      (LittleTop χ.jets β →
        LittleData (ball T.p₀ (lam * r_flat / 4)) psi_inv (k + 1) β) := by
    let r_sub : ℝ := lam * r_flat / 4
    have hrSubPos : 0 < r_sub := by positivity
    have hrSubTan : r_sub < T.r_tan := by
      have : 2 * lam * r_flat ≤ T.r_tan := hDom.trans T.r_dom_le_tan
      dsimp only [r_sub]; linarith [mul_pos hLamPos hrFlat]
    let L_rot : Cartesian →L[ℝ] Transverse := horizontalCLM.comp T.e_rot.toContinuousLinearMap
    have hLrotNorm : ‖L_rot‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      rw [one_mul, ContinuousLinearMap.comp_apply, horizontalCLM_apply]
      exact (norm_horizontal_le _).trans_eq (T.e_rot.norm_map v)
    have hLrotBall : ∀ y ∈ ball (0 : Cartesian) r_sub, L_rot y ∈ ball (0 : Transverse) T.r_tan :=
      fun y hy => by
        rw [Metric.mem_ball, dist_zero_right] at hy ⊢
        calc
          ‖L_rot y‖ ≤ ‖y‖ := (L_rot.le_opNorm y).trans (by
            simpa only [one_mul] using mul_le_of_le_one_left (norm_nonneg y) hLrotNorm)
          _ < T.r_tan := hy.trans hrSubTan
    have hLrotCl : ∀ y ∈ closure (ball (0 : Cartesian) r_sub),
        L_rot y ∈ closure (ball (0 : Transverse) T.r_tan) := fun y hy => by
      have hyC : y ∈ closedBall (0 : Cartesian) r_sub :=
        (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hy
      have hyN : ‖y‖ ≤ r_sub := by simpa [mem_closedBall, dist_zero_right] using hyC
      rw [closure_ball (0 : Transverse) T.r_tan_pos.ne', mem_closedBall, dist_zero_right]
      exact ((L_rot.le_opNorm y).trans (by
        simpa only [one_mul] using mul_le_of_le_one_left (norm_nonneg y) hLrotNorm)).trans
        (hyN.trans hrSubTan.le)
    let a_lo := closedPatchJetsOfLe T.jets hk1
    have hATanH : HolderData (ball (0 : Transverse) T.r_tan) T.a_tan (k + 1) β (4 * T.K_tan) :=
      ⟨a_lo, holderBudget_ofLe_convex (convex_ball (0 : Transverse) T.r_tan) T.jets hβ₀ hβ₁.le
        T.budget hk1⟩
    have hACartH := holderData_congr (fun _ _ => rfl)
      (holderData_compLinear L_rot hLrotNorm hβ₀ hLrotBall hLrotCl hATanH)
    let emb3 : ℝ →L[ℝ] Cartesian := (ContinuousLinearMap.id ℝ ℝ).smulRight (basis3 2)
    have hAVertH := holderData_compCLM emb3 hACartH
    obtain ⟨hIdSubH, hIdSubL⟩ := holderData_id_ball (E := Cartesian) hrSubPos (k + 1) hβ₀ hβ₁
    have hRotH := holderData_compCLM T.e_rot.toContinuousLinearMap hIdSubH
    have hDiffH := holderData_sub hRotH hAVertH
    let scalInv : Cartesian →L[ℝ] Cartesian := lam⁻¹ • ContinuousLinearMap.id ℝ Cartesian
    have hInv0H := holderData_compCLM scalInv hDiffH
    have hInvEq : ∀ x : Cartesian,
        psi_inv x = scalInv (T.e_rot (x - T.p₀) - emb3 (T.a_tan (L_rot (x - T.p₀)))) := by
      intro x
      dsimp only [psi_inv, theta_inv, a_lam, scalInv, emb3, L_rot]
      have hHorEq : horizontal (lam⁻¹ • T.e_rot (x - T.p₀)) = lam⁻¹ • horizontal (T.e_rot (x - T.p₀)) := by
        rw [← horizontalCLM_apply (lam⁻¹ • T.e_rot (x - T.p₀)),
          ← horizontalCLM_apply (T.e_rot (x - T.p₀)), map_smul horizontalCLM]
      rw [hHorEq, smul_smul, mul_inv_cancel₀ hLamPos.ne', one_smul]
      simp only [smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, horizontalCLM_apply]
      rw [smul_sub, smul_smul]
      rfl
    have hInvH : HolderData (ball T.p₀ r_sub) psi_inv (k + 1) β _ :=
      holderData_congr (fun x _ => (hInvEq x).symm) (holderData_translateSub_ball T.p₀ hrSubPos hInv0H)
    refine ⟨⟨_, holderBudget_nonneg hInvH.choose_spec, hInvH⟩, ?_⟩
    intro hLχ
    have hATanL : LittleData (ball (0 : Transverse) T.r_tan) T.a_tan (k + 1) β :=
      ⟨a_lo, littleTop_of_le_convex (convex_ball (0 : Transverse) T.r_tan) T.jets hβ₀ hβ₁ T.budget
        (T.little_of hLχ) hk1⟩
    have hACartL := littleData_congr (fun _ _ => rfl)
      (littleData_compLinear L_rot hLrotNorm hβ₀ hLrotBall hLrotCl hATanL)
    have hAVertL := littleData_compCLM emb3 hACartL
    have hRotL := littleData_compCLM T.e_rot.toContinuousLinearMap hIdSubL
    have hDiffL := littleData_sub hRotL hAVertL
    have hInv0L := littleData_compCLM scalInv hDiffL
    exact littleData_congr (fun x _ => (hInvEq x).symm) (littleData_translateSub_ball T.p₀ hrSubPos hInv0L)
  exact
    { order_le := hk
      beta_nonneg := hβ₀
      beta_lt_one := hβ₁
      lam_pos := hLamPos
      lam_le := hLamLe
      r_flat_pos := hrFlat
      scale_dom := hDom
      scale_lip := hLip
      a_lam := a_lam
      theta := theta
      theta_inv := theta_inv
      psi := psi
      psi_inv := psi_inv
      M_fwd := M_fwd
      J := J
      area_lam := area_lam
      a_lam_def := fun _ => rfl
      theta_def := fun _ => rfl
      theta_inv_def := fun _ => rfl
      psi_def := fun _ => rfl
      psi_inv_def := fun _ => rfl
      M_fwd_def := fun _ => rfl
      J_def := fun _ => rfl
      area_lam_def := fun _ => rfl
      theta_inv_comp := hThetaInv
      theta_comp_inv := hThetaCompInv
      psi_inv_comp := hPsiInv
      psi_comp_inv := hPsiCompInv
      M_fwd_comp_J := hM_comp_J
      J_comp_M_fwd := hJ_comp_M
      M_fwd_det := hM_det
      J_det := hJ_det
      a_lam_lip := hA_lip
      psi_maps_ball := hPsiBall
      psi_maps_dom := hPsiDomBall
      psi_mem_U_iff := hPsiMemU
      psi_maps_half := hPsiMapsHalf
      psi_inj := hPsiInj
      psi_inv_maps_ball := hPsiInvBall
      psi_inv_maps_half := hPsiInvHalf
      psi_inv_preimage_ball := hPsiInvPre
      psi_hasFDerivAt := hPsiDer
      psi_abs_det_fderiv := hPsiAbsDet
      psi_inv_hasFDerivAt := hPsiInvDer
      psi_wall_eq := hWallEq
      psi_inv_wall_eq := hInvWallEq
      grad_a_holder := hGradH
      grad_a_little := hGradL
      M_fwd_sub_holder := hMFwdSubH
      M_fwd_sub_little := hMFwdSubL
      J_sub_holder := hJSubH
      J_sub_little := hJSubL
      J_adj_sub_holder := hJAdjSubH
      J_adj_sub_little := hJAdjSubL
      J_holder := hJH
      J_little := hJL
      area_sub_holder := hAreaSubH
      area_sub_little := hAreaSubL
      psi_holder := hPsiData.1
      psi_little := hPsiData.2
      psi_inv_holder := hPsiInvData.1
      psi_inv_little := hPsiInvData.2 }

end ScaledFlattening

/-! ## Section 6: Transfers and Flattened Weak Stokes Identity -/

section DomainAndChangeOfVariables

/-- Flattened half-ball `flatHalfSpace ∩ ball 0 r`. -/
def flatQ (r : ℝ) : Set Cartesian := flatHalfSpace ∩ ball (0 : Cartesian) r

lemma isOpen_flatQ (r : ℝ) : IsOpen (flatQ r) :=
  isOpen_flatHalfSpace.inter isOpen_ball

lemma convex_flatQ (r : ℝ) : Convex ℝ (flatQ r) := by
  have hConvH : Convex ℝ flatHalfSpace := by
    intro x hx y hy a b ha hb _
    change 0 < (a • x + b • y) 2
    change 0 < x 2 at hx
    change 0 < y 2 at hy
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      rw [zero_mul, zero_add, one_mul]
      exact hy
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      linarith [mul_pos ha_pos hx, mul_nonneg hb hy.le]
  exact hConvH.inter (convex_ball (0 : Cartesian) r)

lemma measurableSet_flatQ (r : ℝ) : MeasurableSet (flatQ r) :=
  (isOpen_flatQ r).measurableSet

lemma isOpen_boundaryChart_domain {U : Set Cartesian} {c : Cartesian} {R : ℝ}
    {j : ℕ} {β K : ℝ} (χ : BoundaryChart U c R j β K) :
    IsOpen (U ∩ ball c R) := by
  rw [χ.domain, isOpen_iff_mem_nhds]
  intro x hx
  rcases hx with ⟨hxBall, hxLt⟩
  have hContA : ContinuousOn (fun z : Cartesian => χ.a (horizontal (χ.e (z - c)))) (ball c R) := by
    have hL : Continuous (fun z : Cartesian => horizontal (χ.e (z - c))) := by
      have hEq : (fun z : Cartesian => horizontal (χ.e (z - c))) =
          fun z => horizontalCLM (χ.e (z - c)) := funext fun z => (horizontalCLM_apply _).symm
      rw [hEq]
      exact horizontalCLM.continuous.comp (χ.e.continuous.comp (continuous_id.sub continuous_const))
    have hMap : MapsTo (fun z : Cartesian => horizontal (χ.e (z - c))) (ball c R)
        (ball (0 : Transverse) R) := fun z hz => by
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hz
      exact (norm_horizontal_le _).trans_lt ((χ.e.norm_map _).symm ▸ hz)
    exact χ.jets.contDiffOn.continuousOn.comp hL.continuousOn hMap
  have hDiffCont : ContinuousAt
      (fun z : Cartesian => (χ.e (z - c)) 2 - χ.a (horizontal (χ.e (z - c)))) x := by
    have hCoord : Continuous (fun z : Cartesian => (χ.e (z - c)) 2) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp
        (χ.e.continuous.comp (continuous_id.sub continuous_const))
    exact hCoord.continuousAt.sub (hContA.continuousAt (isOpen_ball.mem_nhds hxBall))
  have hEvLt : ∀ᶠ z in 𝓝 x, 0 < (χ.e (z - c)) 2 - χ.a (horizontal (χ.e (z - c))) :=
    (continuousAt_const (y := (0 : ℝ))).eventually_lt hDiffCont (sub_pos.mpr hxLt)
  filter_upwards [isOpen_ball.mem_nhds hxBall, hEvLt] with z hzBall hzPos
  exact ⟨hzBall, sub_pos.mp hzPos⟩

lemma measurable_ite_of_continuousOn {E F : Type} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    {s : Set E} (hs : IsOpen s) [DecidablePred (· ∈ s)] {f : E → F} (hf : ContinuousOn f s)
    (c₀ : F) :
    Measurable (fun x => if x ∈ s then f x else c₀) := by
  classical
  rw [BorelSpace.measurable_eq (α := F)]
  refine measurable_generateFrom fun t ht => ?_
  change IsOpen t at ht
  have hOpenPre : IsOpen (s ∩ f ⁻¹' t) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hfx : ContinuousAt f x := (hf x hx.1).continuousAt (hs.mem_nhds hx.1)
    exact Filter.inter_mem (hs.mem_nhds hx.1) (hfx.preimage_mem_nhds (ht.mem_nhds hx.2))
  have hEq : (fun x => if x ∈ s then f x else c₀) ⁻¹' t =
      if c₀ ∈ t then (s ∩ f ⁻¹' t) ∪ sᶜ else s ∩ f ⁻¹' t := by
    ext x
    by_cases hx : x ∈ s <;> by_cases hc : c₀ ∈ t <;> simp [hx, hc]
  rw [hEq]
  split_ifs
  · exact hOpenPre.measurableSet.union hs.measurableSet.compl
  · exact hOpenPre.measurableSet

lemma abs_divergenceOf_le (A : Tensor) : |divergenceOf A| ≤ 3 * ‖A‖ := by
  unfold divergenceOf
  calc
    |∑ i : Fin 3, (A (EuclideanSpace.single i (1 : ℝ))).ofLp i|
        ≤ ∑ i : Fin 3, |(A (EuclideanSpace.single i (1 : ℝ))).ofLp i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, ‖A‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hCoord : |(A (EuclideanSpace.single i (1 : ℝ))).ofLp i| ≤
            ‖A (EuclideanSpace.single i (1 : ℝ))‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (A (EuclideanSpace.single i (1 : ℝ))) i
        have hSingle : ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by
          have hEqS : EuclideanSpace.single i (1 : ℝ) =
              PiLp.single 2 i ((1 : ℝ) : (fun _ : Fin 3 => ℝ) i) := rfl
          rw [hEqS, PiLp.norm_single, Real.norm_eq_abs, abs_one]
        exact hCoord.trans ((A.le_opNorm _).trans (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hSingle (norm_nonneg A)))
    _ = 3 * ‖A‖ := by simp [Finset.sum_const, nsmul_eq_mul]

lemma sqrt_inv_cube_eq_rpow {lam : ℝ} (hLam : 0 < lam) :
    Real.sqrt (lam⁻¹ ^ 3) = lam ^ (-(3 : ℝ) / 2) := by
  have h1 : lam⁻¹ ^ 3 = lam ^ (-(3 : ℝ)) := by
    rw [Real.rpow_neg hLam.le]
    norm_cast
    rw [inv_pow]
  rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_mul hLam.le]
  ring_nf

lemma sqrt_inv_eq_rpow {lam : ℝ} (hLam : 0 < lam) :
    Real.sqrt lam⁻¹ = lam ^ (-(1 : ℝ) / 2) := by
  have h1 : lam⁻¹ = lam ^ (-(1 : ℝ)) := by rw [Real.rpow_neg hLam.le, Real.rpow_one]
  rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_mul hLam.le]
  ring_nf

end DomainAndChangeOfVariables

namespace ScaledFlattening

section GeometryAndMeasure

variable {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
variable {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
variable {k : ℕ} {lam r_flat : ℝ}

/-- Unshifted flattening map `psi₀ y = T.e_rot.symm (lam • theta y)` (`psi y = T.p₀ + psi₀ y`),
independent of `T.p₀`. -/
def psi0 (F : ScaledFlattening T k lam r_flat) (y : Cartesian) : Cartesian :=
  T.e_rot.symm (lam • F.theta y)

lemma psi_eq_add_psi0 (F : ScaledFlattening T k lam r_flat) (y : Cartesian) :
    F.psi y = T.p₀ + F.psi0 y := by
  rw [F.psi_def]; rfl

/-- Unshifted inverse flattening map `psi_inv0 z = theta_inv (lam⁻¹ • T.e_rot z)`
(`psi_inv x = psi_inv0 (x - T.p₀)`), independent of `T.p₀`. -/
def psi_inv0 (F : ScaledFlattening T k lam r_flat) (z : Cartesian) : Cartesian :=
  F.theta_inv (lam⁻¹ • T.e_rot z)

lemma psi_inv_eq_psi_inv0 (F : ScaledFlattening T k lam r_flat) (x : Cartesian) :
    F.psi_inv x = F.psi_inv0 (x - T.p₀) := by
  rw [F.psi_inv_def]; rfl

/-- Open physical neighborhood `F.psi '' ball 0 r_flat = {x | F.psi_inv x ∈ ball 0 r_flat}`. -/
def B_img (F : ScaledFlattening T k lam r_flat) : Set Cartesian :=
  {x : Cartesian | F.psi_inv x ∈ ball (0 : Cartesian) r_flat}

/-- Open physical half-patch `F.psi '' flatQ r_flat = U ∩ F.B_img`. -/
def Q_img (F : ScaledFlattening T k lam r_flat) : Set Cartesian :=
  U ∩ F.B_img

lemma B_img_eq_image (F : ScaledFlattening T k lam r_flat) :
    F.B_img = F.psi '' ball (0 : Cartesian) r_flat := by
  ext x
  constructor
  · intro hx
    exact ⟨F.psi_inv x, hx, F.psi_comp_inv x⟩
  · rintro ⟨y, hy, rfl⟩
    change F.psi_inv (F.psi y) ∈ ball (0 : Cartesian) r_flat
    rw [F.psi_inv_comp y]
    exact hy

lemma Q_img_eq_image (F : ScaledFlattening T k lam r_flat) :
    F.Q_img = F.psi '' flatQ r_flat := by
  ext x
  constructor
  · rintro ⟨hxU, hxB⟩
    refine ⟨F.psi_inv x, ⟨?_, hxB⟩, F.psi_comp_inv x⟩
    have hMem := (F.psi_mem_U_iff (F.psi_inv x) hxB)
    rw [F.psi_comp_inv x] at hMem
    exact hMem.mp hxU
  · rintro ⟨y, ⟨hyH, hyB⟩, rfl⟩
    refine ⟨(F.psi_mem_U_iff y hyB).mpr hyH, ?_⟩
    change F.psi_inv (F.psi y) ∈ ball (0 : Cartesian) r_flat
    rw [F.psi_inv_comp y]
    exact hyB

lemma B_img_subset_ball_tan (F : ScaledFlattening T k lam r_flat) :
    F.B_img ⊆ ball T.p₀ (2 * lam * r_flat) := fun _ hx => F.psi_inv_preimage_ball _ hx

lemma B_img_subset_tanDom (F : ScaledFlattening T k lam r_flat) :
    F.B_img ⊆ ball T.p₀ T.r_dom :=
  F.B_img_subset_ball_tan.trans (Metric.ball_subset_ball F.scale_dom)

lemma B_img_subset_domBall (F : ScaledFlattening T k lam r_flat) :
    F.B_img ⊆ ball c R := by
  rw [F.B_img_eq_image]
  rintro _ ⟨y, hy, rfl⟩
  exact F.psi_maps_dom hy

lemma Q_img_subset_domain (F : ScaledFlattening T k lam r_flat) :
    F.Q_img ⊆ U ∩ ball c R := fun _ hx => ⟨hx.1, F.B_img_subset_domBall hx.2⟩

lemma mem_B_img_iff (F : ScaledFlattening T k lam r_flat) {x : Cartesian} :
    x ∈ F.B_img ↔ F.psi_inv x ∈ ball (0 : Cartesian) r_flat := Iff.rfl

lemma isOpen_B_img (F : ScaledFlattening T k lam r_flat) : IsOpen F.B_img := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hCont : ContinuousAt F.psi_inv x := (F.psi_inv_hasFDerivAt x hx).continuousAt
  exact hCont.preimage_mem_nhds (isOpen_ball.mem_nhds hx)

lemma isOpen_Q_img (F : ScaledFlattening T k lam r_flat) : IsOpen F.Q_img := by
  have hEq : F.Q_img = (U ∩ ball c R) ∩ F.B_img := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨hx.1, F.B_img_subset_domBall hx.2⟩, hx.2⟩
    · intro hx
      exact ⟨hx.1.1, hx.2⟩
  rw [hEq]
  exact (isOpen_boundaryChart_domain χ).inter F.isOpen_B_img

lemma measurableSet_B_img (F : ScaledFlattening T k lam r_flat) : MeasurableSet F.B_img :=
  F.isOpen_B_img.measurableSet

lemma measurableSet_Q_img (F : ScaledFlattening T k lam r_flat) : MeasurableSet F.Q_img :=
  F.isOpen_Q_img.measurableSet

lemma closure_subBall_subset_B_img (F : ScaledFlattening T k lam r_flat) :
    closure (ball T.p₀ (lam * r_flat / 4)) ⊆ F.B_img := by
  intro x hx
  have hxC : x ∈ closedBall T.p₀ (lam * r_flat / 4) :=
    (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hx
  rw [mem_closedBall, dist_eq_norm] at hxC
  let z : Cartesian := lam⁻¹ • T.e_rot (x - T.p₀)
  have hzNorm : ‖z‖ ≤ r_flat / 4 := by
    dsimp only [z]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr F.lam_pos), T.e_rot.norm_map]
    calc
      lam⁻¹ * ‖x - T.p₀‖ ≤ lam⁻¹ * (lam * r_flat / 4) :=
          mul_le_mul_of_nonneg_left hxC (inv_nonneg.mpr F.lam_pos.le)
      _ = r_flat / 4 := by field_simp [F.lam_pos.ne']
  have hHorMem : horizontal z ∈ ball (0 : Transverse) r_flat := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_horizontal_le z).trans_lt (hzNorm.trans_lt (by linarith [F.r_flat_pos]))
  have hALip : |F.a_lam (horizontal z)| ≤ 1 / 2 * ‖horizontal z‖ :=
    F.a_lam_lip (horizontal z) hHorMem
  have hNormPsiInv : ‖F.psi_inv x‖ < r_flat := by
    rw [F.psi_inv_def x, F.theta_inv_def z]
    calc
      ‖z - F.a_lam (horizontal z) • basis3 2‖
          ≤ ‖z‖ + ‖F.a_lam (horizontal z) • basis3 2‖ := norm_sub_le _ _
      _ = ‖z‖ + |F.a_lam (horizontal z)| := by
          rw [norm_smul (F.a_lam (horizontal z)), Real.norm_eq_abs, norm_basis3, mul_one]
      _ ≤ r_flat / 4 + 1 / 2 * ‖z‖ := by
          linarith [hALip, norm_horizontal_le z]
      _ ≤ r_flat / 4 + 1 / 2 * (r_flat / 4) := by linarith [hzNorm]
      _ < r_flat := by linarith [F.r_flat_pos]
  exact mem_ball_zero_iff.mpr hNormPsiInv

lemma subHalf_subset_Q_img (F : ScaledFlattening T k lam r_flat) :
    U ∩ ball T.p₀ (lam * r_flat / 4) ⊆ F.Q_img := fun _ hx =>
  ⟨hx.1, F.closure_subBall_subset_B_img (subset_closure hx.2)⟩

lemma continuousOn_psi (F : ScaledFlattening T k lam r_flat) :
    ContinuousOn F.psi (ball (0 : Cartesian) r_flat) := fun y hy =>
  (F.psi_hasFDerivAt y hy).continuousAt.continuousWithinAt

lemma continuousOn_psi_inv (F : ScaledFlattening T k lam r_flat) :
    ContinuousOn F.psi_inv F.B_img := fun x hx =>
  (F.psi_inv_hasFDerivAt x hx).continuousAt.continuousWithinAt

lemma horizontal_rot_sub_mem_tanBall (F : ScaledFlattening T k lam r_flat) {x : Cartesian}
    (hx : x ∈ F.B_img) :
    horizontal (T.e_rot (x - T.p₀)) ∈ ball (0 : Transverse) T.r_tan := by
  have hy : F.psi_inv x ∈ ball (0 : Cartesian) r_flat := hx
  have hHorPsiInv : horizontal (F.psi_inv x) = lam⁻¹ • horizontal (T.e_rot (x - T.p₀)) := by
    rw [F.psi_inv_def x, F.theta_inv_def]
    have hH1 : ∀ (z : Cartesian) (s : ℝ), horizontal (z - s • basis3 2) = horizontal z := by
      intro z s
      rw [← horizontalCLM_apply, ← horizontalCLM_apply z, map_sub, map_smul,
        show horizontalCLM (basis3 2) = 0 from (horizontalCLM_apply (basis3 2)).trans horizontal_basis3_two,
        smul_zero, sub_zero]
    rw [hH1, ← horizontalCLM_apply, ← horizontalCLM_apply (T.e_rot (x - T.p₀)), map_smul]
  have hHorEq : horizontal (T.e_rot (x - T.p₀)) = lam • horizontal (F.psi_inv x) := by
    rw [hHorPsiInv, smul_smul, mul_inv_cancel₀ F.lam_pos.ne', one_smul]
  rw [hHorEq, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos F.lam_pos]
  rw [Metric.mem_ball, dist_zero_right] at hy
  have hScale : lam * r_flat < T.r_tan := by
    have h1 := F.scale_dom.trans T.r_dom_le_tan
    linarith [mul_pos F.lam_pos F.r_flat_pos]
  calc
    lam * ‖horizontal (F.psi_inv x)‖ ≤ lam * ‖F.psi_inv x‖ :=
        mul_le_mul_of_nonneg_left (norm_horizontal_le _) F.lam_pos.le
    _ < lam * r_flat := mul_lt_mul_of_pos_left hy F.lam_pos
    _ < T.r_tan := hScale

lemma contDiffOn_psi_inv (F : ScaledFlattening T k lam r_flat) :
    ContDiffOn ℝ j F.psi_inv F.B_img := by
  let L₁ : Cartesian → Cartesian := fun x => lam⁻¹ • T.e_rot (x - T.p₀)
  let L₂ : Cartesian → Transverse := fun x => horizontal (T.e_rot (x - T.p₀))
  have hL₁ : ContDiff ℝ ∞ L₁ :=
    (contDiff_const (c := lam⁻¹)).smul
      (T.e_rot.toContinuousLinearMap.contDiff.comp (contDiff_id.sub (contDiff_const (c := T.p₀))))
  have hL₂ : ContDiff ℝ ∞ L₂ := by
    have hEq : L₂ = fun x => horizontalCLM (T.e_rot.toContinuousLinearMap (x - T.p₀)) :=
      funext fun x => (horizontalCLM_apply _).symm
    rw [hEq]
    exact horizontalCLM.contDiff.comp
      (T.e_rot.toContinuousLinearMap.contDiff.comp (contDiff_id.sub (contDiff_const (c := T.p₀))))
  have hA : ContDiffOn ℝ j (fun x => T.a_tan (L₂ x)) F.B_img :=
    T.jets.contDiffOn.comp (hL₂.of_le (by simp)).contDiffOn fun x hx =>
      F.horizontal_rot_sub_mem_tanBall hx
  have hSub : ContDiffOn ℝ j
      (fun x => L₁ x - (lam⁻¹ * T.a_tan (L₂ x)) • basis3 2) F.B_img :=
    (hL₁.of_le (by simp)).contDiffOn.sub
      (((contDiffOn_const (c := lam⁻¹)).mul hA).smul (contDiffOn_const (c := basis3 2)))
  refine hSub.congr fun x hx => ?_
  rw [F.psi_inv_def x, F.theta_inv_def, F.a_lam_def]
  have hHorSmul : lam • horizontal (lam⁻¹ • T.e_rot (x - T.p₀)) = L₂ x := by
    dsimp only [L₂]
    rw [← horizontalCLM_apply, ← horizontalCLM_apply (T.e_rot (x - T.p₀)), map_smul,
      smul_smul, mul_inv_cancel₀ F.lam_pos.ne', one_smul]
  rw [hHorSmul]

lemma contDiffOn_psi_inv_two (F : ScaledFlattening T k lam r_flat) :
    ContDiffOn ℝ (2 : ℕ) F.psi_inv F.B_img :=
  F.contDiffOn_psi_inv.of_le (by exact_mod_cast le_trans (le_max_left 2 (k + 1)) F.order_le)

lemma contDiffOn_psi_inv_one (F : ScaledFlattening T k lam r_flat) :
    ContDiffOn ℝ (1 : ℕ) F.psi_inv F.B_img :=
  F.contDiffOn_psi_inv.of_le (by
    exact_mod_cast le_trans (by norm_num : 1 ≤ 2)
      (le_trans (le_max_left 2 (k + 1)) F.order_le))

lemma psi_inv_abs_det_fderiv (F : ScaledFlattening T k lam r_flat) {x : Cartesian}
    (hx : x ∈ F.B_img) :
    |(fderiv ℝ F.psi_inv x).det| = lam⁻¹ ^ 3 := by
  have hDer := F.psi_inv_hasFDerivAt x hx
  rw [hDer.fderiv]
  change |((lam⁻¹ • F.J (F.psi_inv x)).comp T.e_rot.toContinuousLinearMap : Tensor).det| = lam⁻¹ ^ 3
  have hFin : Module.finrank ℝ Cartesian = 3 := finrank_euclideanSpace_fin
  have hDetComp :
      (((lam⁻¹ • F.J (F.psi_inv x)).comp T.e_rot.toContinuousLinearMap : Tensor).toLinearMap).det =
        ((lam⁻¹ • F.J (F.psi_inv x)).toLinearMap).det *
          (T.e_rot.toContinuousLinearMap.toLinearMap).det :=
    LinearMap.det_comp _ _
  have hDetSmul :
      ((lam⁻¹ • F.J (F.psi_inv x)).toLinearMap).det =
        lam⁻¹ ^ 3 * (F.J (F.psi_inv x)).toLinearMap.det := by
    change (lam⁻¹ • (F.J (F.psi_inv x)).toLinearMap).det = _
    rw [LinearMap.det_smul, hFin]
  change |(((lam⁻¹ • F.J (F.psi_inv x)).comp T.e_rot.toContinuousLinearMap : Tensor).toLinearMap).det| = _
  rw [hDetComp, hDetSmul, abs_mul, abs_mul,
    show LinearMap.det (F.J (F.psi_inv x)).toLinearMap = 1 from F.J_det (F.psi_inv x),
    abs_one, mul_one, linearIsometryEquiv_abs_det_eq_one T.e_rot, mul_one, abs_pow,
    abs_of_pos (inv_pos.mpr F.lam_pos)]

lemma hasFDerivWithinAt_psi (F : ScaledFlattening T k lam r_flat) {s : Set Cartesian}
    (hs : s ⊆ ball (0 : Cartesian) r_flat) :
    ∀ y ∈ s, HasFDerivWithinAt F.psi (fderiv ℝ F.psi y) s y := fun y hy =>
  (F.psi_hasFDerivAt y (hs hy)).hasFDerivWithinAt.congr_fderiv (F.psi_hasFDerivAt y (hs hy)).fderiv.symm

lemma hasFDerivWithinAt_psi_inv (F : ScaledFlattening T k lam r_flat) {s : Set Cartesian}
    (hs : s ⊆ F.B_img) :
    ∀ x ∈ s, HasFDerivWithinAt F.psi_inv (fderiv ℝ F.psi_inv x) s x := fun x hx =>
  (F.psi_inv_hasFDerivAt x (hs hx)).hasFDerivWithinAt.congr_fderiv
    (F.psi_inv_hasFDerivAt x (hs hx)).fderiv.symm

lemma lintegral_image_psi (F : ScaledFlattening T k lam r_flat) {s : Set Cartesian}
    (hms : MeasurableSet s) (hs : s ⊆ ball (0 : Cartesian) r_flat) (g : Cartesian → ENNReal) :
    ∫⁻ x in F.psi '' s, g x = ENNReal.ofReal (lam ^ 3) * ∫⁻ y in s, g (F.psi y) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hms
    (F.hasFDerivWithinAt_psi hs) (F.psi_inj.injOn)]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hms fun y hy => ?_
  rw [F.psi_abs_det_fderiv y (hs hy)]

lemma integral_image_psi {G_sp : Type} [NormedAddCommGroup G_sp] [NormedSpace ℝ G_sp]
    (F : ScaledFlattening T k lam r_flat) {s : Set Cartesian}
    (hms : MeasurableSet s) (hs : s ⊆ ball (0 : Cartesian) r_flat) (g : Cartesian → G_sp) :
    ∫ x in F.psi '' s, g x = lam ^ 3 • ∫ y in s, g (F.psi y) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hms
    (F.hasFDerivWithinAt_psi hs) (F.psi_inj.injOn)]
  rw [← integral_smul]
  refine setIntegral_congr_fun hms fun y hy => ?_
  rw [F.psi_abs_det_fderiv y (hs hy)]

lemma lintegral_Q_img (F : ScaledFlattening T k lam r_flat) (g : Cartesian → ENNReal) :
    ∫⁻ x in F.Q_img, g x = ENNReal.ofReal (lam ^ 3) * ∫⁻ y in flatQ r_flat, g (F.psi y) := by
  rw [F.Q_img_eq_image]
  exact F.lintegral_image_psi (measurableSet_flatQ r_flat) inter_subset_right g

lemma integral_Q_img {G_sp : Type} [NormedAddCommGroup G_sp] [NormedSpace ℝ G_sp]
    (F : ScaledFlattening T k lam r_flat) (g : Cartesian → G_sp) :
    ∫ x in F.Q_img, g x = lam ^ 3 • ∫ y in flatQ r_flat, g (F.psi y) := by
  rw [F.Q_img_eq_image]
  exact F.integral_image_psi (measurableSet_flatQ r_flat) inter_subset_right g

lemma lintegral_B_img (F : ScaledFlattening T k lam r_flat) (g : Cartesian → ENNReal) :
    ∫⁻ x in F.B_img, g x = ENNReal.ofReal (lam ^ 3) * ∫⁻ y in ball (0 : Cartesian) r_flat, g (F.psi y) := by
  rw [F.B_img_eq_image]
  exact F.lintegral_image_psi measurableSet_ball Subset.rfl g

lemma integral_B_img {G_sp : Type} [NormedAddCommGroup G_sp] [NormedSpace ℝ G_sp]
    (F : ScaledFlattening T k lam r_flat) (g : Cartesian → G_sp) :
    ∫ x in F.B_img, g x = lam ^ 3 • ∫ y in ball (0 : Cartesian) r_flat, g (F.psi y) := by
  rw [F.B_img_eq_image]
  exact F.integral_image_psi measurableSet_ball Subset.rfl g

lemma quasiMeasurePreserving_psi_half (F : ScaledFlattening T k lam r_flat) (x₀ : Cartesian)
    [DecidablePred (· ∈ flatQ r_flat)] :
    Measure.QuasiMeasurePreserving (fun y => if y ∈ flatQ r_flat then F.psi y else x₀)
      (volume.restrict (flatQ r_flat)) (volume.restrict (U ∩ ball c R)) := by
  classical
  let psi_ext : Cartesian → Cartesian := fun y => if y ∈ flatQ r_flat then F.psi y else x₀
  refine Measure.QuasiMeasurePreserving.mk ?_ ?_
  · exact measurable_ite_of_continuousOn (isOpen_flatQ r_flat)
      (F.continuousOn_psi.mono inter_subset_right) x₀
  · refine Measure.AbsolutelyContinuous.mk fun t ht hZero => ?_
    rw [Measure.map_apply (measurable_ite_of_continuousOn (isOpen_flatQ r_flat)
      (F.continuousOn_psi.mono inter_subset_right) x₀) ht]
    rw [Measure.restrict_apply' (measurableSet_flatQ r_flat)]
    rw [Measure.restrict_apply' (isOpen_boundaryChart_domain χ).measurableSet] at hZero
    have hPreEq : psi_ext ⁻¹' t ∩ flatQ r_flat = flatQ r_flat ∩ F.psi ⁻¹' t := by
      ext y
      dsimp only [psi_ext]
      simp only [mem_inter_iff, mem_preimage]
      split_ifs with hy
      · exact and_comm
      · constructor <;> intro h
        · exact absurd h.2 hy
        · exact absurd h.1 hy
    rw [hPreEq]
    let s : Set Cartesian := flatQ r_flat ∩ F.psi ⁻¹' t
    have hms : MeasurableSet s := by
      change MeasurableSet (flatQ r_flat ∩ F.psi ⁻¹' t)
      rw [← hPreEq]
      exact ((measurable_ite_of_continuousOn (isOpen_flatQ r_flat)
        (F.continuousOn_psi.mono inter_subset_right) x₀) ht).inter (measurableSet_flatQ r_flat)
    have hsSub : s ⊆ flatQ r_flat := inter_subset_left
    have hImgSub : F.psi '' s ⊆ t ∩ (U ∩ ball c R) := by
      rintro _ ⟨y, ⟨hyQ, hyt⟩, rfl⟩
      exact ⟨hyt, F.psi_maps_half hyQ⟩
    have hImgZero : volume (F.psi '' s) = 0 :=
      le_antisymm ((measure_mono hImgSub).trans hZero.le) zero_le
    have hLInt : volume (F.psi '' s) = ENNReal.ofReal (lam ^ 3) * volume s := by
      have h1 := F.lintegral_image_psi hms (hsSub.trans inter_subset_right) (fun _ => 1)
      simpa only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter] using h1
    rw [hImgZero] at hLInt
    have hLam3Pos : (0 : ENNReal) < ENNReal.ofReal (lam ^ 3) :=
      ENNReal.ofReal_pos.mpr (pow_pos F.lam_pos 3)
    rcases mul_eq_zero.mp hLInt.symm with hBad | hVol
    · exact absurd hBad hLam3Pos.ne'
    · exact hVol

lemma quasiMeasurePreserving_psi_inv_half (F : ScaledFlattening T k lam r_flat) (y₀ : Cartesian)
    [DecidablePred (· ∈ ball T.p₀ (lam * r_flat / 4))] :
    Measure.QuasiMeasurePreserving
      (fun x => if x ∈ ball T.p₀ (lam * r_flat / 4) then F.psi_inv x else y₀)
      (volume.restrict (U ∩ ball T.p₀ (lam * r_flat / 4)))
      (volume.restrict (flatQ (r_flat / 2))) := by
  classical
  let inv_ext : Cartesian → Cartesian := fun x =>
    if x ∈ ball T.p₀ (lam * r_flat / 4) then F.psi_inv x else y₀
  have hContInv : ContinuousOn F.psi_inv (ball T.p₀ (lam * r_flat / 4)) :=
    F.continuousOn_psi_inv.mono (subset_closure.trans F.closure_subBall_subset_B_img)
  have hMeasInv : Measurable inv_ext :=
    measurable_ite_of_continuousOn isOpen_ball hContInv y₀
  refine Measure.QuasiMeasurePreserving.mk hMeasInv ?_
  refine Measure.AbsolutelyContinuous.mk fun t ht hZero => ?_
  rw [Measure.map_apply hMeasInv ht]
  have hDomSub : U ∩ ball T.p₀ (lam * r_flat / 4) ⊆ U ∩ ball c R := fun x hx =>
    ⟨hx.1, F.B_img_subset_domBall (F.closure_subBall_subset_B_img (subset_closure hx.2))⟩
  have hDomOpen : IsOpen (U ∩ ball T.p₀ (lam * r_flat / 4)) := by
    have hEq : U ∩ ball T.p₀ (lam * r_flat / 4) = (U ∩ ball c R) ∩ ball T.p₀ (lam * r_flat / 4) := by
      ext x
      constructor
      · intro hx; exact ⟨hDomSub hx, hx.2⟩
      · intro hx; exact ⟨hx.1.1, hx.2⟩
    rw [hEq]
    exact (isOpen_boundaryChart_domain χ).inter isOpen_ball
  rw [Measure.restrict_apply' hDomOpen.measurableSet]
  rw [Measure.restrict_apply' (measurableSet_flatQ (r_flat / 2))] at hZero
  have hPreEq : inv_ext ⁻¹' t ∩ (U ∩ ball T.p₀ (lam * r_flat / 4)) =
      F.psi_inv ⁻¹' t ∩ (U ∩ ball T.p₀ (lam * r_flat / 4)) := by
    ext x
    dsimp only [inv_ext]
    simp only [mem_inter_iff, mem_preimage]
    split_ifs with hx
    · rfl
    · constructor <;> intro h <;> exact absurd h.2.2 hx
  rw [hPreEq]
  let s : Set Cartesian := F.psi_inv ⁻¹' t ∩ (U ∩ ball T.p₀ (lam * r_flat / 4))
  have hms : MeasurableSet s := by
    change MeasurableSet (F.psi_inv ⁻¹' t ∩ (U ∩ ball T.p₀ (lam * r_flat / 4)))
    rw [← hPreEq]
    exact (hMeasInv ht).inter hDomOpen.measurableSet
  have hsB : s ⊆ F.B_img := fun x hx =>
    F.closure_subBall_subset_B_img (subset_closure hx.2.2)
  have hInj : Set.InjOn F.psi_inv s := fun x₁ _ x₂ _ h => by
    have h1 := congrArg F.psi h
    rwa [F.psi_comp_inv, F.psi_comp_inv] at h1
  have hImgSub : F.psi_inv '' s ⊆ t ∩ flatQ (r_flat / 2) := by
    rintro _ ⟨x, ⟨hxt, hxDom⟩, rfl⟩
    exact ⟨hxt, F.psi_inv_maps_half hxDom⟩
  have hImgZero : volume (F.psi_inv '' s) = 0 :=
    le_antisymm ((measure_mono hImgSub).trans hZero.le) zero_le
  have hLInt : volume (F.psi_inv '' s) = ENNReal.ofReal (lam⁻¹ ^ 3) * volume s := by
    have h1 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hms
      (F.hasFDerivWithinAt_psi_inv hsB) hInj (fun _ => (1 : ENNReal))
    have hLHS : ∫⁻ _ in F.psi_inv '' s, (1 : ENNReal) = volume (F.psi_inv '' s) := by
      simp [Measure.restrict_apply MeasurableSet.univ]
    have hRHS : ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ F.psi_inv x).det| * 1 =
        ENNReal.ofReal (lam⁻¹ ^ 3) * volume s := by
      calc
        ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ F.psi_inv x).det| * 1
            = ∫⁻ _ in s, ENNReal.ofReal (lam⁻¹ ^ 3) * 1 :=
              setLIntegral_congr_fun hms fun x hx => by rw [F.psi_inv_abs_det_fderiv (hsB hx)]
        _ = ENNReal.ofReal (lam⁻¹ ^ 3) * volume s := by
              simp [Measure.restrict_apply MeasurableSet.univ]
    exact hLHS.symm.trans (h1.trans hRHS)
  rw [hImgZero] at hLInt
  have hPos : (0 : ENNReal) < ENNReal.ofReal (lam⁻¹ ^ 3) :=
    ENNReal.ofReal_pos.mpr (pow_pos (inv_pos.mpr F.lam_pos) 3)
  rcases mul_eq_zero.mp hLInt.symm with hBad | hVol
  · exact absurd hBad hPos.ne'
  · exact hVol

end GeometryAndMeasure

end ScaledFlattening

section TranslateAndLipComposition

/-- Preimage of `U` under left translation `z ↦ p₀ + z`. -/
def translatePreimage {E : Type} [Add E] (p₀ : E) (U : Set E) : Set E :=
  {z : E | p₀ + z ∈ U}

lemma closure_translatePreimage {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p₀ : E) (U : Set E) :
    closure (translatePreimage p₀ U) = translatePreimage p₀ (closure U) :=
  ((Homeomorph.addLeft p₀).preimage_closure U).symm

lemma iteratedFDerivWithin_translate {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) (p₀ : E) {f : E → F} :
    ∀ {k : ℕ}, ContDiffOn ℝ k f U → ∀ {z : E}, z ∈ translatePreimage p₀ U →
      iteratedFDerivWithin ℝ k (fun x => f (p₀ + x)) (translatePreimage p₀ U) z =
        iteratedFDerivWithin ℝ k f U (p₀ + z) := by
  intro k
  have hUp : IsOpen (translatePreimage p₀ U) := hU.preimage (continuous_const.add continuous_id)
  induction k with
  | zero =>
    intro _ z _
    ext
    simp [iteratedFDerivWithin_zero_apply]
  | succ k ih =>
    intro hk z hz
    have hC_k : ContDiffOn ℝ k f U := hk.of_le (by exact_mod_cast Nat.le_succ k)
    have hEq_k : EqOn (iteratedFDerivWithin ℝ k (fun x => f (p₀ + x)) (translatePreimage p₀ U))
        (fun x => iteratedFDerivWithin ℝ k f U (p₀ + x)) (translatePreimage p₀ U) :=
      fun x hx => ih hC_k hx
    have hC1 : ContDiffOn ℝ (1 : ℕ) (iteratedFDerivWithin ℝ k f U) U :=
      contDiffOn_iteratedFDerivWithin hU.uniqueDiffOn k 1 (by convert hk using 2)
    have hDiffAt : DifferentiableAt ℝ (iteratedFDerivWithin ℝ k f U) (p₀ + z) :=
      ((hC1.differentiableOn one_ne_zero) (p₀ + z) hz).differentiableAt (hU.mem_nhds hz)
    have hHas : HasFDerivWithinAt (fun x => iteratedFDerivWithin ℝ k f U (p₀ + x))
        (fderiv ℝ (iteratedFDerivWithin ℝ k f U) (p₀ + z)) (translatePreimage p₀ U) z := by
      have hComp := hDiffAt.hasFDerivAt.comp z ((hasFDerivAt_id z).const_add p₀)
      rw [ContinuousLinearMap.comp_id] at hComp
      exact hComp.hasFDerivWithinAt
    rw [iteratedFDerivWithin_succ_eq_comp_left, iteratedFDerivWithin_succ_eq_comp_left]
    simp only [Function.comp_apply]
    congr 1
    rw [fderivWithin_congr hEq_k (ih hC_k hz),
      hHas.fderivWithin (hUp.uniqueDiffOn z hz),
      fderivWithin_eq_fderiv (hU.uniqueDiffOn (p₀ + z) hz) hDiffAt]

/-- `ClosedPatchJets` shifted by an arbitrary point `p₀` on any open set `U`. -/
def closedPatchJetsTranslate {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k : ℕ}
    (p₀ : E) (J : ClosedPatchJets U f k) :
    ClosedPatchJets (translatePreimage p₀ U) (fun z => f (p₀ + z)) k where
  isOpen := J.isOpen.preimage (continuous_const.add continuous_id)
  contDiffOn := J.contDiffOn.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hz => hz)
  jet m z := J.jet m (p₀ + z)
  agree m hm z hz := by
    dsimp only
    rw [J.agree m hm hz]
    exact (iteratedFDerivWithin_translate J.isOpen p₀
      (J.contDiffOn.of_le (by exact_mod_cast hm)) hz).symm
  continuous m hm :=
    (J.continuous m hm).comp (continuous_const.add continuous_id).continuousOn fun z hz => by
      rw [closure_translatePreimage] at hz
      exact hz

lemma holderData_translate {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k : ℕ} {β B : ℝ}
    (p₀ : E) (hf : HolderData U f k β B) :
    HolderData (translatePreimage p₀ U) (fun z => f (p₀ + z)) k β B := by
  obtain ⟨J, M, H, hB, hSum⟩ := hf
  refine ⟨closedPatchJetsTranslate p₀ J, M, H, ⟨hB.M_nonneg, hB.H_nonneg, ?_, ?_⟩, hSum⟩
  · intro m hm z hz
    rw [closure_translatePreimage] at hz
    exact hB.jet_le m hm (p₀ + z) hz
  · intro z₁ hz₁ z₂ hz₂ hNe
    rw [closure_translatePreimage] at hz₁ hz₂
    have hDist : dist (p₀ + z₁) (p₀ + z₂) = dist z₁ z₂ := by simp [dist_eq_norm]
    have hNe' : p₀ + z₁ ≠ p₀ + z₂ := fun h => hNe (add_left_cancel h)
    simpa only [closedPatchJetsTranslate, hDist] using
      hB.increment_le (p₀ + z₁) hz₁ (p₀ + z₂) hz₂ hNe'

lemma littleData_translate {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k : ℕ} {β : ℝ}
    (p₀ : E) (hf : LittleData U f k β) :
    LittleData (translatePreimage p₀ U) (fun z => f (p₀ + z)) k β := by
  obtain ⟨J, hJ⟩ := hf
  refine ⟨closedPatchJetsTranslate p₀ J, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hMod⟩ := hJ ε hε
  refine ⟨δ, hδ, fun z₁ hz₁ z₂ hz₂ hDist => ?_⟩
  rw [closure_translatePreimage] at hz₁ hz₂
  have hDistEq : dist (p₀ + z₁) (p₀ + z₂) = dist z₁ z₂ := by simp [dist_eq_norm]
  simpa only [closedPatchJetsTranslate, hDistEq] using
    hMod (p₀ + z₁) hz₁ (p₀ + z₂) hz₂ (hDistEq.symm ▸ hDist)

/-- `HolderBudget` augmented with an explicit global Lipschitz bound `L` on all lower-order
jets `m < k` over `closure U`, allowing composition and bilinear estimates on non-convex domains. -/
structure LipJetBound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k : ℕ}
    (J : ClosedPatchJets U f k) (β L B : ℝ) : Prop where
  L_nonneg : 0 ≤ L
  budget : HolderBudget J β B
  lip : ∀ m : ℕ, m < k → ∀ x ∈ closure U, ∀ y ∈ closure U,
    ‖J.jet m x - J.jet m y‖ ≤ L * dist x y

lemma lipJetBound_of_convex {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hConv : Convex ℝ U)
    {f : E → F} {k : ℕ} (J : ClosedPatchJets U f k) {β B : ℝ}
    (hB : HolderBudget J β B) :
    LipJetBound J β B B := by
  have hB0 : 0 ≤ B := holderBudget_nonneg hB
  obtain ⟨M, H, hBd, hSum⟩ := hB
  refine ⟨hB0, ⟨M, H, hBd, hSum⟩, fun m hm x hx y hy => ?_⟩
  have hLip := norm_jet_sub_le_lipschitz_of_convex hConv J hBd hm hx hy
  have hMm1 : M (m + 1) ≤ B := by
    have hSingle : M (m + 1) ≤ ∑ i ∈ Finset.range (k + 1), M i :=
      Finset.single_le_sum
        (fun i hi => hBd.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
        (Finset.mem_range.mpr (Nat.succ_lt_succ hm))
    linarith [hBd.H_nonneg]
  exact hLip.trans (mul_le_mul_of_nonneg_right hMm1 dist_nonneg)

lemma lipJetBound_restrict {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U V : Set E} (hV : IsOpen V) (hVU : V ⊆ U)
    {f : E → F} {k : ℕ} {J : ClosedPatchJets U f k} {β L B : ℝ}
    (hJ : LipJetBound J β L B) :
    LipJetBound (J.restrict hV hVU) β L B := by
  obtain ⟨M, H, hBd, hSum⟩ := hJ.budget
  exact ⟨hJ.L_nonneg, ⟨M, H, hBd.restrict hV hVU, hSum⟩, fun m hm x hx y hy =>
    hJ.lip m hm x (closure_mono hVU hx) y (closure_mono hVU hy)⟩

lemma lipJetBound_mono {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k : ℕ}
    {J : ClosedPatchJets U f k} {β L L' B B' : ℝ}
    (hJ : LipJetBound J β L B) (hLL : L ≤ L') (hBB : B ≤ B') :
    LipJetBound J β L' B' :=
  ⟨hJ.L_nonneg.trans hLL, holderBudget_mono hJ.budget hBB, fun m hm x hx y hy =>
    (hJ.lip m hm x hx y hy).trans (mul_le_mul_of_nonneg_right hLL dist_nonneg)⟩

lemma lipJetBound_derivative {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k : ℕ}
    {J : ClosedPatchJets U f (k + 1)} {β L B : ℝ}
    (hJ : LipJetBound J β L B) :
    LipJetBound J.derivative β L B := by
  obtain ⟨M, H, hBd, hSum⟩ := hJ.budget
  refine ⟨hJ.L_nonneg, ⟨fun m => M (m + 1), H, hBd.derivative, ?_⟩, fun m hm x hx y hy => ?_⟩
  · rw [Finset.sum_range_succ'] at hSum
    linarith [hBd.M_nonneg 0 (Nat.zero_le _)]
  · change ‖continuousMultilinearCurryRightEquiv' ℝ m E F (J.jet (m + 1) x) -
        continuousMultilinearCurryRightEquiv' ℝ m E F (J.jet (m + 1) y)‖ ≤ L * dist x y
    rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
    exact hJ.lip (m + 1) (Nat.succ_lt_succ hm) x hx y hy

lemma lipJetBound_add {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f g : E → F} {k : ℕ}
    {Jf : ClosedPatchJets U f k} {Jg : ClosedPatchJets U g k} {β Lf Bf Lg Bg : ℝ}
    (hJf : LipJetBound Jf β Lf Bf) (hJg : LipJetBound Jg β Lg Bg) :
    LipJetBound (closedPatchJetsAdd Jf Jg) β (Lf + Lg) (Bf + Bg) := by
  refine ⟨add_nonneg hJf.L_nonneg hJg.L_nonneg,
    holderBudget_closedPatchJetsAdd hJf.budget hJg.budget, fun m hm x hx y hy => ?_⟩
  change ‖(Jf.jet m x + Jg.jet m x) - (Jf.jet m y + Jg.jet m y)‖ ≤ (Lf + Lg) * dist x y
  rw [add_sub_add_comm]
  calc
    ‖(Jf.jet m x - Jf.jet m y) + (Jg.jet m x - Jg.jet m y)‖
        ≤ ‖Jf.jet m x - Jf.jet m y‖ + ‖Jg.jet m x - Jg.jet m y‖ := norm_add_le _ _
    _ ≤ Lf * dist x y + Lg * dist x y :=
        add_le_add (hJf.lip m hm x hx y hy) (hJg.lip m hm x hx y hy)
    _ = (Lf + Lg) * dist x y := by ring

lemma lipJetBound_ofLe {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {m k : ℕ}
    (J : ClosedPatchJets U f k) {β L B : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hJ : LipJetBound J β L B) (hm : m ≤ k) :
    LipJetBound (closedPatchJetsOfLe J hm) β L (3 * B + L) := by
  have hB0 : 0 ≤ B := holderBudget_nonneg hJ.budget
  obtain ⟨M, H, hBd, hSum⟩ := hJ.budget
  let H' : ℝ := if m < k then max (2 * M m) L else H
  have hMm_le : M m ≤ B := by
    have h1 : M m ≤ ∑ i ∈ Finset.range (k + 1), M i :=
      Finset.single_le_sum
        (fun i hi => hBd.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    linarith [hBd.H_nonneg]
  have hH'_nonneg : 0 ≤ H' := by
    dsimp only [H']
    split_ifs
    · exact le_max_of_le_right hJ.L_nonneg
    · exact hBd.H_nonneg
  refine ⟨hJ.L_nonneg, ⟨M, H', ⟨fun i hi => hBd.M_nonneg i (hi.trans hm), hH'_nonneg,
    fun i hi => hBd.jet_le i (hi.trans hm), ?_⟩, ?_⟩, fun i hi x hx y hy =>
    hJ.lip i (lt_of_lt_of_le hi hm) x hx y hy⟩
  · intro x hx y hy hxy
    dsimp only [H']
    split_ifs with hlt
    · have hDistPos : 0 < dist x y := dist_pos.mpr hxy
      change ‖J.jet m x - J.jet m y‖ ≤ max (2 * M m) L * dist x y ^ β
      by_cases hDistLe : dist x y ≤ 1
      · have hPow1B : dist x y ^ (1 - β) ≤ 1 :=
          Real.rpow_le_one dist_nonneg hDistLe (sub_nonneg.mpr hβ₁)
        have hSplit : dist x y = dist x y ^ (1 - β) * dist x y ^ β := by
          rw [← Real.rpow_add hDistPos, sub_add_cancel, Real.rpow_one]
        calc
          ‖J.jet m x - J.jet m y‖ ≤ L * dist x y := hJ.lip m hlt x hx y hy
          _ = L * (dist x y ^ (1 - β) * dist x y ^ β) := by conv_lhs => rw [hSplit]
          _ ≤ L * (1 * dist x y ^ β) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hPow1B (Real.rpow_nonneg dist_nonneg β)) hJ.L_nonneg
          _ = L * dist x y ^ β := by rw [one_mul]
          _ ≤ max (2 * M m) L * dist x y ^ β :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg β)
      · have hOneLe : (1 : ℝ) ≤ dist x y ^ β :=
          Real.one_le_rpow (by linarith) hβ₀
        calc
          ‖J.jet m x - J.jet m y‖ ≤ ‖J.jet m x‖ + ‖J.jet m y‖ := norm_sub_le _ _
          _ ≤ M m + M m := add_le_add (hBd.jet_le m hm x hx) (hBd.jet_le m hm y hy)
          _ = (2 * M m) * 1 := by ring
          _ ≤ (2 * M m) * dist x y ^ β :=
              mul_le_mul_of_nonneg_left hOneLe (mul_nonneg (by norm_num) (hBd.M_nonneg m hm))
          _ ≤ max (2 * M m) L * dist x y ^ β :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg β)
    · have hmEq : m = k := le_antisymm hm (not_lt.mp hlt)
      subst hmEq
      exact hBd.increment_le x hx y hy hxy
  · have hSumM : ∑ i ∈ Finset.range (m + 1), M i ≤ ∑ i ∈ Finset.range (k + 1), M i :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ hm))
        (fun i hi _ => hBd.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    have hH_le : H ≤ B := by
      have hS0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), M i :=
        Finset.sum_nonneg fun i hi => hBd.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      linarith
    have hH'_le : H' ≤ 2 * B + L := by
      dsimp only [H']
      split_ifs
      · exact max_le (by linarith [hMm_le, hB0, hJ.L_nonneg]) (by linarith [hB0, hJ.L_nonneg])
      · linarith [hH_le, hB0, hJ.L_nonneg]
    have hSumM_le : ∑ i ∈ Finset.range (m + 1), M i ≤ B := by linarith [hSumM, hSum, hBd.H_nonneg]
    linarith

lemma littleTop_of_le_lip {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {m k : ℕ}
    (J : ClosedPatchJets U f k) {β L B : ℝ} (_hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hJ : LipJetBound J β L B) (hL : LittleTop J β) (hm : m ≤ k) :
    LittleTop (closedPatchJetsOfLe J hm) β := by
  rcases lt_or_eq_of_le hm with hlt | rfl
  · intro ε hε
    have hExpPos : 0 < 1 - β := sub_pos.mpr hβ₁
    have hL1Pos : 0 < L + 1 := by linarith [hJ.L_nonneg]
    let δ : ℝ := (ε / (L + 1)) ^ (1 / (1 - β))
    have hδPos : 0 < δ := Real.rpow_pos_of_pos (div_pos hε hL1Pos) _
    refine ⟨δ, hδPos, fun x hx y hy hDist => ?_⟩
    by_cases hEq : x = y
    · subst hEq
      simp only [sub_self, norm_zero, dist_self]
      exact mul_nonneg hε.le (Real.rpow_nonneg le_rfl β)
    · have hDistPos : 0 < dist x y := dist_pos.mpr hEq
      have hSplit : dist x y = dist x y ^ (1 - β) * dist x y ^ β := by
        rw [← Real.rpow_add hDistPos, sub_add_cancel, Real.rpow_one]
      have hPow : dist x y ^ (1 - β) ≤ ε / (L + 1) := by
        have hLe : dist x y ^ (1 - β) ≤ δ ^ (1 - β) :=
          Real.rpow_le_rpow dist_nonneg hDist.le hExpPos.le
        have hInv : δ ^ (1 - β) = ε / (L + 1) := by
          dsimp only [δ]
          rw [← Real.rpow_mul (div_pos hε hL1Pos).le, one_div_mul_cancel hExpPos.ne', Real.rpow_one]
        exact hLe.trans_eq hInv
      calc
        ‖J.jet m x - J.jet m y‖ ≤ L * dist x y := hJ.lip m hlt x hx y hy
        _ = (L * dist x y ^ (1 - β)) * dist x y ^ β := by
            conv_lhs => rw [hSplit]; ring
        _ ≤ (L * (ε / (L + 1))) * dist x y ^ β := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hPow hJ.L_nonneg) (Real.rpow_nonneg dist_nonneg β)
        _ ≤ ε * dist x y ^ β := by
            have hFrac : L * (ε / (L + 1)) ≤ ε := by
              rw [mul_div_assoc', div_le_iff₀ hL1Pos]
              nlinarith [hJ.L_nonneg, hε]
            exact mul_le_mul_of_nonneg_right hFrac (Real.rpow_nonneg dist_nonneg β)
  · exact hL

private def closedPatchJetsCast {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k k' : ℕ}
    (hEq : k = k') (J : ClosedPatchJets U f k) : ClosedPatchJets U f k' :=
  hEq ▸ J

private lemma lipJetBound_cast {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k k' : ℕ}
    (hEq : k = k') {J : ClosedPatchJets U f k} {β L B : ℝ}
    (hJ : LipJetBound J β L B) : LipJetBound (closedPatchJetsCast hEq J) β L B := by
  subst hEq; exact hJ

private lemma littleTop_cast {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k k' : ℕ}
    (hEq : k = k') {J : ClosedPatchJets U f k} {β : ℝ}
    (hL : LittleTop J β) : LittleTop (closedPatchJetsCast hEq J) β := by
  subst hEq; exact hL

private lemma holderData_cast {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k k' : ℕ}
    (hEq : k = k') {β B : ℝ} (hf : HolderData U f k β B) : HolderData U f k' β B := by
  subst hEq; exact hf

private lemma littleData_cast {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k k' : ℕ}
    (hEq : k = k') {β : ℝ} (hf : LittleData U f k β) : LittleData U f k' β := by
  subst hEq; exact hf

theorem exists_closedPatchJets_bilinear_lip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ k : ℕ, ∃ C_bil C_lip : ℝ, 0 ≤ C_bil ∧ 0 ≤ C_lip ∧
      ∀ {U₁ U₂ W : Type} [NormedAddCommGroup U₁] [NormedSpace ℝ U₁]
        [NormedAddCommGroup U₂] [NormedSpace ℝ U₂]
        [NormedAddCommGroup W] [NormedSpace ℝ W]
        (B : U₁ →L[ℝ] U₂ →L[ℝ] W) (Bnorm : ℝ), 0 ≤ Bnorm →
        (∀ u v, ‖B u v‖ ≤ Bnorm * ‖u‖ * ‖v‖) →
        ∀ {U : Set E} {f : E → U₁} {g : E → U₂}
          (Jf : ClosedPatchJets U f k) (Jg : ClosedPatchJets U g k)
          {β Lf Bf Lg Bg : ℝ}, 0 ≤ β → β ≤ 1 →
          LipJetBound Jf β Lf Bf → LipJetBound Jg β Lg Bg →
          ∃ J : ClosedPatchJets U (fun x => B (f x) (g x)) k,
            LipJetBound J β (C_lip * Bnorm * (Bf + Lf) * (Bg + Lg))
              (C_bil * Bnorm * (Bf + Lf) * (Bg + Lg)) := by
  intro k
  induction k with
  | zero =>
    refine ⟨3, 0, by norm_num, le_rfl, ?_⟩
    intro U₁ U₂ W _ _ _ _ _ _ B Bnorm hBnorm0 hBnorm U f g Jf Jg β Lf Bf Lg Bg _hβ₀ _hβ₁ hJf hJg
    have hBf0 : 0 ≤ Bf := holderBudget_nonneg hJf.budget
    have hBg0 : 0 ≤ Bg := holderBudget_nonneg hJg.budget
    obtain ⟨Mf, Hf, hBf, hSumF⟩ := hJf.budget
    obtain ⟨Mg, Hg, hBg, hSumG⟩ := hJg.budget
    simp only [Nat.zero_add, Finset.sum_range_one] at hSumF hSumG
    have hMf0 : 0 ≤ Mf 0 := hBf.M_nonneg 0 le_rfl
    have hMg0 : 0 ≤ Mg 0 := hBg.M_nonneg 0 le_rfl
    have hMf0_le : Mf 0 ≤ Bf := by linarith [hBf.H_nonneg]
    have hMg0_le : Mg 0 ≤ Bg := by linarith [hBg.H_nonneg]
    have hHf_le : Hf ≤ Bf := by linarith [hMf0]
    have hHg_le : Hg ≤ Bg := by linarith [hMg0]
    have hCont : ContinuousOn (fun x => B (Jf.value x) (Jg.value x)) (closure U) :=
      B.continuous₂.comp_continuousOn
        ((closedPatchJets_value_continuousOn Jf).prodMk (closedPatchJets_value_continuousOn Jg))
    have hEq : EqOn (fun x => B (Jf.value x) (Jg.value x)) (fun x => B (f x) (g x)) U :=
      fun x hx => by dsimp only; rw [Jf.value_eq hx, Jg.value_eq hx]
    let J := closedPatchJetsZero Jf.isOpen hCont hEq
    refine ⟨J, by rw [zero_mul, zero_mul, zero_mul], ⟨fun _ => Bnorm * Bf * Bg, Bnorm * (Mf 0 * Hg + Hf * Mg 0),
      holderBound_closedPatchJetsZero Jf.isOpen hCont hEq (by positivity)
        (mul_nonneg hBnorm0 (add_nonneg (mul_nonneg hMf0 hBg.H_nonneg) (mul_nonneg hBf.H_nonneg hMg0)))
        ?_ ?_, ?_⟩, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
    · intro x hx
      have hfx : ‖Jf.value x‖ ≤ Mf 0 := by
        rw [value_eq_curryFin0 Jf x, LinearIsometryEquiv.norm_map]
        exact hBf.jet_le 0 le_rfl x hx
      have hgx : ‖Jg.value x‖ ≤ Mg 0 := by
        rw [value_eq_curryFin0 Jg x, LinearIsometryEquiv.norm_map]
        exact hBg.jet_le 0 le_rfl x hx
      calc
        ‖B (Jf.value x) (Jg.value x)‖ ≤ Bnorm * ‖Jf.value x‖ * ‖Jg.value x‖ := hBnorm _ _
        _ ≤ Bnorm * Bf * Bg :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hfx.trans hMf0_le) hBnorm0)
              (hgx.trans hMg0_le) (norm_nonneg _) (mul_nonneg hBnorm0 hBf0)
    · intro x hx y hy hxy
      have hfx : ‖Jf.value x‖ ≤ Mf 0 := by
        rw [value_eq_curryFin0 Jf x, LinearIsometryEquiv.norm_map]
        exact hBf.jet_le 0 le_rfl x hx
      have hgy : ‖Jg.value y‖ ≤ Mg 0 := by
        rw [value_eq_curryFin0 Jg y, LinearIsometryEquiv.norm_map]
        exact hBg.jet_le 0 le_rfl y hy
      have hfx_y : ‖Jf.value x - Jf.value y‖ ≤ Hf * dist x y ^ β := by
        have hSub : Jf.value x - Jf.value y =
            (continuousMultilinearCurryFin0 ℝ E U₁) (Jf.jet 0 x - Jf.jet 0 y) := by
          rw [value_eq_curryFin0 Jf x, value_eq_curryFin0 Jf y, ← map_sub]
        rw [hSub, LinearIsometryEquiv.norm_map]
        exact hBf.increment_le x hx y hy hxy
      have hgx_y : ‖Jg.value x - Jg.value y‖ ≤ Hg * dist x y ^ β := by
        have hSub : Jg.value x - Jg.value y =
            (continuousMultilinearCurryFin0 ℝ E U₂) (Jg.jet 0 x - Jg.jet 0 y) := by
          rw [value_eq_curryFin0 Jg x, value_eq_curryFin0 Jg y, ← map_sub]
        rw [hSub, LinearIsometryEquiv.norm_map]
        exact hBg.increment_le x hx y hy hxy
      have hSplit : B (Jf.value x) (Jg.value x) - B (Jf.value y) (Jg.value y) =
          B (Jf.value x) (Jg.value x - Jg.value y) + B (Jf.value x - Jf.value y) (Jg.value y) := by
        simp [map_sub]
      rw [hSplit]
      calc
        ‖B (Jf.value x) (Jg.value x - Jg.value y) + B (Jf.value x - Jf.value y) (Jg.value y)‖
            ≤ ‖B (Jf.value x) (Jg.value x - Jg.value y)‖ +
                ‖B (Jf.value x - Jf.value y) (Jg.value y)‖ := norm_add_le _ _
        _ ≤ Bnorm * ‖Jf.value x‖ * ‖Jg.value x - Jg.value y‖ +
              Bnorm * ‖Jf.value x - Jf.value y‖ * ‖Jg.value y‖ :=
            add_le_add (hBnorm _ _) (hBnorm _ _)
        _ ≤ Bnorm * Mf 0 * (Hg * dist x y ^ β) + Bnorm * (Hf * dist x y ^ β) * Mg 0 :=
            add_le_add
              (mul_le_mul (mul_le_mul_of_nonneg_left hfx hBnorm0) hgx_y (norm_nonneg _)
                (mul_nonneg hBnorm0 hMf0))
              (mul_le_mul (mul_le_mul_of_nonneg_left hfx_y hBnorm0) hgy (norm_nonneg _)
                (mul_nonneg hBnorm0 (mul_nonneg hBf.H_nonneg (Real.rpow_nonneg dist_nonneg _))))
        _ = Bnorm * (Mf 0 * Hg + Hf * Mg 0) * dist x y ^ β := by ring
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have h1 : Bnorm * Mf 0 * Mg 0 ≤ Bnorm * Bf * Bg :=
        mul_le_mul (mul_le_mul_of_nonneg_left hMf0_le hBnorm0) hMg0_le hMg0
          (mul_nonneg hBnorm0 hBf0)
      have h2 : Bnorm * (Mf 0 * Hg) ≤ Bnorm * Bf * Bg := by
        rw [← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hMf0_le hBnorm0) hHg_le hBg.H_nonneg
          (mul_nonneg hBnorm0 hBf0)
      have h3 : Bnorm * (Hf * Mg 0) ≤ Bnorm * Bf * Bg := by
        rw [← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hHf_le hBnorm0) hMg0_le hMg0
          (mul_nonneg hBnorm0 hBf0)
      have h4 : Bnorm * Bf * Bg ≤ Bnorm * (Bf + Lf) * (Bg + Lg) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hJf.L_nonneg]) hBnorm0)
          (by linarith [hJg.L_nonneg]) hBg0 (mul_nonneg hBnorm0 (add_nonneg hBf0 hJf.L_nonneg))
      linarith
  | succ k ih =>
    obtain ⟨C_bil, C_lip, hCbil0, hClip0, hIH⟩ := ih
    refine ⟨1 + 8 * C_bil, max 1 (8 * C_lip), by linarith, by positivity, ?_⟩
    intro U₁ U₂ W _ _ _ _ _ _ B Bnorm hBnorm0 hBnorm U f g Jf Jg β Lf Bf Lg Bg hβ₀ hβ₁ hJf hJg
    have hBf0 : 0 ≤ Bf := holderBudget_nonneg hJf.budget
    have hBg0 : 0 ≤ Bg := holderBudget_nonneg hJg.budget
    let B₁ : U₁ →L[ℝ] (E →L[ℝ] U₂) →L[ℝ] (E →L[ℝ] W) :=
      (ContinuousLinearMap.compL ℝ E U₂ W).comp B
    let B₂ : U₂ →L[ℝ] (E →L[ℝ] U₁) →L[ℝ] (E →L[ℝ] W) :=
      (ContinuousLinearMap.compL ℝ E U₁ W).comp B.flip
    have hB₁_norm : ∀ u L, ‖B₁ u L‖ ≤ Bnorm * ‖u‖ * ‖L‖ := fun u L => by
      change ‖(B u).comp L‖ ≤ Bnorm * ‖u‖ * ‖L‖
      have hu : ‖B u‖ ≤ Bnorm * ‖u‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBnorm0 (norm_nonneg u)) fun v => by
          simpa only [mul_assoc] using hBnorm u v
      exact (ContinuousLinearMap.opNorm_comp_le (B u) L).trans
        (mul_le_mul_of_nonneg_right hu (norm_nonneg L))
    have hB₂_norm : ∀ v L, ‖B₂ v L‖ ≤ Bnorm * ‖v‖ * ‖L‖ := fun v L => by
      change ‖(B.flip v).comp L‖ ≤ Bnorm * ‖v‖ * ‖L‖
      have hv : ‖B.flip v‖ ≤ Bnorm * ‖v‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBnorm0 (norm_nonneg v)) fun u => by
          change ‖B u v‖ ≤ Bnorm * ‖v‖ * ‖u‖
          exact (hBnorm u v).trans_eq (by ring)
      exact (ContinuousLinearMap.opNorm_comp_le (B.flip v) L).trans
        (mul_le_mul_of_nonneg_right hv (norm_nonneg L))
    have hJfLe : LipJetBound (closedPatchJetsOfLe Jf (Nat.le_succ k)) β Lf (3 * Bf + Lf) :=
      lipJetBound_ofLe Jf hβ₀ hβ₁ hJf (Nat.le_succ k)
    have hJgLe : LipJetBound (closedPatchJetsOfLe Jg (Nat.le_succ k)) β Lg (3 * Bg + Lg) :=
      lipJetBound_ofLe Jg hβ₀ hβ₁ hJg (Nat.le_succ k)
    have hJfD := lipJetBound_derivative hJf
    have hJgD := lipJetBound_derivative hJg
    obtain ⟨J₁, hJ₁⟩ := hIH B₁ Bnorm hBnorm0 hB₁_norm
      (closedPatchJetsOfLe Jf (Nat.le_succ k)) Jg.derivative hβ₀ hβ₁ hJfLe hJgD
    obtain ⟨J₂, hJ₂⟩ := hIH B₂ Bnorm hBnorm0 hB₂_norm
      (closedPatchJetsOfLe Jg (Nat.le_succ k)) Jf.derivative hβ₀ hβ₁ hJgLe hJfD
    let J' := closedPatchJetsAdd J₁ J₂
    have hJ'Lip : LipJetBound J' β (8 * C_lip * Bnorm * (Bf + Lf) * (Bg + Lg))
        (8 * C_bil * Bnorm * (Bf + Lf) * (Bg + Lg)) := by
      have hSum := lipJetBound_add hJ₁ hJ₂
      have hLe1 : (3 * Bf + Lf + Lf) * (Bg + Lg) ≤ 4 * (Bf + Lf) * (Bg + Lg) :=
        mul_le_mul_of_nonneg_right (by linarith [hBf0, hJf.L_nonneg])
          (add_nonneg hBg0 hJg.L_nonneg)
      have hLe2 : (3 * Bg + Lg + Lg) * (Bf + Lf) ≤ 4 * (Bf + Lf) * (Bg + Lg) := by
        calc
          (3 * Bg + Lg + Lg) * (Bf + Lf)
              ≤ (4 * (Bg + Lg)) * (Bf + Lf) :=
                mul_le_mul_of_nonneg_right (by linarith [hBg0, hJg.L_nonneg])
                  (add_nonneg hBf0 hJf.L_nonneg)
          _ = 4 * (Bf + Lf) * (Bg + Lg) := by ring
      have hLipBd : C_lip * Bnorm * (3 * Bf + Lf + Lf) * (Bg + Lg) +
            C_lip * Bnorm * (3 * Bg + Lg + Lg) * (Bf + Lf) ≤
          8 * C_lip * Bnorm * (Bf + Lf) * (Bg + Lg) := by
        calc
          C_lip * Bnorm * (3 * Bf + Lf + Lf) * (Bg + Lg) +
              C_lip * Bnorm * (3 * Bg + Lg + Lg) * (Bf + Lf)
            = (C_lip * Bnorm) * ((3 * Bf + Lf + Lf) * (Bg + Lg) +
                (3 * Bg + Lg + Lg) * (Bf + Lf)) := by ring
          _ ≤ (C_lip * Bnorm) * (4 * (Bf + Lf) * (Bg + Lg) + 4 * (Bf + Lf) * (Bg + Lg)) :=
              mul_le_mul_of_nonneg_left (add_le_add hLe1 hLe2) (mul_nonneg hClip0 hBnorm0)
          _ = 8 * C_lip * Bnorm * (Bf + Lf) * (Bg + Lg) := by ring
      have hBilBd : C_bil * Bnorm * (3 * Bf + Lf + Lf) * (Bg + Lg) +
            C_bil * Bnorm * (3 * Bg + Lg + Lg) * (Bf + Lf) ≤
          8 * C_bil * Bnorm * (Bf + Lf) * (Bg + Lg) := by
        calc
          C_bil * Bnorm * (3 * Bf + Lf + Lf) * (Bg + Lg) +
              C_bil * Bnorm * (3 * Bg + Lg + Lg) * (Bf + Lf)
            = (C_bil * Bnorm) * ((3 * Bf + Lf + Lf) * (Bg + Lg) +
                (3 * Bg + Lg + Lg) * (Bf + Lf)) := by ring
          _ ≤ (C_bil * Bnorm) * (4 * (Bf + Lf) * (Bg + Lg) + 4 * (Bf + Lf) * (Bg + Lg)) :=
              mul_le_mul_of_nonneg_left (add_le_add hLe1 hLe2) (mul_nonneg hCbil0 hBnorm0)
          _ = 8 * C_bil * Bnorm * (Bf + Lf) * (Bg + Lg) := by ring
      exact lipJetBound_mono hSum hLipBd hBilBd
    have hCont0 : ContinuousOn (fun x => B (Jf.value x) (Jg.value x)) (closure U) :=
      B.continuous₂.comp_continuousOn
        ((closedPatchJets_value_continuousOn Jf).prodMk (closedPatchJets_value_continuousOn Jg))
    have hEq0 : EqOn (fun x => B (Jf.value x) (Jg.value x)) (fun x => B (f x) (g x)) U :=
      fun x hx => by dsimp only; rw [Jf.value_eq hx, Jg.value_eq hx]
    have hDeriv : ∀ x ∈ U, HasFDerivWithinAt (fun y => B (f y) (g y))
        (B₁ (f x) (fderivWithin ℝ g U x) + B₂ (g x) (fderivWithin ℝ f U x)) U x := by
      intro x hx
      have hfx := (Jf.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
        |>.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
      have hgx := (Jg.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
        |>.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
      have hBxy := (B.isBoundedBilinearMap.hasFDerivAt (f x, g x)).hasFDerivWithinAt (s := Set.univ)
      have hComp := hBxy.comp x (hfx.prodMk hgx) (fun _ _ => mem_univ _)
      refine hComp.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [B₁, B₂, ContinuousLinearMap.compL_apply, IsBoundedBilinearMap.deriv_apply]
    obtain ⟨M', H', hB', hSum'⟩ := hJ'Lip.budget
    obtain ⟨Mf, Hf, hBf, hSumF⟩ := hJf.budget
    obtain ⟨Mg, Hg, hBg, hSumG⟩ := hJg.budget
    have hMf0_le : Mf 0 ≤ Bf := by
      have : Mf 0 ≤ ∑ j ∈ Finset.range (k + 2), Mf j :=
        Finset.single_le_sum (fun j hj => hBf.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
          (Finset.mem_range.mpr (Nat.zero_lt_succ _))
      linarith [hBf.H_nonneg]
    have hMg0_le : Mg 0 ≤ Bg := by
      have : Mg 0 ≤ ∑ j ∈ Finset.range (k + 2), Mg j :=
        Finset.single_le_sum (fun j hj => hBg.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
          (Finset.mem_range.mpr (Nat.zero_lt_succ _))
      linarith [hBg.H_nonneg]
    have hM₀_bd : ∀ x ∈ closure U, ‖B (Jf.value x) (Jg.value x)‖ ≤ Bnorm * Bf * Bg := by
      intro x hx
      have hfx : ‖Jf.value x‖ ≤ Mf 0 := by
        rw [value_eq_curryFin0 Jf x, LinearIsometryEquiv.norm_map]
        exact hBf.jet_le 0 (Nat.zero_le _) x hx
      have hgx : ‖Jg.value x‖ ≤ Mg 0 := by
        rw [value_eq_curryFin0 Jg x, LinearIsometryEquiv.norm_map]
        exact hBg.jet_le 0 (Nat.zero_le _) x hx
      calc
        ‖B (Jf.value x) (Jg.value x)‖ ≤ Bnorm * ‖Jf.value x‖ * ‖Jg.value x‖ := hBnorm _ _
        _ ≤ Bnorm * Bf * Bg :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hfx.trans hMf0_le) hBnorm0)
              (hgx.trans hMg0_le) (norm_nonneg _) (mul_nonneg hBnorm0 hBf0)
    let J := closedPatchJetsOfFDeriv hCont0 hEq0 hDeriv J'
    have hBudgetJ : HolderBudget J β ((1 + 8 * C_bil) * Bnorm * (Bf + Lf) * (Bg + Lg)) := by
      have h0 : HolderBudget J β (Bnorm * Bf * Bg + 8 * C_bil * Bnorm * (Bf + Lf) * (Bg + Lg)) := by
        refine ⟨fun j => match j with | 0 => Bnorm * Bf * Bg | m + 1 => M' m, H',
          holderBound_closedPatchJetsOfFDeriv hCont0 hEq0 hDeriv hB'
            (mul_nonneg (mul_nonneg hBnorm0 hBf0) hBg0) hM₀_bd, ?_⟩
        rw [Finset.sum_range_succ']
        dsimp only
        linarith
      have h1 : Bnorm * Bf * Bg ≤ Bnorm * (Bf + Lf) * (Bg + Lg) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hJf.L_nonneg]) hBnorm0)
          (by linarith [hJg.L_nonneg]) hBg0 (mul_nonneg hBnorm0 (add_nonneg hBf0 hJf.L_nonneg))
      exact holderBudget_mono h0 (by nlinarith)
    refine ⟨J, mul_nonneg (mul_nonneg (mul_nonneg (le_max_of_le_left zero_le_one) hBnorm0)
        (add_nonneg hBf0 hJf.L_nonneg)) (add_nonneg hBg0 hJg.L_nonneg),
      hBudgetJ, fun m hm x hx y hy => ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hmPos
    · have hfx_y : ‖Jf.value x - Jf.value y‖ ≤ Lf * dist x y := by
        have hSub : Jf.value x - Jf.value y =
            (continuousMultilinearCurryFin0 ℝ E U₁) (Jf.jet 0 x - Jf.jet 0 y) := by
          rw [value_eq_curryFin0 Jf x, value_eq_curryFin0 Jf y, ← map_sub]
        rw [hSub, LinearIsometryEquiv.norm_map]
        exact hJf.lip 0 (Nat.zero_lt_succ k) x hx y hy
      have hgx_y : ‖Jg.value x - Jg.value y‖ ≤ Lg * dist x y := by
        have hSub : Jg.value x - Jg.value y =
            (continuousMultilinearCurryFin0 ℝ E U₂) (Jg.jet 0 x - Jg.jet 0 y) := by
          rw [value_eq_curryFin0 Jg x, value_eq_curryFin0 Jg y, ← map_sub]
        rw [hSub, LinearIsometryEquiv.norm_map]
        exact hJg.lip 0 (Nat.zero_lt_succ k) x hx y hy
      have hfx : ‖Jf.value x‖ ≤ Bf := by
        rw [value_eq_curryFin0 Jf x, LinearIsometryEquiv.norm_map]
        exact (hBf.jet_le 0 (Nat.zero_le _) x hx).trans hMf0_le
      have hgy : ‖Jg.value y‖ ≤ Bg := by
        rw [value_eq_curryFin0 Jg y, LinearIsometryEquiv.norm_map]
        exact (hBg.jet_le 0 (Nat.zero_le _) y hy).trans hMg0_le
      have hSub0 : J.jet 0 x - J.jet 0 y =
          (continuousMultilinearCurryFin0 ℝ E W).symm
            (B (Jf.value x) (Jg.value x - Jg.value y) + B (Jf.value x - Jf.value y) (Jg.value y)) := by
        dsimp only [J, closedPatchJetsOfFDeriv]
        rw [← LinearIsometryEquiv.map_sub]
        congr 1
        simp [map_sub]
      rw [hSub0, LinearIsometryEquiv.norm_map]
      calc
        ‖B (Jf.value x) (Jg.value x - Jg.value y) + B (Jf.value x - Jf.value y) (Jg.value y)‖
            ≤ Bnorm * ‖Jf.value x‖ * ‖Jg.value x - Jg.value y‖ +
                Bnorm * ‖Jf.value x - Jf.value y‖ * ‖Jg.value y‖ :=
              (norm_add_le _ _).trans (add_le_add (hBnorm _ _) (hBnorm _ _))
        _ ≤ Bnorm * Bf * (Lg * dist x y) + Bnorm * (Lf * dist x y) * Bg :=
            add_le_add
              (mul_le_mul (mul_le_mul_of_nonneg_left hfx hBnorm0) hgx_y (norm_nonneg _)
                (mul_nonneg hBnorm0 hBf0))
              (mul_le_mul (mul_le_mul_of_nonneg_left hfx_y hBnorm0) hgy (norm_nonneg _)
                (mul_nonneg hBnorm0 (mul_nonneg hJf.L_nonneg dist_nonneg)))
        _ = Bnorm * (Bf * Lg + Lf * Bg) * dist x y := by ring
        _ ≤ Bnorm * ((Bf + Lf) * (Bg + Lg)) * dist x y := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hBnorm0) dist_nonneg
            nlinarith [hBf0, hBg0, hJf.L_nonneg, hJg.L_nonneg]
        _ ≤ max 1 (8 * C_lip) * Bnorm * (Bf + Lf) * (Bg + Lg) * dist x y := by
            have hMax : (1 : ℝ) ≤ max 1 (8 * C_lip) := le_max_left _ _
            have hNonneg : 0 ≤ Bnorm * (Bf + Lf) * (Bg + Lg) * dist x y :=
              mul_nonneg
                (mul_nonneg (mul_nonneg hBnorm0 (add_nonneg hBf0 hJf.L_nonneg))
                  (add_nonneg hBg0 hJg.L_nonneg))
                dist_nonneg
            calc
              Bnorm * ((Bf + Lf) * (Bg + Lg)) * dist x y
                  = 1 * (Bnorm * (Bf + Lf) * (Bg + Lg) * dist x y) := by ring
              _ ≤ max 1 (8 * C_lip) * (Bnorm * (Bf + Lf) * (Bg + Lg) * dist x y) :=
                  mul_le_mul_of_nonneg_right hMax hNonneg
              _ = max 1 (8 * C_lip) * Bnorm * (Bf + Lf) * (Bg + Lg) * dist x y := by ring
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hmPos.ne'
      have hm' : m' < k := Nat.succ_lt_succ_iff.mp hm
      have hSubS : J.jet (m' + 1) x - J.jet (m' + 1) y =
          (continuousMultilinearCurryRightEquiv' ℝ m' E W).symm (J'.jet m' x - J'.jet m' y) := by
        dsimp only [J, closedPatchJetsOfFDeriv]
        rw [← LinearIsometryEquiv.map_sub]
      rw [hSubS, LinearIsometryEquiv.norm_map]
      calc
        ‖J'.jet m' x - J'.jet m' y‖
            ≤ (8 * C_lip * Bnorm * (Bf + Lf) * (Bg + Lg)) * dist x y :=
              hJ'Lip.lip m' hm' x hx y hy
        _ ≤ (max 1 (8 * C_lip) * Bnorm * (Bf + Lf) * (Bg + Lg)) * dist x y := by
            have hMax : 8 * C_lip ≤ max 1 (8 * C_lip) := le_max_right _ _
            refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
            have hNonneg : 0 ≤ Bnorm * (Bf + Lf) * (Bg + Lg) :=
              mul_nonneg (mul_nonneg hBnorm0 (add_nonneg hBf0 hJf.L_nonneg))
                (add_nonneg hBg0 hJg.L_nonneg)
            calc
              8 * C_lip * Bnorm * (Bf + Lf) * (Bg + Lg)
                = (8 * C_lip) * (Bnorm * (Bf + Lf) * (Bg + Lg)) := by ring
              _ ≤ max 1 (8 * C_lip) * (Bnorm * (Bf + Lf) * (Bg + Lg)) :=
                  mul_le_mul_of_nonneg_right hMax hNonneg
              _ = max 1 (8 * C_lip) * Bnorm * (Bf + Lf) * (Bg + Lg) := by ring

lemma littleTop_bilinear_lip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ k : ℕ, ∀ {U₁ U₂ W : Type}
      [NormedAddCommGroup U₁] [NormedSpace ℝ U₁]
      [NormedAddCommGroup U₂] [NormedSpace ℝ U₂]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      (B : U₁ →L[ℝ] U₂ →L[ℝ] W) (Bnorm : ℝ), 0 ≤ Bnorm →
      (∀ u v, ‖B u v‖ ≤ Bnorm * ‖u‖ * ‖v‖) →
      ∀ {U : Set E} {f : E → U₁} {g : E → U₂}
      (Jf : ClosedPatchJets U f k) (Jg : ClosedPatchJets U g k)
      (J : ClosedPatchJets U (fun x => B (f x) (g x)) k)
      {β Lf Bf Lg Bg : ℝ}, 0 ≤ β → β < 1 →
      LipJetBound Jf β Lf Bf → LipJetBound Jg β Lg Bg →
      LittleTop Jf β → LittleTop Jg β → LittleTop J β := by
  intro k
  induction k with
  | zero =>
    intro U₁ U₂ W _ _ _ _ _ _ B Bnorm hBnorm0 hBnorm U f g Jf Jg J β Lf Bf Lg Bg hβ₀ _hβ₁
      hJf hJg hLf hLg ε hε
    have hBf0 : 0 ≤ Bf := holderBudget_nonneg hJf.budget
    have hBg0 : 0 ≤ Bg := holderBudget_nonneg hJg.budget
    obtain ⟨Mf, Hf, hBf, hSumF⟩ := hJf.budget
    obtain ⟨Mg, Hg, hBg, hSumG⟩ := hJg.budget
    simp only [Nat.zero_add, Finset.sum_range_one] at hSumF hSumG
    have hMf0 : Mf 0 ≤ Bf := by linarith [hBf.H_nonneg]
    have hMg0 : Mg 0 ≤ Bg := by linarith [hBg.H_nonneg]
    let denom : ℝ := 2 * (Bnorm + 1) * (Bf + Bg + 1)
    have hDenomPos : 0 < denom := by positivity
    obtain ⟨δ₁, hδ₁, hMod₁⟩ := hLf (ε / denom) (div_pos hε hDenomPos)
    obtain ⟨δ₂, hδ₂, hMod₂⟩ := hLg (ε / denom) (div_pos hε hDenomPos)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx y hy hxy => ?_⟩
    let J₀ := closedPatchJetsZero Jf.isOpen
      (B.continuous₂.comp_continuousOn
        ((closedPatchJets_value_continuousOn Jf).prodMk (closedPatchJets_value_continuousOn Jg)))
      (fun z hz => by
        change B (Jf.value z) (Jg.value z) = B (f z) (g z)
        rw [Jf.value_eq hz, Jg.value_eq hz])
    have hValEq : ∀ z ∈ closure U, J.jet 0 z =
        (continuousMultilinearCurryFin0 ℝ E W).symm (B (Jf.value z) (Jg.value z)) := fun z hz =>
      (closedPatchJets_jet_unique J₀ J (fun _ _ => rfl) le_rfl hz).symm
    rw [hValEq x hx, hValEq y hy, ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
    have hfx : ‖Jf.value x‖ ≤ Bf := by
      rw [value_eq_curryFin0 Jf x, LinearIsometryEquiv.norm_map]
      exact (hBf.jet_le 0 le_rfl x hx).trans hMf0
    have hgy : ‖Jg.value y‖ ≤ Bg := by
      rw [value_eq_curryFin0 Jg y, LinearIsometryEquiv.norm_map]
      exact (hBg.jet_le 0 le_rfl y hy).trans hMg0
    have hfx_y : ‖Jf.value x - Jf.value y‖ ≤ (ε / denom) * dist x y ^ β := by
      have hSub : Jf.value x - Jf.value y =
          (continuousMultilinearCurryFin0 ℝ E U₁) (Jf.jet 0 x - Jf.jet 0 y) := by
        rw [value_eq_curryFin0 Jf x, value_eq_curryFin0 Jf y, ← map_sub]
      rw [hSub, LinearIsometryEquiv.norm_map]
      exact hMod₁ x hx y hy (lt_of_lt_of_le hxy (min_le_left _ _))
    have hgx_y : ‖Jg.value x - Jg.value y‖ ≤ (ε / denom) * dist x y ^ β := by
      have hSub : Jg.value x - Jg.value y =
          (continuousMultilinearCurryFin0 ℝ E U₂) (Jg.jet 0 x - Jg.jet 0 y) := by
        rw [value_eq_curryFin0 Jg x, value_eq_curryFin0 Jg y, ← map_sub]
      rw [hSub, LinearIsometryEquiv.norm_map]
      exact hMod₂ x hx y hy (lt_of_lt_of_le hxy (min_le_right _ _))
    have hSplit : B (Jf.value x) (Jg.value x) - B (Jf.value y) (Jg.value y) =
        B (Jf.value x) (Jg.value x - Jg.value y) + B (Jf.value x - Jf.value y) (Jg.value y) := by
      simp [map_sub]
    rw [hSplit]
    have hPowNN : 0 ≤ dist x y ^ β := Real.rpow_nonneg dist_nonneg _
    have hLeSum : Bnorm * Bf + Bnorm * Bg ≤ denom := by
      dsimp only [denom]
      nlinarith [hBnorm0, hBf0, hBg0]
    calc
      ‖B (Jf.value x) (Jg.value x - Jg.value y) + B (Jf.value x - Jf.value y) (Jg.value y)‖
          ≤ Bnorm * ‖Jf.value x‖ * ‖Jg.value x - Jg.value y‖ +
              Bnorm * ‖Jf.value x - Jf.value y‖ * ‖Jg.value y‖ :=
            (norm_add_le _ _).trans (add_le_add (hBnorm _ _) (hBnorm _ _))
      _ ≤ Bnorm * Bf * ((ε / denom) * dist x y ^ β) +
            Bnorm * ((ε / denom) * dist x y ^ β) * Bg :=
          add_le_add
            (mul_le_mul (mul_le_mul_of_nonneg_left hfx hBnorm0) hgx_y (norm_nonneg _)
              (mul_nonneg hBnorm0 hBf0))
            (mul_le_mul (mul_le_mul_of_nonneg_left hfx_y hBnorm0) hgy (norm_nonneg _)
              (mul_nonneg hBnorm0 (mul_nonneg (div_pos hε hDenomPos).le hPowNN)))
      _ = (Bnorm * Bf + Bnorm * Bg) * (ε / denom) * dist x y ^ β := by ring
      _ ≤ denom * (ε / denom) * dist x y ^ β :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hLeSum (div_pos hε hDenomPos).le) hPowNN
      _ = ε * dist x y ^ β := by field_simp [hDenomPos.ne']
  | succ k ih =>
    intro U₁ U₂ W _ _ _ _ _ _ B Bnorm hBnorm0 hBnorm U f g Jf Jg J β Lf Bf Lg Bg hβ₀ hβ₁
      hJf hJg hLf hLg
    let B₁ : U₁ →L[ℝ] (E →L[ℝ] U₂) →L[ℝ] (E →L[ℝ] W) :=
      (ContinuousLinearMap.compL ℝ E U₂ W).comp B
    let B₂ : U₂ →L[ℝ] (E →L[ℝ] U₁) →L[ℝ] (E →L[ℝ] W) :=
      (ContinuousLinearMap.compL ℝ E U₁ W).comp B.flip
    have hB₁_norm : ∀ u L, ‖B₁ u L‖ ≤ Bnorm * ‖u‖ * ‖L‖ := fun u L => by
      change ‖(B u).comp L‖ ≤ Bnorm * ‖u‖ * ‖L‖
      have hu : ‖B u‖ ≤ Bnorm * ‖u‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBnorm0 (norm_nonneg u)) fun v => by
          simpa only [mul_assoc] using hBnorm u v
      exact (ContinuousLinearMap.opNorm_comp_le (B u) L).trans
        (mul_le_mul_of_nonneg_right hu (norm_nonneg L))
    have hB₂_norm : ∀ v L, ‖B₂ v L‖ ≤ Bnorm * ‖v‖ * ‖L‖ := fun v L => by
      change ‖(B.flip v).comp L‖ ≤ Bnorm * ‖v‖ * ‖L‖
      have hv : ‖B.flip v‖ ≤ Bnorm * ‖v‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBnorm0 (norm_nonneg v)) fun u => by
          change ‖B u v‖ ≤ Bnorm * ‖v‖ * ‖u‖
          exact (hBnorm u v).trans_eq (by ring)
      exact (ContinuousLinearMap.opNorm_comp_le (B.flip v) L).trans
        (mul_le_mul_of_nonneg_right hv (norm_nonneg L))
    let JfLe := closedPatchJetsOfLe Jf (Nat.le_succ k)
    let JgLe := closedPatchJetsOfLe Jg (Nat.le_succ k)
    have hJfLe : LipJetBound JfLe β Lf (3 * Bf + Lf) :=
      lipJetBound_ofLe Jf hβ₀ hβ₁.le hJf (Nat.le_succ k)
    have hJgLe : LipJetBound JgLe β Lg (3 * Bg + Lg) :=
      lipJetBound_ofLe Jg hβ₀ hβ₁.le hJg (Nat.le_succ k)
    have hLfLe : LittleTop JfLe β := littleTop_of_le_lip Jf hβ₀ hβ₁ hJf hLf (Nat.le_succ k)
    have hLgLe : LittleTop JgLe β := littleTop_of_le_lip Jg hβ₀ hβ₁ hJg hLg (Nat.le_succ k)
    have hJfD := lipJetBound_derivative hJf
    have hJgD := lipJetBound_derivative hJg
    have hLfD : LittleTop Jf.derivative β := (littleTop_iff_derivative Jf).mp hLf
    have hLgD : LittleTop Jg.derivative β := (littleTop_iff_derivative Jg).mp hLg
    obtain ⟨_Cb, _Cl, _hCb, _hCl, hBil⟩ := exists_closedPatchJets_bilinear_lip (E := E) k
    obtain ⟨J₁, hJ₁⟩ := hBil B₁ Bnorm hBnorm0 hB₁_norm JfLe Jg.derivative hβ₀ hβ₁.le hJfLe hJgD
    obtain ⟨J₂, hJ₂⟩ := hBil B₂ Bnorm hBnorm0 hB₂_norm JgLe Jf.derivative hβ₀ hβ₁.le hJgLe hJfD
    have hLT₁ : LittleTop J₁ β := ih B₁ Bnorm hBnorm0 hB₁_norm JfLe Jg.derivative J₁ hβ₀ hβ₁
      hJfLe hJgD hLfLe hLgD
    have hLT₂ : LittleTop J₂ β := ih B₂ Bnorm hBnorm0 hB₂_norm JgLe Jf.derivative J₂ hβ₀ hβ₁
      hJgLe hJfD hLgLe hLfD
    have hLTAdd : LittleTop (closedPatchJetsAdd J₁ J₂) β := littleTop_closedPatchJetsAdd hLT₁ hLT₂
    have hEqDeriv : EqOn (fun x => B₁ (f x) (fderivWithin ℝ g U x) + B₂ (g x) (fderivWithin ℝ f U x))
        (fderivWithin ℝ (fun x => B (f x) (g x)) U) U := fun x hx => by
      have hfx := (Jf.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
        |>.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
      have hgx := (Jg.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
        |>.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
      have hBxy := (B.isBoundedBilinearMap.hasFDerivAt (f x, g x)).hasFDerivWithinAt (s := Set.univ)
      have hComp := hBxy.comp x (hfx.prodMk hgx) (fun _ _ => mem_univ _)
      have hHas : HasFDerivWithinAt (fun y => B (f y) (g y))
          (B₁ (f x) (fderivWithin ℝ g U x) + B₂ (g x) (fderivWithin ℝ f U x)) U x :=
        hComp.congr_fderiv (ContinuousLinearMap.ext fun v => by
          simp [B₁, B₂, ContinuousLinearMap.compL_apply, IsBoundedBilinearMap.deriv_apply])
      exact (hHas.fderivWithin (Jf.isOpen.uniqueDiffOn x hx)).symm
    exact (littleTop_iff_derivative J).mpr (littleTop_congr (closedPatchJetsAdd J₁ J₂) J.derivative
      hEqDeriv hLTAdd)

private lemma eqOn_closure_of_continuousOn {E F : Type} [PseudoMetricSpace E] [MetricSpace F]
    {U : Set E} {f₁ f₂ : E → F}
    (h₁ : ContinuousOn f₁ (closure U)) (h₂ : ContinuousOn f₂ (closure U))
    (hEq : EqOn f₁ f₂ U) : EqOn f₁ f₂ (closure U) := by
  intro x hx
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨δ₁, hδ₁, h₁'⟩ := Metric.continuousWithinAt_iff.mp (h₁ x hx) (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h₂'⟩ := Metric.continuousWithinAt_iff.mp (h₂ x hx) (ε / 2) (half_pos hε)
  obtain ⟨y, hyU, hyd⟩ := Metric.mem_closure_iff.mp hx (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  have hy1 : dist (f₁ y) (f₁ x) < ε / 2 :=
    h₁' (subset_closure hyU) (lt_of_lt_of_le (dist_comm x y ▸ hyd) (min_le_left _ _))
  have hy2 : dist (f₂ y) (f₂ x) < ε / 2 :=
    h₂' (subset_closure hyU) (lt_of_lt_of_le (dist_comm x y ▸ hyd) (min_le_right _ _))
  calc
    dist (f₁ x) (f₂ x) ≤ dist (f₁ x) (f₁ y) + dist (f₁ y) (f₂ x) := dist_triangle _ _ _
    _ = dist (f₁ y) (f₁ x) + dist (f₂ y) (f₂ x) := by rw [dist_comm (f₁ x), hEq hyU]
    _ ≤ ε / 2 + ε / 2 := (add_lt_add hy1 hy2).le
    _ = ε := add_halves ε

theorem exists_closedPatchJets_comp_lip {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ k : ℕ, ∀ (β Lφ Kφ : ℝ), 0 ≤ β → β ≤ 1 → 0 ≤ Lφ → 0 ≤ Kφ →
      ∃ C_comp L_comp : ℝ, 0 ≤ C_comp ∧ 0 ≤ L_comp ∧
        ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
          {U : Set E} {W : Set V}, Convex ℝ W →
          ∀ {φ : E → V} {g : V → W_sp}
            (Jφ : ClosedPatchJets U φ (max 1 k)) (Jg : ClosedPatchJets W g k),
            ContinuousOn φ (closure U) → MapsTo φ U W →
            LipJetBound Jφ β Lφ Kφ →
            ∀ {Bg : ℝ}, HolderBudget Jg β Bg →
              ∃ J : ClosedPatchJets U (fun x => g (φ x)) k,
                LipJetBound J β (L_comp * Bg) (C_comp * Bg) := by
  intro k
  induction k with
  | zero =>
    intro β Lφ Kφ hβ₀ _hβ₁ hLφ _hKφ
    refine ⟨1 + Lφ ^ β, 0, by positivity, le_rfl, ?_⟩
    intro W_sp _ _ U W _hConvW φ g Jφ Jg hContφ hMap hJφ Bg hJg
    have hBg0 : 0 ≤ Bg := holderBudget_nonneg hJg
    obtain ⟨Mg, Hg, hBg, hSumG⟩ := hJg
    simp only [Nat.zero_add, Finset.sum_range_one] at hSumG
    have hMg0 : 0 ≤ Mg 0 := hBg.M_nonneg 0 le_rfl
    have hMg0_le : Mg 0 ≤ Bg := by linarith [hBg.H_nonneg]
    have hHg_le : Hg ≤ Bg := by linarith [hMg0]
    have hImage : ∀ x ∈ closure U, φ x ∈ closure W := fun x hx =>
      closure_mono hMap.image_subset (hContφ.image_closure ⟨x, hx, rfl⟩)
    have hEqValCl : EqOn Jφ.value φ (closure U) :=
      eqOn_closure_of_continuousOn (closedPatchJets_value_continuousOn Jφ) hContφ
        (fun z hz => Jφ.value_eq hz)
    have hDistφ : ∀ x ∈ closure U, ∀ y ∈ closure U, dist (φ x) (φ y) ≤ Lφ * dist x y := by
      intro x hx y hy
      rw [dist_eq_norm, ← hEqValCl hx, ← hEqValCl hy]
      have hSub : Jφ.value x - Jφ.value y =
          (continuousMultilinearCurryFin0 ℝ E V) (Jφ.jet 0 x - Jφ.jet 0 y) := by
        rw [value_eq_curryFin0 Jφ x, value_eq_curryFin0 Jφ y, ← map_sub]
      rw [hSub, LinearIsometryEquiv.norm_map]
      exact hJφ.lip 0 (by simp) x hx y hy
    have hCont0 : ContinuousOn (fun x => Jg.value (φ x)) (closure U) :=
      (closedPatchJets_value_continuousOn Jg).comp hContφ hImage
    have hEq0 : EqOn (fun x => Jg.value (φ x)) (fun x => g (φ x)) U := fun x hx => by
      dsimp only; rw [Jg.value_eq (hMap hx)]
    let J := closedPatchJetsZero Jφ.isOpen hCont0 hEq0
    refine ⟨J, by rw [zero_mul], ⟨fun _ => Bg, Lφ ^ β * Bg,
      holderBound_closedPatchJetsZero Jφ.isOpen hCont0 hEq0 hBg0 (by positivity) ?_ ?_, ?_⟩,
      fun m hm => absurd hm (Nat.not_lt_zero m)⟩
    · intro x hx
      rw [value_eq_curryFin0 Jg (φ x), LinearIsometryEquiv.norm_map]
      exact (hBg.jet_le 0 le_rfl (φ x) (hImage x hx)).trans hMg0_le
    · intro x hx y hy hxy
      by_cases hφxy : φ x = φ y
      · simp only [hφxy, sub_self, norm_zero]
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hLφ β) hBg0)
          (Real.rpow_nonneg dist_nonneg β)
      · have hInc : ‖Jg.value (φ x) - Jg.value (φ y)‖ ≤ Hg * dist (φ x) (φ y) ^ β := by
          have hSub : Jg.value (φ x) - Jg.value (φ y) =
              (continuousMultilinearCurryFin0 ℝ V W_sp) (Jg.jet 0 (φ x) - Jg.jet 0 (φ y)) := by
            rw [value_eq_curryFin0 Jg (φ x), value_eq_curryFin0 Jg (φ y), ← map_sub]
          rw [hSub, LinearIsometryEquiv.norm_map]
          exact hBg.increment_le (φ x) (hImage x hx) (φ y) (hImage y hy) hφxy
        have hPow : dist (φ x) (φ y) ^ β ≤ Lφ ^ β * dist x y ^ β := by
          calc
            dist (φ x) (φ y) ^ β ≤ (Lφ * dist x y) ^ β :=
                Real.rpow_le_rpow dist_nonneg (hDistφ x hx y hy) hβ₀
            _ = Lφ ^ β * dist x y ^ β := Real.mul_rpow hLφ dist_nonneg
        calc
          ‖Jg.value (φ x) - Jg.value (φ y)‖ ≤ Hg * dist (φ x) (φ y) ^ β := hInc
          _ ≤ Bg * (Lφ ^ β * dist x y ^ β) :=
              mul_le_mul hHg_le hPow (Real.rpow_nonneg dist_nonneg β) hBg0
          _ = (Lφ ^ β * Bg) * dist x y ^ β := by ring
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      nlinarith
  | succ k ih =>
    intro β Lφ Kφ hβ₀ hβ₁ hLφ hKφ
    obtain ⟨C_ih, L_ih, hCih0, hLih0, hIH⟩ := ih β Lφ (3 * Kφ + Lφ) hβ₀ hβ₁ hLφ (by linarith)
    obtain ⟨C_bil, C_lip, hCbil0, hClip0, hBil⟩ := exists_closedPatchJets_bilinear_lip (E := E) k
    let C_comp : ℝ := 1 + C_bil * (C_ih + L_ih) * (3 * Kφ + 2 * Lφ)
    let L_comp : ℝ := max Lφ (C_lip * (C_ih + L_ih) * (3 * Kφ + 2 * Lφ))
    refine ⟨C_comp, L_comp, by positivity, by positivity, ?_⟩
    intro W_sp _ _ U W hConvW φ g Jφ Jg hContφ hMap hJφ Bg hJg
    have hBg0 : 0 ≤ Bg := holderBudget_nonneg hJg
    have hImage : ∀ x ∈ closure U, φ x ∈ closure W := fun x hx =>
      closure_mono hMap.image_subset (hContφ.image_closure ⟨x, hx, rfl⟩)
    have hEqValCl : EqOn Jφ.value φ (closure U) :=
      eqOn_closure_of_continuousOn (closedPatchJets_value_continuousOn Jφ) hContφ
        (fun z hz => Jφ.value_eq hz)
    have hmLe : max 1 k ≤ max 1 (k + 1) := max_le_max_left 1 (Nat.le_succ k)
    let JφLe := closedPatchJetsOfLe Jφ hmLe
    have hJφLe : LipJetBound JφLe β Lφ (3 * Kφ + Lφ) :=
      lipJetBound_ofLe Jφ hβ₀ hβ₁ hJφ hmLe
    obtain ⟨M_g, H_g, hBd_g, hSum_g⟩ := hJg
    have hJgD : HolderBudget Jg.derivative β Bg := by
      refine ⟨fun j => M_g (j + 1), H_g, hBd_g.derivative, ?_⟩
      rw [Finset.sum_range_succ'] at hSum_g
      linarith [hBd_g.M_nonneg 0 (Nat.zero_le _)]
    obtain ⟨JcompD, hJcompD⟩ :=
      hIH hConvW JφLe Jg.derivative hContφ hMap hJφLe hJgD
    let Jφ_k1 := closedPatchJetsOfLe Jφ (le_max_right 1 (k + 1))
    have hJφ_k1 : LipJetBound Jφ_k1 β Lφ (3 * Kφ + Lφ) :=
      lipJetBound_ofLe Jφ hβ₀ hβ₁ hJφ (le_max_right 1 (k + 1))
    let JφD := Jφ_k1.derivative
    have hJφD : LipJetBound JφD β Lφ (3 * Kφ + Lφ) := lipJetBound_derivative hJφ_k1
    let B_comp : (V →L[ℝ] W_sp) →L[ℝ] (E →L[ℝ] V) →L[ℝ] (E →L[ℝ] W_sp) :=
      ContinuousLinearMap.compL ℝ E V W_sp
    have hBcomp_norm : ∀ (L₁ : V →L[ℝ] W_sp) (L₂ : E →L[ℝ] V), ‖B_comp L₁ L₂‖ ≤ 1 * ‖L₁‖ * ‖L₂‖ :=
      fun L₁ L₂ => by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_comp_le L₁ L₂
    obtain ⟨J', hJ'⟩ := hBil B_comp 1 zero_le_one hBcomp_norm JcompD JφD hβ₀ hβ₁ hJcompD hJφD
    have hJ'LipEq : C_lip * 1 * (C_ih * Bg + L_ih * Bg) * ((3 * Kφ + Lφ) + Lφ) =
        (C_lip * (C_ih + L_ih) * (3 * Kφ + 2 * Lφ)) * Bg := by ring
    have hJ'BilEq : C_bil * 1 * (C_ih * Bg + L_ih * Bg) * ((3 * Kφ + Lφ) + Lφ) =
        (C_bil * (C_ih + L_ih) * (3 * Kφ + 2 * Lφ)) * Bg := by ring
    have hJ'Simp : LipJetBound J' β
        ((C_lip * (C_ih + L_ih) * (3 * Kφ + 2 * Lφ)) * Bg)
        ((C_bil * (C_ih + L_ih) * (3 * Kφ + 2 * Lφ)) * Bg) := by
      rw [← hJ'LipEq, ← hJ'BilEq]
      exact hJ'
    have hCont0 : ContinuousOn (fun x => Jg.value (φ x)) (closure U) :=
      (closedPatchJets_value_continuousOn Jg).comp hContφ hImage
    have hEq0 : EqOn (fun x => Jg.value (φ x)) (fun x => g (φ x)) U := fun x hx => by
      dsimp only; rw [Jg.value_eq (hMap hx)]
    have hDeriv : ∀ x ∈ U, HasFDerivWithinAt (fun y => g (φ y))
        (B_comp (fderivWithin ℝ g W (φ x)) (fderivWithin ℝ φ U x)) U x := fun x hx => by
      have hφx := ((Jφ.contDiffOn.of_le (by exact_mod_cast le_max_left 1 (k + 1))).differentiableOn
        one_ne_zero x hx).hasFDerivWithinAt
      have hgx := ((Jg.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))).differentiableOn
        one_ne_zero (φ x) (hMap hx)).hasFDerivWithinAt
      exact hgx.comp x hφx hMap
    obtain ⟨M', H', hB', hSum'⟩ := hJ'Simp.budget
    have hMg0_le : M_g 0 ≤ Bg := by
      have : M_g 0 ≤ ∑ j ∈ Finset.range (k + 2), M_g j :=
        Finset.single_le_sum (fun j hj => hBd_g.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
          (Finset.mem_range.mpr (Nat.zero_lt_succ _))
      linarith [hBd_g.H_nonneg]
    have hM₀_bd : ∀ x ∈ closure U, ‖Jg.value (φ x)‖ ≤ Bg := fun x hx => by
      rw [value_eq_curryFin0 Jg (φ x), LinearIsometryEquiv.norm_map]
      exact (hBd_g.jet_le 0 (Nat.zero_le _) (φ x) (hImage x hx)).trans hMg0_le
    let J := closedPatchJetsOfFDeriv hCont0 hEq0 hDeriv J'
    have hBudgetJ : HolderBudget J β (C_comp * Bg) := by
      have hBdJ := holderBound_closedPatchJetsOfFDeriv hCont0 hEq0 hDeriv hB' hBg0 hM₀_bd
      refine ⟨fun j => match j with | 0 => Bg | m + 1 => M' m, H', hBdJ, ?_⟩
      rw [Finset.sum_range_succ']
      dsimp only [C_comp]
      linarith
    refine ⟨J, mul_nonneg (by positivity) hBg0, hBudgetJ, fun m hm x hx y hy => ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hmPos
    · have hDistφ : dist (φ x) (φ y) ≤ Lφ * dist x y := by
        rw [dist_eq_norm, ← hEqValCl hx, ← hEqValCl hy]
        have hSub : Jφ.value x - Jφ.value y =
            (continuousMultilinearCurryFin0 ℝ E V) (Jφ.jet 0 x - Jφ.jet 0 y) := by
          rw [value_eq_curryFin0 Jφ x, value_eq_curryFin0 Jφ y, ← map_sub]
        rw [hSub, LinearIsometryEquiv.norm_map]
        exact hJφ.lip 0 (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (k + 1))) x hx y hy
      have hLipG := norm_jet_sub_le_lipschitz_of_convex hConvW Jg hBd_g (Nat.zero_lt_succ k)
        (hImage x hx) (hImage y hy)
      have hMg1_le : M_g 1 ≤ Bg := by
        have : M_g 1 ≤ ∑ j ∈ Finset.range (k + 2), M_g j :=
          Finset.single_le_sum (fun j hj => hBd_g.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
            (Finset.mem_range.mpr (by omega))
        linarith [hBd_g.H_nonneg]
      have hSub0 : J.jet 0 x - J.jet 0 y =
          (continuousMultilinearCurryFin0 ℝ E W_sp).symm (Jg.value (φ x) - Jg.value (φ y)) := by
        dsimp only [J, closedPatchJetsOfFDeriv]
        rw [← LinearIsometryEquiv.map_sub]
      have hSubG0 : Jg.value (φ x) - Jg.value (φ y) =
          (continuousMultilinearCurryFin0 ℝ V W_sp) (Jg.jet 0 (φ x) - Jg.jet 0 (φ y)) := by
        rw [value_eq_curryFin0 Jg (φ x), value_eq_curryFin0 Jg (φ y), ← map_sub]
      rw [hSub0, LinearIsometryEquiv.norm_map, hSubG0, LinearIsometryEquiv.norm_map]
      calc
        ‖Jg.jet 0 (φ x) - Jg.jet 0 (φ y)‖ ≤ M_g 1 * dist (φ x) (φ y) := hLipG
        _ ≤ Bg * (Lφ * dist x y) :=
            mul_le_mul hMg1_le hDistφ dist_nonneg hBg0
        _ = Lφ * Bg * dist x y := by ring
        _ ≤ (L_comp * Bg) * dist x y :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) hBg0) dist_nonneg
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hmPos.ne'
      have hm' : m' < k := Nat.succ_lt_succ_iff.mp hm
      have hSubS : J.jet (m' + 1) x - J.jet (m' + 1) y =
          (continuousMultilinearCurryRightEquiv' ℝ m' E W_sp).symm (J'.jet m' x - J'.jet m' y) := by
        dsimp only [J, closedPatchJetsOfFDeriv]
        rw [← LinearIsometryEquiv.map_sub]
      rw [hSubS, LinearIsometryEquiv.norm_map]
      calc
        ‖J'.jet m' x - J'.jet m' y‖
            ≤ ((C_lip * (C_ih + L_ih) * (3 * Kφ + 2 * Lφ)) * Bg) * dist x y :=
              hJ'Simp.lip m' hm' x hx y hy
        _ ≤ (L_comp * Bg) * dist x y :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) hBg0) dist_nonneg

lemma littleTop_comp_lip {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ k : ℕ, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
      {U : Set E} {W : Set V}, Convex ℝ W →
      ∀ {φ : E → V} {g : V → W_sp}
        (Jφ : ClosedPatchJets U φ (max 1 k)) (Jg : ClosedPatchJets W g k)
        (J : ClosedPatchJets U (fun x => g (φ x)) k)
        {β Lφ Kφ Bg : ℝ}, 0 ≤ β → β < 1 → 0 ≤ Lφ → 0 ≤ Kφ →
        ContinuousOn φ (closure U) → MapsTo φ U W →
        LipJetBound Jφ β Lφ Kφ → LittleTop Jφ β →
        HolderBudget Jg β Bg → LittleTop Jg β →
        LittleTop J β := by
  intro k
  induction k with
  | zero =>
    intro W_sp _ _ U W _hConvW φ g Jφ Jg J β Lφ Kφ _Bg hβ₀ _hβ₁ hLφ _hKφ
      hContφ hMap hJφ _hLφ hJg hLg ε hε
    have hImage : ∀ x ∈ closure U, φ x ∈ closure W := fun x hx =>
      closure_mono hMap.image_subset (hContφ.image_closure ⟨x, hx, rfl⟩)
    have hEqValCl : EqOn Jφ.value φ (closure U) :=
      eqOn_closure_of_continuousOn (closedPatchJets_value_continuousOn Jφ) hContφ
        (fun z hz => Jφ.value_eq hz)
    have hDistφ : ∀ x ∈ closure U, ∀ y ∈ closure U, dist (φ x) (φ y) ≤ Lφ * dist x y := by
      intro x hx y hy
      rw [dist_eq_norm, ← hEqValCl hx, ← hEqValCl hy]
      have hSub : Jφ.value x - Jφ.value y =
          (continuousMultilinearCurryFin0 ℝ E V) (Jφ.jet 0 x - Jφ.jet 0 y) := by
        rw [value_eq_curryFin0 Jφ x, value_eq_curryFin0 Jφ y, ← map_sub]
      rw [hSub, LinearIsometryEquiv.norm_map]
      exact hJφ.lip 0 (by simp) x hx y hy
    let denom : ℝ := Lφ ^ β + 1
    have hDenomPos : 0 < denom := by positivity
    obtain ⟨δW, hδW, hModW⟩ := hLg (ε / denom) (div_pos hε hDenomPos)
    refine ⟨δW / (Lφ + 1), div_pos hδW (by linarith), fun x hx y hy hxy => ?_⟩
    have hCont0 : ContinuousOn (fun z => Jg.value (φ z)) (closure U) :=
      (closedPatchJets_value_continuousOn Jg).comp hContφ hImage
    have hEq0 : EqOn (fun z => Jg.value (φ z)) (fun z => g (φ z)) U := fun z hz => by
      dsimp only; rw [Jg.value_eq (hMap hz)]
    let J₀ := closedPatchJetsZero Jφ.isOpen hCont0 hEq0
    have hVal : ∀ z ∈ closure U, J.jet 0 z =
        (continuousMultilinearCurryFin0 ℝ E W_sp).symm (Jg.value (φ z)) := fun z hz => by
      rw [← closedPatchJets_jet_unique J₀ J (fun _ _ => rfl) le_rfl hz]
      rfl
    rw [hVal x hx, hVal y hy, ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
    have hSubG0 : Jg.value (φ x) - Jg.value (φ y) =
        (continuousMultilinearCurryFin0 ℝ V W_sp) (Jg.jet 0 (φ x) - Jg.jet 0 (φ y)) := by
      rw [value_eq_curryFin0 Jg (φ x), value_eq_curryFin0 Jg (φ y), ← map_sub]
    rw [hSubG0, LinearIsometryEquiv.norm_map]
    have hDistW : dist (φ x) (φ y) < δW := by
      calc
        dist (φ x) (φ y) ≤ Lφ * dist x y := hDistφ x hx y hy
        _ ≤ Lφ * (δW / (Lφ + 1)) := mul_le_mul_of_nonneg_left hxy.le hLφ
        _ = (Lφ / (Lφ + 1)) * δW := by ring
        _ < 1 * δW := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr (by linarith)) hδW
        _ = δW := one_mul δW
    have hMod := hModW (φ x) (hImage x hx) (φ y) (hImage y hy) hDistW
    have hPow : dist (φ x) (φ y) ^ β ≤ Lφ ^ β * dist x y ^ β := by
      calc
        dist (φ x) (φ y) ^ β ≤ (Lφ * dist x y) ^ β :=
            Real.rpow_le_rpow dist_nonneg (hDistφ x hx y hy) hβ₀
        _ = Lφ ^ β * dist x y ^ β := Real.mul_rpow hLφ dist_nonneg
    calc
      ‖Jg.jet 0 (φ x) - Jg.jet 0 (φ y)‖ ≤ (ε / denom) * dist (φ x) (φ y) ^ β := hMod
      _ ≤ (ε / denom) * (Lφ ^ β * dist x y ^ β) :=
          mul_le_mul_of_nonneg_left hPow (div_pos hε hDenomPos).le
      _ = (Lφ ^ β / denom) * (ε * dist x y ^ β) := by ring
      _ ≤ 1 * (ε * dist x y ^ β) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hε.le (Real.rpow_nonneg dist_nonneg β))
          exact (div_le_one hDenomPos).mpr (by dsimp only [denom]; linarith)
      _ = ε * dist x y ^ β := one_mul _
  | succ k ih =>
    intro W_sp _ _ U W hConvW φ g Jφ Jg J β Lφ Kφ Bg hβ₀ hβ₁ hLφ hKφ
      hContφ hMap hJφ hLφT hJg hLg
    have hmLe : max 1 k ≤ max 1 (k + 1) := max_le_max_left 1 (Nat.le_succ k)
    let JφLe := closedPatchJetsOfLe Jφ hmLe
    have hJφLe : LipJetBound JφLe β Lφ (3 * Kφ + Lφ) :=
      lipJetBound_ofLe Jφ hβ₀ hβ₁.le hJφ hmLe
    have hLφLe : LittleTop JφLe β :=
      littleTop_of_le_lip Jφ hβ₀ hβ₁ hJφ hLφT hmLe
    obtain ⟨M_g, H_g, hBd_g, hSum_g⟩ := hJg
    have hJgD : HolderBudget Jg.derivative β Bg := by
      refine ⟨fun j => M_g (j + 1), H_g, hBd_g.derivative, ?_⟩
      rw [Finset.sum_range_succ'] at hSum_g
      linarith [hBd_g.M_nonneg 0 (Nat.zero_le _)]
    have hLgD : LittleTop Jg.derivative β := (littleTop_iff_derivative Jg).mp hLg
    obtain ⟨C_ih, L_ih, _hCih0, _hLih0, hComp⟩ :=
      exists_closedPatchJets_comp_lip (E := E) (V := V) k β Lφ (3 * Kφ + Lφ)
        hβ₀ hβ₁.le hLφ (by linarith)
    obtain ⟨JcompD, hJcompD⟩ :=
      hComp hConvW JφLe Jg.derivative hContφ hMap hJφLe hJgD
    have hLT_compD : LittleTop JcompD β :=
      ih hConvW JφLe Jg.derivative JcompD hβ₀ hβ₁ hLφ (by linarith)
        hContφ hMap hJφLe hLφLe hJgD hLgD
    let Jφ_k1 := closedPatchJetsOfLe Jφ (le_max_right 1 (k + 1))
    have hJφ_k1 : LipJetBound Jφ_k1 β Lφ (3 * Kφ + Lφ) :=
      lipJetBound_ofLe Jφ hβ₀ hβ₁.le hJφ (le_max_right 1 (k + 1))
    have hLφ_k1 : LittleTop Jφ_k1 β :=
      littleTop_of_le_lip Jφ hβ₀ hβ₁ hJφ hLφT (le_max_right 1 (k + 1))
    let JφD := Jφ_k1.derivative
    have hJφD : LipJetBound JφD β Lφ (3 * Kφ + Lφ) := lipJetBound_derivative hJφ_k1
    have hLφD : LittleTop JφD β := (littleTop_iff_derivative Jφ_k1).mp hLφ_k1
    let B_comp : (V →L[ℝ] W_sp) →L[ℝ] (E →L[ℝ] V) →L[ℝ] (E →L[ℝ] W_sp) :=
      ContinuousLinearMap.compL ℝ E V W_sp
    have hBcomp_norm : ∀ (L₁ : V →L[ℝ] W_sp) (L₂ : E →L[ℝ] V), ‖B_comp L₁ L₂‖ ≤ 1 * ‖L₁‖ * ‖L₂‖ :=
      fun L₁ L₂ => by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_comp_le L₁ L₂
    obtain ⟨_Cb, _Cl, _hCb0, _hCl0, hBil⟩ := exists_closedPatchJets_bilinear_lip (E := E) k
    obtain ⟨Jbil, _hJbil⟩ :=
      hBil B_comp 1 zero_le_one hBcomp_norm JcompD JφD hβ₀ hβ₁.le hJcompD hJφD
    have hLT_bil : LittleTop Jbil β :=
      littleTop_bilinear_lip k B_comp 1 zero_le_one hBcomp_norm JcompD JφD Jbil
        hβ₀ hβ₁ hJcompD hJφD hLT_compD hLφD
    have hEqDeriv : EqOn (fun x => B_comp (fderivWithin ℝ g W (φ x)) (fderivWithin ℝ φ U x))
        (fderivWithin ℝ (fun y => g (φ y)) U) U := fun x hx => by
      have hφx := ((Jφ.contDiffOn.of_le (by exact_mod_cast le_max_left 1 (k + 1))).differentiableOn
        one_ne_zero x hx).hasFDerivWithinAt
      have hgx := ((Jg.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))).differentiableOn
        one_ne_zero (φ x) (hMap hx)).hasFDerivWithinAt
      exact ((hgx.comp x hφx hMap).fderivWithin (Jφ.isOpen.uniqueDiffOn x hx)).symm
    exact (littleTop_iff_derivative J).mpr (littleTop_congr Jbil J.derivative hEqDeriv hLT_bil)

lemma holderData_comp_lip {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : ℕ) (β Lφ Kφ : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hLφ : 0 ≤ Lφ) (hKφ : 0 ≤ Kφ) :
    ∃ C ≥ 0, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
      {U : Set E} {W : Set V}, Convex ℝ W →
      ∀ {φ : E → V} {g : V → W_sp} (Jφ : ClosedPatchJets U φ (max 1 k)),
        ContinuousOn φ (closure U) → MapsTo φ U W →
        LipJetBound Jφ β Lφ Kφ →
        ∀ {Bg : ℝ}, HolderData W g k β Bg →
          HolderData U (fun x => g (φ x)) k β (C * Bg) := by
  obtain ⟨C, _L, hC0, _hL0, hComp⟩ :=
    exists_closedPatchJets_comp_lip (E := E) (V := V) k β Lφ Kφ hβ₀ hβ₁ hLφ hKφ
  refine ⟨C, hC0, ?_⟩
  intro W_sp _ _ U W hConvW φ g Jφ hContφ hMap hJφ Bg hg
  obtain ⟨Jg, hJg⟩ := hg
  obtain ⟨J, hJ⟩ := hComp hConvW Jφ Jg hContφ hMap hJφ hJg
  exact ⟨J, hJ.budget⟩

lemma littleData_comp_lip {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : ℕ) {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
    {U : Set E} {W : Set V} (hConvW : Convex ℝ W)
    {φ : E → V} {g : V → W_sp} (Jφ : ClosedPatchJets U φ (max 1 k))
    {β Lφ Kφ Bg : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hLφ : 0 ≤ Lφ) (hKφ : 0 ≤ Kφ)
    (hContφ : ContinuousOn φ (closure U)) (hMap : MapsTo φ U W)
    (hJφ : LipJetBound Jφ β Lφ Kφ) (hLφT : LittleTop Jφ β)
    (hgB : HolderData W g k β Bg) (hgL : LittleData W g k β) :
    LittleData U (fun x => g (φ x)) k β := by
  obtain ⟨Jg, hJgB⟩ := hgB
  obtain ⟨Jg', hJgL⟩ := hgL
  have hLg : LittleTop Jg β := littleTop_congr Jg' Jg (fun _ _ => rfl) hJgL
  obtain ⟨_C, _L, _hC, _hL, hComp⟩ :=
    exists_closedPatchJets_comp_lip (E := E) (V := V) k β Lφ Kφ hβ₀ hβ₁.le hLφ hKφ
  obtain ⟨J, _⟩ := hComp hConvW Jφ Jg hContφ hMap hJφ hJgB
  exact ⟨J, littleTop_comp_lip k hConvW Jφ Jg J hβ₀ hβ₁ hLφ hKφ hContφ hMap hJφ hLφT hJgB hLg⟩

end TranslateAndLipComposition

namespace ScaledFlattening

section PullbackAndPushforward

variable {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
variable {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
variable {k : ℕ} {lam r_flat : ℝ}

/-- Flattened velocity `ũ(y) = R_rot (u (ψ y))`. -/
def flatVel (F : ScaledFlattening T k lam r_flat) (u : Cartesian → Cartesian)
    (y : Cartesian) : Cartesian :=
  T.e_rot (u (F.psi y))

/-- Unwarped rotated velocity gradient `G_pull(y) = λ R_rot G(ψ y) R_rot⁻¹`. -/
def flatGradRaw (F : ScaledFlattening T k lam r_flat) (G : Cartesian → Tensor)
    (y : Cartesian) : Tensor :=
  lam • (T.e_rot.toContinuousLinearMap.comp ((G (F.psi y)).comp T.e_rot.symm.toContinuousLinearMap))

/-- Flattened gradient `G̃(y) = G_pull(y) M_fwd(y)`. -/
def flatGrad (F : ScaledFlattening T k lam r_flat) (G : Cartesian → Tensor)
    (y : Cartesian) : Tensor :=
  (F.flatGradRaw G y).comp (F.M_fwd y)

/-- Flattened pressure `p̃(y) = λ p(ψ y)`. -/
def flatPres (F : ScaledFlattening T k lam r_flat) (p : Cartesian → ℝ)
    (y : Cartesian) : ℝ :=
  lam * p (F.psi y)

/-- Flattened body force `f̃(y) = λ² R_rot f(ψ y)`. -/
def flatForce (F : ScaledFlattening T k lam r_flat) (f : Cartesian → Cartesian)
    (y : Cartesian) : Cartesian :=
  lam ^ 2 • T.e_rot (f (F.psi y))

/-- Flattened extra stress `Φ̃(y) = λ R_rot Φ(ψ y) R_rot⁻¹`. -/
def flatStress (F : ScaledFlattening T k lam r_flat) (Φ : Cartesian → Tensor)
    (y : Cartesian) : Tensor :=
  lam • (T.e_rot.toContinuousLinearMap.comp ((Φ (F.psi y)).comp T.e_rot.symm.toContinuousLinearMap))

/-- Flattened divergence datum `d̃(y) = λ d(ψ y)`. -/
def flatDiv (F : ScaledFlattening T k lam r_flat) (d : Cartesian → ℝ)
    (y : Cartesian) : ℝ :=
  lam * d (F.psi y)

/-- Flattened wall traction `b̃(z) = λ R_rot b(ψ z)`. -/
def flatTraction (F : ScaledFlattening T k lam r_flat) (b : Cartesian → Cartesian)
    (z : Cartesian) : Cartesian :=
  lam • T.e_rot (b (F.psi z))

/-- Perturbation divergence operator acting on any tensor field `G'` in flat coordinates. -/
def errDivOf (F : ScaledFlattening T k lam r_flat) (G' : Cartesian → Tensor)
    (y : Cartesian) : ℝ :=
  -divergenceOf ((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian))

/-- Perturbation stress operator acting on `(p', G', Φ')` in flat coordinates. -/
def errStressOf (F : ScaledFlattening T k lam r_flat) (η : ℝ)
    (p' : Cartesian → ℝ) (G' : Cartesian → Tensor) (Φ' : Cartesian → Tensor)
    (y : Cartesian) : Tensor :=
  (η • (((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)) +
    ContinuousLinearMap.adjoint ((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)))).comp
      (ContinuousLinearMap.adjoint (F.J y)) +
    (stress η (p' y) (G' y) + Φ' y).comp
      (ContinuousLinearMap.adjoint (F.J y) - ContinuousLinearMap.id ℝ Cartesian)

/-- Divergence perturbation `d_err = errDivOf (flatGrad G)`. -/
def flatErrDiv (F : ScaledFlattening T k lam r_flat) (G : Cartesian → Tensor)
    (y : Cartesian) : ℝ :=
  F.errDivOf (F.flatGrad G) y

/-- Stress perturbation `Φ_err = errStressOf η (flatPres p) (flatGrad G) (flatStress Φ)`. -/
def flatErrStress (F : ScaledFlattening T k lam r_flat) (η : ℝ)
    (p : Cartesian → ℝ) (G : Cartesian → Tensor) (Φ : Cartesian → Tensor)
    (y : Cartesian) : Tensor :=
  F.errStressOf η (F.flatPres p) (F.flatGrad G) (F.flatStress Φ) y

/-- Wall Jacobian-area perturbation `b_err(z) = (area_lam(z') - 1) b̃(z)`. -/
def flatErrTraction (F : ScaledFlattening T k lam r_flat) (b : Cartesian → Cartesian)
    (z : Cartesian) : Cartesian :=
  (F.area_lam (horizontal z) - 1) • F.flatTraction b z

/-- Pushforward velocity from flat coordinates to physical coordinates. -/
def pushVel (F : ScaledFlattening T k lam r_flat) (ur : Cartesian → Cartesian)
    (x : Cartesian) : Cartesian :=
  T.e_rot.symm (ur (F.psi_inv x))

/-- Pushforward pressure from flat coordinates to physical coordinates. -/
def pushPres (F : ScaledFlattening T k lam r_flat) (pr : Cartesian → ℝ)
    (x : Cartesian) : ℝ :=
  lam⁻¹ * pr (F.psi_inv x)

lemma stress_sub_stress (η p : ℝ) (A B : Tensor) :
    stress η p A - stress η p B = η • ((A - B) + ContinuousLinearMap.adjoint (A - B)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [stress, strain, sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub]
  rw [smul_smul (2 * η) (1 / 2 : ℝ), smul_smul (2 * η) (1 / 2 : ℝ),
    show 2 * η * (1 / 2 : ℝ) = η from by ring, add_sub_add_left_eq_sub, ← smul_sub η,
    add_sub_add_comm]

lemma flatGrad_comp_J (F : ScaledFlattening T k lam r_flat) (G : Cartesian → Tensor)
    (y : Cartesian) :
    (F.flatGrad G y).comp (F.J y) = F.flatGradRaw G y := by
  dsimp only [flatGrad]
  rw [ContinuousLinearMap.comp_assoc, F.M_fwd_comp_J, ContinuousLinearMap.comp_id]

lemma flatGradRaw_sub_flatGrad (F : ScaledFlattening T k lam r_flat) (G : Cartesian → Tensor)
    (y : Cartesian) :
    F.flatGradRaw G y - F.flatGrad G y =
      (F.flatGrad G y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian) := by
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, F.flatGrad_comp_J]

lemma flatErrStress_eq_stress_diff (F : ScaledFlattening T k lam r_flat) (η : ℝ)
    (p : Cartesian → ℝ) (G : Cartesian → Tensor) (Φ : Cartesian → Tensor) (y : Cartesian) :
    F.flatErrStress η p G Φ y =
      (stress η (F.flatPres p y) (F.flatGradRaw G y) -
        stress η (F.flatPres p y) (F.flatGrad G y)).comp (ContinuousLinearMap.adjoint (F.J y)) +
      (stress η (F.flatPres p y) (F.flatGrad G y) + F.flatStress Φ y).comp
        (ContinuousLinearMap.adjoint (F.J y) - ContinuousLinearMap.id ℝ Cartesian) := by
  dsimp only [flatErrStress, errStressOf]
  rw [← F.flatGradRaw_sub_flatGrad G y, ← stress_sub_stress]

lemma norm_grad_tan_scaled_le (F : ScaledFlattening T k lam r_flat) {w : Transverse}
    (hw : w ∈ ball (0 : Transverse) r_flat) :
    ‖fderiv ℝ T.a_tan (lam • w)‖ ≤ T.K_tan * lam * r_flat := by
  have hj2 : 2 ≤ j := le_trans (le_max_left 2 (k + 1)) F.order_le
  have hScale : lam * r_flat < T.r_tan := by
    have h1 := F.scale_dom.trans T.r_dom_le_tan
    linarith [mul_pos F.lam_pos F.r_flat_pos]
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hwTan : lam • w ∈ ball (0 : Transverse) T.r_tan := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos F.lam_pos]
    exact (mul_lt_mul_of_pos_left hw F.lam_pos).trans hScale
  have hLip := norm_fderiv_sub_le_of_holderBudget (convex_ball (0 : Transverse) T.r_tan) hj2
    T.jets T.budget hwTan (Metric.mem_ball_self T.r_tan_pos)
  rw [T.fderiv_zero, sub_zero, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos F.lam_pos] at hLip
  calc
    ‖fderiv ℝ T.a_tan (lam • w)‖ ≤ T.K_tan * (lam * ‖w‖) := hLip
    _ ≤ T.K_tan * (lam * r_flat) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw.le F.lam_pos.le) T.K_tan_nonneg
    _ = T.K_tan * lam * r_flat := by ring

lemma norm_M_fwd_sub_id_le (F : ScaledFlattening T k lam r_flat) {y : Cartesian}
    (hy : y ∈ ball (0 : Cartesian) r_flat) :
    ‖F.M_fwd y - ContinuousLinearMap.id ℝ Cartesian‖ ≤ T.K_tan * lam * r_flat := by
  have hyHor : horizontal y ∈ ball (0 : Transverse) r_flat := by
    rw [Metric.mem_ball, dist_zero_right] at hy ⊢
    exact (norm_horizontal_le y).trans_lt hy
  have hGrad := F.norm_grad_tan_scaled_le hyHor
  have hEq : F.M_fwd y - ContinuousLinearMap.id ℝ Cartesian =
      (ContinuousLinearMap.smulRight (fderiv ℝ T.a_tan (lam • horizontal y)) (basis3 2)).comp
        horizontalCLM := by
    rw [F.M_fwd_def]; abel
  rw [hEq]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg T.K_tan_nonneg F.lam_pos.le) F.r_flat_pos.le) fun v => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, horizontalCLM_apply,
    norm_smul, Real.norm_eq_abs, norm_basis3, mul_one]
  calc
    |(fderiv ℝ T.a_tan (lam • horizontal y)) (horizontal v)|
        ≤ ‖fderiv ℝ T.a_tan (lam • horizontal y)‖ * ‖horizontal v‖ := by
          rw [← Real.norm_eq_abs]
          exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ (T.K_tan * lam * r_flat) * ‖v‖ :=
        mul_le_mul hGrad (norm_horizontal_le v) (norm_nonneg _)
          (mul_nonneg (mul_nonneg T.K_tan_nonneg F.lam_pos.le) F.r_flat_pos.le)

lemma norm_J_sub_id_le (F : ScaledFlattening T k lam r_flat) {y : Cartesian}
    (hy : y ∈ ball (0 : Cartesian) r_flat) :
    ‖F.J y - ContinuousLinearMap.id ℝ Cartesian‖ ≤ T.K_tan * lam * r_flat := by
  have hEq : F.J y - ContinuousLinearMap.id ℝ Cartesian =
      -(F.M_fwd y - ContinuousLinearMap.id ℝ Cartesian) := by
    rw [F.J_def, F.M_fwd_def]; abel
  rw [hEq, norm_neg]
  exact F.norm_M_fwd_sub_id_le hy

lemma norm_M_fwd_le (F : ScaledFlattening T k lam r_flat) {y : Cartesian}
    (hy : y ∈ ball (0 : Cartesian) r_flat) :
    ‖F.M_fwd y‖ ≤ (3 / 2 : ℝ) := by
  have hId : ‖ContinuousLinearMap.id ℝ Cartesian‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  calc
    ‖F.M_fwd y‖ = ‖ContinuousLinearMap.id ℝ Cartesian + (F.M_fwd y - ContinuousLinearMap.id ℝ Cartesian)‖ := by
        rw [add_sub_cancel]
    _ ≤ ‖ContinuousLinearMap.id ℝ Cartesian‖ + ‖F.M_fwd y - ContinuousLinearMap.id ℝ Cartesian‖ :=
        norm_add_le _ _
    _ ≤ 1 + T.K_tan * lam * r_flat := add_le_add hId (F.norm_M_fwd_sub_id_le hy)
    _ ≤ 3 / 2 := by linarith [F.scale_lip]

lemma norm_J_le (F : ScaledFlattening T k lam r_flat) {y : Cartesian}
    (hy : y ∈ ball (0 : Cartesian) r_flat) :
    ‖F.J y‖ ≤ (3 / 2 : ℝ) := by
  have hId : ‖ContinuousLinearMap.id ℝ Cartesian‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  calc
    ‖F.J y‖ = ‖ContinuousLinearMap.id ℝ Cartesian + (F.J y - ContinuousLinearMap.id ℝ Cartesian)‖ := by
        rw [add_sub_cancel]
    _ ≤ ‖ContinuousLinearMap.id ℝ Cartesian‖ + ‖F.J y - ContinuousLinearMap.id ℝ Cartesian‖ :=
        norm_add_le _ _
    _ ≤ 1 + T.K_tan * lam * r_flat := add_le_add hId (F.norm_J_sub_id_le hy)
    _ ≤ 3 / 2 := by linarith [F.scale_lip]

lemma norm_J_adj_sub_id_le (F : ScaledFlattening T k lam r_flat) {y : Cartesian}
    (hy : y ∈ ball (0 : Cartesian) r_flat) :
    ‖ContinuousLinearMap.adjoint (F.J y) - ContinuousLinearMap.id ℝ Cartesian‖ ≤
      T.K_tan * lam * r_flat := by
  rw [← ContinuousLinearMap.adjoint_id (𝕜 := ℝ) (E := Cartesian), ← map_sub ContinuousLinearMap.adjoint,
    ContinuousLinearMap.adjoint.norm_map]
  exact F.norm_J_sub_id_le hy

lemma norm_J_adj_le (F : ScaledFlattening T k lam r_flat) {y : Cartesian}
    (hy : y ∈ ball (0 : Cartesian) r_flat) :
    ‖ContinuousLinearMap.adjoint (F.J y)‖ ≤ (3 / 2 : ℝ) := by
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact F.norm_J_le hy

lemma continuousOn_M_fwd (F : ScaledFlattening T k lam r_flat) :
    ContinuousOn F.M_fwd (ball (0 : Cartesian) r_flat) := by
  obtain ⟨JM, _MM, _HM, _hBM, _⟩ := F.M_fwd_sub_holder
  have hSub := (closedPatchJets_value_continuousOn JM).mono subset_closure
  have hEq : EqOn JM.value (fun y => F.M_fwd y - ContinuousLinearMap.id ℝ Cartesian)
      (ball (0 : Cartesian) r_flat) := fun _ hy => JM.value_eq hy
  have hSubC : ContinuousOn (fun y => F.M_fwd y - ContinuousLinearMap.id ℝ Cartesian)
      (ball (0 : Cartesian) r_flat) := hSub.congr (fun y hy => (hEq hy).symm)
  exact ((continuousOn_const (c := ContinuousLinearMap.id ℝ Cartesian)).add hSubC).congr
    fun y _ => by simp

lemma continuousOn_J (F : ScaledFlattening T k lam r_flat) :
    ContinuousOn F.J (ball (0 : Cartesian) r_flat) := by
  obtain ⟨JJ, _MJ, _HJ, _hBJ, _⟩ := F.J_holder
  have hJ := (closedPatchJets_value_continuousOn JJ).mono subset_closure
  exact hJ.congr fun y hy => (JJ.value_eq hy).symm

lemma memLp_pullback_half {G_sp : Type} [NormedAddCommGroup G_sp] [NormedSpace ℝ G_sp]
    (F : ScaledFlattening T k lam r_flat) {h : Cartesian → G_sp}
    (hh : MemLp h 2 (volume.restrict (U ∩ ball c R))) :
    MemLp (fun y => h (F.psi y)) 2 (volume.restrict (flatQ r_flat)) ∧
      l2Norm (flatQ r_flat) (fun y => h (F.psi y)) ≤
        lam ^ (-(3 : ℝ) / 2) * l2Norm (U ∩ ball c R) h := by
  classical
  let psi_ext : Cartesian → Cartesian := fun y => if y ∈ flatQ r_flat then F.psi y else 0
  have hQMP := F.quasiMeasurePreserving_psi_half 0
  have hMeasExt : AEStronglyMeasurable (fun y => h (psi_ext y)) (volume.restrict (flatQ r_flat)) :=
    hh.aestronglyMeasurable.comp_quasiMeasurePreserving hQMP
  have hAeEq : (fun y => h (psi_ext y)) =ᵐ[volume.restrict (flatQ r_flat)] fun y => h (F.psi y) := by
    filter_upwards [ae_restrict_mem (measurableSet_flatQ r_flat)] with y hy
    simp only [psi_ext, hy, ↓reduceIte]
  have hMeas : AEStronglyMeasurable (fun y => h (F.psi y)) (volume.restrict (flatQ r_flat)) :=
    hMeasExt.congr hAeEq
  have hE1 : eLpNorm (fun y => h (F.psi y)) 2 (volume.restrict (flatQ r_flat)) =
      (∫⁻ y in flatQ r_flat, ‖h (F.psi y)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
  have hE2 : eLpNorm h 2 (volume.restrict (U ∩ ball c R)) =
      (∫⁻ x in U ∩ ball c R, ‖h x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
  have hLInt : ∫⁻ y in flatQ r_flat, ‖h (F.psi y)‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (lam⁻¹ ^ 3) * ∫⁻ x in U ∩ ball c R, ‖h x‖ₑ ^ (2 : ℝ) := by
    have hCh := F.lintegral_Q_img (fun x => ‖h x‖ₑ ^ (2 : ℝ))
    have hSub : ∫⁻ x in F.Q_img, ‖h x‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ x in U ∩ ball c R, ‖h x‖ₑ ^ (2 : ℝ) :=
      lintegral_mono_set F.Q_img_subset_domain
    have hLe : ENNReal.ofReal (lam ^ 3) * ∫⁻ y in flatQ r_flat, ‖h (F.psi y)‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ x in U ∩ ball c R, ‖h x‖ₑ ^ (2 : ℝ) := hCh.symm.trans_le hSub
    calc
      ∫⁻ y in flatQ r_flat, ‖h (F.psi y)‖ₑ ^ (2 : ℝ)
          = (ENNReal.ofReal (lam⁻¹ ^ 3) * ENNReal.ofReal (lam ^ 3)) *
              ∫⁻ y in flatQ r_flat, ‖h (F.psi y)‖ₑ ^ (2 : ℝ) := by
            rw [← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr F.lam_pos.le) 3),
              ← mul_pow, inv_mul_cancel₀ F.lam_pos.ne', one_pow, ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal (lam⁻¹ ^ 3) *
            (ENNReal.ofReal (lam ^ 3) * ∫⁻ y in flatQ r_flat, ‖h (F.psi y)‖ₑ ^ (2 : ℝ)) := by
            rw [mul_assoc]
      _ ≤ ENNReal.ofReal (lam⁻¹ ^ 3) * ∫⁻ x in U ∩ ball c R, ‖h x‖ₑ ^ (2 : ℝ) :=
          mul_le_mul' le_rfl hLe
  have hELp : eLpNorm (fun y => h (F.psi y)) 2 (volume.restrict (flatQ r_flat)) ≤
      ENNReal.ofReal (Real.sqrt (lam⁻¹ ^ 3)) * eLpNorm h 2 (volume.restrict (U ∩ ball c R)) := by
    rw [hE1, hE2]
    calc
      (∫⁻ y in flatQ r_flat, ‖h (F.psi y)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
          ≤ (ENNReal.ofReal (lam⁻¹ ^ 3) *
              ∫⁻ x in U ∩ ball c R, ‖h x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hLInt (by norm_num)
      _ = ENNReal.ofReal (lam⁻¹ ^ 3) ^ (1 / 2 : ℝ) *
            (∫⁻ x in U ∩ ball c R, ‖h x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = ENNReal.ofReal (Real.sqrt (lam⁻¹ ^ 3)) *
            (∫⁻ x in U ∩ ball c R, ‖h x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (inv_nonneg.mpr F.lam_pos.le) 3)
              (by norm_num), ← Real.sqrt_eq_rpow]
  have hTop : eLpNorm (fun y => h (F.psi y)) 2 (volume.restrict (flatQ r_flat)) < ⊤ :=
    hELp.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh.eLpNorm_lt_top)
  refine ⟨⟨hMeas, hTop⟩, ?_⟩
  unfold l2Norm
  have hReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hh.eLpNorm_lt_top.ne) hELp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    sqrt_inv_cube_eq_rpow F.lam_pos] at hReal
  exact hReal

lemma memLp_flatVel (F : ScaledFlattening T k lam r_flat) {u : Cartesian → Cartesian}
    (hu : MemLp u 2 (volume.restrict (U ∩ ball c R))) :
    MemLp (F.flatVel u) 2 (volume.restrict (flatQ r_flat)) ∧
      l2Norm (flatQ r_flat) (F.flatVel u) ≤ lam ^ (-(3 : ℝ) / 2) * l2Norm (U ∩ ball c R) u := by
  obtain ⟨hMem, hBd⟩ := F.memLp_pullback_half hu
  have hMeas : AEStronglyMeasurable (F.flatVel u) (volume.restrict (flatQ r_flat)) :=
    T.e_rot.continuous.comp_aestronglyMeasurable hMem.aestronglyMeasurable
  have hEnorm : eLpNorm (F.flatVel u) 2 (volume.restrict (flatQ r_flat)) =
      eLpNorm (fun y => u (F.psi y)) 2 (volume.restrict (flatQ r_flat)) := by
    refine le_antisymm ?_ ?_
    · refine eLpNorm_mono_enorm_ae (Eventually.of_forall fun y => ?_)
      dsimp only [flatVel]
      rw [← ofReal_norm, ← ofReal_norm, T.e_rot.norm_map]
    · refine eLpNorm_mono_enorm_ae (Eventually.of_forall fun y => ?_)
      dsimp only [flatVel]
      rw [← ofReal_norm, ← ofReal_norm, T.e_rot.norm_map]
  refine ⟨⟨hMeas, hEnorm ▸ hMem.eLpNorm_lt_top⟩, ?_⟩
  unfold l2Norm
  rw [hEnorm]
  exact hBd

lemma memLp_flatPres (F : ScaledFlattening T k lam r_flat) {p : Cartesian → ℝ}
    (hp : MemLp p 2 (volume.restrict (U ∩ ball c R))) :
    MemLp (F.flatPres p) 2 (volume.restrict (flatQ r_flat)) ∧
      l2Norm (flatQ r_flat) (F.flatPres p) ≤ lam ^ (-(1 : ℝ) / 2) * l2Norm (U ∩ ball c R) p := by
  obtain ⟨hMem, hBd⟩ := F.memLp_pullback_half hp
  have hEq : F.flatPres p = lam • (fun y => p (F.psi y)) := rfl
  have hMem' : MemLp (F.flatPres p) 2 (volume.restrict (flatQ r_flat)) := hMem.const_smul lam
  refine ⟨hMem', ?_⟩
  unfold l2Norm
  rw [hEq, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg F.lam_pos.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal F.lam_pos.le]
  calc
    lam * (eLpNorm (fun y => p (F.psi y)) 2 (volume.restrict (flatQ r_flat))).toReal
        ≤ lam * (lam ^ (-(3 : ℝ) / 2) * (eLpNorm p 2 (volume.restrict (U ∩ ball c R))).toReal) :=
          mul_le_mul_of_nonneg_left hBd F.lam_pos.le
    _ = (lam * lam ^ (-(3 : ℝ) / 2)) * (eLpNorm p 2 (volume.restrict (U ∩ ball c R))).toReal := by
          ring
    _ = lam ^ (-(1 : ℝ) / 2) * (eLpNorm p 2 (volume.restrict (U ∩ ball c R))).toReal := by
          have hExp : lam * lam ^ (-(3 : ℝ) / 2) = lam ^ (-(1 : ℝ) / 2) := by
            calc
              lam * lam ^ (-(3 : ℝ) / 2)
                  = lam ^ (1 : ℝ) * lam ^ (-(3 : ℝ) / 2) := by rw [Real.rpow_one]
              _ = lam ^ ((1 : ℝ) + (-(3 : ℝ) / 2)) := (Real.rpow_add F.lam_pos _ _).symm
              _ = lam ^ (-(1 : ℝ) / 2) := by norm_num
          rw [hExp]

lemma memLp_conj_pullback (F : ScaledFlattening T k lam r_flat) {A : Cartesian → Tensor}
    (hA : MemLp A 2 (volume.restrict (U ∩ ball c R))) :
    MemLp (fun y => lam • (T.e_rot.toContinuousLinearMap.comp
        ((A (F.psi y)).comp T.e_rot.symm.toContinuousLinearMap))) 2 (volume.restrict (flatQ r_flat)) ∧
      l2Norm (flatQ r_flat) (fun y => lam • (T.e_rot.toContinuousLinearMap.comp
          ((A (F.psi y)).comp T.e_rot.symm.toContinuousLinearMap))) ≤
        lam ^ (-(1 : ℝ) / 2) * l2Norm (U ∩ ball c R) A := by
  obtain ⟨hMem, hBd⟩ := F.memLp_pullback_half hA
  let conjL : Tensor →L[ℝ] Tensor :=
    (ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian T.e_rot.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).flip T.e_rot.symm.toContinuousLinearMap)
  let pull : Cartesian → Tensor := fun y => lam • conjL (A (F.psi y))
  have hConjNorm (M : Tensor) : ‖conjL M‖ = ‖M‖ := by
    change ‖T.e_rot.toContinuousLinearMap.comp (M.comp T.e_rot.symm.toContinuousLinearMap)‖ = ‖M‖
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun v => ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      change ‖T.e_rot (M (T.e_rot.symm v))‖ ≤ ‖M‖ * ‖v‖
      rw [T.e_rot.norm_map]
      exact (M.le_opNorm _).trans_eq (by rw [T.e_rot.symm.norm_map])
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
      have hConjAp (w : Cartesian) : conjL M w = T.e_rot (M (T.e_rot.symm w)) := rfl
      calc
        ‖M v‖ = ‖T.e_rot (M v)‖ := (T.e_rot.norm_map _).symm
        _ = ‖conjL M (T.e_rot v)‖ := by rw [hConjAp, T.e_rot.symm_apply_apply]
        _ ≤ ‖conjL M‖ * ‖T.e_rot v‖ := (conjL M).le_opNorm _
        _ = ‖conjL M‖ * ‖v‖ := by rw [T.e_rot.norm_map]
  have hMemConj : MemLp pull 2 (volume.restrict (flatQ r_flat)) :=
    (conjL.comp_memLp' hMem).const_smul lam
  have hConjEnorm : eLpNorm (fun y => conjL (A (F.psi y))) 2 (volume.restrict (flatQ r_flat)) =
      eLpNorm (fun y => A (F.psi y)) 2 (volume.restrict (flatQ r_flat)) := by
    refine le_antisymm ?_ ?_
    · refine eLpNorm_mono_enorm_ae (Eventually.of_forall fun y => ?_)
      rw [← ofReal_norm, ← ofReal_norm, hConjNorm]
    · refine eLpNorm_mono_enorm_ae (Eventually.of_forall fun y => ?_)
      rw [← ofReal_norm, ← ofReal_norm, hConjNorm]
  have hEnorm : eLpNorm pull 2 (volume.restrict (flatQ r_flat)) =
      ENNReal.ofReal lam * eLpNorm (fun y => A (F.psi y)) 2 (volume.restrict (flatQ r_flat)) := by
    have h1 : pull = (lam • fun y => conjL (A (F.psi y))) := rfl
    rw [h1, eLpNorm_const_smul lam (fun y => conjL (A (F.psi y))) 2
      (volume.restrict (flatQ r_flat)), ← ofReal_norm, Real.norm_of_nonneg F.lam_pos.le,
      hConjEnorm]
  change MemLp pull 2 _ ∧ l2Norm _ pull ≤ _
  refine ⟨hMemConj, ?_⟩
  unfold l2Norm
  rw [hEnorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal F.lam_pos.le]
  calc
    lam * (eLpNorm (fun y => A (F.psi y)) 2 (volume.restrict (flatQ r_flat))).toReal
        ≤ lam * (lam ^ (-(3 : ℝ) / 2) * (eLpNorm A 2 (volume.restrict (U ∩ ball c R))).toReal) :=
          mul_le_mul_of_nonneg_left hBd F.lam_pos.le
    _ = (lam * lam ^ (-(3 : ℝ) / 2)) * (eLpNorm A 2 (volume.restrict (U ∩ ball c R))).toReal := by
          ring
    _ = lam ^ (-(1 : ℝ) / 2) * (eLpNorm A 2 (volume.restrict (U ∩ ball c R))).toReal := by
          have hExp : lam * lam ^ (-(3 : ℝ) / 2) = lam ^ (-(1 : ℝ) / 2) := by
            calc
              lam * lam ^ (-(3 : ℝ) / 2)
                  = lam ^ (1 : ℝ) * lam ^ (-(3 : ℝ) / 2) := by rw [Real.rpow_one]
              _ = lam ^ ((1 : ℝ) + (-(3 : ℝ) / 2)) := (Real.rpow_add F.lam_pos _ _).symm
              _ = lam ^ (-(1 : ℝ) / 2) := by norm_num
          rw [hExp]

lemma memLp_flatGradRaw (F : ScaledFlattening T k lam r_flat) {G : Cartesian → Tensor}
    (hG : MemLp G 2 (volume.restrict (U ∩ ball c R))) :
    MemLp (F.flatGradRaw G) 2 (volume.restrict (flatQ r_flat)) ∧
      l2Norm (flatQ r_flat) (F.flatGradRaw G) ≤ lam ^ (-(1 : ℝ) / 2) * l2Norm (U ∩ ball c R) G :=
  F.memLp_conj_pullback hG

lemma memLp_flatStress (F : ScaledFlattening T k lam r_flat) {Φ : Cartesian → Tensor}
    (hΦ : MemLp Φ 2 (volume.restrict (U ∩ ball c R))) :
    MemLp (F.flatStress Φ) 2 (volume.restrict (flatQ r_flat)) ∧
      l2Norm (flatQ r_flat) (F.flatStress Φ) ≤ lam ^ (-(1 : ℝ) / 2) * l2Norm (U ∩ ball c R) Φ :=
  F.memLp_conj_pullback hΦ

lemma memLp_flatGrad (F : ScaledFlattening T k lam r_flat) {G : Cartesian → Tensor}
    (hG : MemLp G 2 (volume.restrict (U ∩ ball c R))) :
    MemLp (F.flatGrad G) 2 (volume.restrict (flatQ r_flat)) ∧
      l2Norm (flatQ r_flat) (F.flatGrad G) ≤
        (3 / 2 : ℝ) * lam ^ (-(1 : ℝ) / 2) * l2Norm (U ∩ ball c R) G := by
  obtain ⟨hMemRaw, hBdRaw⟩ := F.memLp_flatGradRaw hG
  have hMMeas : AEStronglyMeasurable F.M_fwd (volume.restrict (flatQ r_flat)) :=
    (F.continuousOn_M_fwd.mono inter_subset_right).aestronglyMeasurable (measurableSet_flatQ r_flat)
  let compB : Tensor →L[ℝ] Tensor →L[ℝ] Tensor :=
    ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian
  have hMeas : AEStronglyMeasurable (F.flatGrad G) (volume.restrict (flatQ r_flat)) :=
    compB.continuous₂.comp_aestronglyMeasurable (hMemRaw.aestronglyMeasurable.prodMk hMMeas)
  have hPoint : ∀ᵐ y ∂(volume.restrict (flatQ r_flat)),
      ‖F.flatGrad G y‖ ≤ (3 / 2 : ℝ) * ‖F.flatGradRaw G y‖ := by
    filter_upwards [ae_restrict_mem (measurableSet_flatQ r_flat)] with y hy
    calc
      ‖(F.flatGradRaw G y).comp (F.M_fwd y)‖
          ≤ ‖F.flatGradRaw G y‖ * ‖F.M_fwd y‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖F.flatGradRaw G y‖ * (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (F.norm_M_fwd_le hy.2) (norm_nonneg _)
      _ = (3 / 2 : ℝ) * ‖F.flatGradRaw G y‖ := by ring
  have hMem : MemLp (F.flatGrad G) 2 (volume.restrict (flatQ r_flat)) :=
    (hMemRaw.norm.const_mul (3 / 2 : ℝ)).mono' hMeas hPoint
  refine ⟨hMem, ?_⟩
  have hEnorm : ∀ᵐ y ∂(volume.restrict (flatQ r_flat)),
      ‖F.flatGrad G y‖ₑ ≤ ‖(3 / 2 : ℝ) • F.flatGradRaw G y‖ₑ :=
    hPoint.mono fun y hy => by
      rw [← ofReal_norm, ← ofReal_norm, norm_smul, Real.norm_of_nonneg (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hy
  have hELp := (eLpNorm_mono_enorm_ae hEnorm).trans_eq
    (eLpNorm_const_smul (3 / 2 : ℝ) (F.flatGradRaw G) 2 (volume.restrict (flatQ r_flat)))
  rw [← ofReal_norm, Real.norm_of_nonneg (by norm_num)] at hELp
  unfold l2Norm
  have hReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMemRaw.eLpNorm_lt_top.ne) hELp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hReal
  calc
    (eLpNorm (F.flatGrad G) 2 (volume.restrict (flatQ r_flat))).toReal
        ≤ (3 / 2 : ℝ) * (eLpNorm (F.flatGradRaw G) 2 (volume.restrict (flatQ r_flat))).toReal := hReal
    _ ≤ (3 / 2 : ℝ) * (lam ^ (-(1 : ℝ) / 2) * l2Norm (U ∩ ball c R) G) :=
        mul_le_mul_of_nonneg_left hBdRaw (by norm_num)
    _ = (3 / 2 : ℝ) * lam ^ (-(1 : ℝ) / 2) * l2Norm (U ∩ ball c R) G := by ring

lemma memLp_flatErrDiv (F : ScaledFlattening T k lam r_flat) {G : Cartesian → Tensor}
    (hG : MemLp G 2 (volume.restrict (U ∩ ball c R))) :
    MemLp (F.flatErrDiv G) 2 (volume.restrict (flatQ r_flat)) ∧
      l2Norm (flatQ r_flat) (F.flatErrDiv G) ≤
        3 * (T.K_tan * lam * r_flat) * l2Norm (flatQ r_flat) (F.flatGrad G) := by
  obtain ⟨hMemG, _⟩ := F.memLp_flatGrad hG
  have hJMeas : AEStronglyMeasurable (fun y => F.J y - ContinuousLinearMap.id ℝ Cartesian)
      (volume.restrict (flatQ r_flat)) :=
    ((F.continuousOn_J.sub continuousOn_const).mono inter_subset_right).aestronglyMeasurable
      (measurableSet_flatQ r_flat)
  let compB : Tensor →L[ℝ] Tensor →L[ℝ] Tensor :=
    ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian
  let divL : Tensor →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun A => -divergenceOf A
        map_add' := fun A B => by
          unfold divergenceOf
          simp only [add_apply, PiLp.add_apply, Finset.sum_add_distrib, neg_add]
        map_smul' := fun r A => by
          unfold divergenceOf
          simp only [smul_apply, PiLp.smul_apply, smul_eq_mul,
            ← Finset.mul_sum, RingHom.id_apply]
          ring }
      3
      (fun A => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Real.norm_eq_abs, abs_neg]
        exact abs_divergenceOf_le A)
  have hMeas : AEStronglyMeasurable (F.flatErrDiv G) (volume.restrict (flatQ r_flat)) :=
    divL.continuous.comp_aestronglyMeasurable
      (compB.continuous₂.comp_aestronglyMeasurable (hMemG.aestronglyMeasurable.prodMk hJMeas))
  have hConstNN : 0 ≤ 3 * (T.K_tan * lam * r_flat) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg T.K_tan_nonneg F.lam_pos.le) F.r_flat_pos.le)
  have hPoint : ∀ᵐ y ∂(volume.restrict (flatQ r_flat)),
      ‖F.flatErrDiv G y‖ ≤ (3 * (T.K_tan * lam * r_flat)) * ‖F.flatGrad G y‖ := by
    filter_upwards [ae_restrict_mem (measurableSet_flatQ r_flat)] with y hy
    dsimp only [flatErrDiv, errDivOf]
    rw [Real.norm_eq_abs, abs_neg]
    calc
      |divergenceOf ((F.flatGrad G y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian))|
          ≤ 3 * ‖(F.flatGrad G y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)‖ :=
            abs_divergenceOf_le _
      _ ≤ 3 * (‖F.flatGrad G y‖ * ‖F.J y - ContinuousLinearMap.id ℝ Cartesian‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by norm_num)
      _ ≤ 3 * (‖F.flatGrad G y‖ * (T.K_tan * lam * r_flat)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (F.norm_J_sub_id_le hy.2) (norm_nonneg _)) (by norm_num)
      _ = (3 * (T.K_tan * lam * r_flat)) * ‖F.flatGrad G y‖ := by ring
  have hMem : MemLp (F.flatErrDiv G) 2 (volume.restrict (flatQ r_flat)) :=
    ((hMemG.norm.const_mul (3 * (T.K_tan * lam * r_flat))).mono' hMeas hPoint)
  refine ⟨hMem, ?_⟩
  have hEnorm : ∀ᵐ y ∂(volume.restrict (flatQ r_flat)),
      ‖F.flatErrDiv G y‖ₑ ≤ ‖(3 * (T.K_tan * lam * r_flat)) • ‖F.flatGrad G y‖‖ₑ :=
    hPoint.mono fun y hy => by
      rw [← ofReal_norm, ← ofReal_norm, smul_eq_mul,
        Real.norm_of_nonneg (mul_nonneg hConstNN (norm_nonneg _))]
      exact ENNReal.ofReal_le_ofReal hy
  have hELp := (eLpNorm_mono_enorm_ae hEnorm).trans_eq
    ((eLpNorm_const_smul (3 * (T.K_tan * lam * r_flat)) (fun y => ‖F.flatGrad G y‖) 2
      (volume.restrict (flatQ r_flat))).trans
      (by rw [eLpNorm_norm]))
  rw [← ofReal_norm, Real.norm_of_nonneg hConstNN] at hELp
  unfold l2Norm
  have hReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMemG.eLpNorm_lt_top.ne) hELp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hConstNN] at hReal
  exact hReal

private lemma aestronglyMeasurable_errStressOf (F : ScaledFlattening T k lam r_flat) (η : ℝ)
    {p' : Cartesian → ℝ} {G' Φ' : Cartesian → Tensor}
    (hp' : MemLp p' 2 (volume.restrict (flatQ r_flat)))
    (hG' : MemLp G' 2 (volume.restrict (flatQ r_flat)))
    (hΦ' : MemLp Φ' 2 (volume.restrict (flatQ r_flat))) :
    AEStronglyMeasurable (F.errStressOf η p' G' Φ') (volume.restrict (flatQ r_flat)) := by
  have hJMeas : AEStronglyMeasurable F.J (volume.restrict (flatQ r_flat)) :=
    (F.continuousOn_J.mono inter_subset_right).aestronglyMeasurable (measurableSet_flatQ r_flat)
  have hJSubMeas : AEStronglyMeasurable (fun y => F.J y - ContinuousLinearMap.id ℝ Cartesian)
      (volume.restrict (flatQ r_flat)) := hJMeas.sub aestronglyMeasurable_const
  let adjL : Tensor →L[ℝ] Tensor :=
    LinearMap.mkContinuous
      { toFun := ContinuousLinearMap.adjoint
        map_add' := fun A B => map_add ContinuousLinearMap.adjoint A B
        map_smul' := fun r A => by
          ext v
          refine ext_inner_right ℝ fun w => by simp [smul_apply] }
      1
      (fun A => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [one_mul, ContinuousLinearMap.adjoint.norm_map])
  have hJAdjMeas : AEStronglyMeasurable (fun y => ContinuousLinearMap.adjoint (F.J y))
      (volume.restrict (flatQ r_flat)) := adjL.continuous.comp_aestronglyMeasurable hJMeas
  have hJAdjSubMeas : AEStronglyMeasurable
      (fun y => ContinuousLinearMap.adjoint (F.J y) - ContinuousLinearMap.id ℝ Cartesian)
      (volume.restrict (flatQ r_flat)) := hJAdjMeas.sub aestronglyMeasurable_const
  let compB : Tensor →L[ℝ] Tensor →L[ℝ] Tensor :=
    ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian
  have hDiffGMeas : AEStronglyMeasurable
      (fun y => (G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian))
      (volume.restrict (flatQ r_flat)) :=
    compB.continuous₂.comp_aestronglyMeasurable (hG'.aestronglyMeasurable.prodMk hJSubMeas)
  have hT1Meas : AEStronglyMeasurable
      (fun y => (η • ((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian) +
        ContinuousLinearMap.adjoint ((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)))).comp
          (ContinuousLinearMap.adjoint (F.J y)))
      (volume.restrict (flatQ r_flat)) :=
    compB.continuous₂.comp_aestronglyMeasurable
      (((hDiffGMeas.add (adjL.continuous.comp_aestronglyMeasurable hDiffGMeas)).const_smul η).prodMk
        hJAdjMeas)
  let idL : ℝ →L[ℝ] Tensor :=
    (-1 : ℝ) • ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ Cartesian))
  let strL : Tensor →L[ℝ] Tensor :=
    (2 * η) • ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ Tensor + adjL))
  have hEq : ∀ y, idL (p' y) + strL (G' y) = stress η (p' y) (G' y) := fun y => by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [idL, strL, adjL, stress, strain]
  have hS1 : AEStronglyMeasurable (fun y => stress η (p' y) (G' y)) (volume.restrict (flatQ r_flat)) :=
    ((idL.continuous.comp_aestronglyMeasurable hp'.aestronglyMeasurable).add
      (strL.continuous.comp_aestronglyMeasurable hG'.aestronglyMeasurable)).congr
      (Eventually.of_forall hEq)
  have hT2Meas : AEStronglyMeasurable
      (fun y => (stress η (p' y) (G' y) + Φ' y).comp
        (ContinuousLinearMap.adjoint (F.J y) - ContinuousLinearMap.id ℝ Cartesian))
      (volume.restrict (flatQ r_flat)) :=
    compB.continuous₂.comp_aestronglyMeasurable
      ((hS1.add hΦ'.aestronglyMeasurable).prodMk hJAdjSubMeas)
  exact hT1Meas.add hT2Meas

private lemma norm_errStressOf_le (F : ScaledFlattening T k lam r_flat) {η : ℝ} (hη : 0 ≤ η)
    (p' : Cartesian → ℝ) (G' Φ' : Cartesian → Tensor) {y : Cartesian}
    (hy : y ∈ ball (0 : Cartesian) r_flat) :
    ‖F.errStressOf η p' G' Φ' y‖ ≤
      (T.K_tan * lam * r_flat) * (5 * η * ‖G' y‖ + ‖p' y‖ + ‖Φ' y‖) := by
  let eps : ℝ := T.K_tan * lam * r_flat
  have hEps0 : 0 ≤ eps := mul_nonneg (mul_nonneg T.K_tan_nonneg F.lam_pos.le) F.r_flat_pos.le
  have hJSub := F.norm_J_sub_id_le hy
  have hJAdj := F.norm_J_adj_le hy
  have hJAdjSub := F.norm_J_adj_sub_id_le hy
  have hDiffNorm : ‖(G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)‖ ≤ eps * ‖G' y‖ := by
    calc
      ‖(G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)‖
          ≤ ‖G' y‖ * ‖F.J y - ContinuousLinearMap.id ℝ Cartesian‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖G' y‖ * eps := mul_le_mul_of_nonneg_left hJSub (norm_nonneg _)
      _ = eps * ‖G' y‖ := by ring
  have hT1Norm :
      ‖(η • ((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian) +
        ContinuousLinearMap.adjoint ((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)))).comp
          (ContinuousLinearMap.adjoint (F.J y))‖ ≤ 3 * η * eps * ‖G' y‖ := by
    have hSum : ‖(G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian) +
        ContinuousLinearMap.adjoint ((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian))‖ ≤
        2 * (eps * ‖G' y‖) := by
      calc
        _ ≤ ‖(G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)‖ +
            ‖ContinuousLinearMap.adjoint ((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian))‖ :=
              norm_add_le _ _
        _ = 2 * ‖(G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map]; ring
        _ ≤ 2 * (eps * ‖G' y‖) := by linarith
    calc
      ‖(η • ((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian) +
          ContinuousLinearMap.adjoint ((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)))).comp
            (ContinuousLinearMap.adjoint (F.J y))‖
          ≤ ‖η • ((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian) +
              ContinuousLinearMap.adjoint ((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)))‖ *
              ‖ContinuousLinearMap.adjoint (F.J y)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (η * (2 * (eps * ‖G' y‖))) * (3 / 2 : ℝ) := by
          refine mul_le_mul ?_ hJAdj (norm_nonneg _)
            (mul_nonneg hη (mul_nonneg (by norm_num) (mul_nonneg hEps0 (norm_nonneg _))))
          rw [norm_smul, Real.norm_of_nonneg hη]
          exact mul_le_mul_of_nonneg_left hSum hη
      _ = 3 * η * eps * ‖G' y‖ := by ring
  have hIdNorm : ‖ContinuousLinearMap.id ℝ Cartesian‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  have hStr : ‖stress η (p' y) (G' y)‖ ≤ ‖p' y‖ + 2 * η * ‖G' y‖ := by
    unfold stress strain
    have hA : ‖G' y + ContinuousLinearMap.adjoint (G' y)‖ ≤ 2 * ‖G' y‖ := by
      calc
        _ ≤ ‖G' y‖ + ‖ContinuousLinearMap.adjoint (G' y)‖ := norm_add_le _ _
        _ = 2 * ‖G' y‖ := by rw [ContinuousLinearMap.adjoint.norm_map]; ring
    calc
      ‖-(p' y) • ContinuousLinearMap.id ℝ Cartesian +
          (2 * η) • ((1 / 2 : ℝ) • (G' y + ContinuousLinearMap.adjoint (G' y)))‖
          ≤ ‖-(p' y) • ContinuousLinearMap.id ℝ Cartesian‖ +
              ‖(2 * η) • ((1 / 2 : ℝ) • (G' y + ContinuousLinearMap.adjoint (G' y)))‖ :=
            norm_add_le _ _
      _ ≤ ‖p' y‖ + 2 * η * ‖G' y‖ := by
          refine add_le_add ?_ ?_
          · rw [norm_smul, norm_neg, Real.norm_eq_abs]
            exact (mul_le_mul_of_nonneg_left hIdNorm (abs_nonneg _)).trans_eq (mul_one _)
          · rw [norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg (by norm_num) hη),
              Real.norm_of_nonneg (by norm_num)]
            calc
              2 * η * (1 / 2 * ‖G' y + ContinuousLinearMap.adjoint (G' y)‖)
                  ≤ 2 * η * (1 / 2 * (2 * ‖G' y‖)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA (by norm_num))
                      (mul_nonneg (by norm_num) hη)
              _ = 2 * η * ‖G' y‖ := by ring
  have hStressNorm : ‖stress η (p' y) (G' y) + Φ' y‖ ≤ ‖p' y‖ + 2 * η * ‖G' y‖ + ‖Φ' y‖ :=
    (norm_add_le _ _).trans (add_le_add hStr le_rfl)
  have hStressNonneg : 0 ≤ ‖p' y‖ + 2 * η * ‖G' y‖ + ‖Φ' y‖ :=
    add_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hη) (norm_nonneg _)))
      (norm_nonneg _)
  have hT2Norm :
      ‖(stress η (p' y) (G' y) + Φ' y).comp
          (ContinuousLinearMap.adjoint (F.J y) - ContinuousLinearMap.id ℝ Cartesian)‖ ≤
        (‖p' y‖ + 2 * η * ‖G' y‖ + ‖Φ' y‖) * eps :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hStressNorm hJAdjSub (norm_nonneg _) hStressNonneg)
  dsimp only [errStressOf]
  calc
    ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
    _ ≤ 3 * η * eps * ‖G' y‖ + (‖p' y‖ + 2 * η * ‖G' y‖ + ‖Φ' y‖) * eps :=
        add_le_add hT1Norm hT2Norm
    _ = eps * (5 * η * ‖G' y‖ + ‖p' y‖ + ‖Φ' y‖) := by ring

lemma memLp_flatErrStress (F : ScaledFlattening T k lam r_flat) {η : ℝ} (hη : 0 ≤ η)
    {p : Cartesian → ℝ} {G Φ : Cartesian → Tensor}
    (hp : MemLp p 2 (volume.restrict (U ∩ ball c R)))
    (hG : MemLp G 2 (volume.restrict (U ∩ ball c R)))
    (hΦ : MemLp Φ 2 (volume.restrict (U ∩ ball c R))) :
    MemLp (F.flatErrStress η p G Φ) 2 (volume.restrict (flatQ r_flat)) ∧
      l2Norm (flatQ r_flat) (F.flatErrStress η p G Φ) ≤
        (T.K_tan * lam * r_flat) *
          (5 * η * l2Norm (flatQ r_flat) (F.flatGrad G) +
            l2Norm (flatQ r_flat) (F.flatPres p) +
            l2Norm (flatQ r_flat) (F.flatStress Φ)) := by
  obtain ⟨hMemP, _⟩ := F.memLp_flatPres hp
  obtain ⟨hMemG, _⟩ := F.memLp_flatGrad hG
  obtain ⟨hMemΦ, _⟩ := F.memLp_flatStress hΦ
  have hMeas : AEStronglyMeasurable (F.flatErrStress η p G Φ) (volume.restrict (flatQ r_flat)) :=
    F.aestronglyMeasurable_errStressOf η hMemP hMemG hMemΦ
  let eps : ℝ := T.K_tan * lam * r_flat
  have hEps0 : 0 ≤ eps := mul_nonneg (mul_nonneg T.K_tan_nonneg F.lam_pos.le) F.r_flat_pos.le
  let rhs : Cartesian → ℝ := eps • ((5 * η) • (fun y => ‖F.flatGrad G y‖) +
    (fun y => ‖F.flatPres p y‖) + (fun y => ‖F.flatStress Φ y‖))
  have hRhsMem : MemLp rhs 2 (volume.restrict (flatQ r_flat)) :=
    (((hMemG.norm.const_mul (5 * η)).add hMemP.norm).add hMemΦ.norm).const_mul eps
  have hPoint : ∀ᵐ y ∂(volume.restrict (flatQ r_flat)), ‖F.flatErrStress η p G Φ y‖ ≤ rhs y := by
    filter_upwards [ae_restrict_mem (measurableSet_flatQ r_flat)] with y hy
    exact F.norm_errStressOf_le hη (F.flatPres p) (F.flatGrad G) (F.flatStress Φ) hy.2
  have hMem : MemLp (F.flatErrStress η p G Φ) 2 (volume.restrict (flatQ r_flat)) :=
    hRhsMem.mono' hMeas hPoint
  refine ⟨hMem, ?_⟩
  have hEnorm : ∀ᵐ y ∂(volume.restrict (flatQ r_flat)),
      ‖F.flatErrStress η p G Φ y‖ₑ ≤ ‖rhs y‖ₑ :=
    hPoint.mono fun y hy => by
      have hRhsNN : 0 ≤ rhs y := by
        dsimp only [rhs, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg hEps0
          (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hη) (norm_nonneg _))
            (norm_nonneg _)) (norm_nonneg _))
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg hRhsNN]
      exact ENNReal.ofReal_le_ofReal hy
  have hELp1 : eLpNorm (F.flatErrStress η p G Φ) 2 (volume.restrict (flatQ r_flat)) ≤
      ENNReal.ofReal eps * (ENNReal.ofReal (5 * η) * eLpNorm (F.flatGrad G) 2 (volume.restrict (flatQ r_flat)) +
        eLpNorm (F.flatPres p) 2 (volume.restrict (flatQ r_flat)) +
        eLpNorm (F.flatStress Φ) 2 (volume.restrict (flatQ r_flat))) := by
    refine (eLpNorm_mono_enorm_ae hEnorm).trans ?_
    dsimp only [rhs]
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hEps0]
    refine mul_le_mul' le_rfl ?_
    have hA1 : AEStronglyMeasurable ((5 * η) • fun y => ‖F.flatGrad G y‖) (volume.restrict (flatQ r_flat)) :=
      (hMemG.norm.const_smul (5 * η)).aestronglyMeasurable
    have hA2 : AEStronglyMeasurable (fun y => ‖F.flatPres p y‖) (volume.restrict (flatQ r_flat)) :=
      hMemP.norm.aestronglyMeasurable
    have hA3 : AEStronglyMeasurable (fun y => ‖F.flatStress Φ y‖) (volume.restrict (flatQ r_flat)) :=
      hMemΦ.norm.aestronglyMeasurable
    calc
      eLpNorm (((5 * η) • fun y => ‖F.flatGrad G y‖) + (fun y => ‖F.flatPres p y‖) +
          (fun y => ‖F.flatStress Φ y‖)) 2 (volume.restrict (flatQ r_flat))
          ≤ eLpNorm (((5 * η) • fun y => ‖F.flatGrad G y‖) + (fun y => ‖F.flatPres p y‖)) 2
              (volume.restrict (flatQ r_flat)) +
              eLpNorm (fun y => ‖F.flatStress Φ y‖) 2 (volume.restrict (flatQ r_flat)) :=
            eLpNorm_add_le (hA1.add hA2) hA3 (by norm_num)
      _ ≤ (eLpNorm ((5 * η) • fun y => ‖F.flatGrad G y‖) 2 (volume.restrict (flatQ r_flat)) +
            eLpNorm (fun y => ‖F.flatPres p y‖) 2 (volume.restrict (flatQ r_flat))) +
            eLpNorm (fun y => ‖F.flatStress Φ y‖) 2 (volume.restrict (flatQ r_flat)) :=
            add_le_add (eLpNorm_add_le hA1 hA2 (by norm_num)) le_rfl
      _ = ENNReal.ofReal (5 * η) * eLpNorm (F.flatGrad G) 2 (volume.restrict (flatQ r_flat)) +
            eLpNorm (F.flatPres p) 2 (volume.restrict (flatQ r_flat)) +
            eLpNorm (F.flatStress Φ) 2 (volume.restrict (flatQ r_flat)) := by
            rw [eLpNorm_const_smul (5 * η) (fun y => ‖F.flatGrad G y‖) 2
                (volume.restrict (flatQ r_flat)),
              ← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (by norm_num) hη),
              eLpNorm_norm (F.flatGrad G), eLpNorm_norm (F.flatPres p),
              eLpNorm_norm (F.flatStress Φ)]
  have hFinRhs : ENNReal.ofReal eps * (ENNReal.ofReal (5 * η) * eLpNorm (F.flatGrad G) 2
        (volume.restrict (flatQ r_flat)) +
      eLpNorm (F.flatPres p) 2 (volume.restrict (flatQ r_flat)) +
      eLpNorm (F.flatStress Φ) 2 (volume.restrict (flatQ r_flat))) ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨?_, hMemP.eLpNorm_lt_top.ne⟩,
      hMemΦ.eLpNorm_lt_top.ne⟩
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMemG.eLpNorm_lt_top.ne
  unfold l2Norm
  have hReal := ENNReal.toReal_mono hFinRhs hELp1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hEps0,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      hMemG.eLpNorm_lt_top.ne, hMemP.eLpNorm_lt_top.ne⟩) hMemΦ.eLpNorm_lt_top.ne,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMemG.eLpNorm_lt_top.ne)
      hMemP.eLpNorm_lt_top.ne,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hη)] at hReal
  exact hReal

lemma holderData_psi0_uniform (F : ScaledFlattening T k lam r_flat) :
    HolderData (ball (0 : Cartesian) r_flat) F.psi0 (k + 1) β
        (5 * r_flat + 4 + (2 + 2 * r_flat) / (2 * r_flat)) ∧
      (LittleTop χ.jets β → LittleData (ball (0 : Cartesian) r_flat) F.psi0 (k + 1) β) := by
  obtain ⟨hALamH, hALamL⟩ :=
    holderData_a_lam T F.order_le F.beta_nonneg F.beta_lt_one F.lam_pos F.lam_le F.r_flat_pos
      F.scale_dom F.scale_lip
  obtain ⟨hIdH, hIdL⟩ :=
    holderData_id_ball (E := Cartesian) F.r_flat_pos (k + 1) F.beta_nonneg F.beta_lt_one
  have hHorBallCLM : ∀ y ∈ ball (0 : Cartesian) r_flat,
      horizontalCLM y ∈ ball (0 : Transverse) r_flat := fun y hy => by
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [horizontalCLM_apply, Metric.mem_ball, dist_zero_right]
    exact (norm_horizontal_le y).trans_lt hy
  have hHorClCLM : ∀ y ∈ closure (ball (0 : Cartesian) r_flat),
      horizontalCLM y ∈ closure (ball (0 : Transverse) r_flat) := fun y hy => by
    have hyC : y ∈ closedBall (0 : Cartesian) r_flat :=
      (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hy
    have hyN : ‖y‖ ≤ r_flat := by simpa only [mem_closedBall, dist_zero_right] using hyC
    rw [closure_ball (0 : Transverse) F.r_flat_pos.ne', mem_closedBall, dist_zero_right,
      horizontalCLM_apply]
    exact (norm_horizontal_le y).trans hyN
  have hHorNorm : ‖horizontalCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul, horizontalCLM_apply]; exact norm_horizontal_le v
  let emb3 : ℝ →L[ℝ] Cartesian := (ContinuousLinearMap.id ℝ ℝ).smulRight (basis3 2)
  have hEmb3Norm : ‖emb3‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by
      rw [one_mul, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        norm_smul, Real.norm_eq_abs, norm_basis3, mul_one]
  let linOut : Cartesian →L[ℝ] Cartesian := lam • T.e_rot.symm.toContinuousLinearMap
  have hLinNorm : ‖linOut‖ ≤ lam :=
    ContinuousLinearMap.opNorm_le_bound _ F.lam_pos.le fun v => by
      rw [smul_apply, norm_smul, Real.norm_of_nonneg F.lam_pos.le]
      change lam * ‖T.e_rot.symm v‖ ≤ lam * ‖v‖
      rw [T.e_rot.symm.norm_map]
  have hPsi0Eq : ∀ y : Cartesian,
      linOut (((id : Cartesian → Cartesian) +
        fun x => emb3 (lam⁻¹ * T.a_tan (lam • horizontal x))) y) = F.psi0 y := fun y => by
    dsimp only [Pi.add_apply, id_eq, linOut, emb3, psi0]
    rw [F.theta_def, F.a_lam_def]
    change lam • T.e_rot.symm (y + (lam⁻¹ * T.a_tan (lam • horizontal y)) • basis3 2) =
      T.e_rot.symm (lam • (y + (lam⁻¹ * T.a_tan (lam • horizontal y)) • basis3 2))
    rw [map_smul]
  have hALamCartH := holderData_congr (fun y _ => by rw [horizontalCLM_apply])
    (holderData_compLinear horizontalCLM hHorNorm F.beta_nonneg hHorBallCLM hHorClCLM hALamH)
  have hALamVertH := holderData_mono (holderData_compCLM emb3 hALamCartH)
    (mul_le_of_le_one_left
      (add_nonneg F.r_flat_pos.le (mul_nonneg (by linarith [F.r_flat_pos]) T.K_tan_nonneg))
      hEmb3Norm)
  have hThetaH := holderData_add hIdH hALamVertH
  have hOutH := holderData_compCLM linOut hThetaH
  have hKtl : T.K_tan * lam ≤ 1 / (2 * r_flat) :=
    (le_div_iff₀ (mul_pos (by norm_num) F.r_flat_pos)).mpr (by linarith [F.scale_lip])
  have hOutBd : ‖linOut‖ * ((4 * r_flat + 4) + (r_flat + (2 + 2 * r_flat) * T.K_tan)) ≤
      5 * r_flat + 4 + (2 + 2 * r_flat) / (2 * r_flat) := by
    have hNonneg : 0 ≤ (4 * r_flat + 4) + (r_flat + (2 + 2 * r_flat) * T.K_tan) :=
      add_nonneg (by linarith [F.r_flat_pos])
        (add_nonneg F.r_flat_pos.le (mul_nonneg (by linarith [F.r_flat_pos]) T.K_tan_nonneg))
    have h54 : 0 ≤ 5 * r_flat + 4 := by linarith [F.r_flat_pos]
    have h22 : 0 ≤ 2 + 2 * r_flat := by linarith [F.r_flat_pos]
    calc
      ‖linOut‖ * ((4 * r_flat + 4) + (r_flat + (2 + 2 * r_flat) * T.K_tan))
          ≤ lam * ((5 * r_flat + 4) + (2 + 2 * r_flat) * T.K_tan) :=
            (mul_le_mul_of_nonneg_right hLinNorm hNonneg).trans_eq (by ring)
      _ = lam * (5 * r_flat + 4) + (2 + 2 * r_flat) * (T.K_tan * lam) := by ring
      _ ≤ 1 * (5 * r_flat + 4) + (2 + 2 * r_flat) * (1 / (2 * r_flat)) :=
          add_le_add
            (mul_le_mul_of_nonneg_right F.lam_le h54)
            (mul_le_mul_of_nonneg_left hKtl h22)
      _ = 5 * r_flat + 4 + (2 + 2 * r_flat) / (2 * r_flat) := by ring
  refine ⟨holderData_congr (fun y _ => hPsi0Eq y) (holderData_mono hOutH hOutBd), fun hLχ => ?_⟩
  have hALamCartL := littleData_congr (fun y _ => by rw [horizontalCLM_apply])
    (littleData_compLinear horizontalCLM hHorNorm F.beta_nonneg hHorBallCLM hHorClCLM (hALamL hLχ))
  have hALamVertL := littleData_compCLM emb3 hALamCartL
  have hThetaL := littleData_add hIdL hALamVertL
  exact littleData_congr (fun y _ => hPsi0Eq y) (littleData_compCLM linOut hThetaL)

lemma holderData_pullback_half (m : ℕ) (β r_flat : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hrFlat : 0 < r_flat) :
    ∃ C ≥ 0, ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
      {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
      {k : ℕ} {lam : ℝ} (F : ScaledFlattening T k lam r_flat) (_ : m ≤ k)
      {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
      {g : Cartesian → W_sp} {Bg : ℝ},
      HolderData (U ∩ ball c R) g m β Bg →
      HolderData (flatQ r_flat) (fun y => g (F.psi y)) m β (C * Bg) := by
  let B0 : ℝ := 4 * (5 * r_flat + 4 + (2 + 2 * r_flat) / (2 * r_flat))
  have hB0 : 0 ≤ B0 := by positivity
  obtain ⟨C, hC0, hComp⟩ := holderData_comp (E := Cartesian) (V := Cartesian) m β B0 hβ₀ hβ₁ hB0
  refine ⟨C, hC0, ?_⟩
  intro U c R j K χ w₀ T k lam F hm W_sp _ _ g Bg hg
  have hPsi0 := (F.holderData_psi0_uniform).1
  have hPsi0Q : HolderData (flatQ r_flat) F.psi0 (max 1 m) β B0 :=
    holderData_ofLe_convex (convex_flatQ r_flat)
      (Nat.max_le.mpr ⟨Nat.succ_le_succ (Nat.zero_le k), hm.trans (Nat.le_succ k)⟩) hβ₀ hβ₁
      (holderData_restrict (isOpen_flatQ r_flat) inter_subset_right hPsi0)
  have hTrans : HolderData (translatePreimage T.p₀ (U ∩ ball c R))
      (fun z => g (T.p₀ + z)) m β Bg := holderData_translate T.p₀ hg
  have hMap : MapsTo F.psi0 (flatQ r_flat) (translatePreimage T.p₀ (U ∩ ball c R)) := by
    intro y hy
    change T.p₀ + F.psi0 y ∈ U ∩ ball c R
    rw [← F.psi_eq_add_psi0]
    exact F.psi_maps_half hy
  exact holderData_congr (fun y _ => by rw [F.psi_eq_add_psi0])
    (hComp (convex_flatQ r_flat) hMap hPsi0Q hTrans)

lemma littleData_pullback_half (m : ℕ) {U : Set Cartesian} {c : Cartesian} {R : ℝ}
    {j : ℕ} {β K : ℝ} {χ : BoundaryChart U c R j β K} {w₀ : Transverse}
    {T : TangentGraph χ w₀} {k : ℕ} {lam r_flat : ℝ}
    (F : ScaledFlattening T k lam r_flat) (hm : m ≤ k)
    {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
    {g : Cartesian → W_sp} {Bg : ℝ}
    (hgB : HolderData (U ∩ ball c R) g m β Bg)
    (hgL : LittleData (U ∩ ball c R) g m β)
    (hLχ : LittleTop χ.jets β) :
    LittleData (flatQ r_flat) (fun y => g (F.psi y)) m β := by
  let B0 : ℝ := 4 * (5 * r_flat + 4 + (2 + 2 * r_flat) / (2 * r_flat))
  have hPsi0H : HolderData (flatQ r_flat) F.psi0 (max 1 m) β B0 :=
    holderData_ofLe_convex (convex_flatQ r_flat)
      (Nat.max_le.mpr ⟨by omega, hm.trans (Nat.le_succ k)⟩) F.beta_nonneg F.beta_lt_one.le
      (holderData_restrict (isOpen_flatQ r_flat) inter_subset_right (F.holderData_psi0_uniform).1)
  have hPsi0L : LittleData (flatQ r_flat) F.psi0 (max 1 m) β := by
    obtain ⟨Jp, hJpH⟩ := holderData_restrict (isOpen_flatQ r_flat) inter_subset_right
      (F.holderData_psi0_uniform).1
    obtain ⟨Jp', hJpL⟩ := littleData_restrict (isOpen_flatQ r_flat) inter_subset_right
      ((F.holderData_psi0_uniform).2 hLχ)
    exact ⟨closedPatchJetsOfLe Jp (Nat.max_le.mpr ⟨by omega, hm.trans (Nat.le_succ k)⟩),
      littleTop_of_le_convex (convex_flatQ r_flat) Jp F.beta_nonneg F.beta_lt_one hJpH
        (littleTop_congr Jp' Jp (fun _ _ => rfl) hJpL) _⟩
  have hMap : MapsTo F.psi0 (flatQ r_flat) (translatePreimage T.p₀ (U ∩ ball c R)) := by
    intro y hy
    change T.p₀ + F.psi0 y ∈ U ∩ ball c R
    rw [← F.psi_eq_add_psi0]
    exact F.psi_maps_half hy
  exact littleData_congr (fun y _ => by rw [F.psi_eq_add_psi0])
    (littleData_comp m (convex_flatQ r_flat) hMap F.beta_nonneg F.beta_lt_one
      hPsi0H (holderData_translate T.p₀ hgB) hPsi0L (littleData_translate T.p₀ hgL))

lemma forceBound_flatForce (k : ℕ) (β r_flat : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hrFlat : 0 < r_flat) :
    ∃ C ≥ 0, ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
      {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
      {lam : ℝ} (F : ScaledFlattening T k lam r_flat)
      {f : Cartesian → Cartesian} {Bf : ℝ}, 0 ≤ Bf →
      ForceBound (U ∩ ball c R) β f Bf k →
      ForceBound (flatQ r_flat) β (F.flatForce f) (C * lam ^ 2 * Bf) k := by
  cases k with
  | zero =>
    refine ⟨1, zero_le_one, ?_⟩
    intro U c R j K χ w₀ T lam F f Bf _hBf0 hf
    rcases hf with ⟨hfNonneg, hfMeas, hfBd⟩
    classical
    let psi_ext : Cartesian → Cartesian := fun y => if y ∈ flatQ r_flat then F.psi y else 0
    have hQMP := F.quasiMeasurePreserving_psi_half 0
    have hMeasExt : AEStronglyMeasurable (fun y => f (psi_ext y)) (volume.restrict (flatQ r_flat)) :=
      hfMeas.comp_quasiMeasurePreserving hQMP
    have hAeEq : (fun y => f (psi_ext y)) =ᵐ[volume.restrict (flatQ r_flat)]
        fun y => f (F.psi y) := by
      filter_upwards [ae_restrict_mem (measurableSet_flatQ r_flat)] with y hy
      simp only [psi_ext, hy, ↓reduceIte]
    have hMeasPull : AEStronglyMeasurable (F.flatForce f) (volume.restrict (flatQ r_flat)) :=
      ((T.e_rot.continuous.comp_aestronglyMeasurable (hMeasExt.congr hAeEq)).const_smul
        (lam ^ 2))
    have hBdPull : ∀ᵐ y ∂(volume.restrict (flatQ r_flat)),
        ‖F.flatForce f y‖ ≤ 1 * lam ^ 2 * Bf := by
      have hEv := hQMP.ae hfBd
      filter_upwards [hEv, ae_restrict_mem (measurableSet_flatQ r_flat)] with y hyBd hyMem
      have hEq : (if y ∈ flatQ r_flat then F.psi y else 0) = F.psi y := by
        simp only [hyMem, ↓reduceIte]
      rw [hEq] at hyBd
      dsimp only [flatForce]
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg lam), T.e_rot.norm_map, one_mul]
      exact mul_le_mul_of_nonneg_left hyBd (sq_nonneg lam)
    exact ⟨mul_nonneg (mul_nonneg zero_le_one (sq_nonneg lam)) hfNonneg, hMeasPull, hBdPull⟩
  | succ n =>
    obtain ⟨C, hC0, hPull⟩ := holderData_pullback_half n β r_flat hβ₀ hβ₁ hrFlat
    refine ⟨C, hC0, ?_⟩
    intro U c R j K χ w₀ T lam F f Bf hBf0 hf
    change HolderData (U ∩ ball c R) f n β Bf at hf
    have hP := hPull F (Nat.le_succ n) hf
    let linF : Cartesian →L[ℝ] Cartesian := lam ^ 2 • T.e_rot.toContinuousLinearMap
    have hLinNorm : ‖linF‖ ≤ lam ^ 2 := ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg lam) fun v => by
      rw [smul_apply, norm_smul, Real.norm_of_nonneg (sq_nonneg lam)]
      change lam ^ 2 * ‖T.e_rot v‖ ≤ lam ^ 2 * ‖v‖
      rw [T.e_rot.norm_map]
    have hC := holderData_compCLM linF hP
    have hBd : ‖linF‖ * (C * Bf) ≤ C * lam ^ 2 * Bf := by
      calc
        ‖linF‖ * (C * Bf) ≤ lam ^ 2 * (C * Bf) :=
            mul_le_mul_of_nonneg_right hLinNorm (mul_nonneg hC0 hBf0)
        _ = C * lam ^ 2 * Bf := by ring
    exact holderData_congr (fun _ _ => rfl) (holderData_mono hC hBd)

lemma forceLittle_flatForce {U : Set Cartesian} {c : Cartesian} {R : ℝ}
    {j : ℕ} {β K : ℝ} {χ : BoundaryChart U c R j β K} {w₀ : Transverse}
    {T : TangentGraph χ w₀} {k : ℕ} {lam r_flat : ℝ}
    (F : ScaledFlattening T k lam r_flat) {f : Cartesian → Cartesian} {Bf : ℝ}
    (hfB : ForceBound (U ∩ ball c R) β f Bf k) (hfL : ForceLittle (U ∩ ball c R) β f k)
    (hLχ : LittleTop χ.jets β) :
    ForceLittle (flatQ r_flat) β (F.flatForce f) k := by
  cases k with
  | zero => trivial
  | succ n =>
    change LittleData (flatQ r_flat) (F.flatForce f) n β
    change HolderData (U ∩ ball c R) f n β Bf at hfB
    change LittleData (U ∩ ball c R) f n β at hfL
    let linF : Cartesian →L[ℝ] Cartesian := lam ^ 2 • T.e_rot.toContinuousLinearMap
    exact littleData_congr (fun _ _ => rfl)
      (littleData_compCLM linF (F.littleData_pullback_half n (Nat.le_succ n) hfB hfL hLχ))

lemma holderData_flatStress (k : ℕ) (β r_flat : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hrFlat : 0 < r_flat) :
    ∃ C ≥ 0, ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
      {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
      {lam : ℝ} (F : ScaledFlattening T k lam r_flat)
      {Φ : Cartesian → Tensor} {BΦ : ℝ}, 0 ≤ BΦ →
      HolderData (U ∩ ball c R) Φ k β BΦ →
      HolderData (flatQ r_flat) (F.flatStress Φ) k β (C * lam * BΦ) := by
  obtain ⟨C, hC0, hPull⟩ := holderData_pullback_half k β r_flat hβ₀ hβ₁ hrFlat
  refine ⟨C, hC0, ?_⟩
  intro U c R j K χ w₀ T lam F Φ BΦ hBΦ0 hΦ
  have hP := hPull F le_rfl hΦ
  let conjL : Tensor →L[ℝ] Tensor :=
    lam • ((ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian T.e_rot.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).flip T.e_rot.symm.toContinuousLinearMap))
  have hConjNorm : ‖conjL‖ ≤ lam := ContinuousLinearMap.opNorm_le_bound _ F.lam_pos.le fun A => by
    rw [smul_apply, norm_smul, Real.norm_of_nonneg F.lam_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ F.lam_pos.le
    change ‖T.e_rot.toContinuousLinearMap.comp (A.comp T.e_rot.symm.toContinuousLinearMap)‖ ≤ ‖A‖
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change ‖T.e_rot (A (T.e_rot.symm v))‖ ≤ ‖A‖ * ‖v‖
    rw [T.e_rot.norm_map]
    exact (A.le_opNorm _).trans_eq (by rw [T.e_rot.symm.norm_map])
  have hC := holderData_compCLM conjL hP
  have hBd : ‖conjL‖ * (C * BΦ) ≤ C * lam * BΦ := by
    calc
      ‖conjL‖ * (C * BΦ) ≤ lam * (C * BΦ) :=
          mul_le_mul_of_nonneg_right hConjNorm (mul_nonneg hC0 hBΦ0)
      _ = C * lam * BΦ := by ring
  exact holderData_congr (fun _ _ => rfl) (holderData_mono hC hBd)

lemma littleData_flatStress {U : Set Cartesian} {c : Cartesian} {R : ℝ}
    {j : ℕ} {β K : ℝ} {χ : BoundaryChart U c R j β K} {w₀ : Transverse}
    {T : TangentGraph χ w₀} {k : ℕ} {lam r_flat : ℝ}
    (F : ScaledFlattening T k lam r_flat) {Φ : Cartesian → Tensor} {BΦ : ℝ}
    (hΦB : HolderData (U ∩ ball c R) Φ k β BΦ)
    (hΦL : LittleData (U ∩ ball c R) Φ k β)
    (hLχ : LittleTop χ.jets β) :
    LittleData (flatQ r_flat) (F.flatStress Φ) k β := by
  let conjL : Tensor →L[ℝ] Tensor :=
    lam • ((ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian T.e_rot.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).flip T.e_rot.symm.toContinuousLinearMap))
  exact littleData_congr (fun _ _ => rfl)
    (littleData_compCLM conjL (F.littleData_pullback_half k le_rfl hΦB hΦL hLχ))

lemma holderData_flatDiv (k : ℕ) (β r_flat : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hrFlat : 0 < r_flat) :
    ∃ C ≥ 0, ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
      {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
      {lam : ℝ} (F : ScaledFlattening T k lam r_flat)
      {d : Cartesian → ℝ} {Bd : ℝ}, 0 ≤ Bd →
      HolderData (U ∩ ball c R) d k β Bd →
      HolderData (flatQ r_flat) (F.flatDiv d) k β (C * lam * Bd) := by
  obtain ⟨C, hC0, hPull⟩ := holderData_pullback_half k β r_flat hβ₀ hβ₁ hrFlat
  refine ⟨C, hC0, ?_⟩
  intro U c R j K χ w₀ T lam F d Bd hBd0 hd
  have hP := hPull F le_rfl hd
  let scalL : ℝ →L[ℝ] ℝ := lam • ContinuousLinearMap.id ℝ ℝ
  have hScalNorm : ‖scalL‖ ≤ lam := ContinuousLinearMap.opNorm_le_bound _ F.lam_pos.le fun r => by
    rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_of_nonneg F.lam_pos.le]
  have hC := holderData_compCLM scalL hP
  have hBd : ‖scalL‖ * (C * Bd) ≤ C * lam * Bd := by
    calc
      ‖scalL‖ * (C * Bd) ≤ lam * (C * Bd) :=
          mul_le_mul_of_nonneg_right hScalNorm (mul_nonneg hC0 hBd0)
      _ = C * lam * Bd := by ring
  exact holderData_congr (fun _ _ => rfl) (holderData_mono hC hBd)

lemma littleData_flatDiv {U : Set Cartesian} {c : Cartesian} {R : ℝ}
    {j : ℕ} {β K : ℝ} {χ : BoundaryChart U c R j β K} {w₀ : Transverse}
    {T : TangentGraph χ w₀} {k : ℕ} {lam r_flat : ℝ}
    (F : ScaledFlattening T k lam r_flat) {d : Cartesian → ℝ} {Bd : ℝ}
    (hdB : HolderData (U ∩ ball c R) d k β Bd)
    (hdL : LittleData (U ∩ ball c R) d k β)
    (hLχ : LittleTop χ.jets β) :
    LittleData (flatQ r_flat) (F.flatDiv d) k β := by
  let scalL : ℝ →L[ℝ] ℝ := lam • ContinuousLinearMap.id ℝ ℝ
  exact littleData_congr (fun _ _ => rfl)
    (littleData_compCLM scalL (F.littleData_pullback_half k le_rfl hdB hdL hLχ))

lemma horizontal_toFlatPlane (w : Transverse) (y : ℝ) :
    horizontal (toFlatPlane w y) = w := by
  ext i
  fin_cases i <;> rfl

lemma wallMap_scaled_mapsTo (F : ScaledFlattening T k lam r_flat) :
    MapsTo (fun w : Transverse => T.wallMap (lam • w)) (ball (0 : Transverse) r_flat) χ.wallPatch := by
  intro w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hScale : lam * r_flat < T.r_tan := by
    have h1 := F.scale_dom.trans T.r_dom_le_tan
    linarith [mul_pos F.lam_pos F.r_flat_pos]
  have hLamW : lam • w ∈ ball (0 : Transverse) T.r_tan := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos F.lam_pos]
    exact (mul_lt_mul_of_pos_left hw F.lam_pos).trans hScale
  refine T.wall_maps_patch (lam • w) hLamW ?_
  rw [T.wall_graph_eq (lam • w) hLamW, ← F.psi_wall_eq w]
  have hFlatMem : toFlatPlane w 0 ∈ ball (0 : Cartesian) r_flat := by
    rw [Metric.mem_ball, dist_zero_right, norm_toFlatPlane_zero]
    exact hw
  exact Metric.ball_subset_ball F.scale_dom (F.psi_maps_ball hFlatMem)

lemma holderData_flatTraction_plane (k : ℕ) (β B_wall : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hBwall0 : 0 ≤ B_wall) :
    ∃ C ≥ 0, ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
      {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
      {lam r_flat : ℝ} (F : ScaledFlattening T k lam r_flat),
      HolderData (ball (0 : Transverse) T.r_tan) T.wallMap j β B_wall →
      ∀ {b : Cartesian → Cartesian} {Bb : ℝ}, 0 ≤ Bb →
      HolderData χ.wallPatch (b ∘ χ.graphPoint) k β Bb →
      HolderData (ball (0 : Transverse) r_flat) (fun w => F.flatTraction b (toFlatPlane w 0))
        k β (C * lam * Bb) := by
  obtain ⟨C, hC0, hComp⟩ :=
    holderData_comp (E := Transverse) (V := Transverse) k β (4 * B_wall) hβ₀ hβ₁
      (mul_nonneg (by norm_num) hBwall0)
  refine ⟨C, hC0, ?_⟩
  intro U c R j K χ w₀ T lam r_flat F hWall b Bb hBb0 hb
  have hScaleLe : lam * r_flat ≤ T.r_tan := by
    have h1 := F.scale_dom.trans T.r_dom_le_tan
    linarith [mul_pos F.lam_pos F.r_flat_pos]
  have hkLeJ : max 1 k ≤ j := Nat.max_le.mpr
    ⟨le_trans (by norm_num) (le_trans (le_max_left 2 (k + 1)) F.order_le),
     le_trans (Nat.le_succ k) (le_trans (le_max_right 2 (k + 1)) F.order_le)⟩
  have hWallLe := holderData_ofLe_convex (convex_ball (0 : Transverse) T.r_tan)
    hkLeJ hβ₀ hβ₁ hWall
  let scalL : Transverse →L[ℝ] Transverse := lam • ContinuousLinearMap.id ℝ Transverse
  have hScalNorm : ‖scalL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [one_mul, smul_apply, ContinuousLinearMap.id_apply,
      norm_smul, Real.norm_eq_abs, abs_of_pos F.lam_pos]
    exact mul_le_of_le_one_left (norm_nonneg w) F.lam_le
  have hScalBall : ∀ w ∈ ball (0 : Transverse) r_flat, scalL w ∈ ball (0 : Transverse) T.r_tan := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    change ‖lam • w‖ < T.r_tan
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos F.lam_pos]
    exact (mul_lt_mul_of_pos_left hw F.lam_pos).trans_le hScaleLe
  have hScalCl : ∀ w ∈ closure (ball (0 : Transverse) r_flat),
      scalL w ∈ closure (ball (0 : Transverse) T.r_tan) := by
    intro w hw
    have hwC : w ∈ closedBall (0 : Transverse) r_flat :=
      (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hw
    have hwN : ‖w‖ ≤ r_flat := by simpa only [mem_closedBall, dist_zero_right] using hwC
    rw [closure_ball (0 : Transverse) T.r_tan_pos.ne', mem_closedBall, dist_zero_right]
    change ‖lam • w‖ ≤ T.r_tan
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos F.lam_pos]
    exact (mul_le_mul_of_nonneg_left hwN F.lam_pos.le).trans hScaleLe
  have hWallScaled : HolderData (ball (0 : Transverse) r_flat)
      (fun w => T.wallMap (lam • w)) (max 1 k) β (4 * B_wall) :=
    holderData_congr (fun _ _ => rfl)
      (holderData_compLinear scalL hScalNorm hβ₀ hScalBall hScalCl hWallLe)
  have hCompB := hComp (convex_ball (0 : Transverse) r_flat) F.wallMap_scaled_mapsTo hWallScaled hb
  have hEqB : EqOn (fun w => (b ∘ χ.graphPoint) (T.wallMap (lam • w)))
      (fun w => b (F.psi (toFlatPlane w 0))) (ball (0 : Transverse) r_flat) := fun w hw => by
    have hLamW : lam • w ∈ ball (0 : Transverse) T.r_tan := hScalBall w hw
    change b (χ.graphPoint (T.wallMap (lam • w))) = b (F.psi (toFlatPlane w 0))
    rw [T.wall_graph_eq (lam • w) hLamW, ← F.psi_wall_eq w]
  have hPullB := holderData_congr hEqB hCompB
  let linOut : Cartesian →L[ℝ] Cartesian := lam • T.e_rot.toContinuousLinearMap
  have hLinNorm : ‖linOut‖ ≤ lam := ContinuousLinearMap.opNorm_le_bound _ F.lam_pos.le fun v => by
    rw [smul_apply, norm_smul, Real.norm_of_nonneg F.lam_pos.le]
    change lam * ‖T.e_rot v‖ ≤ lam * ‖v‖
    rw [T.e_rot.norm_map]
  have hC := holderData_compCLM linOut hPullB
  have hBd : ‖linOut‖ * (C * Bb) ≤ C * lam * Bb := by
    calc
      ‖linOut‖ * (C * Bb) ≤ lam * (C * Bb) :=
          mul_le_mul_of_nonneg_right hLinNorm (mul_nonneg hC0 hBb0)
      _ = C * lam * Bb := by ring
  exact holderData_congr (fun _ _ => rfl) (holderData_mono hC hBd)

lemma littleData_flatTraction_plane {U : Set Cartesian} {c : Cartesian} {R : ℝ}
    {j : ℕ} {β K : ℝ} {χ : BoundaryChart U c R j β K} {w₀ : Transverse}
    {T : TangentGraph χ w₀} {k : ℕ} {lam r_flat : ℝ}
    (F : ScaledFlattening T k lam r_flat) {b : Cartesian → Cartesian} {Bb : ℝ}
    (hbB : HolderData χ.wallPatch (b ∘ χ.graphPoint) k β Bb)
    (hbL : LittleData χ.wallPatch (b ∘ χ.graphPoint) k β)
    (hLχ : LittleTop χ.jets β) :
    LittleData (ball (0 : Transverse) r_flat) (fun w => F.flatTraction b (toFlatPlane w 0)) k β := by
  obtain ⟨B_wall, _hBw0, hWall⟩ := T.wall_holder
  have hWallL := T.wall_little hLχ
  have hScaleLe : lam * r_flat ≤ T.r_tan := by
    have h1 := F.scale_dom.trans T.r_dom_le_tan
    linarith [mul_pos F.lam_pos F.r_flat_pos]
  have hkLeJ : max 1 k ≤ j := Nat.max_le.mpr
    ⟨le_trans (by norm_num) (le_trans (le_max_left 2 (k + 1)) F.order_le),
     le_trans (Nat.le_succ k) (le_trans (le_max_right 2 (k + 1)) F.order_le)⟩
  have hWallLeH := holderData_ofLe_convex (convex_ball (0 : Transverse) T.r_tan)
    hkLeJ F.beta_nonneg F.beta_lt_one.le hWall
  have hWallLeL : LittleData (ball (0 : Transverse) T.r_tan) T.wallMap (max 1 k) β := by
    obtain ⟨Jw, hJwH⟩ := hWall
    obtain ⟨Jw', hJwL⟩ := hWallL
    exact ⟨closedPatchJetsOfLe Jw hkLeJ,
      littleTop_of_le_convex (convex_ball (0 : Transverse) T.r_tan) Jw F.beta_nonneg F.beta_lt_one
        hJwH (littleTop_congr Jw' Jw (fun _ _ => rfl) hJwL) hkLeJ⟩
  let scalL : Transverse →L[ℝ] Transverse := lam • ContinuousLinearMap.id ℝ Transverse
  have hScalNorm : ‖scalL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [one_mul, smul_apply, ContinuousLinearMap.id_apply,
      norm_smul, Real.norm_eq_abs, abs_of_pos F.lam_pos]
    exact mul_le_of_le_one_left (norm_nonneg w) F.lam_le
  have hScalBall : ∀ w ∈ ball (0 : Transverse) r_flat, scalL w ∈ ball (0 : Transverse) T.r_tan := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    change ‖lam • w‖ < T.r_tan
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos F.lam_pos]
    exact (mul_lt_mul_of_pos_left hw F.lam_pos).trans_le hScaleLe
  have hScalCl : ∀ w ∈ closure (ball (0 : Transverse) r_flat),
      scalL w ∈ closure (ball (0 : Transverse) T.r_tan) := by
    intro w hw
    have hwC : w ∈ closedBall (0 : Transverse) r_flat :=
      (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hw
    have hwN : ‖w‖ ≤ r_flat := by simpa only [mem_closedBall, dist_zero_right] using hwC
    rw [closure_ball (0 : Transverse) T.r_tan_pos.ne', mem_closedBall, dist_zero_right]
    change ‖lam • w‖ ≤ T.r_tan
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos F.lam_pos]
    exact (mul_le_mul_of_nonneg_left hwN F.lam_pos.le).trans hScaleLe
  have hWallScaledH := holderData_congr (fun _ _ => rfl)
    (holderData_compLinear scalL hScalNorm F.beta_nonneg hScalBall hScalCl hWallLeH)
  have hWallScaledL := littleData_congr (fun _ _ => rfl)
    (littleData_compLinear scalL hScalNorm F.beta_nonneg hScalBall hScalCl hWallLeL)
  have hCompL := littleData_comp k (convex_ball (0 : Transverse) r_flat) F.wallMap_scaled_mapsTo
    F.beta_nonneg F.beta_lt_one hWallScaledH hbB hWallScaledL hbL
  have hEqB : EqOn (fun w => (b ∘ χ.graphPoint) (T.wallMap (lam • w)))
      (fun w => b (F.psi (toFlatPlane w 0))) (ball (0 : Transverse) r_flat) := fun w hw => by
    have hLamW : lam • w ∈ ball (0 : Transverse) T.r_tan := hScalBall w hw
    change b (χ.graphPoint (T.wallMap (lam • w))) = b (F.psi (toFlatPlane w 0))
    rw [T.wall_graph_eq (lam • w) hLamW, ← F.psi_wall_eq w]
  let linOut : Cartesian →L[ℝ] Cartesian := lam • T.e_rot.toContinuousLinearMap
  exact littleData_congr (fun _ _ => rfl)
    (littleData_compCLM linOut (littleData_congr hEqB hCompL))

lemma holderData_flatErrTraction_plane (k : ℕ) (β r_flat B_wall : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hrFlat : 0 < r_flat) (hBwall0 : 0 ≤ B_wall) :
    ∃ C ≥ 0, ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
      {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
      {lam : ℝ} (F : ScaledFlattening T k lam r_flat),
      HolderData (ball (0 : Transverse) T.r_tan) T.wallMap j β B_wall →
      ∀ {b : Cartesian → Cartesian} {Bb : ℝ}, 0 ≤ Bb →
      HolderData χ.wallPatch (b ∘ χ.graphPoint) k β Bb →
      HolderData (ball (0 : Transverse) r_flat)
        (fun w => F.flatErrTraction b (toFlatPlane w 0)) k β
        (C * (T.K_tan * lam) * (lam * Bb)) := by
  obtain ⟨C_bil, hCbil0, hBil⟩ := holderData_bilinear (E := Transverse) k
  obtain ⟨C_tr, hCtr0, hTr⟩ := holderData_flatTraction_plane k β B_wall hβ₀ hβ₁.le hBwall0
  let C_area : ℝ := areaSubConst k β r_flat
  have hCarea0 : 0 ≤ C_area := by
    dsimp only [C_area, areaSubConst]
    split_ifs with hCond
    · exact mul_nonneg (Classical.choose_spec (exists_area_sub_const k hCond.1 hCond.2.1 hCond.2.2)).1
        (by linarith [hrFlat])
    · exact le_rfl
  refine ⟨C_bil * C_area * C_tr, mul_nonneg (mul_nonneg hCbil0 hCarea0) hCtr0, ?_⟩
  intro U c R j K χ w₀ T lam F hWall b Bb hBb0 hb
  have hTrH := hTr F hWall hBb0 hb
  have hArea := F.area_sub_holder
  let smulB : ℝ →L[ℝ] Cartesian →L[ℝ] Cartesian := ContinuousLinearMap.lsmul ℝ ℝ
  have hSmulNorm : ∀ (a : ℝ) (v : Cartesian), ‖smulB a v‖ ≤ 1 * ‖a‖ * ‖v‖ := fun a v => by
    change ‖a • v‖ ≤ 1 * ‖a‖ * ‖v‖
    rw [one_mul, norm_smul]
  have hProd := hBil smulB 1 zero_le_one hSmulNorm (convex_ball (0 : Transverse) r_flat)
    hβ₀ hβ₁.le hArea hTrH
  have hEq : EqOn (fun w => smulB (F.area_lam w - 1) (F.flatTraction b (toFlatPlane w 0)))
      (fun w => F.flatErrTraction b (toFlatPlane w 0)) (ball (0 : Transverse) r_flat) :=
    fun w _ => by
      dsimp only [flatErrTraction]
      rw [horizontal_toFlatPlane]
      rfl
  have hBdEq : C_bil * 1 * (areaSubConst k β r_flat * (T.K_tan * lam)) * (C_tr * lam * Bb) =
      (C_bil * C_area * C_tr) * (T.K_tan * lam) * (lam * Bb) := by
    dsimp only [C_area]; ring
  rw [hBdEq] at hProd
  exact holderData_congr hEq hProd

lemma littleData_flatErrTraction_plane {U : Set Cartesian} {c : Cartesian} {R : ℝ}
    {j : ℕ} {β K : ℝ} {χ : BoundaryChart U c R j β K} {w₀ : Transverse}
    {T : TangentGraph χ w₀} {k : ℕ} {lam r_flat : ℝ}
    (F : ScaledFlattening T k lam r_flat) {b : Cartesian → Cartesian} {Bb : ℝ}
    (hbB : HolderData χ.wallPatch (b ∘ χ.graphPoint) k β Bb)
    (hbL : LittleData χ.wallPatch (b ∘ χ.graphPoint) k β)
    (hLχ : LittleTop χ.jets β) :
    LittleData (ball (0 : Transverse) r_flat)
      (fun w => F.flatErrTraction b (toFlatPlane w 0)) k β := by
  obtain ⟨B_wall, hBw0, hWall⟩ := T.wall_holder
  obtain ⟨C_tr, hCtr0, hTr⟩ := holderData_flatTraction_plane k β B_wall F.beta_nonneg F.beta_lt_one.le hBw0
  have hBb0 : 0 ≤ Bb := holderBudget_nonneg hbB.choose_spec
  have hTrH := hTr F hWall hBb0 hbB
  have hTrL := F.littleData_flatTraction_plane hbB hbL hLχ
  let smulB : ℝ →L[ℝ] Cartesian →L[ℝ] Cartesian := ContinuousLinearMap.lsmul ℝ ℝ
  have hSmulNorm : ∀ (a : ℝ) (v : Cartesian), ‖smulB a v‖ ≤ 1 * ‖a‖ * ‖v‖ := fun a v => by
    change ‖a • v‖ ≤ 1 * ‖a‖ * ‖v‖
    rw [one_mul, norm_smul]
  have hProdL := littleData_bilinear (E := Transverse) k smulB 1 zero_le_one hSmulNorm
    (convex_ball (0 : Transverse) r_flat) F.beta_nonneg F.beta_lt_one
    F.area_sub_holder hTrH (F.area_sub_little hLχ) hTrL
  exact littleData_congr (fun w _ => by
    dsimp only [flatErrTraction]
    rw [horizontal_toFlatPlane]; rfl) hProdL

lemma holderData_errDivOf (k : ℕ) (β r_flat : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (_hrFlat : 0 < r_flat) :
    ∃ C ≥ 0, ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
      {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
      {lam : ℝ} (F : ScaledFlattening T k lam r_flat)
      {G' : Cartesian → Tensor} {BG' : ℝ}, 0 ≤ BG' →
      HolderData (flatQ r_flat) G' k β BG' →
      HolderData (flatQ r_flat) (F.errDivOf G') k β (C * (T.K_tan * lam) * BG') := by
  obtain ⟨C_bil, hCbil0, hBil⟩ := holderData_bilinear (E := Cartesian) k
  refine ⟨3 * C_bil * (3 * r_flat + 2),
    mul_nonneg (mul_nonneg (by norm_num) hCbil0) (by linarith [_hrFlat]), ?_⟩
  intro U c R j K χ w₀ T lam F G' BG' hBG0 hG'
  have hJSub := holderData_restrict (isOpen_flatQ r_flat) inter_subset_right F.J_sub_holder
  let compB : Tensor →L[ℝ] Tensor →L[ℝ] Tensor :=
    ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian
  have hCompNorm : ∀ A B : Tensor, ‖compB A B‖ ≤ 1 * ‖A‖ * ‖B‖ := fun A B => by
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_comp_le A B
  have hProd := hBil compB 1 zero_le_one hCompNorm (convex_flatQ r_flat) hβ₀ hβ₁ hG' hJSub
  let divL : Tensor →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun A => -divergenceOf A
        map_add' := fun A B => by
          unfold divergenceOf
          simp only [add_apply, PiLp.add_apply, Finset.sum_add_distrib, neg_add]
        map_smul' := fun r A => by
          unfold divergenceOf
          simp only [smul_apply, PiLp.smul_apply, smul_eq_mul,
            ← Finset.mul_sum, RingHom.id_apply]
          ring }
      3
      (fun A => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Real.norm_eq_abs, abs_neg]
        exact abs_divergenceOf_le A)
  have hDivNorm : ‖divL‖ ≤ 3 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
  have hC := holderData_compCLM divL hProd
  have hKtl : 0 ≤ T.K_tan * lam := mul_nonneg T.K_tan_nonneg F.lam_pos.le
  have hBd : ‖divL‖ * (C_bil * 1 * BG' * ((3 * r_flat + 2) * T.K_tan * lam)) ≤
      3 * C_bil * (3 * r_flat + 2) * (T.K_tan * lam) * BG' := by
    calc
      ‖divL‖ * (C_bil * 1 * BG' * ((3 * r_flat + 2) * T.K_tan * lam))
          ≤ 3 * (C_bil * 1 * BG' * ((3 * r_flat + 2) * T.K_tan * lam)) :=
            mul_le_mul_of_nonneg_right hDivNorm
              (mul_nonneg (mul_nonneg (mul_nonneg hCbil0 zero_le_one) hBG0)
                (mul_nonneg (mul_nonneg (by linarith [_hrFlat]) T.K_tan_nonneg) F.lam_pos.le))
      _ = 3 * C_bil * (3 * r_flat + 2) * (T.K_tan * lam) * BG' := by ring
  exact holderData_congr (fun _ _ => rfl) (holderData_mono hC hBd)

lemma littleData_errDivOf {U : Set Cartesian} {c : Cartesian} {R : ℝ}
    {j : ℕ} {β K : ℝ} {χ : BoundaryChart U c R j β K} {w₀ : Transverse}
    {T : TangentGraph χ w₀} {k : ℕ} {lam r_flat : ℝ}
    (F : ScaledFlattening T k lam r_flat) {G' : Cartesian → Tensor} {BG' : ℝ}
    (hG'B : HolderData (flatQ r_flat) G' k β BG')
    (hG'L : LittleData (flatQ r_flat) G' k β)
    (hLχ : LittleTop χ.jets β) :
    LittleData (flatQ r_flat) (F.errDivOf G') k β := by
  have hJSubH := holderData_restrict (isOpen_flatQ r_flat) inter_subset_right F.J_sub_holder
  have hJSubL := littleData_restrict (isOpen_flatQ r_flat) inter_subset_right (F.J_sub_little hLχ)
  let compB : Tensor →L[ℝ] Tensor →L[ℝ] Tensor :=
    ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian
  have hCompNorm : ∀ A B : Tensor, ‖compB A B‖ ≤ 1 * ‖A‖ * ‖B‖ := fun A B => by
    rw [one_mul]; exact ContinuousLinearMap.opNorm_comp_le A B
  have hProdL := littleData_bilinear (E := Cartesian) k compB 1 zero_le_one hCompNorm
    (convex_flatQ r_flat) F.beta_nonneg F.beta_lt_one hG'B hJSubH hG'L hJSubL
  let divL : Tensor →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun A => -divergenceOf A
        map_add' := fun A B => by
          unfold divergenceOf
          simp only [add_apply, PiLp.add_apply, Finset.sum_add_distrib, neg_add]
        map_smul' := fun r A => by
          unfold divergenceOf
          simp only [smul_apply, PiLp.smul_apply, smul_eq_mul,
            ← Finset.mul_sum, RingHom.id_apply]
          ring }
      3
      (fun A => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Real.norm_eq_abs, abs_neg]
        exact abs_divergenceOf_le A)
  exact littleData_congr (fun _ _ => rfl) (littleData_compCLM divL hProdL)

private lemma holderData_stress_sum (k : ℕ) (β : ℝ) {V : Set Cartesian}
    {η : ℝ} (hη : 0 ≤ η)
    {p' : Cartesian → ℝ} {G' Φ' : Cartesian → Tensor} {Bp' BG' BΦ' : ℝ}
    (hBp0 : 0 ≤ Bp') (hBG0 : 0 ≤ BG')
    (hp' : HolderData V p' k β Bp') (hG' : HolderData V G' k β BG')
    (hΦ' : HolderData V Φ' k β BΦ') :
    HolderData V (fun y => stress η (p' y) (G' y) + Φ' y) k β (Bp' + 2 * η * BG' + BΦ') := by
  let idL : ℝ →L[ℝ] Tensor :=
    (-1 : ℝ) • ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ Cartesian))
  have hIdLNorm : ‖idL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by
    rw [one_mul, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, norm_smul, norm_neg, norm_one, one_mul,
      norm_smul, Real.norm_eq_abs]
    have hId : ‖ContinuousLinearMap.id ℝ Cartesian‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
    exact (mul_le_mul_of_nonneg_left hId (abs_nonneg r)).trans_eq (mul_one _)
  have hPresTerm := holderData_mono (holderData_compCLM idL hp')
    ((mul_le_mul_of_nonneg_right hIdLNorm hBp0).trans_eq (one_mul _))
  let strL : Tensor →L[ℝ] Tensor :=
    (2 * η) • ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ Tensor + adjointCLM))
  have hStrNorm : ‖strL‖ ≤ 2 * η :=
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) hη) fun A => by
      rw [smul_apply, smul_apply, norm_smul, norm_smul,
        Real.norm_of_nonneg (mul_nonneg (by norm_num) hη),
        Real.norm_of_nonneg (by norm_num),
        add_apply, ContinuousLinearMap.id_apply]
      have hAdjA : ‖adjointCLM A‖ ≤ ‖A‖ := by
        change ‖ContinuousLinearMap.adjoint A‖ ≤ ‖A‖
        rw [ContinuousLinearMap.adjoint.norm_map]
      calc
        2 * η * (1 / 2 * ‖A + adjointCLM A‖)
            ≤ 2 * η * (1 / 2 * (‖A‖ + ‖A‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  ((norm_add_le _ _).trans (add_le_add_right hAdjA _)) (by norm_num))
                (mul_nonneg (by norm_num) hη)
        _ = 2 * η * ‖A‖ := by ring
  have hStrTerm := holderData_mono (holderData_compCLM strL hG')
    (mul_le_mul_of_nonneg_right hStrNorm hBG0)
  have hEq : EqOn (fun y => idL (p' y) + strL (G' y) + Φ' y)
      (fun y => stress η (p' y) (G' y) + Φ' y) V := fun y _ => by
    refine congrArg (· + Φ' y) ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp [idL, strL, adjointCLM, stress, strain]
  exact holderData_congr hEq (holderData_add (holderData_add hPresTerm hStrTerm) hΦ')

private lemma holderData_errStress_t1 (k : ℕ) (β r_flat : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hrFlat : 0 < r_flat) :
    ∃ C₁ ≥ 0, ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
      {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
      {lam : ℝ} (F : ScaledFlattening T k lam r_flat) {η : ℝ}, 0 ≤ η →
      ∀ {G' : Cartesian → Tensor} {BG' : ℝ}, 0 ≤ BG' →
      HolderData (flatQ r_flat) G' k β BG' →
      HolderData (flatQ r_flat)
        (fun y => (η • ((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian) +
          ContinuousLinearMap.adjoint ((G' y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)))).comp
            (ContinuousLinearMap.adjoint (F.J y)))
        k β (C₁ * (T.K_tan * lam) * (η * BG')) := by
  obtain ⟨C_bil, hCbil0, hBil⟩ := holderData_bilinear (E := Cartesian) k
  let B_J : ℝ := 1 + (3 * r_flat + 2) / (2 * r_flat)
  have hBJ0 : 0 ≤ B_J := add_nonneg zero_le_one
    (div_nonneg (by linarith [hrFlat]) (by linarith [hrFlat]))
  refine ⟨2 * C_bil ^ 2 * (3 * r_flat + 2) * B_J,
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith [hrFlat])) hBJ0, ?_⟩
  intro U c R j K χ w₀ T lam F η hη G' BG' hBG0 hG'
  have hKtl : T.K_tan * lam ≤ 1 / (2 * r_flat) :=
    (le_div_iff₀ (mul_pos (by norm_num) hrFlat)).mpr (by linarith [F.scale_lip])
  have hJSub := holderData_restrict (isOpen_flatQ r_flat) inter_subset_right F.J_sub_holder
  have hJ := holderData_restrict (isOpen_flatQ r_flat) inter_subset_right F.J_holder
  have hJAdj : HolderData (flatQ r_flat) (fun y => ContinuousLinearMap.adjoint (F.J y)) k β B_J := by
    have hC := holderData_compCLM adjointCLM hJ
    have hJNN : 0 ≤ 1 + (3 * r_flat + 2) * T.K_tan * lam :=
      add_nonneg zero_le_one
        (mul_nonneg (mul_nonneg (by linarith [hrFlat]) T.K_tan_nonneg) F.lam_pos.le)
    have hBd : ‖adjointCLM‖ * (1 + (3 * r_flat + 2) * T.K_tan * lam) ≤ B_J := by
      calc
        ‖adjointCLM‖ * (1 + (3 * r_flat + 2) * T.K_tan * lam)
            ≤ 1 * (1 + (3 * r_flat + 2) * T.K_tan * lam) :=
              mul_le_mul_of_nonneg_right norm_adjointCLM_le hJNN
        _ = 1 + (3 * r_flat + 2) * (T.K_tan * lam) := by ring
        _ ≤ 1 + (3 * r_flat + 2) * (1 / (2 * r_flat)) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hKtl (by linarith [hrFlat])) 1
        _ = B_J := by dsimp only [B_J]; ring
    exact holderData_congr (fun _ _ => rfl) (holderData_mono hC hBd)
  let compB : Tensor →L[ℝ] Tensor →L[ℝ] Tensor :=
    ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian
  have hCompNorm : ∀ A B : Tensor, ‖compB A B‖ ≤ 1 * ‖A‖ * ‖B‖ := fun A B => by
    rw [one_mul]; exact ContinuousLinearMap.opNorm_comp_le A B
  have hDiffG := hBil compB 1 zero_le_one hCompNorm (convex_flatQ r_flat) hβ₀ hβ₁ hG' hJSub
  let symEta : Tensor →L[ℝ] Tensor := η • (ContinuousLinearMap.id ℝ Tensor + adjointCLM)
  have hSymNorm : ‖symEta‖ ≤ 2 * η :=
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) hη) fun A => by
      rw [smul_apply, norm_smul, Real.norm_of_nonneg hη, add_apply, ContinuousLinearMap.id_apply]
      have hAdjA : ‖adjointCLM A‖ ≤ ‖A‖ := by
        change ‖ContinuousLinearMap.adjoint A‖ ≤ ‖A‖
        rw [ContinuousLinearMap.adjoint.norm_map]
      calc
        η * ‖A + adjointCLM A‖ ≤ η * (‖A‖ + ‖adjointCLM A‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) hη
        _ ≤ η * (‖A‖ + ‖A‖) := mul_le_mul_of_nonneg_left (add_le_add_right hAdjA _) hη
        _ = 2 * η * ‖A‖ := by ring
  have hDiffBdNN : 0 ≤ C_bil * 1 * BG' * ((3 * r_flat + 2) * T.K_tan * lam) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCbil0 zero_le_one) hBG0)
      (mul_nonneg (mul_nonneg (by linarith [hrFlat]) T.K_tan_nonneg) F.lam_pos.le)
  have hSymDiff := holderData_mono (holderData_compCLM symEta hDiffG)
    (mul_le_mul_of_nonneg_right hSymNorm hDiffBdNN)
  have hT1 := hBil compB 1 zero_le_one hCompNorm (convex_flatQ r_flat) hβ₀ hβ₁ hSymDiff hJAdj
  have hBdEq :
      C_bil * 1 * (2 * η * (C_bil * 1 * BG' * ((3 * r_flat + 2) * T.K_tan * lam))) * B_J =
        (2 * C_bil ^ 2 * (3 * r_flat + 2) * B_J) * (T.K_tan * lam) * (η * BG') := by ring
  exact holderData_congr (fun _ _ => rfl) (holderData_mono hT1 hBdEq.le)

lemma holderData_errStressOf (k : ℕ) (β r_flat : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hrFlat : 0 < r_flat) :
    ∃ C ≥ 0, ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
      {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
      {lam : ℝ} (F : ScaledFlattening T k lam r_flat) {η : ℝ}, 0 ≤ η →
      ∀ {p' : Cartesian → ℝ} {G' Φ' : Cartesian → Tensor} {Bp' BG' BΦ' : ℝ},
      0 ≤ Bp' → 0 ≤ BG' → 0 ≤ BΦ' →
      HolderData (flatQ r_flat) p' k β Bp' →
      HolderData (flatQ r_flat) G' k β BG' →
      HolderData (flatQ r_flat) Φ' k β BΦ' →
      HolderData (flatQ r_flat) (F.errStressOf η p' G' Φ') k β
        (C * (T.K_tan * lam) * (η * BG' + Bp' + BΦ')) := by
  obtain ⟨C₁, hC10, hT1⟩ := holderData_errStress_t1 k β r_flat hβ₀ hβ₁ hrFlat
  obtain ⟨C_bil, hCbil0, hBil⟩ := holderData_bilinear (E := Cartesian) k
  let C₂ : ℝ := 2 * C_bil * (3 * r_flat + 2)
  have hC20 : 0 ≤ C₂ := mul_nonneg (mul_nonneg (by norm_num) hCbil0) (by linarith [hrFlat])
  refine ⟨C₁ + C₂, add_nonneg hC10 hC20, ?_⟩
  intro U c R j K χ w₀ T lam F η hη p' G' Φ' Bp' BG' BΦ' hBp0 hBG0 hBΦ0 hp' hG' hΦ'
  have hKtlNN : 0 ≤ T.K_tan * lam := mul_nonneg T.K_tan_nonneg F.lam_pos.le
  have hPart1 := hT1 F hη hBG0 hG'
  have hStressH := holderData_stress_sum k β hη hBp0 hBG0 hp' hG' hΦ'
  have hJAdjSub := holderData_restrict (isOpen_flatQ r_flat) inter_subset_right F.J_adj_sub_holder
  let compB : Tensor →L[ℝ] Tensor →L[ℝ] Tensor :=
    ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian
  have hCompNorm : ∀ A B : Tensor, ‖compB A B‖ ≤ 1 * ‖A‖ * ‖B‖ := fun A B => by
    rw [one_mul]; exact ContinuousLinearMap.opNorm_comp_le A B
  have hPart2 := hBil compB 1 zero_le_one hCompNorm (convex_flatQ r_flat) hβ₀ hβ₁ hStressH hJAdjSub
  have hSum := holderData_add hPart1 hPart2
  have hBdTot :
      C₁ * (T.K_tan * lam) * (η * BG') +
        C_bil * 1 * (Bp' + 2 * η * BG' + BΦ') * ((3 * r_flat + 2) * T.K_tan * lam) ≤
      (C₁ + C₂) * (T.K_tan * lam) * (η * BG' + Bp' + BΦ') := by
    have hLhsEq :
        C₁ * (T.K_tan * lam) * (η * BG') +
          C_bil * 1 * (Bp' + 2 * η * BG' + BΦ') * ((3 * r_flat + 2) * T.K_tan * lam) =
        C₁ * (T.K_tan * lam) * (η * BG') +
          (C_bil * (3 * r_flat + 2)) * (T.K_tan * lam) * (2 * (η * BG') + Bp' + BΦ') := by ring
    have h1 : C₁ * (T.K_tan * lam) * (η * BG') ≤
        C₁ * (T.K_tan * lam) * (η * BG' + Bp' + BΦ') :=
      mul_le_mul_of_nonneg_left (by linarith [hBp0, hBΦ0]) (mul_nonneg hC10 hKtlNN)
    have h2 : (C_bil * (3 * r_flat + 2)) * (T.K_tan * lam) * (2 * (η * BG') + Bp' + BΦ') ≤
        C₂ * (T.K_tan * lam) * (η * BG' + Bp' + BΦ') := by
      have hMid : 2 * (η * BG') + Bp' + BΦ' ≤ 2 * (η * BG' + Bp' + BΦ') := by
        linarith [hBp0, hBΦ0]
      calc
        (C_bil * (3 * r_flat + 2)) * (T.K_tan * lam) * (2 * (η * BG') + Bp' + BΦ')
            ≤ (C_bil * (3 * r_flat + 2)) * (T.K_tan * lam) * (2 * (η * BG' + Bp' + BΦ')) :=
              mul_le_mul_of_nonneg_left hMid
                (mul_nonneg (mul_nonneg hCbil0 (by linarith [hrFlat])) hKtlNN)
        _ = C₂ * (T.K_tan * lam) * (η * BG' + Bp' + BΦ') := by dsimp only [C₂]; ring
    rw [hLhsEq]
    calc
      C₁ * (T.K_tan * lam) * (η * BG') +
          (C_bil * (3 * r_flat + 2)) * (T.K_tan * lam) * (2 * (η * BG') + Bp' + BΦ')
          ≤ C₁ * (T.K_tan * lam) * (η * BG' + Bp' + BΦ') +
              C₂ * (T.K_tan * lam) * (η * BG' + Bp' + BΦ') := add_le_add h1 h2
      _ = (C₁ + C₂) * (T.K_tan * lam) * (η * BG' + Bp' + BΦ') := by ring
  exact holderData_congr (fun _ _ => rfl) (holderData_mono hSum hBdTot)

lemma littleData_errStressOf {U : Set Cartesian} {c : Cartesian} {R : ℝ}
    {j : ℕ} {β K : ℝ} {χ : BoundaryChart U c R j β K} {w₀ : Transverse}
    {T : TangentGraph χ w₀} {k : ℕ} {lam r_flat : ℝ}
    (F : ScaledFlattening T k lam r_flat) (η : ℝ)
    {p' : Cartesian → ℝ} {G' Φ' : Cartesian → Tensor} {Bp' BG' BΦ' : ℝ}
    (hp'B : HolderData (flatQ r_flat) p' k β Bp')
    (hG'B : HolderData (flatQ r_flat) G' k β BG')
    (hΦ'B : HolderData (flatQ r_flat) Φ' k β BΦ')
    (hp'L : LittleData (flatQ r_flat) p' k β)
    (hG'L : LittleData (flatQ r_flat) G' k β)
    (hΦ'L : LittleData (flatQ r_flat) Φ' k β)
    (hLχ : LittleTop χ.jets β) :
    LittleData (flatQ r_flat) (F.errStressOf η p' G' Φ') k β := by
  have hJSubH := holderData_restrict (isOpen_flatQ r_flat) inter_subset_right F.J_sub_holder
  have hJSubL := littleData_restrict (isOpen_flatQ r_flat) inter_subset_right (F.J_sub_little hLχ)
  have hJAdjSubH := holderData_restrict (isOpen_flatQ r_flat) inter_subset_right F.J_adj_sub_holder
  have hJAdjSubL := littleData_restrict (isOpen_flatQ r_flat) inter_subset_right (F.J_adj_sub_little hLχ)
  have hJH := holderData_restrict (isOpen_flatQ r_flat) inter_subset_right F.J_holder
  have hJL := littleData_restrict (isOpen_flatQ r_flat) inter_subset_right (F.J_little hLχ)
  have hJAdjH : HolderData (flatQ r_flat) (fun y => ContinuousLinearMap.adjoint (F.J y)) k β
      (‖adjointCLM‖ * (1 + (3 * r_flat + 2) * T.K_tan * lam)) :=
    holderData_congr (fun _ _ => rfl) (holderData_compCLM adjointCLM hJH)
  have hJAdjL : LittleData (flatQ r_flat) (fun y => ContinuousLinearMap.adjoint (F.J y)) k β :=
    littleData_congr (fun _ _ => rfl) (littleData_compCLM adjointCLM hJL)
  let compB : Tensor →L[ℝ] Tensor →L[ℝ] Tensor :=
    ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian
  have hCompNorm : ∀ A B : Tensor, ‖compB A B‖ ≤ 1 * ‖A‖ * ‖B‖ := fun A B => by
    rw [one_mul]; exact ContinuousLinearMap.opNorm_comp_le A B
  obtain ⟨C_bil, _hCb, hBil⟩ := holderData_bilinear (E := Cartesian) k
  have hDiffGH := hBil compB 1 zero_le_one hCompNorm (convex_flatQ r_flat)
    F.beta_nonneg F.beta_lt_one.le hG'B hJSubH
  have hDiffGL := littleData_bilinear (E := Cartesian) k compB 1 zero_le_one hCompNorm
    (convex_flatQ r_flat) F.beta_nonneg F.beta_lt_one hG'B hJSubH hG'L hJSubL
  let symEta : Tensor →L[ℝ] Tensor := η • (ContinuousLinearMap.id ℝ Tensor + adjointCLM)
  have hSymH := holderData_compCLM symEta hDiffGH
  have hSymL := littleData_compCLM symEta hDiffGL
  have hT1L := littleData_bilinear (E := Cartesian) k compB 1 zero_le_one hCompNorm
    (convex_flatQ r_flat) F.beta_nonneg F.beta_lt_one hSymH hJAdjH hSymL hJAdjL
  let idL : ℝ →L[ℝ] Tensor :=
    (-1 : ℝ) • ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ Cartesian))
  let strL : Tensor →L[ℝ] Tensor := (2 * η) • ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ Tensor + adjointCLM))
  have hStressH : HolderData (flatQ r_flat) (fun y => stress η (p' y) (G' y) + Φ' y) k β
      (‖idL‖ * Bp' + ‖strL‖ * BG' + BΦ') :=
    holderData_congr (fun y _ => by
      dsimp only [Pi.add_apply]; ext v; simp [idL, strL, adjointCLM, stress, strain])
      (holderData_add (holderData_add (holderData_compCLM idL hp'B) (holderData_compCLM strL hG'B)) hΦ'B)
  have hStressL : LittleData (flatQ r_flat) (fun y => stress η (p' y) (G' y) + Φ' y) k β :=
    littleData_congr (fun y _ => by
      dsimp only [Pi.add_apply]; ext v; simp [idL, strL, adjointCLM, stress, strain])
      (littleData_add (littleData_add (littleData_compCLM idL hp'L) (littleData_compCLM strL hG'L)) hΦ'L)
  have hT2L := littleData_bilinear (E := Cartesian) k compB 1 zero_le_one hCompNorm
    (convex_flatQ r_flat) F.beta_nonneg F.beta_lt_one hStressH hJAdjSubH hStressL hJAdjSubL
  exact littleData_congr (fun _ _ => rfl) (littleData_add hT1L hT2L)

lemma holderData_psi_inv_uniform (F : ScaledFlattening T k lam r_flat) :
    HolderData (ball T.p₀ (lam * r_flat / 4)) F.psi_inv (k + 1) β
        (lam⁻¹ * (lam * r_flat + 4 + 4 * T.K_tan)) ∧
      (LittleTop χ.jets β →
        LittleData (ball T.p₀ (lam * r_flat / 4)) F.psi_inv (k + 1) β) := by
  let r_sub : ℝ := lam * r_flat / 4
  have hrSubPos : 0 < r_sub := div_pos (mul_pos F.lam_pos F.r_flat_pos) (by norm_num)
  have hrSubTan : r_sub < T.r_tan := by
    have h1 := F.scale_dom.trans T.r_dom_le_tan
    dsimp only [r_sub]; linarith [mul_pos F.lam_pos F.r_flat_pos]
  let L_rot : Cartesian →L[ℝ] Transverse := horizontalCLM.comp T.e_rot.toContinuousLinearMap
  have hLrotNorm : ‖L_rot‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul, ContinuousLinearMap.comp_apply, horizontalCLM_apply]
    exact (norm_horizontal_le _).trans_eq (T.e_rot.norm_map v)
  have hLrotBall : ∀ y ∈ ball (0 : Cartesian) r_sub, L_rot y ∈ ball (0 : Transverse) T.r_tan :=
    fun y hy => by
      rw [Metric.mem_ball, dist_zero_right] at hy ⊢
      exact ((L_rot.le_opNorm y).trans
        (mul_le_of_le_one_left (norm_nonneg y) hLrotNorm)).trans_lt (hy.trans hrSubTan)
  have hLrotCl : ∀ y ∈ closure (ball (0 : Cartesian) r_sub),
      L_rot y ∈ closure (ball (0 : Transverse) T.r_tan) := fun y hy => by
    have hyC : y ∈ closedBall (0 : Cartesian) r_sub :=
      (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall) hy
    have hyN : ‖y‖ ≤ r_sub := by simpa only [mem_closedBall, dist_zero_right] using hyC
    rw [closure_ball (0 : Transverse) T.r_tan_pos.ne', mem_closedBall, dist_zero_right]
    exact ((L_rot.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg y) hLrotNorm)).trans
      (hyN.trans hrSubTan.le)
  have hk1 : k + 1 ≤ j := le_trans (le_max_right 2 (k + 1)) F.order_le
  let a_lo := closedPatchJetsOfLe T.jets hk1
  have hATanH : HolderData (ball (0 : Transverse) T.r_tan) T.a_tan (k + 1) β (4 * T.K_tan) :=
    ⟨a_lo, holderBudget_ofLe_convex (convex_ball (0 : Transverse) T.r_tan) T.jets
      F.beta_nonneg F.beta_lt_one.le T.budget hk1⟩
  have hACartH := holderData_congr (fun _ _ => rfl)
    (holderData_compLinear L_rot hLrotNorm F.beta_nonneg hLrotBall hLrotCl hATanH)
  let emb3 : ℝ →L[ℝ] Cartesian := (ContinuousLinearMap.id ℝ ℝ).smulRight (basis3 2)
  have hEmb3Norm : ‖emb3‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by
    rw [one_mul, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      norm_smul, Real.norm_eq_abs, norm_basis3, mul_one]
  have hAVertH := holderData_mono (holderData_compCLM emb3 hACartH)
    (mul_le_of_le_one_left (mul_nonneg (by norm_num) T.K_tan_nonneg) hEmb3Norm)
  obtain ⟨hIdSubH, hIdSubL⟩ :=
    holderData_id_ball (E := Cartesian) hrSubPos (k + 1) F.beta_nonneg F.beta_lt_one
  have hErotNorm : ‖T.e_rot.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; change ‖T.e_rot v‖ ≤ ‖v‖; rw [T.e_rot.norm_map]
  have hRotH := holderData_mono (holderData_compCLM T.e_rot.toContinuousLinearMap hIdSubH)
    (mul_le_of_le_one_left (by linarith [hrSubPos] : 0 ≤ 4 * r_sub + 4) hErotNorm)
  have hDiffH := holderData_sub hRotH hAVertH
  let scalInv : Cartesian →L[ℝ] Cartesian := lam⁻¹ • ContinuousLinearMap.id ℝ Cartesian
  have hScalNorm : ‖scalInv‖ ≤ lam⁻¹ := ContinuousLinearMap.opNorm_le_bound _
    (inv_nonneg.mpr F.lam_pos.le) fun v => by
      rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr F.lam_pos).le]
  have hInv0H := holderData_mono (holderData_compCLM scalInv hDiffH)
    (mul_le_mul_of_nonneg_right hScalNorm
      (add_nonneg (add_nonneg (mul_nonneg (by norm_num) hrSubPos.le) (by norm_num))
        (mul_nonneg (by norm_num) T.K_tan_nonneg)))
  have hEqBd : lam⁻¹ * (4 * r_sub + 4 + 4 * T.K_tan) =
      lam⁻¹ * (lam * r_flat + 4 + 4 * T.K_tan) := by
    dsimp only [r_sub]; ring
  rw [hEqBd] at hInv0H
  have hInvEq : ∀ x : Cartesian,
      scalInv (T.e_rot (x - T.p₀) - emb3 (T.a_tan (L_rot (x - T.p₀)))) = F.psi_inv x := by
    intro x
    rw [F.psi_inv_def x, F.theta_inv_def, F.a_lam_def]
    dsimp only [scalInv, emb3, L_rot]
    have hHorEq : horizontal (lam⁻¹ • T.e_rot (x - T.p₀)) =
        lam⁻¹ • horizontal (T.e_rot (x - T.p₀)) := by
      rw [← horizontalCLM_apply (lam⁻¹ • T.e_rot (x - T.p₀)),
        ← horizontalCLM_apply (T.e_rot (x - T.p₀)), map_smul horizontalCLM]
    rw [hHorEq, smul_smul, mul_inv_cancel₀ F.lam_pos.ne', one_smul]
    simp only [smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, horizontalCLM_apply]
    rw [smul_sub, smul_smul]
    rfl
  refine ⟨holderData_congr (fun x _ => hInvEq x)
    (holderData_translateSub_ball T.p₀ hrSubPos hInv0H), fun hLχ => ?_⟩
  have hATanL : LittleData (ball (0 : Transverse) T.r_tan) T.a_tan (k + 1) β :=
    ⟨a_lo, littleTop_of_le_convex (convex_ball (0 : Transverse) T.r_tan) T.jets
      F.beta_nonneg F.beta_lt_one T.budget (T.little_of hLχ) hk1⟩
  have hACartL := littleData_congr (fun _ _ => rfl)
    (littleData_compLinear L_rot hLrotNorm F.beta_nonneg hLrotBall hLrotCl hATanL)
  have hAVertL := littleData_compCLM emb3 hACartL
  have hRotL := littleData_compCLM T.e_rot.toContinuousLinearMap hIdSubL
  have hDiffL := littleData_sub hRotL hAVertL
  have hInv0L := littleData_compCLM scalInv hDiffL
  exact littleData_congr (fun x _ => hInvEq x) (littleData_translateSub_ball T.p₀ hrSubPos hInv0L)

lemma holderData_pushVel_ball (k : ℕ) (β B_inv : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hBinv0 : 0 ≤ B_inv) :
    ∃ C ≥ 0, ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
      {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
      {lam r_flat : ℝ} (F : ScaledFlattening T k lam r_flat),
      lam⁻¹ * (lam * r_flat + 4 + 4 * T.K_tan) ≤ B_inv →
      ∀ {ur : Cartesian → Cartesian} {Bu : ℝ}, 0 ≤ Bu →
      HolderData (ball (0 : Cartesian) (r_flat / 2)) ur (k + 1) β Bu →
      HolderData (U ∩ ball T.p₀ (lam * r_flat / 4)) (F.pushVel ur) (k + 1) β (C * Bu) := by
  obtain ⟨C, hC0, hComp⟩ := holderData_comp (E := Cartesian) (V := Cartesian) (k + 1) β B_inv
    hβ₀ hβ₁ hBinv0
  refine ⟨C, hC0, ?_⟩
  intro U c R j K χ w₀ T lam r_flat F hBLe ur Bu hBu0 hur
  have hPsiInvH := holderData_mono (F.holderData_psi_inv_uniform).1 hBLe
  have hCompU := hComp (convex_ball T.p₀ (lam * r_flat / 4)) F.psi_inv_maps_ball
    (holderData_cast (Nat.max_eq_right (Nat.succ_pos k)).symm hPsiInvH) hur
  have hRes : HolderData (U ∩ ball T.p₀ (lam * r_flat / 4)) (fun x => ur (F.psi_inv x)) (k + 1) β
      (C * Bu) := by
    have hDomOpen : IsOpen (U ∩ ball T.p₀ (lam * r_flat / 4)) := by
      have hEq : U ∩ ball T.p₀ (lam * r_flat / 4) =
          (U ∩ ball c R) ∩ ball T.p₀ (lam * r_flat / 4) := by
        ext x
        constructor
        · intro hx
          exact ⟨⟨hx.1, F.B_img_subset_domBall (F.closure_subBall_subset_B_img (subset_closure hx.2))⟩,
            hx.2⟩
        · intro hx; exact ⟨hx.1.1, hx.2⟩
      rw [hEq]
      exact (isOpen_boundaryChart_domain χ).inter isOpen_ball
    exact holderData_restrict hDomOpen inter_subset_right hCompU
  have hRotNorm : ‖T.e_rot.symm.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; change ‖T.e_rot.symm v‖ ≤ ‖v‖; rw [T.e_rot.symm.norm_map]
  exact holderData_congr (fun _ _ => rfl) (holderData_mono
    (holderData_compCLM T.e_rot.symm.toContinuousLinearMap hRes)
    (mul_le_of_le_one_left (mul_nonneg hC0 hBu0) hRotNorm))

lemma littleData_pushVel_ball {U : Set Cartesian} {c : Cartesian} {R : ℝ}
    {j : ℕ} {β K : ℝ} {χ : BoundaryChart U c R j β K} {w₀ : Transverse}
    {T : TangentGraph χ w₀} {k : ℕ} {lam r_flat : ℝ}
    (F : ScaledFlattening T k lam r_flat) {ur : Cartesian → Cartesian} {Bu : ℝ}
    (hurB : HolderData (ball (0 : Cartesian) (r_flat / 2)) ur (k + 1) β Bu)
    (hurL : LittleData (ball (0 : Cartesian) (r_flat / 2)) ur (k + 1) β)
    (hLχ : LittleTop χ.jets β) :
    LittleData (U ∩ ball T.p₀ (lam * r_flat / 4)) (F.pushVel ur) (k + 1) β := by
  have hPsiInvH := (F.holderData_psi_inv_uniform).1
  have hPsiInvL := (F.holderData_psi_inv_uniform).2 hLχ
  have hCompL := littleData_comp (k + 1) (convex_ball T.p₀ (lam * r_flat / 4))
    F.psi_inv_maps_ball F.beta_nonneg F.beta_lt_one
    (holderData_cast (Nat.max_eq_right (Nat.succ_pos k)).symm hPsiInvH) hurB
    (littleData_cast (Nat.max_eq_right (Nat.succ_pos k)).symm hPsiInvL) hurL
  have hDomOpen : IsOpen (U ∩ ball T.p₀ (lam * r_flat / 4)) := by
    have hEq : U ∩ ball T.p₀ (lam * r_flat / 4) =
        (U ∩ ball c R) ∩ ball T.p₀ (lam * r_flat / 4) := by
      ext x
      constructor
      · intro hx
        exact ⟨⟨hx.1, F.B_img_subset_domBall (F.closure_subBall_subset_B_img (subset_closure hx.2))⟩,
          hx.2⟩
      · intro hx; exact ⟨hx.1.1, hx.2⟩
    rw [hEq]
    exact (isOpen_boundaryChart_domain χ).inter isOpen_ball
  exact littleData_congr (fun _ _ => rfl)
    (littleData_compCLM T.e_rot.symm.toContinuousLinearMap
      (littleData_restrict hDomOpen inter_subset_right hCompL))

lemma holderData_pushPres_ball (k : ℕ) (β B_inv : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hBinv0 : 0 ≤ B_inv) :
    ∃ C ≥ 0, ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
      {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
      {lam r_flat : ℝ} (F : ScaledFlattening T k lam r_flat),
      lam⁻¹ * (lam * r_flat + 4 + 4 * T.K_tan) ≤ B_inv →
      ∀ {pr : Cartesian → ℝ} {Bp : ℝ}, 0 ≤ Bp →
      HolderData (ball (0 : Cartesian) (r_flat / 2)) pr k β Bp →
      HolderData (U ∩ ball T.p₀ (lam * r_flat / 4)) (F.pushPres pr) k β (C * lam⁻¹ * Bp) := by
  obtain ⟨C, hC0, hComp⟩ := holderData_comp (E := Cartesian) (V := Cartesian) k β (4 * B_inv)
    hβ₀ hβ₁ (mul_nonneg (by norm_num) hBinv0)
  refine ⟨C, hC0, ?_⟩
  intro U c R j K χ w₀ T lam r_flat F hBLe pr Bp hBp0 hpr
  have hPsiInvH := holderData_ofLe_convex (convex_ball T.p₀ (lam * r_flat / 4))
    (Nat.max_le.mpr ⟨Nat.succ_le_succ (Nat.zero_le k), Nat.le_succ k⟩ : max 1 k ≤ k + 1)
    hβ₀ hβ₁ (holderData_mono (F.holderData_psi_inv_uniform).1 hBLe)
  have hCompU := hComp (convex_ball T.p₀ (lam * r_flat / 4)) F.psi_inv_maps_ball hPsiInvH hpr
  have hDomOpen : IsOpen (U ∩ ball T.p₀ (lam * r_flat / 4)) := by
    have hEq : U ∩ ball T.p₀ (lam * r_flat / 4) =
        (U ∩ ball c R) ∩ ball T.p₀ (lam * r_flat / 4) := by
      ext x
      constructor
      · intro hx
        exact ⟨⟨hx.1, F.B_img_subset_domBall (F.closure_subBall_subset_B_img (subset_closure hx.2))⟩,
          hx.2⟩
      · intro hx; exact ⟨hx.1.1, hx.2⟩
    rw [hEq]
    exact (isOpen_boundaryChart_domain χ).inter isOpen_ball
  have hRes := holderData_restrict hDomOpen inter_subset_right hCompU
  let scalInv : ℝ →L[ℝ] ℝ := lam⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hScalNorm : ‖scalInv‖ ≤ lam⁻¹ := ContinuousLinearMap.opNorm_le_bound _
    (inv_nonneg.mpr F.lam_pos.le) fun r => by
      rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr F.lam_pos).le]
  have hC := holderData_compCLM scalInv hRes
  have hBd : ‖scalInv‖ * (C * Bp) ≤ C * lam⁻¹ * Bp := by
    calc
      ‖scalInv‖ * (C * Bp) ≤ lam⁻¹ * (C * Bp) :=
          mul_le_mul_of_nonneg_right hScalNorm (mul_nonneg hC0 hBp0)
      _ = C * lam⁻¹ * Bp := by ring
  exact holderData_congr (fun _ _ => rfl) (holderData_mono hC hBd)

lemma littleData_pushPres_ball {U : Set Cartesian} {c : Cartesian} {R : ℝ}
    {j : ℕ} {β K : ℝ} {χ : BoundaryChart U c R j β K} {w₀ : Transverse}
    {T : TangentGraph χ w₀} {k : ℕ} {lam r_flat : ℝ}
    (F : ScaledFlattening T k lam r_flat) {pr : Cartesian → ℝ} {Bp : ℝ}
    (hprB : HolderData (ball (0 : Cartesian) (r_flat / 2)) pr k β Bp)
    (hprL : LittleData (ball (0 : Cartesian) (r_flat / 2)) pr k β)
    (hLχ : LittleTop χ.jets β) :
    LittleData (U ∩ ball T.p₀ (lam * r_flat / 4)) (F.pushPres pr) k β := by
  have hPsiInvH0 := (F.holderData_psi_inv_uniform).1
  have hPsiInvL0 := (F.holderData_psi_inv_uniform).2 hLχ
  have hPsiInvH := holderData_ofLe_convex (convex_ball T.p₀ (lam * r_flat / 4))
    (Nat.max_le.mpr ⟨Nat.succ_le_succ (Nat.zero_le k), Nat.le_succ k⟩ : max 1 k ≤ k + 1)
    F.beta_nonneg F.beta_lt_one.le hPsiInvH0
  have hPsiInvL : LittleData (ball T.p₀ (lam * r_flat / 4)) F.psi_inv (max 1 k) β := by
    obtain ⟨Jp, hJpH⟩ := hPsiInvH0
    obtain ⟨Jp', hJpL⟩ := hPsiInvL0
    exact ⟨closedPatchJetsOfLe Jp
      (Nat.max_le.mpr ⟨Nat.succ_le_succ (Nat.zero_le k), Nat.le_succ k⟩ : max 1 k ≤ k + 1),
      littleTop_of_le_convex (convex_ball T.p₀ (lam * r_flat / 4)) Jp F.beta_nonneg F.beta_lt_one
        hJpH (littleTop_congr Jp' Jp (fun _ _ => rfl) hJpL)
        (Nat.max_le.mpr ⟨Nat.succ_le_succ (Nat.zero_le k), Nat.le_succ k⟩ : max 1 k ≤ k + 1)⟩
  have hCompL := littleData_comp k (convex_ball T.p₀ (lam * r_flat / 4))
    F.psi_inv_maps_ball F.beta_nonneg F.beta_lt_one
    hPsiInvH hprB hPsiInvL hprL
  have hDomOpen : IsOpen (U ∩ ball T.p₀ (lam * r_flat / 4)) := by
    have hEq : U ∩ ball T.p₀ (lam * r_flat / 4) =
        (U ∩ ball c R) ∩ ball T.p₀ (lam * r_flat / 4) := by
      ext x
      constructor
      · intro hx
        exact ⟨⟨hx.1, F.B_img_subset_domBall (F.closure_subBall_subset_B_img (subset_closure hx.2))⟩,
          hx.2⟩
      · intro hx; exact ⟨hx.1.1, hx.2⟩
    rw [hEq]
    exact (isOpen_boundaryChart_domain χ).inter isOpen_ball
  let scalInv : ℝ →L[ℝ] ℝ := lam⁻¹ • ContinuousLinearMap.id ℝ ℝ
  exact littleData_congr (fun _ _ => rfl)
    (littleData_compCLM scalInv (littleData_restrict hDomOpen inter_subset_right hCompL))

lemma holderData_pushVel_half (k : ℕ) (β B_inv : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hBinv0 : 0 ≤ B_inv) :
    ∃ C ≥ 0, ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
      {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
      {lam r_flat : ℝ} (F : ScaledFlattening T k lam r_flat),
      lam⁻¹ * (lam * r_flat + 4 + 4 * T.K_tan) ≤ B_inv →
      ∀ {ur : Cartesian → Cartesian} {Bu : ℝ}, 0 ≤ Bu →
      HolderData (flatQ (r_flat / 2)) ur (k + 1) β Bu →
      HolderData (U ∩ ball T.p₀ (lam * r_flat / 4)) (F.pushVel ur) (k + 1) β (C * Bu) := by
  obtain ⟨C, hC0, hComp⟩ := holderData_comp_lip (E := Cartesian) (V := Cartesian) (k + 1) β B_inv B_inv
    hβ₀ hβ₁ hBinv0 hBinv0
  refine ⟨C, hC0, ?_⟩
  intro U c R j K χ w₀ T lam r_flat F hBLe ur Bu hBu0 hur
  obtain ⟨J_inv, hJinvB⟩ := holderData_mono (F.holderData_psi_inv_uniform).1 hBLe
  have hDomOpen : IsOpen (U ∩ ball T.p₀ (lam * r_flat / 4)) := by
    have hEq : U ∩ ball T.p₀ (lam * r_flat / 4) =
        (U ∩ ball c R) ∩ ball T.p₀ (lam * r_flat / 4) := by
      ext x
      constructor
      · intro hx
        exact ⟨⟨hx.1, F.B_img_subset_domBall (F.closure_subBall_subset_B_img (subset_closure hx.2))⟩,
          hx.2⟩
      · intro hx; exact ⟨hx.1.1, hx.2⟩
    rw [hEq]
    exact (isOpen_boundaryChart_domain χ).inter isOpen_ball
  let J_res := J_inv.restrict hDomOpen inter_subset_right
  have hLip : LipJetBound J_res β B_inv B_inv :=
    lipJetBound_restrict hDomOpen inter_subset_right
      (lipJetBound_of_convex (convex_ball T.p₀ (lam * r_flat / 4)) J_inv hJinvB)
  have hContInv : ContinuousOn F.psi_inv (closure (U ∩ ball T.p₀ (lam * r_flat / 4))) :=
    F.continuousOn_psi_inv.mono ((closure_mono inter_subset_right).trans F.closure_subBall_subset_B_img)
  have hCompU := hComp (convex_flatQ (r_flat / 2))
    (closedPatchJetsCast (Nat.max_eq_right (Nat.succ_pos k)).symm J_res)
    hContInv F.psi_inv_maps_half
    (lipJetBound_cast (Nat.max_eq_right (Nat.succ_pos k)).symm hLip) hur
  have hRotNorm : ‖T.e_rot.symm.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; change ‖T.e_rot.symm v‖ ≤ ‖v‖; rw [T.e_rot.symm.norm_map]
  exact holderData_congr (fun _ _ => rfl) (holderData_mono
    (holderData_compCLM T.e_rot.symm.toContinuousLinearMap hCompU)
    (mul_le_of_le_one_left (mul_nonneg hC0 hBu0) hRotNorm))

lemma littleData_pushVel_half {U : Set Cartesian} {c : Cartesian} {R : ℝ}
    {j : ℕ} {β K : ℝ} {χ : BoundaryChart U c R j β K} {w₀ : Transverse}
    {T : TangentGraph χ w₀} {k : ℕ} {lam r_flat : ℝ}
    (F : ScaledFlattening T k lam r_flat) {ur : Cartesian → Cartesian} {Bu : ℝ}
    (hurB : HolderData (flatQ (r_flat / 2)) ur (k + 1) β Bu)
    (hurL : LittleData (flatQ (r_flat / 2)) ur (k + 1) β)
    (hLχ : LittleTop χ.jets β) :
    LittleData (U ∩ ball T.p₀ (lam * r_flat / 4)) (F.pushVel ur) (k + 1) β := by
  let B_inv : ℝ := lam⁻¹ * (lam * r_flat + 4 + 4 * T.K_tan)
  have hBinv0 : 0 ≤ B_inv :=
    mul_nonneg (inv_nonneg.mpr F.lam_pos.le)
      (add_nonneg (add_nonneg (mul_nonneg F.lam_pos.le F.r_flat_pos.le) (by norm_num))
        (mul_nonneg (by norm_num) T.K_tan_nonneg))
  obtain ⟨J_inv, hJinvB⟩ := (F.holderData_psi_inv_uniform).1
  obtain ⟨J_inv', hJinvL⟩ := (F.holderData_psi_inv_uniform).2 hLχ
  have hDomOpen : IsOpen (U ∩ ball T.p₀ (lam * r_flat / 4)) := by
    have hEq : U ∩ ball T.p₀ (lam * r_flat / 4) =
        (U ∩ ball c R) ∩ ball T.p₀ (lam * r_flat / 4) := by
      ext x
      constructor
      · intro hx
        exact ⟨⟨hx.1, F.B_img_subset_domBall (F.closure_subBall_subset_B_img (subset_closure hx.2))⟩,
          hx.2⟩
      · intro hx; exact ⟨hx.1.1, hx.2⟩
    rw [hEq]
    exact (isOpen_boundaryChart_domain χ).inter isOpen_ball
  let J_res := J_inv.restrict hDomOpen inter_subset_right
  have hLip : LipJetBound J_res β B_inv B_inv :=
    lipJetBound_restrict hDomOpen inter_subset_right
      (lipJetBound_of_convex (convex_ball T.p₀ (lam * r_flat / 4)) J_inv hJinvB)
  have hResL : LittleTop J_res β :=
    littleTop_restrict J_inv (littleTop_congr J_inv' J_inv (fun _ _ => rfl) hJinvL)
      hDomOpen inter_subset_right
  have hContInv : ContinuousOn F.psi_inv (closure (U ∩ ball T.p₀ (lam * r_flat / 4))) :=
    F.continuousOn_psi_inv.mono ((closure_mono inter_subset_right).trans F.closure_subBall_subset_B_img)
  have hCompL := littleData_comp_lip (k + 1) (convex_flatQ (r_flat / 2))
    (closedPatchJetsCast (Nat.max_eq_right (Nat.succ_pos k)).symm J_res)
    F.beta_nonneg F.beta_lt_one hBinv0 hBinv0 hContInv F.psi_inv_maps_half
    (lipJetBound_cast (Nat.max_eq_right (Nat.succ_pos k)).symm hLip)
    (littleTop_cast (Nat.max_eq_right (Nat.succ_pos k)).symm hResL) hurB hurL
  exact littleData_congr (fun _ _ => rfl)
    (littleData_compCLM T.e_rot.symm.toContinuousLinearMap hCompL)

lemma holderData_pushPres_half (k : ℕ) (β B_inv : ℝ)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hBinv0 : 0 ≤ B_inv) :
    ∃ C ≥ 0, ∀ {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {K : ℝ}
      {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
      {lam r_flat : ℝ} (F : ScaledFlattening T k lam r_flat),
      lam⁻¹ * (lam * r_flat + 4 + 4 * T.K_tan) ≤ B_inv →
      ∀ {pr : Cartesian → ℝ} {Bp : ℝ}, 0 ≤ Bp →
      HolderData (flatQ (r_flat / 2)) pr k β Bp →
      HolderData (U ∩ ball T.p₀ (lam * r_flat / 4)) (F.pushPres pr) k β (C * lam⁻¹ * Bp) := by
  obtain ⟨C, hC0, hComp⟩ := holderData_comp_lip (E := Cartesian) (V := Cartesian) k β B_inv
    (3 * B_inv + B_inv) hβ₀ hβ₁ hBinv0 (by linarith)
  refine ⟨C, hC0, ?_⟩
  intro U c R j K χ w₀ T lam r_flat F hBLe pr Bp hBp0 hpr
  obtain ⟨J_inv, hJinvB⟩ := holderData_mono (F.holderData_psi_inv_uniform).1 hBLe
  have hDomOpen : IsOpen (U ∩ ball T.p₀ (lam * r_flat / 4)) := by
    have hEq : U ∩ ball T.p₀ (lam * r_flat / 4) =
        (U ∩ ball c R) ∩ ball T.p₀ (lam * r_flat / 4) := by
      ext x
      constructor
      · intro hx
        exact ⟨⟨hx.1, F.B_img_subset_domBall (F.closure_subBall_subset_B_img (subset_closure hx.2))⟩,
          hx.2⟩
      · intro hx; exact ⟨hx.1.1, hx.2⟩
    rw [hEq]
    exact (isOpen_boundaryChart_domain χ).inter isOpen_ball
  let J_res0 := J_inv.restrict hDomOpen inter_subset_right
  let J_res := closedPatchJetsOfLe J_res0
    (Nat.max_le.mpr ⟨Nat.succ_le_succ (Nat.zero_le k), Nat.le_succ k⟩ : max 1 k ≤ k + 1)
  have hLip0 : LipJetBound J_res0 β B_inv B_inv :=
    lipJetBound_restrict hDomOpen inter_subset_right
      (lipJetBound_of_convex (convex_ball T.p₀ (lam * r_flat / 4)) J_inv hJinvB)
  have hLip : LipJetBound J_res β B_inv (3 * B_inv + B_inv) :=
    lipJetBound_ofLe J_res0 hβ₀ hβ₁ hLip0
      (Nat.max_le.mpr ⟨Nat.succ_le_succ (Nat.zero_le k), Nat.le_succ k⟩ : max 1 k ≤ k + 1)
  have hContInv : ContinuousOn F.psi_inv (closure (U ∩ ball T.p₀ (lam * r_flat / 4))) :=
    F.continuousOn_psi_inv.mono ((closure_mono inter_subset_right).trans F.closure_subBall_subset_B_img)
  have hCompU := hComp (convex_flatQ (r_flat / 2)) J_res hContInv F.psi_inv_maps_half hLip hpr
  let scalInv : ℝ →L[ℝ] ℝ := lam⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hScalNorm : ‖scalInv‖ ≤ lam⁻¹ := ContinuousLinearMap.opNorm_le_bound _
    (inv_nonneg.mpr F.lam_pos.le) fun r => by
      rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr F.lam_pos).le]
  have hC := holderData_compCLM scalInv hCompU
  have hBd : ‖scalInv‖ * (C * Bp) ≤ C * lam⁻¹ * Bp := by
    calc
      ‖scalInv‖ * (C * Bp) ≤ lam⁻¹ * (C * Bp) :=
          mul_le_mul_of_nonneg_right hScalNorm (mul_nonneg hC0 hBp0)
      _ = C * lam⁻¹ * Bp := by ring
  exact holderData_congr (fun _ _ => rfl) (holderData_mono hC hBd)

lemma littleData_pushPres_half {U : Set Cartesian} {c : Cartesian} {R : ℝ}
    {j : ℕ} {β K : ℝ} {χ : BoundaryChart U c R j β K} {w₀ : Transverse}
    {T : TangentGraph χ w₀} {k : ℕ} {lam r_flat : ℝ}
    (F : ScaledFlattening T k lam r_flat) {pr : Cartesian → ℝ} {Bp : ℝ}
    (hprB : HolderData (flatQ (r_flat / 2)) pr k β Bp)
    (hprL : LittleData (flatQ (r_flat / 2)) pr k β)
    (hLχ : LittleTop χ.jets β) :
    LittleData (U ∩ ball T.p₀ (lam * r_flat / 4)) (F.pushPres pr) k β := by
  let B_inv : ℝ := lam⁻¹ * (lam * r_flat + 4 + 4 * T.K_tan)
  have hBinv0 : 0 ≤ B_inv :=
    mul_nonneg (inv_nonneg.mpr F.lam_pos.le)
      (add_nonneg (add_nonneg (mul_nonneg F.lam_pos.le F.r_flat_pos.le) (by norm_num))
        (mul_nonneg (by norm_num) T.K_tan_nonneg))
  obtain ⟨J_inv, hJinvB⟩ := (F.holderData_psi_inv_uniform).1
  obtain ⟨J_inv', hJinvL⟩ := (F.holderData_psi_inv_uniform).2 hLχ
  have hDomOpen : IsOpen (U ∩ ball T.p₀ (lam * r_flat / 4)) := by
    have hEq : U ∩ ball T.p₀ (lam * r_flat / 4) =
        (U ∩ ball c R) ∩ ball T.p₀ (lam * r_flat / 4) := by
      ext x
      constructor
      · intro hx
        exact ⟨⟨hx.1, F.B_img_subset_domBall (F.closure_subBall_subset_B_img (subset_closure hx.2))⟩,
          hx.2⟩
      · intro hx; exact ⟨hx.1.1, hx.2⟩
    rw [hEq]
    exact (isOpen_boundaryChart_domain χ).inter isOpen_ball
  let J_res0 := J_inv.restrict hDomOpen inter_subset_right
  let J_res := closedPatchJetsOfLe J_res0
    (Nat.max_le.mpr ⟨Nat.succ_le_succ (Nat.zero_le k), Nat.le_succ k⟩ : max 1 k ≤ k + 1)
  have hLip0 : LipJetBound J_res0 β B_inv B_inv :=
    lipJetBound_restrict hDomOpen inter_subset_right
      (lipJetBound_of_convex (convex_ball T.p₀ (lam * r_flat / 4)) J_inv hJinvB)
  have hLip : LipJetBound J_res β B_inv (3 * B_inv + B_inv) :=
    lipJetBound_ofLe J_res0 F.beta_nonneg F.beta_lt_one.le hLip0
      (Nat.max_le.mpr ⟨Nat.succ_le_succ (Nat.zero_le k), Nat.le_succ k⟩ : max 1 k ≤ k + 1)
  have hResL0 : LittleTop J_res0 β :=
    littleTop_restrict J_inv (littleTop_congr J_inv' J_inv (fun _ _ => rfl) hJinvL)
      hDomOpen inter_subset_right
  have hResL : LittleTop J_res β :=
    littleTop_of_le_lip J_res0 F.beta_nonneg F.beta_lt_one hLip0 hResL0
      (Nat.max_le.mpr ⟨Nat.succ_le_succ (Nat.zero_le k), Nat.le_succ k⟩ : max 1 k ≤ k + 1)
  have hContInv : ContinuousOn F.psi_inv (closure (U ∩ ball T.p₀ (lam * r_flat / 4))) :=
    F.continuousOn_psi_inv.mono ((closure_mono inter_subset_right).trans F.closure_subBall_subset_B_img)
  have hCompL := littleData_comp_lip k (convex_flatQ (r_flat / 2)) J_res
    F.beta_nonneg F.beta_lt_one hBinv0
    (add_nonneg (mul_nonneg (by norm_num) hBinv0) hBinv0 : 0 ≤ 3 * B_inv + B_inv)
    hContInv F.psi_inv_maps_half hLip hResL hprB hprL
  let scalInv : ℝ →L[ℝ] ℝ := lam⁻¹ • ContinuousLinearMap.id ℝ ℝ
  exact littleData_congr (fun _ _ => rfl) (littleData_compCLM scalInv hCompL)

lemma ae_eq_pushVel_of_ae_eq (F : ScaledFlattening T k lam r_flat)
    {ur u : Cartesian → Cartesian}
    (hAe : ur =ᵐ[volume.restrict (flatQ (r_flat / 2))] F.flatVel u) :
    F.pushVel ur =ᵐ[volume.restrict (U ∩ ball T.p₀ (lam * r_flat / 4))] u := by
  classical
  let inv_ext : Cartesian → Cartesian := fun x =>
    if x ∈ ball T.p₀ (lam * r_flat / 4) then F.psi_inv x else 0
  have hQMP := F.quasiMeasurePreserving_psi_inv_half 0
  have hEv := hQMP.ae hAe
  have hDomOpen : IsOpen (U ∩ ball T.p₀ (lam * r_flat / 4)) := by
    have hEq : U ∩ ball T.p₀ (lam * r_flat / 4) =
        (U ∩ ball c R) ∩ ball T.p₀ (lam * r_flat / 4) := by
      ext x
      constructor
      · intro hx
        exact ⟨⟨hx.1, F.B_img_subset_domBall (F.closure_subBall_subset_B_img (subset_closure hx.2))⟩,
          hx.2⟩
      · intro hx; exact ⟨hx.1.1, hx.2⟩
    rw [hEq]
    exact (isOpen_boundaryChart_domain χ).inter isOpen_ball
  filter_upwards [hEv, ae_restrict_mem hDomOpen.measurableSet] with x hxAe hxMem
  have hExt : (if x ∈ ball T.p₀ (lam * r_flat / 4) then F.psi_inv x else 0) = F.psi_inv x := by
    split_ifs with h
    · rfl
    · exact (h hxMem.2).elim
  rw [hExt] at hxAe
  dsimp only [pushVel, flatVel] at hxAe ⊢
  rw [F.psi_comp_inv] at hxAe
  rw [hxAe, T.e_rot.symm_apply_apply]

lemma ae_eq_pushPres_of_ae_eq (F : ScaledFlattening T k lam r_flat)
    {pr p : Cartesian → ℝ}
    (hAe : pr =ᵐ[volume.restrict (flatQ (r_flat / 2))] F.flatPres p) :
    F.pushPres pr =ᵐ[volume.restrict (U ∩ ball T.p₀ (lam * r_flat / 4))] p := by
  classical
  let inv_ext : Cartesian → Cartesian := fun x =>
    if x ∈ ball T.p₀ (lam * r_flat / 4) then F.psi_inv x else 0
  have hQMP := F.quasiMeasurePreserving_psi_inv_half 0
  have hEv := hQMP.ae hAe
  have hDomOpen : IsOpen (U ∩ ball T.p₀ (lam * r_flat / 4)) := by
    have hEq : U ∩ ball T.p₀ (lam * r_flat / 4) =
        (U ∩ ball c R) ∩ ball T.p₀ (lam * r_flat / 4) := by
      ext x
      constructor
      · intro hx
        exact ⟨⟨hx.1, F.B_img_subset_domBall (F.closure_subBall_subset_B_img (subset_closure hx.2))⟩,
          hx.2⟩
      · intro hx; exact ⟨hx.1.1, hx.2⟩
    rw [hEq]
    exact (isOpen_boundaryChart_domain χ).inter isOpen_ball
  filter_upwards [hEv, ae_restrict_mem hDomOpen.measurableSet] with x hxAe hxMem
  have hExt : (if x ∈ ball T.p₀ (lam * r_flat / 4) then F.psi_inv x else 0) = F.psi_inv x := by
    split_ifs with h
    · rfl
    · exact (h hxMem.2).elim
  rw [hExt] at hxAe
  dsimp only [pushPres, flatPres] at hxAe ⊢
  rw [F.psi_comp_inv] at hxAe
  rw [hxAe, ← mul_assoc, inv_mul_cancel₀ F.lam_pos.ne', one_mul]

end PullbackAndPushforward

/-! ### Section 6C: Weak form transformation (`WeakDerivative`, divergence, wall pairing, Stokes) -/

section WeakFormFlattening

variable {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
variable {χ : BoundaryChart U c R j β K} {w₀ : Transverse} {T : TangentGraph χ w₀}
variable {k : ℕ} {lam r_flat : ℝ}

private lemma memLp_two_of_holderData {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E] {μ : Measure E}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {V : Set E} (hV_fin : μ V < ⊤) {g : E → W} {m : ℕ} {β' B : ℝ}
    (hg : HolderData V g m β' B) : MemLp g 2 (μ.restrict V) := by
  obtain ⟨J, hJB⟩ := hg
  have hCont : ContinuousOn g V :=
    ((closedPatchJets_value_continuousOn J).mono subset_closure).congr fun x hx =>
      (J.value_eq hx).symm
  have hMeas : AEStronglyMeasurable g (μ.restrict V) :=
    hCont.aestronglyMeasurable J.isOpen.measurableSet
  refine ⟨hMeas, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  have hLInt : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂(μ.restrict V) ≤ ENNReal.ofReal B ^ (2 : ℝ) * μ V := by
    calc
      ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂(μ.restrict V)
          ≤ ∫⁻ _ : E, ENNReal.ofReal B ^ (2 : ℝ) ∂(μ.restrict V) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem J.isOpen.measurableSet] with x hx
            have hNorm : ‖g x‖ ≤ B := norm_le_of_holderData ⟨J, hJB⟩ hx
            rw [← ofReal_norm]
            exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hNorm) (by norm_num)
      _ = ENNReal.ofReal B ^ (2 : ℝ) * μ V := by
            rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact (ENNReal.rpow_le_rpow hLInt (by norm_num)).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
        hV_fin.ne))

private lemma integrableOn_of_aestronglyMeasurable_bound {E W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {μ : Measure E} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {V : Set E} (hV_fin : μ V < ⊤) {g : E → W} {M : ℝ}
    (hMeas : AEStronglyMeasurable g (μ.restrict V))
    (hBd : ∀ᵐ x ∂μ.restrict V, ‖g x‖ ≤ M) :
    IntegrableOn g V μ := by
  refine ⟨hMeas, ?_⟩
  change ∫⁻ x, ‖g x‖ₑ ∂(μ.restrict V) < ⊤
  have hLe : ∫⁻ x, ‖g x‖ₑ ∂(μ.restrict V) ≤ ENNReal.ofReal (max M 0) * μ V := by
    calc
      ∫⁻ x, ‖g x‖ₑ ∂(μ.restrict V)
          ≤ ∫⁻ _ : E, ENNReal.ofReal (max M 0) ∂(μ.restrict V) := by
            refine lintegral_mono_ae (hBd.mono fun x hx => ?_)
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hx.trans (le_max_left _ _))
      _ = ENNReal.ofReal (max M 0) * μ V := by
            rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact hLe.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV_fin)

private lemma integrable_of_memLp_two_finite {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Q : Set Cartesian} (hQ_fin : volume Q < ⊤) {g : Cartesian → W}
    (hg : MemLp g 2 (volume.restrict Q)) :
    Integrable g (volume.restrict Q) := by
  have hOne : MemLp (fun _ : Cartesian => (1 : ℝ)) 2 (volume.restrict Q) := by
    refine ⟨aestronglyMeasurable_const, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, enorm_one, ENNReal.one_rpow, lintegral_const,
      one_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hQ_fin.ne
  have hNormInt : Integrable (fun x => ‖g x‖) (volume.restrict Q) :=
    (MemLp.integrable_mul hOne hg.norm).congr (Eventually.of_forall fun _ => one_mul _)
  exact hNormInt.mono' hg.aestronglyMeasurable (Eventually.of_forall fun _ => le_rfl)

private lemma integrableOn_forceBound_compact
    {f : Cartesian → Cartesian} {Bf : ℝ} (hf : ForceBound (U ∩ ball c R) β f Bf k) :
    ∀ K_sub : Set Cartesian, IsCompact K_sub → K_sub ⊆ ball c R →
      IntegrableOn f (U ∩ ball c R ∩ K_sub) volume := by
  intro K_sub _hK _hKT
  have hFin : volume (U ∩ ball c R ∩ K_sub) < ⊤ :=
    (measure_mono (inter_subset_left.trans inter_subset_right)).trans_lt measure_ball_lt_top
  cases k with
  | zero =>
    rcases hf with ⟨_hfNonneg, hfMeas, hfBd⟩
    have hfMeasSub : AEStronglyMeasurable f (volume.restrict (U ∩ ball c R ∩ K_sub)) :=
      hfMeas.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
    have hfBdSub : ∀ᵐ x ∂volume.restrict (U ∩ ball c R ∩ K_sub), ‖f x‖ ≤ Bf :=
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hfBd
    exact integrableOn_of_aestronglyMeasurable_bound hFin hfMeasSub hfBdSub
  | succ n =>
    change HolderData (U ∩ ball c R) f n β Bf at hf
    have hfMem := memLp_two_of_holderData (μ := volume)
      ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top) hf
    have hfMeasSub : AEStronglyMeasurable f (volume.restrict (U ∩ ball c R ∩ K_sub)) :=
      hfMem.aestronglyMeasurable.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
    obtain ⟨Jf, hJfB⟩ := hf
    exact integrableOn_of_aestronglyMeasurable_bound hFin hfMeasSub
      (by
        filter_upwards [ae_mono (Measure.restrict_mono inter_subset_left le_rfl)
          (ae_restrict_mem Jf.isOpen.measurableSet)] with x hx
        exact norm_le_of_holderData ⟨Jf, hJfB⟩ hx)

private lemma traction_integrable_of_holderData (hj1 : 1 ≤ j)
    (χ : BoundaryChart U c R j β K) {b : Cartesian → Cartesian} {Bb : ℝ}
    (hb : HolderData χ.wallPatch (b ∘ χ.graphPoint) k β Bb) :
    AEStronglyMeasurable (b ∘ χ.graphPoint) (volume.restrict χ.wallPatch) ∧
      IntegrableOn (fun w => ‖b (χ.graphPoint w)‖ * χ.areaDensity w) χ.wallPatch volume := by
  have hContG : ContinuousOn χ.graphPoint (ball (0 : Transverse) R) := by
    have hContFlat : ContinuousOn (fun w : Transverse => toFlatPlane w (χ.a w))
        (ball (0 : Transverse) R) :=
      (toFlatPlaneCLM.continuous.comp_continuousOn
        (continuousOn_id.prodMk χ.jets.contDiffOn.continuousOn)).congr
        (fun _ _ => by simp only [Function.comp_apply, id_eq, toFlatPlaneCLM_apply])
    exact continuousOn_const.add (χ.e.symm.continuous.comp_continuousOn hContFlat)
  have hWallOpen : IsOpen χ.wallPatch := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    exact Filter.inter_mem (isOpen_ball.mem_nhds hw.1)
      ((hContG.continuousAt (isOpen_ball.mem_nhds hw.1)).preimage_mem_nhds
        (isOpen_ball.mem_nhds hw.2))
  have hWallMeas : MeasurableSet χ.wallPatch := hWallOpen.measurableSet
  have hWallSub : χ.wallPatch ⊆ ball (0 : Transverse) R := fun _ hw => hw.1
  have hContDa : ContinuousOn (fun w : Transverse => fderiv ℝ χ.a w) (ball (0 : Transverse) R) := by
    have hC1 : ContDiffOn ℝ 1 χ.a (ball (0 : Transverse) R) :=
      χ.jets.contDiffOn.of_le (by exact_mod_cast hj1)
    exact (hC1.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn le_rfl).congr
      (fun w hw => (fderivWithin_of_isOpen isOpen_ball hw).symm)
  have hContDens : ContinuousOn χ.areaDensity (ball (0 : Transverse) R) :=
    ContinuousOn.sqrt (continuousOn_const.add ((hContDa.norm).pow 2))
  obtain ⟨Jb, hJbB⟩ := hb
  have hContB : ContinuousOn (b ∘ χ.graphPoint) χ.wallPatch :=
    ((closedPatchJets_value_continuousOn Jb).mono subset_closure).congr fun w hw =>
      (Jb.value_eq hw).symm
  have hbMeas : AEStronglyMeasurable (b ∘ χ.graphPoint) (volume.restrict χ.wallPatch) :=
    hContB.aestronglyMeasurable hWallMeas
  have hProdMeas : AEStronglyMeasurable (fun w => ‖b (χ.graphPoint w)‖ * χ.areaDensity w)
      (volume.restrict χ.wallPatch) :=
    hbMeas.norm.mul ((hContDens.mono hWallSub).aestronglyMeasurable hWallMeas)
  have hWallFin : volume χ.wallPatch < ⊤ :=
    (measure_mono hWallSub).trans_lt measure_ball_lt_top
  have hProdBd : ∀ᵐ w ∂volume.restrict χ.wallPatch,
      ‖‖b (χ.graphPoint w)‖ * χ.areaDensity w‖ ≤ max Bb 0 * Real.sqrt (1 + K ^ 2) := by
    filter_upwards [ae_restrict_mem hWallMeas] with w hw
    have hbNorm : ‖b (χ.graphPoint w)‖ ≤ max Bb 0 := by
      have h1 : ‖(b ∘ χ.graphPoint) w‖ ≤ Bb := norm_le_of_holderData ⟨Jb, hJbB⟩ hw
      exact h1.trans (le_max_left _ _)
    have hGradBd : ‖fderiv ℝ χ.a w‖ ≤ K := by
      have hK_df := norm_fderiv_le_of_holderBudget hj1 χ.jets χ.budget hw.1
      exact hK_df
    have hDensNN : 0 ≤ χ.areaDensity w := Real.sqrt_nonneg _
    have hDensBd : χ.areaDensity w ≤ Real.sqrt (1 + K ^ 2) := by
      unfold BoundaryChart.areaDensity
      refine Real.sqrt_le_sqrt (add_le_add le_rfl ?_)
      exact sq_le_sq' (by linarith [norm_nonneg (fderiv ℝ χ.a w), holderBudget_nonneg χ.budget]) hGradBd
    rw [Real.norm_eq_abs, abs_mul, abs_norm, abs_of_nonneg hDensNN]
    exact mul_le_mul hbNorm hDensBd hDensNN (le_max_right _ _)
  exact ⟨hbMeas, integrableOn_of_aestronglyMeasurable_bound hWallFin hProdMeas hProdBd⟩

private lemma setIntegral_eq_of_subset_of_zero_outside {E W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {μ : Measure E}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B) (hSub : A ⊆ B)
    {g : E → W} (hZero : ∀ x ∉ A, g x = 0) :
    (∫ x in B, g x ∂μ) = ∫ x in A, g x ∂μ := by
  rw [← MeasureTheory.integral_indicator hB, ← MeasureTheory.integral_indicator hA]
  refine congrArg (fun (f : E → W) => ∫ x, f x ∂μ) (funext fun x => ?_)
  by_cases hxA : x ∈ A
  · simp [hxA, hSub hxA]
  · simp [hxA, hZero x hxA]

open Classical in
private noncomputable def extFromBImg {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : ScaledFlattening T k lam r_flat) (m : Cartesian → ℝ) (φ : Cartesian → W)
    (x : Cartesian) : W :=
  if x ∈ F.B_img then m x • φ (F.psi_inv x) else 0

private lemma extFromBImg_tsupport_subset {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : ScaledFlattening T k lam r_flat) (m : Cartesian → ℝ) {φ : Cartesian → W}
    (hφc : HasCompactSupport φ) (hSupp : tsupport φ ⊆ ball (0 : Cartesian) r_flat) :
    HasCompactSupport (F.extFromBImg m φ) ∧
      tsupport (F.extFromBImg m φ) ⊆ F.psi '' tsupport φ := by
  let K_img : Set Cartesian := F.psi '' tsupport φ
  have hK_comp : IsCompact K_img :=
    hφc.isCompact.image_of_continuousOn (F.continuousOn_psi.mono hSupp)
  have hSub : Function.support (F.extFromBImg m φ) ⊆ K_img := by
    intro x hx
    rw [Function.mem_support] at hx
    by_cases hxB : x ∈ F.B_img
    · have hNe : φ (F.psi_inv x) ≠ 0 := by
        intro hZero
        apply hx
        simp only [extFromBImg, hxB, ↓reduceIte, hZero, smul_zero]
      exact ⟨F.psi_inv x, subset_closure (Function.mem_support.mpr hNe), F.psi_comp_inv x⟩
    · exfalso
      apply hx
      simp only [extFromBImg, hxB, ↓reduceIte]
  exact ⟨HasCompactSupport.of_support_subset_isCompact hK_comp hSub,
    closure_minimal hSub hK_comp.isClosed⟩

private lemma extFromBImg_tsupport_subset_BImg {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : ScaledFlattening T k lam r_flat) (m : Cartesian → ℝ) {φ : Cartesian → W}
    (hφc : HasCompactSupport φ) (hSupp : tsupport φ ⊆ ball (0 : Cartesian) r_flat) :
    tsupport (F.extFromBImg m φ) ⊆ F.B_img := by
  refine (F.extFromBImg_tsupport_subset m hφc hSupp).2.trans ?_
  rw [F.B_img_eq_image]
  exact image_mono hSupp

private lemma extFromBImg_tsupport_subset_QImg {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : ScaledFlattening T k lam r_flat) (m : Cartesian → ℝ) {φ : Cartesian → W}
    (hφc : HasCompactSupport φ) (hSuppQ : tsupport φ ⊆ flatQ r_flat) :
    tsupport (F.extFromBImg m φ) ⊆ F.Q_img := by
  refine (F.extFromBImg_tsupport_subset m hφc (hSuppQ.trans inter_subset_right)).2.trans ?_
  rw [F.Q_img_eq_image]
  exact image_mono hSuppQ

private lemma extFromBImg_contDiff {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : ScaledFlattening T k lam r_flat) {m : Cartesian → ℝ} {φ : Cartesian → W}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hSupp : tsupport φ ⊆ ball (0 : Cartesian) r_flat)
    (hm : ContDiffOn ℝ 1 m F.B_img) :
    ContDiff ℝ 1 (F.extFromBImg m φ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ F.B_img
  · have hCD : ContDiffOn ℝ 1 (fun z => m z • φ (F.psi_inv z)) F.B_img :=
      hm.smul ((hφ.contDiffOn).comp F.contDiffOn_psi_inv_one (fun _ _ => mem_univ _))
    have hEq : F.extFromBImg m φ =ᶠ[𝓝 x] fun z => m z • φ (F.psi_inv z) := by
      refine Filter.Eventually.mono (F.isOpen_B_img.mem_nhds hx) fun z hz => ?_
      change z ∈ F.B_img at hz
      simp only [extFromBImg, hz, ↓reduceIte]
    exact (hCD.contDiffAt (F.isOpen_B_img.mem_nhds hx)).congr_of_eventuallyEq hEq
  · have hNotT : x ∉ tsupport (F.extFromBImg m φ) := fun hMem =>
      hx (F.extFromBImg_tsupport_subset_BImg m hφc hSupp hMem)
    have hOpenC : IsOpen (tsupport (F.extFromBImg m φ))ᶜ :=
      (isClosed_tsupport (f := F.extFromBImg m φ)).isOpen_compl
    have hEq : F.extFromBImg m φ =ᶠ[𝓝 x] fun _ => (0 : W) := by
      refine Filter.Eventually.mono (hOpenC.mem_nhds hNotT) fun z hz => ?_
      exact image_eq_zero_of_notMem_tsupport hz
    exact contDiffAt_const.congr_of_eventuallyEq hEq

private lemma extFromBImg_psi_eq {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : ScaledFlattening T k lam r_flat) (m : Cartesian → ℝ) (φ : Cartesian → W)
    {y : Cartesian} (hy : y ∈ ball (0 : Cartesian) r_flat) :
    F.extFromBImg m φ (F.psi y) = m (F.psi y) • φ y := by
  have hMem : F.psi y ∈ F.B_img := by
    rw [F.B_img_eq_image]
    exact ⟨y, hy, rfl⟩
  simp only [extFromBImg, hMem, ↓reduceIte, F.psi_inv_comp]

private lemma fderiv_extFromBImg_one {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : ScaledFlattening T k lam r_flat) {φ : Cartesian → W}
    (hφ : ContDiff ℝ 1 φ) {y : Cartesian} (hy : y ∈ ball (0 : Cartesian) r_flat) :
    fderiv ℝ (F.extFromBImg (fun _ => 1) φ) (F.psi y) =
      (fderiv ℝ φ y).comp ((lam⁻¹ • F.J y).comp T.e_rot.toContinuousLinearMap) := by
  have hMem : F.psi y ∈ F.B_img := by
    rw [F.B_img_eq_image]
    exact ⟨y, hy, rfl⟩
  have hEq : F.extFromBImg (fun _ => 1) φ =ᶠ[𝓝 (F.psi y)] fun z => φ (F.psi_inv z) := by
    refine Filter.Eventually.mono (F.isOpen_B_img.mem_nhds hMem) fun z hz => ?_
    change z ∈ F.B_img at hz
    simp only [extFromBImg, hz, ↓reduceIte, one_smul]
  rw [hEq.fderiv_eq]
  have hDphi : HasFDerivAt φ (fderiv ℝ φ (F.psi_inv (F.psi y))) (F.psi_inv (F.psi y)) :=
    (hφ.differentiable (by norm_num) (F.psi_inv (F.psi y))).hasFDerivAt
  have hDinv := F.psi_inv_hasFDerivAt (F.psi y) hMem
  have hComp := hDphi.comp (F.psi y) hDinv
  rw [F.psi_inv_comp y] at hComp
  exact hComp.fderiv

private lemma fderiv_extFromBImg_one_apply (F : ScaledFlattening T k lam r_flat)
    {φ : Cartesian → ℝ} (hφ : ContDiff ℝ 1 φ)
    {y : Cartesian} (hy : y ∈ ball (0 : Cartesian) r_flat) (v : Cartesian) :
    fderiv ℝ (F.extFromBImg (fun _ => 1) φ) (F.psi y) (T.e_rot.symm (F.M_fwd y v)) =
      lam⁻¹ * fderiv ℝ φ y v := by
  rw [F.fderiv_extFromBImg_one hφ hy, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, smul_apply]
  change (fderiv ℝ φ y) (lam⁻¹ • (F.J y (T.e_rot (T.e_rot.symm (F.M_fwd y v))))) =
    lam⁻¹ * fderiv ℝ φ y v
  rw [T.e_rot.apply_symm_apply, map_smul, smul_eq_mul]
  have hJM : F.J y (F.M_fwd y v) = v := by
    change ((F.J y).comp (F.M_fwd y)) v = v
    rw [F.J_comp_M_fwd y, ContinuousLinearMap.id_apply]
  rw [hJM]

private def alphaDir (T : TangentGraph χ w₀) (e : Cartesian) (x : Cartesian) : ℝ :=
  (fderiv ℝ T.a_tan (horizontal (T.e_rot (x - T.p₀)))) (horizontal e)

private lemma alphaDir_contDiffOn (F : ScaledFlattening T k lam r_flat) (e : Cartesian) :
    ContDiffOn ℝ 1 (alphaDir T e) F.B_img := by
  have hj2 : 2 ≤ j := le_trans (le_max_left 2 (k + 1)) F.order_le
  have hA2 : ContDiffOn ℝ (2 : ℕ) T.a_tan (ball (0 : Transverse) T.r_tan) :=
    T.jets.contDiffOn.of_le (by exact_mod_cast hj2)
  have hDf : ContDiffOn ℝ 1 (fderiv ℝ T.a_tan) (ball (0 : Transverse) T.r_tan) := by
    have hFw : ContDiffOn ℝ 1 (fderivWithin ℝ T.a_tan (ball (0 : Transverse) T.r_tan))
        (ball (0 : Transverse) T.r_tan) :=
      hA2.fderivWithin isOpen_ball.uniqueDiffOn (by norm_num)
    exact hFw.congr fun w hw => (fderivWithin_of_isOpen isOpen_ball hw).symm
  let L₂ : Cartesian → Transverse := fun x =>
    horizontalCLM (T.e_rot.toContinuousLinearMap (x - T.p₀))
  have hL₂ : ContDiff ℝ ∞ L₂ :=
    horizontalCLM.contDiff.comp
      (T.e_rot.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const))
  have hComp : ContDiffOn ℝ 1 (fun x => fderiv ℝ T.a_tan (L₂ x)) F.B_img :=
    hDf.comp (hL₂.of_le (by simp)).contDiffOn fun x hx => by
      dsimp only [L₂]
      rw [horizontalCLM_apply]
      exact F.horizontal_rot_sub_mem_tanBall hx
  have hApp : ContDiffOn ℝ 1 (fun x => (fderiv ℝ T.a_tan (L₂ x)) (horizontal e)) F.B_img :=
    (ContinuousLinearMap.apply ℝ ℝ (horizontal e)).contDiff.comp_contDiffOn hComp
  refine hApp.congr fun x _ => ?_
  dsimp only [alphaDir, L₂]
  rw [horizontalCLM_apply]
  rfl

private lemma alphaDir_add_vert (T : TangentGraph χ w₀) (e x : Cartesian) (t : ℝ) :
    alphaDir T e (x + t • T.e_rot.symm (basis3 2)) = alphaDir T e x := by
  dsimp only [alphaDir]
  have hEq : x + t • T.e_rot.symm (basis3 2) - T.p₀ =
      (x - T.p₀) + t • T.e_rot.symm (basis3 2) := by abel
  rw [hEq, map_add, map_smul, T.e_rot.apply_symm_apply,
    ← horizontalCLM_apply, ← horizontalCLM_apply (T.e_rot (x - T.p₀)),
    map_add horizontalCLM, map_smul horizontalCLM,
    show horizontalCLM (basis3 2) = 0 from (horizontalCLM_apply (basis3 2)).trans horizontal_basis3_two,
    smul_zero, add_zero, horizontalCLM_apply]

private lemma alphaDir_psi (F : ScaledFlattening T k lam r_flat) (e y : Cartesian) :
    alphaDir T e (F.psi y) = (fderiv ℝ T.a_tan (lam • horizontal y)) (horizontal e) := by
  dsimp only [alphaDir]
  rw [F.psi_def, add_sub_cancel_left, T.e_rot.apply_symm_apply, F.theta_def,
    ← horizontalCLM_apply, ← horizontalCLM_apply y, map_smul horizontalCLM,
    map_add horizontalCLM, map_smul horizontalCLM,
    show horizontalCLM (basis3 2) = 0 from (horizontalCLM_apply (basis3 2)).trans horizontal_basis3_two,
    smul_zero, add_zero, horizontalCLM_apply]

private lemma fderiv_extFromBImg_alpha_vert (F : ScaledFlattening T k lam r_flat) (e : Cartesian)
    {φ : Cartesian → ℝ} (hφ : ContDiff ℝ 1 φ) {y : Cartesian} (hy : y ∈ ball (0 : Cartesian) r_flat) :
    fderiv ℝ (F.extFromBImg (alphaDir T e) φ) (F.psi y) (T.e_rot.symm (basis3 2)) =
      alphaDir T e (F.psi y) *
        fderiv ℝ (F.extFromBImg (fun _ => 1) φ) (F.psi y) (T.e_rot.symm (basis3 2)) := by
  have hMem : F.psi y ∈ F.B_img := by
    rw [F.B_img_eq_image]
    exact ⟨y, hy, rfl⟩
  let g := F.extFromBImg (fun _ => 1) φ
  have hEq : F.extFromBImg (alphaDir T e) φ =ᶠ[𝓝 (F.psi y)] fun z => alphaDir T e z * g z := by
    refine Filter.Eventually.mono (F.isOpen_B_img.mem_nhds hMem) fun z hz => ?_
    change z ∈ F.B_img at hz
    simp only [extFromBImg, g, hz, ↓reduceIte, smul_eq_mul, one_mul]
  have hAlphaDiff : DifferentiableAt ℝ (alphaDir T e) (F.psi y) :=
    ((F.alphaDir_contDiffOn e).contDiffAt (F.isOpen_B_img.mem_nhds hMem)).differentiableAt
      (by norm_num)
  have hGDiff : DifferentiableAt ℝ g (F.psi y) := by
    have hEqG : g =ᶠ[𝓝 (F.psi y)] fun z => φ (F.psi_inv z) :=
      Filter.Eventually.mono (F.isOpen_B_img.mem_nhds hMem) fun z hz => by
        change z ∈ F.B_img at hz
        simp only [g, extFromBImg, hz, ↓reduceIte, one_smul]
    exact hEqG.differentiableAt_iff.mpr
      ((hφ.differentiable (by norm_num) (F.psi_inv (F.psi y))).comp (F.psi y)
        (F.psi_inv_hasFDerivAt (F.psi y) hMem).differentiableAt)
  have hMul : fderiv ℝ (F.extFromBImg (alphaDir T e) φ) (F.psi y) =
      alphaDir T e (F.psi y) • fderiv ℝ g (F.psi y) +
        g (F.psi y) • fderiv ℝ (alphaDir T e) (F.psi y) := by
    rw [hEq.fderiv_eq]
    exact (hAlphaDiff.hasFDerivAt.mul hGDiff.hasFDerivAt).fderiv
  have hAlphaVertZero : fderiv ℝ (alphaDir T e) (F.psi y) (T.e_rot.symm (basis3 2)) = 0 := by
    let path : ℝ → Cartesian := fun t => F.psi y + t • T.e_rot.symm (basis3 2)
    have hPath : HasDerivAt path (T.e_rot.symm (basis3 2)) 0 := by
      simpa [path] using ((hasDerivAt_id (0 : ℝ)).smul_const (T.e_rot.symm (basis3 2))).const_add
        (F.psi y)
    have hComp : HasDerivAt (fun t => alphaDir T e (path t))
        (fderiv ℝ (alphaDir T e) (F.psi y) (T.e_rot.symm (basis3 2))) 0 := by
      have hPath0 : path 0 = F.psi y := by simp [path]
      have hFD : HasFDerivAt (alphaDir T e) (fderiv ℝ (alphaDir T e) (F.psi y)) (path 0) := by
        rw [hPath0]
        exact hAlphaDiff.hasFDerivAt
      exact hFD.comp_hasDerivAt 0 hPath
    have hConst : HasDerivAt (fun t => alphaDir T e (path t)) 0 0 := by
      have hCeq : (fun t => alphaDir T e (path t)) = fun _ => alphaDir T e (F.psi y) :=
        funext fun t => alphaDir_add_vert T e (F.psi y) t
      rw [hCeq]
      exact hasDerivAt_const 0 _
    exact hComp.unique hConst
  rw [hMul, add_apply, smul_apply, smul_apply, hAlphaVertZero,
    smul_zero, add_zero, smul_eq_mul]

/-- Pullback of weak derivatives under the scaled curved flattening map `ψ`. -/
lemma weakDerivative_flattened (F : ScaledFlattening T k lam r_flat)
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor}
    (hu : MemLp u 2 (volume.restrict (U ∩ ball c R)))
    (hG : MemLp G 2 (volume.restrict (U ∩ ball c R)))
    (hWeak : WeakDerivative volume (U ∩ ball c R) u G) :
    WeakDerivative volume (flatQ r_flat) (F.flatVel u) (F.flatGrad G) := by
  intro e φ hφ hφc hφQ
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hφB : tsupport φ ⊆ ball (0 : Cartesian) r_flat := hφQ.trans inter_subset_right
  let g := F.extFromBImg (fun _ => 1) φ
  let h := F.extFromBImg (alphaDir T e) φ
  have hg_cs : HasCompactSupport g := (F.extFromBImg_tsupport_subset (fun _ => 1) hφc hφB).1
  have hh_cs : HasCompactSupport h := (F.extFromBImg_tsupport_subset (alphaDir T e) hφc hφB).1
  have hg_Qimg : tsupport g ⊆ F.Q_img := F.extFromBImg_tsupport_subset_QImg (fun _ => 1) hφc hφQ
  have hh_Qimg : tsupport h ⊆ F.Q_img := F.extFromBImg_tsupport_subset_QImg (alphaDir T e) hφc hφQ
  have hg_cd : ContDiff ℝ 1 g :=
    F.extFromBImg_contDiff hφ1 hφc hφB contDiffOn_const
  have hh_cd : ContDiff ℝ 1 h :=
    F.extFromBImg_contDiff hφ1 hφc hφB (F.alphaDir_contDiffOn e)
  have h1 := weakDerivative_c1_test (isOpen_boundaryChart_domain χ) hu hG hWeak
    (T.e_rot.symm e) hg_cd hg_cs (hg_Qimg.trans F.Q_img_subset_domain)
  have h2 := weakDerivative_c1_test (isOpen_boundaryChart_domain χ) hu hG hWeak
    (T.e_rot.symm (basis3 2)) hh_cd hh_cs (hh_Qimg.trans F.Q_img_subset_domain)
  have hDomMeas : MeasurableSet (U ∩ ball c R) := (isOpen_boundaryChart_domain χ).measurableSet
  have hFderivZero {ψ₀ : Cartesian → ℝ} (hSub : tsupport ψ₀ ⊆ F.Q_img)
      {x : Cartesian} (hx : x ∉ F.Q_img) : fderiv ℝ ψ₀ x = 0 := by
    have hxT : x ∉ tsupport ψ₀ := fun hMem => hx (hSub hMem)
    have hOpenC : IsOpen (tsupport ψ₀)ᶜ := (isClosed_tsupport (f := ψ₀)).isOpen_compl
    have hEq0 : ψ₀ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.Eventually.mono (hOpenC.mem_nhds hxT) fun z hz => image_eq_zero_of_notMem_tsupport hz
    rw [hEq0.fderiv_eq]
    simp
  have hLHS1 : (∫ x in U ∩ ball c R, fderiv ℝ g x (T.e_rot.symm e) • u x) =
      ∫ x in F.Q_img, fderiv ℝ g x (T.e_rot.symm e) • u x :=
    setIntegral_eq_of_subset_of_zero_outside F.measurableSet_Q_img hDomMeas F.Q_img_subset_domain
      fun x hx => by rw [hFderivZero hg_Qimg hx, zero_apply, zero_smul]
  have hLHS2 : (∫ x in U ∩ ball c R, fderiv ℝ h x (T.e_rot.symm (basis3 2)) • u x) =
      ∫ x in F.Q_img, fderiv ℝ h x (T.e_rot.symm (basis3 2)) • u x :=
    setIntegral_eq_of_subset_of_zero_outside F.measurableSet_Q_img hDomMeas F.Q_img_subset_domain
      fun x hx => by rw [hFderivZero hh_Qimg hx, zero_apply, zero_smul]
  have hRHS1 : (∫ x in U ∩ ball c R, g x • G x (T.e_rot.symm e)) =
      ∫ x in F.Q_img, g x • G x (T.e_rot.symm e) :=
    setIntegral_eq_of_subset_of_zero_outside F.measurableSet_Q_img hDomMeas F.Q_img_subset_domain
      fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun hMem => hx (hg_Qimg hMem)), zero_smul]
  have hRHS2 : (∫ x in U ∩ ball c R, h x • G x (T.e_rot.symm (basis3 2))) =
      ∫ x in F.Q_img, h x • G x (T.e_rot.symm (basis3 2)) :=
    setIntegral_eq_of_subset_of_zero_outside F.measurableSet_Q_img hDomMeas F.Q_img_subset_domain
      fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun hMem => hx (hh_Qimg hMem)), zero_smul]
  rw [hLHS1, hRHS1] at h1
  rw [hLHS2, hRHS2] at h2
  have hQFin : volume F.Q_img < ⊤ :=
    (measure_mono (F.Q_img_subset_domain.trans inter_subset_right)).trans_lt measure_ball_lt_top
  have huQ : MemLp u 2 (volume.restrict F.Q_img) :=
    hu.mono_measure (Measure.restrict_mono F.Q_img_subset_domain le_rfl)
  have hGQ : MemLp G 2 (volume.restrict F.Q_img) :=
    hG.mono_measure (Measure.restrict_mono F.Q_img_subset_domain le_rfl)
  have huInt : Integrable u (volume.restrict F.Q_img) := integrable_of_memLp_two_finite hQFin huQ
  have hGInt : Integrable G (volume.restrict F.Q_img) := integrable_of_memLp_two_finite hQFin hGQ
  have hIntC1 {ψ₀ : Cartesian → ℝ} (hCd : ContDiff ℝ 1 ψ₀) (hCs : HasCompactSupport ψ₀)
      (ξ : Cartesian) :
      Integrable (fun x => fderiv ℝ ψ₀ x ξ • u x) (volume.restrict F.Q_img) := by
    obtain ⟨M, _, hM⟩ := exists_global_norm_bound_of_hasCompactSupport (hCs.fderiv ℝ)
      (hCd.continuous_fderiv (by norm_num))
    have hMeas : AEStronglyMeasurable (fun x => fderiv ℝ ψ₀ x ξ • u x)
        (volume.restrict F.Q_img) :=
      ((hCd.continuous_fderiv (by norm_num)).clm_apply continuous_const).aestronglyMeasurable.smul
        huQ.aestronglyMeasurable
    refine (huInt.norm.const_mul (M * ‖ξ‖)).mono' hMeas (Eventually.of_forall fun x => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ ψ₀ x).le_opNorm ξ).trans (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
  have hIntC0 {ψ₀ : Cartesian → ℝ} (hCd : ContDiff ℝ 1 ψ₀) (hCs : HasCompactSupport ψ₀)
      (ξ : Cartesian) :
      Integrable (fun x => ψ₀ x • G x ξ) (volume.restrict F.Q_img) := by
    obtain ⟨M, _, hM⟩ := exists_global_norm_bound_of_hasCompactSupport hCs hCd.continuous
    have hGξMeas : AEStronglyMeasurable (fun x => G x ξ) (volume.restrict F.Q_img) :=
      ((ContinuousLinearMap.apply ℝ Cartesian ξ).continuous.comp_aestronglyMeasurable
        hGQ.aestronglyMeasurable)
    have hGξInt : Integrable (fun x => G x ξ) (volume.restrict F.Q_img) :=
      (ContinuousLinearMap.apply ℝ Cartesian ξ).integrable_comp hGInt
    have hMeas : AEStronglyMeasurable (fun x => ψ₀ x • G x ξ) (volume.restrict F.Q_img) :=
      hCd.continuous.aestronglyMeasurable.smul hGξMeas
    refine (hGξInt.norm.const_mul M).mono' hMeas (Eventually.of_forall fun x => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← Real.norm_eq_abs]
    exact hM x
  have hSumQ := congrArg₂ (· + ·) h1 h2
  rw [← integral_add (hIntC1 hg_cd hg_cs _) (hIntC1 hh_cd hh_cs _),
    ← neg_add, ← integral_add (hIntC0 hg_cd hg_cs _) (hIntC0 hh_cd hh_cs _)] at hSumQ
  rw [F.integral_Q_img, F.integral_Q_img] at hSumQ
  have hMatchL : ∀ y ∈ flatQ r_flat,
      fderiv ℝ g (F.psi y) (T.e_rot.symm e) • u (F.psi y) +
        fderiv ℝ h (F.psi y) (T.e_rot.symm (basis3 2)) • u (F.psi y) =
      (lam⁻¹ * fderiv ℝ φ y e) • u (F.psi y) := fun y hy => by
    rw [← add_smul, F.fderiv_extFromBImg_alpha_vert e hφ1 hy.2,
      F.alphaDir_psi e y]
    have hM : F.M_fwd y e = e + ((fderiv ℝ T.a_tan (lam • horizontal y)) (horizontal e)) • basis3 2 := by
      rw [F.M_fwd_def, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, horizontalCLM_apply]
    have hVec : T.e_rot.symm e + ((fderiv ℝ T.a_tan (lam • horizontal y)) (horizontal e)) •
        T.e_rot.symm (basis3 2) = T.e_rot.symm (F.M_fwd y e) := by
      rw [hM, map_add, map_smul]
    have hSumDer : fderiv ℝ g (F.psi y) (T.e_rot.symm e) +
        (fderiv ℝ T.a_tan (lam • horizontal y)) (horizontal e) *
          fderiv ℝ g (F.psi y) (T.e_rot.symm (basis3 2)) =
        fderiv ℝ g (F.psi y) (T.e_rot.symm (F.M_fwd y e)) := by
      rw [← hVec, map_add, map_smul, smul_eq_mul]
    rw [hSumDer, F.fderiv_extFromBImg_one_apply hφ1 hy.2 e]
  have hMatchR : ∀ y ∈ flatQ r_flat,
      g (F.psi y) • G (F.psi y) (T.e_rot.symm e) +
        h (F.psi y) • G (F.psi y) (T.e_rot.symm (basis3 2)) =
      φ y • G (F.psi y) (T.e_rot.symm (F.M_fwd y e)) := fun y hy => by
    have hGpsi : g (F.psi y) = φ y := by
      simpa only [one_smul] using F.extFromBImg_psi_eq (fun _ => 1) φ hy.2
    have hHpsi : h (F.psi y) = ((fderiv ℝ T.a_tan (lam • horizontal y)) (horizontal e)) * φ y := by
      dsimp only [h]
      rw [F.extFromBImg_psi_eq (alphaDir T e) φ hy.2, F.alphaDir_psi e y, smul_eq_mul]
    have hM : F.M_fwd y e = e + ((fderiv ℝ T.a_tan (lam • horizontal y)) (horizontal e)) • basis3 2 := by
      rw [F.M_fwd_def, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, horizontalCLM_apply]
    rw [hGpsi, hHpsi, hM, map_add, map_smul, map_add, map_smul, smul_add, smul_smul, mul_comm]
  have hCongL : (∫ y in flatQ r_flat,
        fderiv ℝ g (F.psi y) (T.e_rot.symm e) • u (F.psi y) +
          fderiv ℝ h (F.psi y) (T.e_rot.symm (basis3 2)) • u (F.psi y)) =
      ∫ y in flatQ r_flat, (lam⁻¹ * fderiv ℝ φ y e) • u (F.psi y) :=
    setIntegral_congr_fun (measurableSet_flatQ r_flat) hMatchL
  have hCongR : (∫ y in flatQ r_flat,
        g (F.psi y) • G (F.psi y) (T.e_rot.symm e) +
          h (F.psi y) • G (F.psi y) (T.e_rot.symm (basis3 2))) =
      ∫ y in flatQ r_flat, φ y • G (F.psi y) (T.e_rot.symm (F.M_fwd y e)) :=
    setIntegral_congr_fun (measurableSet_flatQ r_flat) hMatchR
  rw [hCongL, hCongR] at hSumQ
  have hRot := congrArg T.e_rot hSumQ
  have hFlatFin : volume (flatQ r_flat) < ⊤ :=
    (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
  have hMemU := (F.memLp_pullback_half hu).1
  have hMemFlatG := (F.memLp_flatGrad hG).1
  have hIntU : Integrable (fun y => u (F.psi y)) (volume.restrict (flatQ r_flat)) :=
    integrable_of_memLp_two_finite hFlatFin hMemU
  have hIntFlatG : Integrable (F.flatGrad G) (volume.restrict (flatQ r_flat)) :=
    integrable_of_memLp_two_finite hFlatFin hMemFlatG
  have hIntLHS_pull : Integrable (fun y => (lam⁻¹ * fderiv ℝ φ y e) • u (F.psi y))
      (volume.restrict (flatQ r_flat)) := by
    obtain ⟨M₁, _, hM₁⟩ := exists_global_norm_bound_of_hasCompactSupport (hφc.fderiv ℝ)
      (hφ.continuous_fderiv (by norm_num))
    have hMeas : AEStronglyMeasurable (fun y => (lam⁻¹ * fderiv ℝ φ y e) • u (F.psi y))
        (volume.restrict (flatQ r_flat)) :=
      (continuous_const.mul ((hφ.continuous_fderiv (by norm_num)).clm_apply
        continuous_const)).aestronglyMeasurable.smul hMemU.aestronglyMeasurable
    refine (hIntU.norm.const_mul (lam⁻¹ * (M₁ * ‖e‖))).mono' hMeas (Eventually.of_forall fun y => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr F.lam_pos), mul_assoc,
      mul_assoc (lam⁻¹) (M₁ * ‖e‖)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      (inv_pos.mpr F.lam_pos).le
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ φ y).le_opNorm e).trans (mul_le_mul_of_nonneg_right (hM₁ y) (norm_nonneg _))
  have hIntRHS_pull : Integrable (fun y => φ y • G (F.psi y) (T.e_rot.symm (F.M_fwd y e)))
      (volume.restrict (flatQ r_flat)) := by
    have hEqR : EqOn (fun y => φ y • G (F.psi y) (T.e_rot.symm (F.M_fwd y e)))
        (fun y => (lam⁻¹ * φ y) • T.e_rot.symm (F.flatGrad G y e)) (flatQ r_flat) := fun y _ => by
      dsimp only [flatGrad, flatGradRaw]
      simp only [ContinuousLinearMap.comp_apply, smul_apply]
      change φ y • G (F.psi y) (T.e_rot.symm (F.M_fwd y e)) =
        (lam⁻¹ * φ y) • T.e_rot.symm (lam • T.e_rot (G (F.psi y) (T.e_rot.symm (F.M_fwd y e))))
      rw [map_smul, T.e_rot.symm_apply_apply, smul_smul,
        show (lam⁻¹ * φ y) * lam = φ y by field_simp [F.lam_pos.ne']]
    obtain ⟨M₀, _, hM₀⟩ := exists_global_norm_bound_of_hasCompactSupport hφc hφ.continuous
    have hIntGe : Integrable (fun y => F.flatGrad G y e) (volume.restrict (flatQ r_flat)) :=
      (ContinuousLinearMap.apply ℝ Cartesian e).integrable_comp hIntFlatG
    have hMeasGe : AEStronglyMeasurable (fun y => F.flatGrad G y e)
        (volume.restrict (flatQ r_flat)) :=
      (ContinuousLinearMap.apply ℝ Cartesian e).continuous.comp_aestronglyMeasurable
        hMemFlatG.aestronglyMeasurable
    have hIntRot : Integrable (fun y => (lam⁻¹ * φ y) • T.e_rot.symm (F.flatGrad G y e))
        (volume.restrict (flatQ r_flat)) := by
      have hMeas : AEStronglyMeasurable
          (fun y => (lam⁻¹ * φ y) • T.e_rot.symm (F.flatGrad G y e))
          (volume.restrict (flatQ r_flat)) :=
        (continuous_const.mul hφ.continuous).aestronglyMeasurable.smul
          (T.e_rot.symm.continuous.comp_aestronglyMeasurable hMeasGe)
      refine (hIntGe.norm.const_mul (lam⁻¹ * M₀)).mono' hMeas (Eventually.of_forall fun y => ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr F.lam_pos),
        T.e_rot.symm.norm_map, mul_assoc, mul_assoc (lam⁻¹) M₀ ‖F.flatGrad G y e‖]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        (inv_pos.mpr F.lam_pos).le
      rw [← Real.norm_eq_abs]
      exact hM₀ y
    exact hIntRot.congr (ae_restrict_mem (measurableSet_flatQ r_flat) |>.mono fun y hy => (hEqR hy).symm)
  rw [map_smul, map_neg, map_smul] at hRot
  change lam ^ 3 • T.e_rot.toContinuousLinearMap
      (∫ y in flatQ r_flat, (lam⁻¹ * fderiv ℝ φ y e) • u (F.psi y)) =
    -(lam ^ 3 • T.e_rot.toContinuousLinearMap
      (∫ y in flatQ r_flat, φ y • G (F.psi y) (T.e_rot.symm (F.M_fwd y e)))) at hRot
  rw [← T.e_rot.toContinuousLinearMap.integral_comp_comm hIntLHS_pull,
    ← T.e_rot.toContinuousLinearMap.integral_comp_comm hIntRHS_pull] at hRot
  have hRotL : (∫ y in flatQ r_flat, T.e_rot.toContinuousLinearMap
        ((lam⁻¹ * fderiv ℝ φ y e) • u (F.psi y))) =
      lam⁻¹ • ∫ y in flatQ r_flat, fderiv ℝ φ y e • F.flatVel u y := by
    rw [← integral_smul]
    refine setIntegral_congr_fun (measurableSet_flatQ r_flat) fun y _ => ?_
    change T.e_rot ((lam⁻¹ * fderiv ℝ φ y e) • u (F.psi y)) =
      lam⁻¹ • (fderiv ℝ φ y e • T.e_rot (u (F.psi y)))
    rw [map_smul, mul_smul]
  have hRotR : (∫ y in flatQ r_flat, T.e_rot.toContinuousLinearMap
        (φ y • G (F.psi y) (T.e_rot.symm (F.M_fwd y e)))) =
      lam⁻¹ • ∫ y in flatQ r_flat, φ y • F.flatGrad G y e := by
    rw [← integral_smul]
    refine setIntegral_congr_fun (measurableSet_flatQ r_flat) fun y _ => ?_
    change T.e_rot (φ y • G (F.psi y) (T.e_rot.symm (F.M_fwd y e))) =
      lam⁻¹ • (φ y • (F.flatGrad G y e))
    dsimp only [flatGrad, flatGradRaw]
    simp only [ContinuousLinearMap.comp_apply, smul_apply]
    change T.e_rot (φ y • G (F.psi y) (T.e_rot.symm (F.M_fwd y e))) =
      lam⁻¹ • (φ y • (lam • T.e_rot (G (F.psi y) (T.e_rot.symm (F.M_fwd y e)))))
    rw [map_smul, smul_smul, smul_smul,
      show lam⁻¹ * φ y * lam = φ y by field_simp [F.lam_pos.ne']]
  rw [hRotL, hRotR, smul_smul, smul_smul] at hRot
  have hScaled := congrArg (fun v => (lam ^ 2)⁻¹ • v) hRot
  have hLam2Ne : lam ^ 2 ≠ 0 := pow_ne_zero 2 F.lam_pos.ne'
  have hCoef : lam ^ 3 * lam⁻¹ = lam ^ 2 := by
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ F.lam_pos.ne', mul_one]
  rw [hCoef, smul_neg, smul_smul, smul_smul, inv_mul_cancel₀ hLam2Ne, one_smul, one_smul] at hScaled
  exact hScaled

/-- Divergence identity under the scaled curved flattening map `ψ`. -/
lemma divergence_flattened (F : ScaledFlattening T k lam r_flat)
    {G : Cartesian → Tensor} {d : Cartesian → ℝ}
    (hDiv : ∀ᵐ x ∂volume.restrict (U ∩ ball c R), divergenceOf (G x) = d x) :
    ∀ᵐ y ∂volume.restrict (flatQ r_flat),
      divergenceOf (F.flatGrad G y) = F.flatDiv d y + F.flatErrDiv G y := by
  classical
  have hQMP := F.quasiMeasurePreserving_psi_half 0
  have hEv := hQMP.ae hDiv
  filter_upwards [hEv, ae_restrict_mem (measurableSet_flatQ r_flat)] with y hyDiv hyMem
  have hIf : (if y ∈ flatQ r_flat then F.psi y else 0) = F.psi y := by simp only [hyMem, ↓reduceIte]
  rw [hIf] at hyDiv
  have hDivLin : divergenceOf (F.flatGrad G y) - F.flatErrDiv G y =
      lam * divergenceOf (G (F.psi y)) := by
    have hSub : divergenceOf (F.flatGrad G y) - F.flatErrDiv G y =
        divergenceOf (F.flatGrad G y + (F.flatGrad G y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian)) := by
      dsimp only [flatErrDiv, errDivOf, divergenceOf]
      simp only [add_apply, PiLp.add_apply, Finset.sum_add_distrib]
      ring
    have hCompEq : F.flatGrad G y + (F.flatGrad G y).comp (F.J y - ContinuousLinearMap.id ℝ Cartesian) =
        F.flatGradRaw G y := by
      rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, add_sub_cancel, F.flatGrad_comp_J]
    rw [hSub, hCompEq]
    dsimp only [flatGradRaw, divergenceOf]
    simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    change lam * divergenceOf (T.e_rot.toContinuousLinearMap.comp
      ((G (F.psi y)).comp T.e_rot.symm.toContinuousLinearMap)) =
      lam * divergenceOf (G (F.psi y))
    rw [divergenceOf_conj_isometry T.e_rot]
  dsimp only [flatDiv]
  rw [hyDiv] at hDivLin
  exact eq_add_of_sub_eq hDivLin

/-- Wall pairing identity transforming `χ.wallPairing b ψ` to `lam * flatWallPairing (b̃ + b_err) φ`. -/
lemma wallPairing_flattened (F : ScaledFlattening T k lam r_flat) (b : Cartesian → Cartesian)
    {φ : Cartesian → Cartesian} (hφc : HasCompactSupport φ)
    (hφB : tsupport φ ⊆ ball (0 : Cartesian) r_flat) :
    χ.wallPairing b (F.extFromBImg (fun _ => 1) (fun y => T.e_rot.symm (φ y))) =
      lam * flatWallPairing (F.flatTraction b + F.flatErrTraction b) φ := by
  let ψ := F.extFromBImg (fun _ => 1) (fun y => T.e_rot.symm (φ y))
  have hPhiRotCs : HasCompactSupport (fun y => T.e_rot.symm (φ y)) :=
    hφc.comp_left T.e_rot.symm.map_zero
  have hPhiRotSub : tsupport (fun y => T.e_rot.symm (φ y)) ⊆ ball (0 : Cartesian) r_flat :=
    (tsupport_comp_subset T.e_rot.symm.map_zero φ).trans hφB
  have hSuppTan : tsupport ψ ⊆ ball T.p₀ T.r_dom :=
    (F.extFromBImg_tsupport_subset_BImg (fun _ => 1) hPhiRotCs hPhiRotSub).trans F.B_img_subset_tanDom
  have hj1 : 1 ≤ j := le_trans (by norm_num) (le_trans (le_max_left 2 (k + 1)) F.order_le)
  rw [wallPairing_eq_tangentGraph hj1 T b ψ hSuppTan]
  let x_wall : Transverse → Cartesian := fun z' =>
    T.p₀ + T.e_rot.symm (toFlatPlane z' (T.a_tan z'))
  have hScaleLt : lam * r_flat < T.r_tan := by
    have h1 := F.scale_dom.trans T.r_dom_le_tan
    linarith [mul_pos F.lam_pos F.r_flat_pos]
  have hBallSub : ball (0 : Transverse) (lam * r_flat) ⊆ ball (0 : Transverse) T.r_tan :=
    Metric.ball_subset_ball hScaleLt.le
  have hZeroOut : ∀ z' ∉ ball (0 : Transverse) (lam * r_flat),
      ⟪b (x_wall z'), ψ (x_wall z')⟫_ℝ * Real.sqrt (1 + ‖fderiv ℝ T.a_tan z'‖ ^ 2) = 0 := by
    intro z' hz'
    have hNotB : x_wall z' ∉ F.B_img := by
      intro hxB
      have hInvB : F.psi_inv (x_wall z') ∈ ball (0 : Cartesian) r_flat := hxB
      rw [F.psi_inv_wall_eq z', Metric.mem_ball, dist_zero_right, norm_toFlatPlane_zero,
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr F.lam_pos)] at hInvB
      apply hz'
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖z'‖ = lam * (lam⁻¹ * ‖z'‖) := by
            rw [← mul_assoc, mul_inv_cancel₀ F.lam_pos.ne', one_mul]
        _ < lam * r_flat := mul_lt_mul_of_pos_left hInvB F.lam_pos
    have hPsi0 : ψ (x_wall z') = 0 := by simp only [ψ, extFromBImg, hNotB, ↓reduceIte]
    rw [hPsi0, inner_zero_right, zero_mul]
  rw [setIntegral_eq_of_subset_of_zero_outside measurableSet_ball measurableSet_ball hBallSub hZeroOut]
  let s_fun : Transverse → Transverse := fun w => lam • w
  have hImEq : s_fun '' ball (0 : Transverse) r_flat = ball (0 : Transverse) (lam * r_flat) := by
    ext z'
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [Metric.mem_ball, dist_zero_right] at hw ⊢
      change ‖lam • w‖ < lam * r_flat
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos F.lam_pos]
      exact mul_lt_mul_of_pos_left hw F.lam_pos
    · intro hz'
      refine ⟨lam⁻¹ • z', ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right] at hz' ⊢
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr F.lam_pos)]
        calc lam⁻¹ * ‖z'‖ < lam⁻¹ * (lam * r_flat) :=
              mul_lt_mul_of_pos_left hz' (inv_pos.mpr F.lam_pos)
          _ = r_flat := by rw [← mul_assoc, inv_mul_cancel₀ F.lam_pos.ne', one_mul]
      · dsimp only [s_fun]
        rw [smul_smul, mul_inv_cancel₀ F.lam_pos.ne', one_smul]
  have hDetS (w : Transverse) : |(fderiv ℝ s_fun w).det| = lam ^ 2 := by
    have hDer : HasFDerivAt s_fun (lam • ContinuousLinearMap.id ℝ Transverse) w :=
      (hasFDerivAt_id w).const_smul lam
    rw [hDer.fderiv]
    have hFin2 : Module.finrank ℝ Transverse = 2 := finrank_euclideanSpace_fin
    change |((lam • ContinuousLinearMap.id ℝ Transverse : Transverse →L[ℝ] Transverse).toLinearMap).det| =
      lam ^ 2
    have hSm : ((lam • ContinuousLinearMap.id ℝ Transverse : Transverse →L[ℝ] Transverse).toLinearMap).det =
        lam ^ 2 * (ContinuousLinearMap.id ℝ Transverse).toLinearMap.det := by
      change (lam • (ContinuousLinearMap.id ℝ Transverse).toLinearMap).det = _
      rw [LinearMap.det_smul, hFin2]
    rw [hSm, ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one, abs_pow,
      abs_of_pos F.lam_pos]
  have hHasDer : ∀ w ∈ ball (0 : Transverse) r_flat,
      HasFDerivWithinAt s_fun (fderiv ℝ s_fun w) (ball (0 : Transverse) r_flat) w := fun w _ =>
    ((hasFDerivAt_id w).const_smul lam).hasFDerivWithinAt.congr_fderiv
      ((hasFDerivAt_id w).const_smul lam).fderiv.symm
  have hInj : InjOn s_fun (ball (0 : Transverse) r_flat) :=
    fun _ _ _ _ hEq => smul_right_injective Transverse F.lam_pos.ne' hEq
  rw [← hImEq, integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball hHasDer hInj]
  have hCong : (∫ w in ball (0 : Transverse) r_flat,
        |(fderiv ℝ s_fun w).det| •
          (⟪b (x_wall (s_fun w)), ψ (x_wall (s_fun w))⟫_ℝ *
            Real.sqrt (1 + ‖fderiv ℝ T.a_tan (s_fun w)‖ ^ 2))) =
      lam • ∫ w in ball (0 : Transverse) r_flat,
        ⟪F.flatTraction b (toFlatPlane w 0) + F.flatErrTraction b (toFlatPlane w 0),
          φ (toFlatPlane w 0)⟫_ℝ := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_ball fun w hw => ?_
    rw [hDetS w]
    dsimp only [s_fun, x_wall]
    have hwCart : toFlatPlane w 0 ∈ ball (0 : Cartesian) r_flat := by
      rw [Metric.mem_ball, dist_zero_right, norm_toFlatPlane_zero, ← dist_zero_right w]
      exact Metric.mem_ball.mp hw
    rw [← F.psi_wall_eq w]
    have hPsiEval : ψ (F.psi (toFlatPlane w 0)) = T.e_rot.symm (φ (toFlatPlane w 0)) := by
      simpa only [ψ, one_smul] using
        F.extFromBImg_psi_eq (fun _ => 1) (fun y => T.e_rot.symm (φ y)) hwCart
    rw [hPsiEval]
    have hInner : ⟪b (F.psi (toFlatPlane w 0)), T.e_rot.symm (φ (toFlatPlane w 0))⟫_ℝ =
        ⟪T.e_rot (b (F.psi (toFlatPlane w 0))), φ (toFlatPlane w 0)⟫_ℝ := by
      calc
        ⟪b (F.psi (toFlatPlane w 0)), T.e_rot.symm (φ (toFlatPlane w 0))⟫_ℝ
            = ⟪T.e_rot (b (F.psi (toFlatPlane w 0))),
                T.e_rot (T.e_rot.symm (φ (toFlatPlane w 0)))⟫_ℝ := (T.e_rot.inner_map_map _ _).symm
        _ = ⟪T.e_rot (b (F.psi (toFlatPlane w 0))), φ (toFlatPlane w 0)⟫_ℝ := by
            rw [T.e_rot.apply_symm_apply]
    rw [hInner]
    have hArea : Real.sqrt (1 + ‖fderiv ℝ T.a_tan (lam • w)‖ ^ 2) = F.area_lam w :=
      (F.area_lam_def w).symm
    rw [hArea]
    dsimp only [flatTraction, flatErrTraction]
    rw [horizontal_toFlatPlane, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, smul_eq_mul, smul_eq_mul]
    ring
  rw [hCong]
  unfold flatWallPairing
  simp only [Pi.add_apply]
  rw [← MeasureTheory.setIntegral_univ (μ := volume),
    setIntegral_eq_of_subset_of_zero_outside measurableSet_ball MeasurableSet.univ (subset_univ _)
      (fun w hw => by
        have hNotCart : toFlatPlane w 0 ∉ ball (0 : Cartesian) r_flat := by
          intro hc
          apply hw
          rw [Metric.mem_ball, dist_zero_right] at hc ⊢
          rwa [norm_toFlatPlane_zero] at hc
        have hPhi0 : φ (toFlatPlane w 0) = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hMem => hNotCart (hφB hMem))
        rw [hPhi0, inner_zero_right]),
    smul_eq_mul]

private lemma smul_stress (s η pr : ℝ) (A : Tensor) :
    s • stress η pr A = stress η (s * pr) (s • A) := by
  have hAdj : ContinuousLinearMap.adjoint (s • A) = s • ContinuousLinearMap.adjoint A := by
    refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, smul_apply, smul_apply,
      real_inner_smul_right, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
  ext v i
  simp only [stress, strain, hAdj, smul_apply, add_apply, ContinuousLinearMap.id_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Flattened weak Stokes identity (taking explicit integrability witnesses for `Φ, f, b`). -/
lemma flattened_weak_stokes_raw (F : ScaledFlattening T k lam r_flat) {η : ℝ}
    {T_phys : Set Cartesian} (hT_phys : IsOpen T_phys) (hB_T : F.B_img ⊆ T_phys)
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    {b : Cartesian → Cartesian}
    (hSol : LocalWeakSolution η (U ∩ ball c R) T_phys χ.wallPairing u G p f Φ d b)
    (hΦ : MemLp Φ 2 (volume.restrict (U ∩ ball c R)))
    (hf_int : ∀ K_sub : Set Cartesian, IsCompact K_sub → K_sub ⊆ T_phys →
      IntegrableOn f (U ∩ ball c R ∩ K_sub) volume)
    (hb_meas : AEStronglyMeasurable (b ∘ χ.graphPoint) (volume.restrict χ.wallPatch))
    (hb_int : IntegrableOn (fun w => ‖b (χ.graphPoint w)‖ * χ.areaDensity w) χ.wallPatch volume) :
    LocalWeakSolution η (flatQ r_flat) (ball (0 : Cartesian) r_flat) flatWallPairing
      (F.flatVel u) (F.flatGrad G) (F.flatPres p) (F.flatForce f)
      (F.flatStress Φ + F.flatErrStress η p G Φ)
      (F.flatDiv d + F.flatErrDiv G)
      (F.flatTraction b + F.flatErrTraction b) := by
  have hj1 : 1 ≤ j := le_trans (by norm_num) (le_trans (le_max_left 2 (k + 1)) F.order_le)
  refine
    { velocity_memLp := (F.memLp_flatVel hSol.velocity_memLp).1
      gradient_memLp := (F.memLp_flatGrad hSol.gradient_memLp).1
      pressure_memLp := (F.memLp_flatPres hSol.pressure_memLp).1
      weakGradient := F.weakDerivative_flattened hSol.velocity_memLp hSol.gradient_memLp hSol.weakGradient
      divergence := F.divergence_flattened hSol.divergence
      momentum := ?_ }
  intro φ hφ hφc hφB
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  let φRot : Cartesian → Cartesian := fun y => T.e_rot.symm (φ y)
  have hφRot_cd : ContDiff ℝ 1 φRot := T.e_rot.symm.toContinuousLinearMap.contDiff.comp hφ1
  have hφRot_cs : HasCompactSupport φRot := hφc.comp_left T.e_rot.symm.map_zero
  have hφRot_B : tsupport φRot ⊆ ball (0 : Cartesian) r_flat :=
    (tsupport_comp_subset T.e_rot.symm.map_zero φ).trans hφB
  let ψ := F.extFromBImg (fun _ => 1) φRot
  have hψ_cd : ContDiff ℝ 1 ψ := F.extFromBImg_contDiff hφRot_cd hφRot_cs hφRot_B contDiffOn_const
  have hψ_cs : HasCompactSupport ψ := (F.extFromBImg_tsupport_subset (fun _ => 1) hφRot_cs hφRot_B).1
  have hψ_Bimg : tsupport ψ ⊆ F.B_img := F.extFromBImg_tsupport_subset_BImg (fun _ => 1) hφRot_cs hφRot_B
  have hMomPhys := localWeakSolution_momentum_c1_test hj1 χ hT_phys hSol hΦ hf_int hb_meas hb_int
    hψ_cd hψ_cs (hψ_Bimg.trans hB_T)
  have hU_Bimg_sub_Qimg : (U ∩ ball c R) ∩ F.B_img ⊆ F.Q_img := by
    rintro x ⟨hxDom, hxB⟩
    have hyB : F.psi_inv x ∈ ball (0 : Cartesian) r_flat := hxB
    have hxEq : x = F.psi (F.psi_inv x) := (F.psi_comp_inv x).symm
    have hHalf : F.psi_inv x ∈ flatHalfSpace := by
      rw [← F.psi_mem_U_iff (F.psi_inv x) hyB, ← hxEq]
      exact hxDom.1
    rw [F.Q_img_eq_image]
    exact ⟨F.psi_inv x, ⟨hHalf, hyB⟩, hxEq.symm⟩
  have hNotQimg_zero {x : Cartesian} (hxDom : x ∈ U ∩ ball c R) (hxNotQ : x ∉ F.Q_img) :
      x ∉ tsupport ψ := fun hxT => hxNotQ (hU_Bimg_sub_Qimg ⟨hxDom, hψ_Bimg hxT⟩)
  have hDomMeas : MeasurableSet (U ∩ ball c R) := (isOpen_boundaryChart_domain χ).measurableSet
  have hPhysLHS :
      (∫ x in U ∩ ball c R, frobeniusPairing (stress η (p x) (G x) + Φ x) (fderiv ℝ ψ x)) =
        ∫ x in F.Q_img, frobeniusPairing (stress η (p x) (G x) + Φ x) (fderiv ℝ ψ x) := by
    rw [← MeasureTheory.integral_indicator hDomMeas, ← MeasureTheory.integral_indicator F.measurableSet_Q_img]
    refine congrArg (fun (g : Cartesian → ℝ) => ∫ x, g x) (funext fun x => ?_)
    by_cases hxQ : x ∈ F.Q_img
    · simp [hxQ, F.Q_img_subset_domain hxQ]
    · by_cases hxDom : x ∈ U ∩ ball c R
      · have hxT := hNotQimg_zero hxDom hxQ
        have hOpenC : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport (f := ψ)).isOpen_compl
        have hEq0 : ψ =ᶠ[𝓝 x] fun _ => (0 : Cartesian) :=
          Filter.Eventually.mono (hOpenC.mem_nhds hxT) fun z hz => image_eq_zero_of_notMem_tsupport hz
        simp [hxQ, hxDom, hEq0.fderiv_eq, frobeniusPairing]
      · simp [hxQ, hxDom]
  have hPhysRHS : (∫ x in U ∩ ball c R, ⟪f x, ψ x⟫_ℝ) = ∫ x in F.Q_img, ⟪f x, ψ x⟫_ℝ := by
    rw [← MeasureTheory.integral_indicator hDomMeas, ← MeasureTheory.integral_indicator F.measurableSet_Q_img]
    refine congrArg (fun (g : Cartesian → ℝ) => ∫ x, g x) (funext fun x => ?_)
    by_cases hxQ : x ∈ F.Q_img
    · simp [hxQ, F.Q_img_subset_domain hxQ]
    · by_cases hxDom : x ∈ U ∩ ball c R
      · simp [hxQ, hxDom, image_eq_zero_of_notMem_tsupport (hNotQimg_zero hxDom hxQ)]
      · simp [hxQ, hxDom]
  rw [hPhysLHS, hPhysRHS, F.integral_Q_img, F.integral_Q_img] at hMomPhys
  have hWallEq : χ.wallPairing b ψ = lam * flatWallPairing (F.flatTraction b + F.flatErrTraction b) φ :=
    F.wallPairing_flattened b hφc hφB
  have hFderivPsi (y : Cartesian) (hy : y ∈ ball (0 : Cartesian) r_flat) :
      fderiv ℝ ψ (F.psi y) =
        lam⁻¹ • (T.e_rot.symm.toContinuousLinearMap.comp
          (((fderiv ℝ φ y).comp (F.J y)).comp T.e_rot.toContinuousLinearMap)) := by
    have hMem : F.psi y ∈ F.B_img := by rw [F.B_img_eq_image]; exact ⟨y, hy, rfl⟩
    have hEqψ : ψ =ᶠ[𝓝 (F.psi y)] fun z => T.e_rot.symm (φ (F.psi_inv z)) :=
      Filter.Eventually.mono (F.isOpen_B_img.mem_nhds hMem) fun z hz => by
        change z ∈ F.B_img at hz
        simp only [ψ, extFromBImg, φRot, hz, ↓reduceIte, one_smul]
    rw [hEqψ.fderiv_eq]
    have hDrot : HasFDerivAt (fun w : Cartesian => T.e_rot.symm w)
        T.e_rot.symm.toContinuousLinearMap (φ (F.psi_inv (F.psi y))) :=
      T.e_rot.symm.toContinuousLinearMap.hasFDerivAt
    have hDphi : HasFDerivAt φ (fderiv ℝ φ (F.psi_inv (F.psi y))) (F.psi_inv (F.psi y)) :=
      (hφ1.differentiable (by norm_num) _).hasFDerivAt
    have hComp := hDrot.comp (F.psi y) (hDphi.comp (F.psi y) (F.psi_inv_hasFDerivAt (F.psi y) hMem))
    rw [F.psi_inv_comp y] at hComp
    rw [show (fun z => T.e_rot.symm (φ (F.psi_inv z))) =
        (fun w : Cartesian => T.e_rot.symm w) ∘ (φ ∘ F.psi_inv) from rfl, hComp.fderiv]
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul]
  have hPointLHS : ∀ y ∈ flatQ r_flat,
      frobeniusPairing (stress η (p (F.psi y)) (G (F.psi y)) + Φ (F.psi y)) (fderiv ℝ ψ (F.psi y)) =
        lam⁻¹ * (lam⁻¹ * frobeniusPairing
          (stress η (F.flatPres p y) (F.flatGrad G y) +
            (F.flatStress Φ y + F.flatErrStress η p G Φ y)) (fderiv ℝ φ y)) := by
    intro y hy
    rw [hFderivPsi y hy.2]
    let S_phys : Tensor := stress η (p (F.psi y)) (G (F.psi y)) + Φ (F.psi y)
    let S_raw : Tensor := stress η (F.flatPres p y) (F.flatGradRaw G y) + F.flatStress Φ y
    have hSRawEq : lam • (T.e_rot.toContinuousLinearMap.comp
        (S_phys.comp T.e_rot.symm.toContinuousLinearMap)) = S_raw := by
      dsimp only [S_phys, S_raw, flatPres, flatGradRaw, flatStress]
      rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, smul_add,
        stress_conj_isometry T.e_rot, smul_stress]
    have hFrob1 :
        frobeniusPairing S_phys (lam⁻¹ • (T.e_rot.symm.toContinuousLinearMap.comp
            (((fderiv ℝ φ y).comp (F.J y)).comp T.e_rot.toContinuousLinearMap))) =
          lam⁻¹ * frobeniusPairing S_phys (T.e_rot.symm.toContinuousLinearMap.comp
            (((fderiv ℝ φ y).comp (F.J y)).comp T.e_rot.toContinuousLinearMap)) := by
      unfold frobeniusPairing
      simp only [smul_apply, real_inner_smul_right, Finset.mul_sum]
    have hFrob2 :
        frobeniusPairing S_phys (T.e_rot.symm.toContinuousLinearMap.comp
            (((fderiv ℝ φ y).comp (F.J y)).comp T.e_rot.toContinuousLinearMap)) =
          frobeniusPairing (T.e_rot.toContinuousLinearMap.comp
            (S_phys.comp T.e_rot.symm.toContinuousLinearMap)) ((fderiv ℝ φ y).comp (F.J y)) := by
      have hConj := frobeniusPairing_conj_isometry T.e_rot.symm
        (T.e_rot.toContinuousLinearMap.comp (S_phys.comp T.e_rot.symm.toContinuousLinearMap))
        ((fderiv ℝ φ y).comp (F.J y))
      have hEq1 : T.e_rot.symm.toContinuousLinearMap.comp
          ((T.e_rot.toContinuousLinearMap.comp (S_phys.comp T.e_rot.symm.toContinuousLinearMap)).comp
            T.e_rot.toContinuousLinearMap) = S_phys := by
        ext v; simp
      simp only [LinearIsometryEquiv.symm_symm] at hConj
      rw [hEq1] at hConj
      exact hConj
    have hFrob3 :
        frobeniusPairing (T.e_rot.toContinuousLinearMap.comp
            (S_phys.comp T.e_rot.symm.toContinuousLinearMap)) ((fderiv ℝ φ y).comp (F.J y)) =
          lam⁻¹ * frobeniusPairing S_raw ((fderiv ℝ φ y).comp (F.J y)) := by
      have hInv : T.e_rot.toContinuousLinearMap.comp
          (S_phys.comp T.e_rot.symm.toContinuousLinearMap) = lam⁻¹ • S_raw := by
        rw [← hSRawEq, smul_smul, inv_mul_cancel₀ F.lam_pos.ne', one_smul]
      rw [hInv, frobeniusPairing_smul_left]
    have hFlatTotEq :
        stress η (F.flatPres p y) (F.flatGrad G y) +
            (F.flatStress Φ y + F.flatErrStress η p G Φ y) =
          S_raw.comp (ContinuousLinearMap.adjoint (F.J y)) := by
      dsimp only [flatErrStress, errStressOf, S_raw]
      rw [← F.flatGradRaw_sub_flatGrad G y, ← stress_sub_stress]
      ext v
      simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_sub]
      abel
    rw [hFrob1, hFrob2, hFrob3, hFlatTotEq, ← frobeniusPairing_comp_right_adjoint]
  have hPointRHS : ∀ y ∈ flatQ r_flat,
      ⟪f (F.psi y), ψ (F.psi y)⟫_ℝ = lam⁻¹ * (lam⁻¹ * ⟪F.flatForce f y, φ y⟫_ℝ) := by
    intro y hy
    have hPsiVal : ψ (F.psi y) = T.e_rot.symm (φ y) := by
      simpa only [ψ, one_smul] using F.extFromBImg_psi_eq (fun _ => 1) φRot hy.2
    rw [hPsiVal]
    have hInner : ⟪f (F.psi y), T.e_rot.symm (φ y)⟫_ℝ = ⟪T.e_rot (f (F.psi y)), φ y⟫_ℝ := by
      calc
        ⟪f (F.psi y), T.e_rot.symm (φ y)⟫_ℝ
            = ⟪T.e_rot (f (F.psi y)), T.e_rot (T.e_rot.symm (φ y))⟫_ℝ :=
              (T.e_rot.inner_map_map _ _).symm
        _ = ⟪T.e_rot (f (F.psi y)), φ y⟫_ℝ := by rw [T.e_rot.apply_symm_apply]
    rw [hInner]
    dsimp only [flatForce]
    rw [real_inner_smul_left]
    field_simp [F.lam_pos.ne']
  rw [setIntegral_congr_fun (measurableSet_flatQ r_flat) hPointLHS,
    setIntegral_congr_fun (measurableSet_flatQ r_flat) hPointRHS,
    smul_eq_mul, smul_eq_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, hWallEq] at hMomPhys
  have hScaled := congrArg (fun r => lam⁻¹ * r) hMomPhys
  have hL :
      lam⁻¹ * (lam ^ 3 * (lam⁻¹ * (lam⁻¹ * ∫ y in flatQ r_flat,
        frobeniusPairing (stress η (F.flatPres p y) (F.flatGrad G y) +
          (F.flatStress Φ y + F.flatErrStress η p G Φ y)) (fderiv ℝ φ y)))) =
      ∫ y in flatQ r_flat,
        frobeniusPairing (stress η (F.flatPres p y) (F.flatGrad G y) +
          (F.flatStress Φ y + F.flatErrStress η p G Φ y)) (fderiv ℝ φ y) := by
    field_simp [F.lam_pos.ne']
  have hR :
      lam⁻¹ * (lam ^ 3 * (lam⁻¹ * (lam⁻¹ * ∫ y in flatQ r_flat, ⟪F.flatForce f y, φ y⟫_ℝ)) +
        lam * flatWallPairing (F.flatTraction b + F.flatErrTraction b) φ) =
      (∫ y in flatQ r_flat, ⟪F.flatForce f y, φ y⟫_ℝ) +
        flatWallPairing (F.flatTraction b + F.flatErrTraction b) φ := by
    field_simp [F.lam_pos.ne']
  rw [hL, hR] at hScaled
  exact hScaled

/-- Flattened weak Stokes identity directly from `ForceBound` and `HolderData` hypotheses
on `(U ∩ ball c R, ball c R)`. -/
lemma flattened_weak_stokes (F : ScaledFlattening T k lam r_flat) {η : ℝ}
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    {b : Cartesian → Cartesian} {Bf BΦ Bb : ℝ}
    (hSol : LocalWeakSolution η (U ∩ ball c R) (ball c R) χ.wallPairing u G p f Φ d b)
    (hf : ForceBound (U ∩ ball c R) β f Bf k)
    (hΦ : HolderData (U ∩ ball c R) Φ k β BΦ)
    (hb : HolderData χ.wallPatch (b ∘ χ.graphPoint) k β Bb) :
    LocalWeakSolution η (flatQ r_flat) (ball (0 : Cartesian) r_flat) flatWallPairing
      (F.flatVel u) (F.flatGrad G) (F.flatPres p) (F.flatForce f)
      (F.flatStress Φ + F.flatErrStress η p G Φ)
      (F.flatDiv d + F.flatErrDiv G)
      (F.flatTraction b + F.flatErrTraction b) := by
  have hj1 : 1 ≤ j := le_trans (by norm_num) (le_trans (le_max_left 2 (k + 1)) F.order_le)
  have hΦ_mem : MemLp Φ 2 (volume.restrict (U ∩ ball c R)) :=
    memLp_two_of_holderData ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top) hΦ
  have hf_int : ∀ K_sub : Set Cartesian, IsCompact K_sub → K_sub ⊆ ball c R →
      IntegrableOn f (U ∩ ball c R ∩ K_sub) volume :=
    integrableOn_forceBound_compact hf
  obtain ⟨hb_meas, hb_int⟩ := traction_integrable_of_holderData hj1 χ hb
  exact F.flattened_weak_stokes_raw isOpen_ball F.B_img_subset_domBall hSol
    hΦ_mem hf_int hb_meas hb_int

end WeakFormFlattening

end ScaledFlattening
/-- The flux defect on the flattened patch, expressed as a volume stress
for the reference graph with forward derivative `K₀`. -/
noncomputable def graphChangeFlux (η p : ℝ) (G Φ J J₀ K₀ : Tensor) : Tensor :=
  let S := stress η p (G.comp J) + Φ
  let S₀ := stress η p (G.comp J₀) + Φ
  (S.comp J.adjoint - S₀.comp J₀.adjoint).comp K₀.adjoint

/-- Pairing against a reference-graph test gradient recovers the weak stress
on the moving graph after adding the graph-change flux. -/
theorem frobeniusPairing_graphChangeFlux (η p : ℝ) (G Φ J J₀ K₀ A : Tensor)
    (hInv : J₀.comp K₀ = ContinuousLinearMap.id ℝ Cartesian) :
    frobeniusPairing (stress η p (G.comp J₀) + (Φ + graphChangeFlux η p G Φ J J₀ K₀))
        (A.comp J₀) =
      frobeniusPairing (stress η p (G.comp J) + Φ) (A.comp J) := by
  let S := stress η p (G.comp J) + Φ
  let S₀ := stress η p (G.comp J₀) + Φ
  let D := S.comp J.adjoint - S₀.comp J₀.adjoint
  have hAlg : S₀.comp J₀.adjoint + D = S.comp J.adjoint := by
    dsimp only [D]
    abel
  have hComp : (A.comp J₀).comp K₀ = A := by
    change A.comp (J₀.comp K₀) = A
    rw [hInv, ContinuousLinearMap.comp_id]
  have hPush : frobeniusPairing (D.comp K₀.adjoint) (A.comp J₀) = frobeniusPairing D A := by
    rw [← frobeniusPairing_comp_right_adjoint, hComp]
  change frobeniusPairing (stress η p (G.comp J₀) + (Φ + D.comp K₀.adjoint)) (A.comp J₀) =
    frobeniusPairing S (A.comp J)
  rw [← add_assoc]
  change frobeniusPairing (S₀ + D.comp K₀.adjoint) (A.comp J₀) = frobeniusPairing S (A.comp J)
  rw [frobeniusPairing_add_left, hPush,
    frobeniusPairing_comp_right_adjoint S₀ A J₀, ← frobeniusPairing_add_left,
    hAlg, ← frobeniusPairing_comp_right_adjoint]

/-- A change in the graph derivative gives the same Hölder budget for the
change in the inverse shear derivative on the common flattened patch. -/
theorem holderData_unshear_jacobian_sub {a a₀ : Transverse → ℝ}
    (ha : ContDiff ℝ 1 a) (ha₀ : ContDiff ℝ 1 a₀)
    {r β B : ℝ} (hr : 0 < r) (hβ : 0 ≤ β) {k : ℕ}
    (hDa : HolderData (ball (0 : Transverse) r)
      (fun w => fderiv ℝ a w - fderiv ℝ a₀ w) k β B) :
    HolderData (ball (0 : Cartesian) r)
      (fun z => fderiv ℝ (Lemma05NormalShear.unshear a) (Lemma05NormalShear.shear a z) -
        fderiv ℝ (Lemma05NormalShear.unshear a₀) (Lemma05NormalShear.shear a₀ z)) k β B := by
  let h := Lemma05NormalShear.horizontal
  have hH : h = horizontalCLM := by
    ext z i
    fin_cases i <;> rfl
  have hNorm : ‖h‖ ≤ 1 := hH.symm ▸ norm_horizontalCLM_le
  have hContract : ∀ z : Cartesian, ‖h z‖ ≤ ‖z‖ := fun z =>
    (h.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg z) hNorm)
  have hBall : ∀ z ∈ ball (0 : Cartesian) r, h z ∈ ball (0 : Transverse) r :=
    fun z hz => mem_ball_zero_iff.mpr ((hContract z).trans_lt (mem_ball_zero_iff.mp hz))
  have hCl : ∀ z ∈ closure (ball (0 : Cartesian) r), h z ∈ closure (ball (0 : Transverse) r) := by
    intro z hz
    rw [closure_ball _ hr.ne'] at hz ⊢
    exact mem_closedBall_zero_iff.mpr ((hContract z).trans (mem_closedBall_zero_iff.mp hz))
  let E : Type := Transverse →L[ℝ] ℝ
  let P : E →L[ℝ] Tensor :=
    -(((ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian).flip (Lemma05NormalShear.axis 2)).comp
      ((ContinuousLinearMap.compL ℝ Cartesian Transverse ℝ).flip h))
  have hP (D : E) : P D = -((D.comp h).smulRight (Lemma05NormalShear.axis 2)) := rfl
  have hAxis : ‖Lemma05NormalShear.axis 2‖ = 1 := by simp [Lemma05NormalShear.axis, PiLp.norm_single]
  have hPNorm : ‖P‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun D => ?_
    rw [hP, norm_neg, one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, norm_smul, hAxis, mul_one]
    exact (D.le_opNorm (h z)).trans (mul_le_mul_of_nonneg_left (hContract z) (norm_nonneg D))
  have hComp := holderData_compCLM P (holderData_compLinear h hNorm hβ hBall hCl hDa)
  have hB : 0 ≤ B := by
    obtain ⟨_, M, H, hBound, hSum⟩ := hDa
    have hSum_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1), M j :=
      Finset.sum_nonneg fun j hj =>
        hBound.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    exact (add_nonneg hSum_nn hBound.H_nonneg).trans hSum
  refine holderData_congr (fun z _ => ?_)
    (holderData_mono hComp (mul_le_of_le_one_left hB hPNorm))
  rw [hP, (Lemma05NormalShear.hasFDerivAt_unshear ((ha.differentiable one_ne_zero) _)).fderiv,
    (Lemma05NormalShear.hasFDerivAt_unshear ((ha₀.differentiable one_ne_zero) _)).fderiv,
    Lemma05NormalShear.horizontal_shear, Lemma05NormalShear.horizontal_shear]
  change -((fderiv ℝ a (h z) - fderiv ℝ a₀ (h z)).comp h).smulRight (Lemma05NormalShear.axis 2) = _
  ext v i
  simp only [neg_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring


end

end DropFormation.Manuscript.AppA.Lemma05CurvedFlattening
