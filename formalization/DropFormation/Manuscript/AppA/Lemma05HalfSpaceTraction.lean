import DropFormation.Manuscript.AppA.Lemma05AnnularUniform
import DropFormation.Manuscript.AppA.Lemma05LowFrequency
import DropFormation.Manuscript.AppA.Lemma05WallHolder
import DropFormation.Manuscript.AppA.Lemma05FlatVolumeSchauder
import DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
import DropFormation.Manuscript.AppA.Lemma05Statement
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.LpSpace

/-!
# Flat half-space traction correction in Lemma A.5

Constructs the homogeneous half-space Stokes correction `(w, q)` solving
`-η Δ w + ∇ q = 0`, `div w = 0` in `{x₃ > 0}` with prescribed boundary traction `G`
on `{x₃ = 0}` against the outward normal `-e₃`. Proves `C^{k+1,β} × C^{k,β}`
Schauder bounds on `closure {x₃ > 0}`, `L⁶ × H¹ × L²` energy bounds, and the
weak traction identity.
-/

open MeasureTheory Metric Set Filter Topology
open scoped BigOperators ContDiff ENNReal FourierTransform InnerProductSpace LineDeriv SchwartzMap

namespace DropFormation.Manuscript.AppA.Lemma05HalfSpaceTraction

open Lemma05FlatModes Lemma05AnnularKernel Lemma05AnnularFourierConvention
open Lemma05AnnularProfiles Lemma05AnnularTraction Lemma05AnnularUniform
open Lemma05LowFrequency Lemma05WallHolder Lemma05FlatVolumeSchauder
open DropFormation.Manuscript.AppC.Lemma02Stress
open Lemma05ClosedPatchAlgebra Lemma05Statement

noncomputable section

/-! ## Section 1: Half-space geometry and coordinate projections -/

def halfSpace : Set Cartesian := {x : Cartesian | 0 < x 2}

def closedHalfSpace : Set Cartesian := {x : Cartesian | 0 ≤ x 2}

def projPlane (x : Cartesian) : Plane := WithLp.toLp 2 ![x 0, x 1]

def toHalfSpace (x' : Plane) (y : ℝ) : Cartesian := WithLp.toLp 2 ![x' 0, x' 1, y]

def basisVec3 (j : Fin 3) : Cartesian := EuclideanSpace.single j (1 : ℝ)

def coordProjCLM (j : Fin 3) : Cartesian →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).comp
    (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap

@[simp] lemma coordProjCLM_apply (j : Fin 3) (x : Cartesian) : coordProjCLM j x = x j := rfl

def projPlaneCLM : Cartesian →L[ℝ] Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 => coordProjCLM i.castSucc)

@[simp] lemma projPlaneCLM_apply (x : Cartesian) : projPlaneCLM x = projPlane x := by
  ext i; fin_cases i <;> rfl

def toHalfSpaceCLM : Plane × ℝ →L[ℝ] Cartesian :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 =>
      match i with
      | 0 => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
          (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).comp
            (ContinuousLinearMap.fst ℝ Plane ℝ)
      | 1 => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp
          (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).comp
            (ContinuousLinearMap.fst ℝ Plane ℝ)
      | 2 => ContinuousLinearMap.snd ℝ Plane ℝ)

def splitHalfSpaceCLM : Cartesian →L[ℝ] Plane × ℝ :=
  projPlaneCLM.prod (coordProjCLM 2)

def toHalfSpaceCLE : (Plane × ℝ) ≃L[ℝ] Cartesian :=
  ContinuousLinearEquiv.equivOfInverse toHalfSpaceCLM splitHalfSpaceCLM
    (fun p => by
      ext i
      · fin_cases i <;> rfl
      · rfl)
    (fun x => by
      ext i; fin_cases i <;> rfl)

@[simp] lemma toHalfSpaceCLE_apply (x' : Plane) (y : ℝ) :
    toHalfSpaceCLE (x', y) = toHalfSpace x' y := by
  ext i; fin_cases i <;> rfl

@[simp] lemma toHalfSpaceCLE_symm_apply (x : Cartesian) :
    toHalfSpaceCLE.symm x = (projPlane x, x 2) := by
  ext i
  · exact congrFun (congrArg WithLp.ofLp (projPlaneCLM_apply x)) i
  · rfl

lemma convex_closedHalfSpace : Convex ℝ closedHalfSpace := by
  intro x hx y hy a b ha hb _
  change 0 ≤ (a • x + b • y) 2
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

lemma isOpen_halfSpace : IsOpen halfSpace :=
  isOpen_lt continuous_const (coordProjCLM 2).continuous

lemma closure_halfSpace_eq : closure halfSpace = closedHalfSpace := by
  apply Subset.antisymm
  · refine closure_minimal (fun x (hx : 0 < x 2) => ?_)
      (isClosed_le continuous_const (coordProjCLM 2).continuous)
    exact le_of_lt hx
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨toHalfSpace (projPlane x) (x 2 + ε / 2), ?_, ?_⟩
    · change 0 < (toHalfSpace (projPlane x) (x 2 + ε / 2)) 2
      have h2 : (toHalfSpace (projPlane x) (x 2 + ε / 2)) 2 = x 2 + ε / 2 := rfl
      rw [h2]
      linarith [show (0 : ℝ) ≤ x 2 from hx]
    · rw [dist_eq_norm]
      have hDiff : x - toHalfSpace (projPlane x) (x 2 + ε / 2) = (-(ε / 2)) • basisVec3 2 := by
        ext i
        fin_cases i <;> simp [toHalfSpace, projPlane, basisVec3, PiLp.sub_apply, PiLp.smul_apply,
          EuclideanSpace.single]
      rw [hDiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith),
        show ‖basisVec3 2‖ = 1 by simp [basisVec3, PiLp.norm_single], mul_one]
      linarith

lemma uniqueDiffOn_closedHalfSpace : UniqueDiffOn ℝ closedHalfSpace := by
  have hEq : closedHalfSpace = toHalfSpaceCLE '' ((Set.univ : Set Plane) ×ˢ Set.Ici (0 : ℝ)) := by
    ext x
    constructor
    · intro hx
      refine ⟨(projPlane x, x 2), ⟨Set.mem_univ _, hx⟩, ?_⟩
      ext i; fin_cases i <;> rfl
    · rintro ⟨p, ⟨_, hp2⟩, rfl⟩
      exact hp2
  rw [hEq]
  exact toHalfSpaceCLE.uniqueDiffOn_image (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0))

lemma norm_clm_le_sum_basis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m => Cartesian) F) :
    ‖M‖ ≤ ∑ α : Fin m → Fin 3, ‖M (fun i => basisVec3 (α i))‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    fun v => ?_
  have hv (i : Fin m) : v i = ∑ j : Fin 3, ((v i) j) • basisVec3 j := by
    ext k
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, basisVec3, EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hExp : M v = ∑ α : Fin m → Fin 3, (∏ i : Fin m, (v i) (α i)) •
      M (fun i => basisVec3 (α i)) := by
    conv_lhs => rw [show v = fun i => ∑ j ∈ (Finset.univ : Finset (Fin 3)),
      ((v i) j) • basisVec3 j from funext hv]
    change M.toMultilinearMap (fun i => ∑ j ∈ (Finset.univ : Finset (Fin 3)),
      ((v i) j) • basisVec3 j) = _
    rw [M.toMultilinearMap.map_sum_finset (g := fun i j => ((v i) j) • basisVec3 j)
      (A := fun _ => (Finset.univ : Finset (Fin 3)))]
    rw [Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun α _ => ?_
    exact M.toMultilinearMap.map_smul_univ (fun i => (v i) (α i)) (fun i => basisVec3 (α i))
  rw [hExp]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod, mul_comm (‖M fun i => basisVec3 (α i)‖)]
  have hProd : (∏ i : Fin m, |(v i) (α i)|) ≤ ∏ i : Fin m, ‖v i‖ :=
    Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => PiLp.norm_apply_le (v i) (α i)
  exact mul_le_mul_of_nonneg_right hProd (norm_nonneg _)

/-! ## Section 2: Annular planar traction Schwartz symbols, decay, vanishing moments, and L² bounds -/

/-- The smooth radial planar annulus symbol `lpAnnulus 2` as a Schwartz function on `Plane`. -/
def planarAnnulusSchwartz : Symbol :=
  (hasCompactSupport_lpAnnulus 2).toSchwartzMap (contDiff_lpAnnulus 2)

@[simp] lemma planarAnnulusSchwartz_apply (ξ : Plane) :
    planarAnnulusSchwartz ξ = lpAnnulus 2 ξ := rfl

lemma zero_notMem_tsupport_planarAnnulus :
    (0 : Plane) ∉ tsupport (planarAnnulusSchwartz : Plane → ℂ) :=
  zero_notMem_tsupport_lpAnnulus 2

lemma tsupport_planarAnnulus_subset :
    tsupport (planarAnnulusSchwartz : Plane → ℂ) ⊆ closedBall (0 : Plane) 4 :=
  tsupport_lpAnnulus_subset 2

lemma planarAnnulus_eq_zero_of_norm_le {ξ : Plane} (hξ : ‖ξ‖ ≤ 1) :
    planarAnnulusSchwartz ξ = 0 :=
  lpAnnulus_eq_zero_of_norm_le hξ

/-- Smooth radial cutoff equal to `1` on `closedBall 0 1` and supported in `closedBall 0 2`. -/
def planarLowSchwartz : Symbol :=
  ((hasCompactSupport_lpCutoff 2).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (contDiff_lpCutoff 2))

@[simp] lemma planarLowSchwartz_apply (ξ : Plane) :
    planarLowSchwartz ξ = ((lpCutoff 2 ξ : ℝ) : ℂ) := rfl

lemma closedBall_zero_four_min_norm {ξ : Plane} (hξ : ξ ∈ tsupport (lpAnnulus 2)) :
    (1 : ℝ) ≤ ‖ξ‖ := by
  by_contra! h
  have hDisj : Disjoint (ball (0 : Plane) 1) (Function.support (lpAnnulus 2)) := by
    rw [Set.disjoint_left]
    intro z hz hSupp
    exact hSupp (lpAnnulus_eq_zero_of_norm_le (mem_ball_zero_iff.mp hz).le)
  exact Set.disjoint_left.mp (hDisj.closure_right isOpen_ball) (mem_ball_zero_iff.mpr h) hξ

/-- Annular domain `K_ann = {ξ : Plane | 1 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 4}` avoiding `0`. -/
def annularRing : Set Plane := {ξ : Plane | (1 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 4}

lemma isCompact_annularRing : IsCompact annularRing :=
  (isCompact_closedBall (0 : Plane) 4).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    fun _ h => mem_closedBall_zero_iff.mpr h.2

lemma tsupport_lpAnnulus_subset_annularRing : tsupport (lpAnnulus 2) ⊆ annularRing :=
  fun _ hξ => ⟨closedBall_zero_four_min_norm hξ,
    mem_closedBall_zero_iff.mp (tsupport_lpAnnulus_subset 2 hξ)⟩

/-- Schwartz realization of `tractionMatrixEntry` for `θ = lpAnnulus 2`. -/
def tractionSchwartz (output : TractionComponent) (input : Fin 3) {η a : ℝ}
    (hη : 0 < η) (ha : 0 < a) (j : ℕ) (l : Fin 2 → ℕ) (y : ℝ) : Symbol :=
  cutoffDerivativeSymbolSchwartz output isCompact_annularRing tsupport_lpAnnulus_subset_annularRing
    (contDiff_lpAnnulus 2) hη ha zero_lt_one (fun _ h => h.1)
    (fun i => if i.val = input.val then 1 else 0) (if input.val = 2 then 1 else 0) j l y

@[simp] lemma tractionSchwartz_apply (output : TractionComponent) (input : Fin 3) {η a : ℝ}
    (hη : 0 < η) (ha : 0 < a) (j : ℕ) (l : Fin 2 → ℕ) (y : ℝ) (ξ : Plane) :
    tractionSchwartz output input hη ha j l y ξ =
      tractionMatrixEntry output input (lpAnnulus 2) a η j l y ξ := rfl

lemma tractionSchwartz_notMem_zero (output : TractionComponent) (input : Fin 3) {η a : ℝ}
    (hη : 0 < η) (ha : 0 < a) (j : ℕ) (l : Fin 2 → ℕ) (y : ℝ) :
    (0 : Plane) ∉ tsupport ((tractionSchwartz output input hη ha j l y : Symbol) : Plane → ℂ) :=
  cutoffDerivativeSymbolSchwartz_notMem_zero output isCompact_annularRing
    tsupport_lpAnnulus_subset_annularRing (contDiff_lpAnnulus 2) hη ha zero_lt_one
    (fun _ h => h.1) (fun i => if i.val = input.val then 1 else 0)
    (if input.val = 2 then 1 else 0) j l y

/-- Monomial in `Plane = ℝ²` along `Fin n → Plane`. -/
def planarMonomial {n : ℕ} (v : Fin n → Plane) (x : Plane) : ℝ :=
  ∏ i, inner ℝ x (v i)

lemma planar_inverse_iterated_mixed_direction (m : Symbol) {n : ℕ}
    (v : Fin n → Plane) (x : Plane) :
    (𝓕⁻ (∂^{v} m)) x = (-(2 * (Real.pi : ℂ) * Complex.I)) ^ n •
      (planarMonomial v x • (𝓕⁻ m) x) := by
  induction n with
  | zero => simp [planarMonomial]
  | succ n ih =>
    have htemp : (inner ℝ · (v 0)).HasTemperateGrowth := by fun_prop
    have hmonomial : planarMonomial v x =
        inner ℝ x (v 0) * planarMonomial (Fin.tail v) x := by
      unfold planarMonomial
      exact Fin.prod_univ_succ (fun i => inner ℝ x (v i))
    rw [LineDeriv.iteratedLineDerivOp_succ_left, SchwartzMap.fourierInv_lineDerivOp_eq]
    simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htemp]
    rw [ih (Fin.tail v), hmonomial, pow_succ]
    simp only [Complex.real_smul, Complex.ofReal_mul, smul_eq_mul]
    ring

private lemma planar_integral_inverse_eq_at_zero (m : Symbol) :
    (∫ x : Plane, (𝓕⁻ m) x) = m 0 := by
  have h : (𝓕 (𝓕⁻ m) : Symbol) (0 : Plane) = m 0 :=
    congrArg (fun f : Symbol => f 0) (FourierTransform.fourier_fourierInv_eq m)
  rw [SchwartzMap.fourier_coe, Real.fourier_eq'] at h
  simpa only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_smul] using h

lemma planar_inverse_kernel_directionalMoment (m : Symbol)
    (hm : (0 : Plane) ∉ tsupport (m : Plane → ℂ))
    {n : ℕ} (v : Fin n → Plane) :
    Integrable (fun x : Plane => planarMonomial v x • (𝓕⁻ m) x) volume ∧
      (∫ x : Plane, planarMonomial v x • (𝓕⁻ m) x) = 0 := by
  let K : Symbol := 𝓕⁻ (∂^{v} m)
  let P : Plane → ℂ := fun x => planarMonomial v x • (𝓕⁻ m) x
  let c : ℂ := -(2 * (Real.pi : ℂ) * Complex.I)
  have hc : c ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have hcn : c ^ n ≠ 0 := pow_ne_zero _ hc
  have hid (x : Plane) : K x = c ^ n • P x :=
    planar_inverse_iterated_mixed_direction m v x
  have hderiv : (∂^{v} m : Symbol) (0 : Plane) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h =>
      hm (SchwartzMap.tsupport_iteratedLineDerivOp_subset v m h)
  have hK : (∫ x : Plane, K x) = 0 :=
    (planar_integral_inverse_eq_at_zero (∂^{v} m)).trans hderiv
  constructor
  · refine (K.integrable.smul ((c ^ n)⁻¹)).congr ?_
    exact Eventually.of_forall fun x => by
      change (c ^ n)⁻¹ • K x = P x
      rw [hid, smul_smul, inv_mul_cancel₀ hcn, one_smul]
  · have hscaled : c ^ n • (∫ x : Plane, P x) = 0 := by
      rw [← integral_smul]
      exact (integral_congr_ae (Eventually.of_forall fun x => (hid x).symm)).trans hK
    exact (smul_eq_zero.mp hscaled).resolve_left hcn

lemma planar_angular_kernel_directionalMoment (m : Symbol)
    (hm : (0 : Plane) ∉ tsupport (m : Plane → ℂ))
    {n : ℕ} (v : Fin n → Plane) :
    Integrable (fun x : Plane => planarMonomial v x • angularInverse m x) volume ∧
      (∫ x : Plane, planarMonomial v x • angularInverse m x) = 0 := by
  let a : ℝ := (2 * Real.pi)⁻¹
  have ha : 0 < a := inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  let P : Plane → ℂ := fun x => planarMonomial v x • (𝓕⁻ m) x
  obtain ⟨hI, hzero⟩ := planar_inverse_kernel_directionalMoment m hm v
  have hScaled : ∀ x : Plane,
      planarMonomial v x • angularInverse m x =
        (a ^ (2 : ℕ)) • ((a⁻¹ ^ n : ℝ) • P (a • x)) := by
    intro x
    have hMon : planarMonomial v (a • x) = a ^ n * planarMonomial v x := by
      simp only [planarMonomial, real_inner_smul_left, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [angularInverse_eq_scaled_inverse, ← SchwartzMap.fourierInv_coe]
    have hA : (a⁻¹ ^ n : ℝ) * (a ^ n : ℝ) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ ha.ne', one_pow]
    have hEq : (2 * Real.pi)⁻¹ = a := rfl
    have h2 : ((2 * Real.pi) ^ (2 : ℕ))⁻¹ = a ^ (2 : ℕ) := by rw [← inv_pow]
    have hPA : P (a • x) = (a ^ n * planarMonomial v x) • (𝓕⁻ m) (a • x) := by
      dsimp only [P]; rw [hMon]
    rw [hPA, h2, hEq, ← smul_assoc (a⁻¹ ^ n : ℝ), smul_eq_mul, ← mul_assoc, hA, one_mul, smul_comm]
  have hIntP : Integrable (fun x : Plane => P (a • x)) volume := hI.comp_smul ha.ne'
  constructor
  · refine ((hIntP.smul (a⁻¹ ^ n : ℝ)).smul (a ^ (2 : ℕ))).congr ?_
    exact Eventually.of_forall fun x => (hScaled x).symm
  · have hEqInt : (∫ x : Plane, planarMonomial v x • angularInverse m x) =
        (a ^ (2 : ℕ)) • ((a⁻¹ ^ n : ℝ) • ∫ x : Plane, P (a • x)) := by
      rw [← integral_smul, ← integral_smul]
      exact integral_congr_ae (Eventually.of_forall hScaled)
    rw [hEqInt, Measure.integral_comp_smul_of_nonneg (volume : Measure Plane) P a (hR := ha.le)]
    rw [show ∫ x : Plane, P x = 0 from hzero, smul_zero, smul_zero, smul_zero]

lemma tractionKernel_angular_moment (output : TractionComponent) (input : Fin 3)
    {η a : ℝ} (hη : 0 < η) (ha : 0 < a) (j : ℕ) (l : Fin 2 → ℕ) (y : ℝ)
    {m : ℕ} (v : Fin m → Plane) :
    Integrable (fun z' : Plane =>
      (∏ r : Fin m, inner ℝ z' (v r)) •
        angularInverse (tractionMatrixEntry output input (lpAnnulus 2) a η j l y) z') volume ∧
      (∫ z' : Plane, (∏ r : Fin m, inner ℝ z' (v r)) •
        angularInverse (tractionMatrixEntry output input (lpAnnulus 2) a η j l y) z') = 0 := by
  exact planar_angular_kernel_directionalMoment (tractionSchwartz output input hη ha j l y)
    (tractionSchwartz_notMem_zero output input hη ha j l y) v

lemma tractionKernel_l1_le (order : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (output : TractionComponent) (input : Fin 3) (j : ℕ) (l : Fin 2 → ℕ),
      j + ∑ i, l i = order → ∀ (n : ℤ) (y : ℝ), 0 ≤ y →
        (∫ x : Plane, ‖angularInverse (tractionMatrixEntry output input (lpAnnulus 2)
          ((2 : ℝ) ^ n) η j l y) x‖) ≤
        C * (2 : ℝ) ^ (output.degree j l * n) * Real.exp (-(1 / 2 : ℝ) * ((2 : ℝ) ^ n * y)) :=
  integral_norm_annular_traction_uniform_le order isCompact_annularRing
    tsupport_lpAnnulus_subset_annularRing (contDiff_lpAnnulus 2) hη zero_lt_one (fun _ h => h.1)

lemma tractionKernel_decay_uniform (order : ℕ) {η : ℝ} (hη : 0 < η) (N : ℕ) (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (output : TractionComponent) (input : Fin 3) (j : ℕ) (l : Fin 2 → ℕ),
      j + ∑ i, l i ≤ order → ∀ {a : ℝ}, 0 < a → ∀ (y : ℝ), 0 ≤ y → ∀ (x : Plane),
        ‖angularInverse (tractionMatrixEntry output input (lpAnnulus 2) a η j l y) x‖ ≤
          C * Real.exp (-(1 / 2 : ℝ) * (a * y)) *
            a ^ ((2 : ℤ) + output.degree j l) / (1 + a * ‖x‖) ^ N := by
  classical
  let hEx (output : TractionComponent) (input : Fin 3) (j : ℕ) (l : Fin 2 → ℕ) :=
    norm_annular_traction_entry_le output input isCompact_annularRing
      tsupport_lpAnnulus_subset_annularRing (contDiff_lpAnnulus 2) hη zero_lt_one (fun _ h => h.1)
      j l N hN
  let compOf : Fin 4 → TractionComponent := fun i =>
    match i with
    | 0 => .tangential 0
    | 1 => .tangential 1
    | 2 => .normal
    | 3 => .pressure
  let lOf (l₀ l₁ : ℕ) : Fin 2 → ℕ := ![l₀, l₁]
  let idxType := Fin 4 × Fin 3 × Fin (order + 1) × Fin (order + 1) × Fin (order + 1)
  let C_idx (q : idxType) : ℝ :=
    Classical.choose (hEx (compOf q.1) q.2.1 q.2.2.1.val (lOf q.2.2.2.1.val q.2.2.2.2.val))
  have hC_idx (q : idxType) :=
    Classical.choose_spec (hEx (compOf q.1) q.2.1 q.2.2.1.val (lOf q.2.2.2.1.val q.2.2.2.2.val))
  let C : ℝ := ∑ q : idxType, C_idx q
  have hC : 0 ≤ C := Finset.sum_nonneg fun q _ => (hC_idx q).1
  refine ⟨C, hC, ?_⟩
  intro output input j l hjl a ha y hy x
  have hj_lt : j < order + 1 := by omega
  have hl0_lt : l 0 < order + 1 := by
    have : l 0 ≤ ∑ i : Fin 2, l i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
    omega
  have hl1_lt : l 1 < order + 1 := by
    have : l 1 ≤ ∑ i : Fin 2, l i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 1)
    omega
  obtain ⟨c, hc⟩ : ∃ c : Fin 4, compOf c = output := by
    cases output with
    | tangential i =>
      fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    | normal => exact ⟨2, rfl⟩
    | pressure => exact ⟨3, rfl⟩
  let q₀ : idxType := (c, input, ⟨j, hj_lt⟩, ⟨l 0, hl0_lt⟩, ⟨l 1, hl1_lt⟩)
  have hl_eq : lOf (l 0) (l 1) = l := by ext i; fin_cases i <;> rfl
  have hSpec := (hC_idx q₀).2 ha y hy x
  change ‖angularInverse (tractionMatrixEntry (compOf q₀.1) q₀.2.1 (lpAnnulus 2) a η
        q₀.2.2.1.val (lOf q₀.2.2.2.1.val q₀.2.2.2.2.val) y) x‖ ≤
      C_idx q₀ * Real.exp (-(1 / 2 : ℝ) * (a * y)) *
        a ^ ((2 : ℤ) + (compOf q₀.1).degree q₀.2.2.1.val (lOf q₀.2.2.2.1.val q₀.2.2.2.2.val)) /
      (1 + a * ‖x‖) ^ N at hSpec
  have hSpec' : ‖angularInverse (tractionMatrixEntry output input (lpAnnulus 2) a η j l y) x‖ ≤
      C_idx q₀ * Real.exp (-(1 / 2 : ℝ) * (a * y)) *
        a ^ ((2 : ℤ) + output.degree j l) / (1 + a * ‖x‖) ^ N := by
    simpa only [q₀, hc, hl_eq] using hSpec
  have hLe : C_idx q₀ ≤ C :=
    Finset.single_le_sum (fun q _ => (hC_idx q).1) (Finset.mem_univ q₀)
  refine hSpec'.trans ?_
  gcongr

/-! ### Planar L² Young and Plancherel multiplier inequalities -/

/-- Young's `L¹ * L² → L²` bound on `Plane = ℝ²` for integrable kernels. -/
lemma planarConvolution_l1_l2_le {K G : Plane → ℂ}
    (hK : Integrable K volume) (hG : MemLp G 2 volume) :
    MemLp (planarConvolution K G) 2 volume ∧
      eLpNorm (planarConvolution K G) 2 volume ≤
        ENNReal.ofReal (∫ z : Plane, ‖K z‖) * eLpNorm G 2 volume := by
  have hMeas : AEStronglyMeasurable (planarConvolution K G) volume :=
    (hK.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ)
      hG.aestronglyMeasurable).integral_prod_right'
  have hG2 : Integrable (fun x : Plane => ‖G x‖ ^ (2 : ℕ)) volume :=
    (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG
  have hK1_nn : 0 ≤ ∫ z : Plane, ‖K z‖ := integral_nonneg fun z => norm_nonneg _
  have hProd : Integrable (fun p : Plane × Plane => ‖K p.2‖ * ‖G (p.1 - p.2)‖ ^ (2 : ℕ))
      (volume.prod volume) :=
    hK.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hG2
  have hFubini : (∫ x : Plane, ∫ z : Plane, ‖K z‖ * ‖G (x - z)‖ ^ (2 : ℕ)) =
      (∫ z : Plane, ‖K z‖) * ∫ x : Plane, ‖G x‖ ^ (2 : ℕ) := by
    rw [integral_integral_swap hProd]
    simp_rw [integral_const_mul, integral_sub_right_eq_self (fun x => ‖G x‖ ^ (2 : ℕ))]
    exact integral_mul_const _ _
  have hConj : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hAE_slice : ∀ᵐ x ∂volume, Integrable (fun z : Plane => ‖K z‖ * ‖G (x - z)‖ ^ (2 : ℕ)) volume :=
    (integrable_prod_iff hProd.aestronglyMeasurable).mp hProd |>.1
  have hPoint_sq : ∀ᵐ x ∂volume, ‖planarConvolution K G x‖ ^ (2 : ℕ) ≤
      (∫ z : Plane, ‖K z‖) * ∫ z : Plane, ‖K z‖ * ‖G (x - z)‖ ^ (2 : ℕ) := by
    filter_upwards [hAE_slice] with x hx
    let u : Plane → ℝ := fun z => Real.sqrt ‖K z‖
    let v : Plane → ℝ := fun z => Real.sqrt ‖K z‖ * ‖G (x - z)‖
    have hu_mem : MemLp u 2 volume := by
      refine (memLp_two_iff_integrable_sq_norm
        (Real.continuous_sqrt.comp_aestronglyMeasurable hK.aestronglyMeasurable.norm)).mpr ?_
      refine hK.norm.congr (Eventually.of_forall fun z => ?_)
      dsimp only [u]
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _)]
    have hv_mem : MemLp v 2 volume := by
      have hv_meas : AEStronglyMeasurable v volume :=
        (Real.continuous_sqrt.comp_aestronglyMeasurable hK.aestronglyMeasurable.norm).mul
          (hG.aestronglyMeasurable.comp_quasiMeasurePreserving
            ((volume : Measure Plane).measurePreserving_sub_left x).quasiMeasurePreserving).norm
      refine (memLp_two_iff_integrable_sq_norm hv_meas).mpr ?_
      refine hx.congr (Eventually.of_forall fun z => ?_)
      simp only [v, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (norm_nonneg _), mul_pow, Real.sq_sqrt (norm_nonneg _)]
    have huv_int : Integrable (fun z : Plane => u z * v z) volume := hu_mem.integrable_mul hv_mem
    have hK_mul_int : Integrable (fun z : Plane => K z * G (x - z)) volume := by
      refine huv_int.norm.mono' (hK.aestronglyMeasurable.mul
        (hG.aestronglyMeasurable.comp_quasiMeasurePreserving
          ((volume : Measure Plane).measurePreserving_sub_left x).quasiMeasurePreserving)) ?_
      refine Eventually.of_forall fun z => ?_
      rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))]
      rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have hu_ofReal : MemLp u (ENNReal.ofReal 2) volume := by
      simpa only [ENNReal.ofReal_ofNat] using hu_mem
    have hv_ofReal : MemLp v (ENNReal.ofReal 2) volume := by
      simpa only [ENNReal.ofReal_ofNat] using hv_mem
    have hCS := integral_mul_norm_le_Lp_mul_Lq hConj hu_ofReal hv_ofReal
    have huv_abs : Integrable (fun z : Plane => ‖u z‖ * ‖v z‖) volume :=
      (hu_mem.norm.integrable_mul hv_mem.norm)
    have hSqrt : ‖planarConvolution K G x‖ ≤
        (∫ z : Plane, ‖K z‖) ^ (1 / 2 : ℝ) *
          (∫ z : Plane, ‖K z‖ * ‖G (x - z)‖ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
      have h1 : ‖planarConvolution K G x‖ ≤ ∫ z : Plane, ‖u z‖ * ‖v z‖ := by
        change ‖∫ z : Plane, K z * G (x - z)‖ ≤ _
        refine (norm_integral_le_integral_norm _).trans (integral_mono hK_mul_int.norm huv_abs fun z => ?_)
        rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
        dsimp only [u, v]
        rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      refine h1.trans (hCS.trans_eq ?_)
      congr 1
      · congr 1
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only [u]
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two,
          Real.sq_sqrt (norm_nonneg _)]
      · congr 1
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only [v]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (norm_nonneg _),
          Real.rpow_two, mul_pow, Real.sq_sqrt (norm_nonneg _)]
    have hSqPow := pow_le_pow_left₀ (norm_nonneg _) hSqrt 2
    refine hSqPow.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (integral_nonneg fun z => norm_nonneg _),
      ← Real.rpow_mul (integral_nonneg fun z => mul_nonneg (norm_nonneg _) (sq_nonneg _))]
    norm_num
  have hRHS_int : Integrable (fun x : Plane =>
      (∫ z : Plane, ‖K z‖) * ∫ z : Plane, ‖K z‖ * ‖G (x - z)‖ ^ (2 : ℕ)) volume :=
    (hProd.integral_prod_left).const_mul _
  have hConv_sq : Integrable (fun x : Plane => ‖planarConvolution K G x‖ ^ (2 : ℕ)) volume :=
    hRHS_int.mono' (hMeas.norm.pow 2) (by
      filter_upwards [hPoint_sq] with x hx
      rwa [Real.norm_of_nonneg (sq_nonneg _)])
  have hMem : MemLp (planarConvolution K G) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hMeas).mpr hConv_sq
  refine ⟨hMem, ?_⟩
  have hIntLe : (∫ x : Plane, ‖planarConvolution K G x‖ ^ (2 : ℕ)) ≤
      (∫ z : Plane, ‖K z‖) ^ (2 : ℕ) * ∫ x : Plane, ‖G x‖ ^ (2 : ℕ) := by
    calc
      ∫ x : Plane, ‖planarConvolution K G x‖ ^ (2 : ℕ)
          ≤ ∫ x : Plane, (∫ z : Plane, ‖K z‖) * ∫ z : Plane, ‖K z‖ * ‖G (x - z)‖ ^ (2 : ℕ) :=
        integral_mono_ae hConv_sq hRHS_int hPoint_sq
      _ = (∫ z : Plane, ‖K z‖) * ∫ x : Plane, ∫ z : Plane, ‖K z‖ * ‖G (x - z)‖ ^ (2 : ℕ) :=
        integral_const_mul _ _
      _ = (∫ z : Plane, ‖K z‖) ^ (2 : ℕ) * ∫ x : Plane, ‖G x‖ ^ (2 : ℕ) := by
        rw [hFubini]; ring
  have hLHS_eq : (eLpNorm (planarConvolution K G) 2 volume).toReal =
      (∫ x : Plane, ‖planarConvolution K G x‖ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
    have h2 := lpNorm_eq_integral_norm_rpow_toReal (f := planarConvolution K G)
      (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num : 0 < (2 : ℝ))) ENNReal.ofReal_ne_top hMeas
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] at h2
    simp only [lpNorm, hMeas, ↓reduceIte, Real.rpow_two, ← one_div] at h2
    exact h2
  have hRHS_eq : (eLpNorm G 2 volume).toReal =
      (∫ x : Plane, ‖G x‖ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
    have h2 := lpNorm_eq_integral_norm_rpow_toReal (f := G)
      (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num : 0 < (2 : ℝ))) ENNReal.ofReal_ne_top
      hG.aestronglyMeasurable
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] at h2
    simp only [lpNorm, hG.aestronglyMeasurable, ↓reduceIte, Real.rpow_two, ← one_div] at h2
    exact h2
  have hToReal : (eLpNorm (planarConvolution K G) 2 volume).toReal ≤
      (∫ z : Plane, ‖K z‖) * (eLpNorm G 2 volume).toReal := by
    rw [hLHS_eq, hRHS_eq]
    have hRpow := Real.rpow_le_rpow (integral_nonneg fun x => sq_nonneg _) hIntLe (by norm_num : 0 ≤ (1 / 2 : ℝ))
    refine hRpow.trans_eq ?_
    rw [Real.mul_rpow (sq_nonneg _) (integral_nonneg fun x => sq_nonneg _),
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hK1_nn]
    norm_num
  rw [← ENNReal.ofReal_toReal hMem.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hG.eLpNorm_ne_top,
    ← ENNReal.ofReal_mul hK1_nn]
  exact ENNReal.ofReal_le_ofReal hToReal

set_option maxHeartbeats 800000 in
/-- Plancherel `L²(Plane)` multiplier bound: `(angularInverse m) ⋆ G` has `L²` norm
at most `(sup ‖m‖) * ‖G‖_{L²}`. -/
lemma planarConvolution_angularInverse_l2_le (m : Symbol) {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ ξ : Plane, ‖m ξ‖ ≤ B) {G : Plane → ℂ} (hG : MemLp G 2 volume) :
    MemLp (planarConvolution (angularInverse m) G) 2 volume ∧
      eLpNorm (planarConvolution (angularInverse m) G) 2 volume ≤
        ENNReal.ofReal B * eLpNorm G 2 volume := by
  have hK_int : Integrable (angularInverse (m : Plane → ℂ)) volume := integrable_angularInverse m
  obtain ⟨hConv_mem, _⟩ := planarConvolution_l1_l2_le hK_int hG
  refine ⟨hConv_mem, ?_⟩
  let scale : Plane → Plane := fun ξ => (2 * Real.pi) • ξ
  have hScale : scale.HasTemperateGrowth := by
    have : scale = (2 * Real.pi) • ContinuousLinearMap.id ℝ Plane := rfl
    rw [this]; fun_prop
  have hUpper : ∃ (k : ℕ) (C : ℝ), ∀ x : Plane, ‖x‖ ≤ C * (1 + ‖scale x‖) ^ k :=
    ⟨1, 1, fun x => by
      rw [pow_one, one_mul]
      have h1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      calc
        ‖x‖ ≤ (2 * Real.pi) * ‖x‖ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (norm_nonneg x)
        _ = ‖scale x‖ := by
          simp only [scale, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
        _ ≤ 1 + ‖scale x‖ := le_add_of_nonneg_left zero_le_one⟩
  let mTilde : Symbol := SchwartzMap.compCLM ℂ hScale hUpper m
  have hmTilde_bd (ξ : Plane) : ‖mTilde ξ‖ ≤ B := hm (scale ξ)
  let K_sch : Symbol := 𝓕⁻ mTilde
  have hK_sch_eq (x : Plane) : K_sch x = angularInverse m x := by
    rw [angularInverse_eq_inverse_frequency_dilate, SchwartzMap.fourierInv_coe]
    rfl
  have hK_l2 : MemLp (angularInverse (m : Plane → ℂ)) 2 volume := memLp_angularInverse m 2
  have hConv_int_at {H : Plane → ℂ} (hH : MemLp H 2 volume) (x : Plane) :
      Integrable (fun z : Plane => angularInverse (m : Plane → ℂ) z * H (x - z)) volume :=
    hK_l2.integrable_mul (hH.comp_measurePreserving ((volume : Measure Plane).measurePreserving_sub_left x))
  let toConv (G_lp : Lp ℂ 2 (volume : Measure Plane)) : Lp ℂ 2 (volume : Measure Plane) :=
    (planarConvolution_l1_l2_le hK_int (Lp.memLp G_lp)).1.toLp
      (planarConvolution (angularInverse m) G_lp)
  let convOp : Lp ℂ 2 (volume : Measure Plane) →L[ℝ] Lp ℂ 2 (volume : Measure Plane) :=
    LinearMap.mkContinuous
      { toFun := toConv
        map_add' := fun G1 G2 => by
          apply Lp.ext
          have h1 := (planarConvolution_l1_l2_le hK_int (Lp.memLp G1)).1.coeFn_toLp
          have h2 := (planarConvolution_l1_l2_le hK_int (Lp.memLp G2)).1.coeFn_toLp
          have h12 := (planarConvolution_l1_l2_le hK_int (Lp.memLp (G1 + G2))).1.coeFn_toLp
          filter_upwards [h1, h2, h12, Lp.coeFn_add (toConv G1) (toConv G2)] with x hx1 hx2 hx12 hAdd
          have hAE : (fun z => angularInverse (m : Plane → ℂ) z * ((G1 + G2 : Lp ℂ 2 volume) (x - z))) =ᵐ[volume]
              fun z => angularInverse (m : Plane → ℂ) z * (G1 (x - z) + G2 (x - z)) := by
            have hS := ((volume : Measure Plane).measurePreserving_sub_left x).quasiMeasurePreserving.ae
              (Lp.coeFn_add G1 G2)
            filter_upwards [hS] with z hz
            rw [hz, Pi.add_apply]
          have hPt : planarConvolution (angularInverse m) (G1 + G2 : Lp ℂ 2 volume) x =
              planarConvolution (angularInverse m) G1 x + planarConvolution (angularInverse m) G2 x := by
            change (∫ z : Plane, angularInverse (m : Plane → ℂ) z * ((G1 + G2 : Lp ℂ 2 volume) (x - z))) = _
            rw [integral_congr_ae hAE]
            have hAddZ : (fun z : Plane => angularInverse (m : Plane → ℂ) z * (G1 (x - z) + G2 (x - z))) =
                fun z => angularInverse (m : Plane → ℂ) z * G1 (x - z) +
                  angularInverse (m : Plane → ℂ) z * G2 (x - z) := by
              ext z; ring
            rw [hAddZ, integral_add (hConv_int_at (Lp.memLp G1) x) (hConv_int_at (Lp.memLp G2) x)]
            rfl
          change toConv (G1 + G2) x = (toConv G1 + toConv G2) x
          rw [hAdd]
          change (planarConvolution_l1_l2_le hK_int (Lp.memLp (G1 + G2))).1.toLp _ x =
            toConv G1 x + toConv G2 x
          rw [hx12, hPt, ← hx1, ← hx2]
        map_smul' := fun r G1 => by
          apply Lp.ext
          have h1 := (planarConvolution_l1_l2_le hK_int (Lp.memLp G1)).1.coeFn_toLp
          have hr1 := (planarConvolution_l1_l2_le hK_int (Lp.memLp (r • G1))).1.coeFn_toLp
          filter_upwards [h1, hr1, Lp.coeFn_smul r (toConv G1)] with x hx1 hrx hSmul
          have hAE : (fun z => angularInverse (m : Plane → ℂ) z * ((r • G1 : Lp ℂ 2 volume) (x - z))) =ᵐ[volume]
              fun z => r • (angularInverse (m : Plane → ℂ) z * G1 (x - z)) := by
            have hS := ((volume : Measure Plane).measurePreserving_sub_left x).quasiMeasurePreserving.ae
              (Lp.coeFn_smul r G1)
            filter_upwards [hS] with z hz
            rw [hz, Pi.smul_apply, Complex.real_smul, Complex.real_smul]
            ring
          have hPt : planarConvolution (angularInverse m) (r • G1 : Lp ℂ 2 volume) x =
              r • planarConvolution (angularInverse m) G1 x := by
            change (∫ z : Plane, angularInverse (m : Plane → ℂ) z * ((r • G1 : Lp ℂ 2 volume) (x - z))) = _
            rw [integral_congr_ae hAE, integral_smul]
            rfl
          change toConv (r • G1) x = (r • toConv G1) x
          rw [hSmul]
          change (planarConvolution_l1_l2_le hK_int (Lp.memLp (r • G1))).1.toLp _ x = r • toConv G1 x
          rw [hrx, hPt, ← hx1] }
      (∫ z : Plane, ‖angularInverse (m : Plane → ℂ) z‖)
      (fun G_lp => by
        have hBd := (planarConvolution_l1_l2_le hK_int (Lp.memLp G_lp)).2
        have hNorm1 : ‖toConv G_lp‖ =
            (eLpNorm (planarConvolution (angularInverse m) G_lp) 2 volume).toReal := by
          rw [Lp.norm_def]
          congr 1
          exact eLpNorm_congr_ae (planarConvolution_l1_l2_le hK_int (Lp.memLp G_lp)).1.coeFn_toLp
        change ‖toConv G_lp‖ ≤ _
        rw [hNorm1]
        have hK1_nn : 0 ≤ ∫ z : Plane, ‖angularInverse (m : Plane → ℂ) z‖ :=
          integral_nonneg fun z => norm_nonneg _
        have hToReal : (eLpNorm (planarConvolution (angularInverse m) G_lp) 2 volume).toReal ≤
            (∫ z : Plane, ‖angularInverse (m : Plane → ℂ) z‖) * ‖G_lp‖ := by
          have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top G_lp)) hBd
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK1_nn, ← Lp.norm_def] at h
        exact hToReal)
  have hOp_bound : ∀ G_lp : Lp ℂ 2 (volume : Measure Plane), ‖convOp G_lp‖ ≤ B * ‖G_lp‖ := by
    intro G_lp
    have hDense : DenseRange (SchwartzMap.toLpCLM ℂ (E := Plane) ℂ 2 volume) :=
      SchwartzMap.denseRange_toLpCLM (μ := volume) ENNReal.ofNat_ne_top
    refine DenseRange.induction_on hDense G_lp
      (isClosed_le convOp.continuous.norm (continuous_const.mul continuous_norm)) fun g => ?_
    have hK_conv_eq :
        convOp (SchwartzMap.toLpCLM ℂ ℂ 2 volume g) =
          (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) K_sch g).toLp 2 := by
      apply Lp.ext
      have hL := (planarConvolution_l1_l2_le hK_int (Lp.memLp (SchwartzMap.toLpCLM ℂ ℂ 2 volume g))).1.coeFn_toLp
      have hR := (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) K_sch g).coeFn_toLp 2 volume
      filter_upwards [hL, hR] with x hxL hxR
      change toConv (SchwartzMap.toLpCLM ℂ ℂ 2 volume g) x = _
      rw [hxL, hxR, SchwartzMap.convolution_apply]
      change (∫ z : Plane, angularInverse (m : Plane → ℂ) z *
          ((SchwartzMap.toLpCLM ℂ ℂ 2 volume g : Lp ℂ 2 volume) (x - z))) =
        ∫ z : Plane, K_sch z * g (x - z)
      refine integral_congr_ae ?_
      have hSub := ((volume : Measure Plane).measurePreserving_sub_left x).quasiMeasurePreserving.ae
        (g.coeFn_toLp 2 volume)
      filter_upwards [hSub] with z hz
      rw [← hK_sch_eq z]
      change K_sch z * (g.toLp 2 volume) (x - z) = K_sch z * g (x - z)
      rw [hz]
    rw [hK_conv_eq, ← MeasureTheory.Lp.norm_fourier_eq, SchwartzMap.toLp_fourier_eq,
      SchwartzMap.fourier_convolution]
    have hPair_le : ‖(SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
        (𝓕 K_sch) (𝓕 g)).toLp 2‖ ≤ B * ‖(𝓕 g).toLp 2‖ := by
      have hEqF : 𝓕 K_sch = mTilde := FourierTransform.fourier_fourierInv_eq mTilde
      have hENorm : eLpNorm ((SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
          (𝓕 K_sch) (𝓕 g)).toLp 2) 2 volume ≤
          ENNReal.ofReal B * eLpNorm ((𝓕 g).toLp 2) 2 volume := by
        rw [eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ 2 volume),
          eLpNorm_congr_ae (SchwartzMap.coeFn_toLp (𝓕 g) 2 volume)]
        have hSmulEq : ENNReal.ofReal B * eLpNorm ((𝓕 g : Symbol) : Plane → ℂ) 2 volume =
            eLpNorm (B • ((𝓕 g : Symbol) : Plane → ℂ)) 2 volume := by
          rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg hB]
        rw [hSmulEq]
        refine eLpNorm_mono_ae (Eventually.of_forall fun ξ => ?_)
        change ‖((𝓕 K_sch) ξ * (𝓕 g) ξ)‖ ≤ ‖B • ((𝓕 g : Symbol) ξ)‖
        rw [hEqF, norm_mul, norm_smul, Real.norm_of_nonneg hB]
        exact mul_le_mul_of_nonneg_right (hmTilde_bd ξ) (norm_nonneg _)
      have hTR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) hENorm
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, ← Lp.norm_def, ← Lp.norm_def] at hTR
    refine hPair_le.trans_eq ?_
    congr 1
    rw [← SchwartzMap.toLp_fourier_eq]
    exact MeasureTheory.Lp.norm_fourier_eq _
  have hG_lp_eq := hOp_bound (hG.toLp G)
  have hOut_ae : convOp (hG.toLp G) =ᵐ[volume] planarConvolution (angularInverse m) G := by
    have h1 := (planarConvolution_l1_l2_le hK_int (Lp.memLp (hG.toLp G))).1.coeFn_toLp
    filter_upwards [h1] with x hx
    change toConv (hG.toLp G) x = _
    rw [hx]
    change (∫ z : Plane, angularInverse (m : Plane → ℂ) z * (hG.toLp G : Lp ℂ 2 volume) (x - z)) =
      ∫ z : Plane, angularInverse (m : Plane → ℂ) z * G (x - z)
    refine integral_congr_ae ?_
    have hSub := ((volume : Measure Plane).measurePreserving_sub_left x).quasiMeasurePreserving.ae
      (hG.coeFn_toLp)
    filter_upwards [hSub] with z hz
    rw [hz]
  have hLHS : ‖convOp (hG.toLp G)‖ = (eLpNorm (planarConvolution (angularInverse m) G) 2 volume).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hOut_ae]
  have hRHS : ‖hG.toLp G‖ = (eLpNorm G 2 volume).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hG.coeFn_toLp]
  rw [hLHS, hRHS] at hG_lp_eq
  rw [← ENNReal.ofReal_toReal hConv_mem.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hG.eLpNorm_ne_top,
    ← ENNReal.ofReal_mul hB]
  exact ENNReal.ofReal_le_ofReal hG_lp_eq

/-! ## Section 3: Dyadic traction blocks, smooth derivatives, and Hölder reconstruction -/

/-- Enlarged radial annular cutoff equal to `1` on `{1 ≤ ‖ξ‖ ≤ 4}` and supported in `{1/2 ≤ ‖ξ‖ ≤ 8}`. -/
def enlargedAnnulusFn (ξ : Plane) : ℂ :=
  ((lpCutoff 2 ((4 : ℝ)⁻¹ • ξ) - lpCutoff 2 ((2 : ℝ) • ξ) : ℝ) : ℂ)

lemma contDiff_enlargedAnnulusFn : ContDiff ℝ ∞ enlargedAnnulusFn :=
  Complex.ofRealCLM.contDiff.comp
    (((contDiff_lpCutoff 2).comp (contDiff_id.const_smul (4 : ℝ)⁻¹)).sub
      ((contDiff_lpCutoff 2).comp (contDiff_id.const_smul (2 : ℝ))))

lemma tsupport_enlargedAnnulusFn_subset :
    tsupport enlargedAnnulusFn ⊆ closedBall (0 : Plane) 8 := by
  refine closure_minimal (fun ξ hξ => ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra! h
  apply hξ
  have h1 : 2 ≤ ‖(4 : ℝ)⁻¹ • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have h2 : 2 ≤ ‖(2 : ℝ) • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  simp [enlargedAnnulusFn, lpCutoff_eq_zero h1, lpCutoff_eq_zero h2]

def enlargedAnnulusSchwartz : Symbol :=
  (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 8)
    (fun _ hx => tsupport_enlargedAnnulusFn_subset (subset_closure hx))).toSchwartzMap
    contDiff_enlargedAnnulusFn

@[simp] lemma enlargedAnnulusSchwartz_apply (ξ : Plane) :
    enlargedAnnulusSchwartz ξ = enlargedAnnulusFn ξ := rfl

lemma enlargedAnnulusSchwartz_norm_le_one (ξ : Plane) : ‖enlargedAnnulusSchwartz ξ‖ ≤ 1 := by
  rw [enlargedAnnulusSchwartz_apply, enlargedAnnulusFn, Complex.norm_real, Real.norm_eq_abs]
  have hL := lpCutoff_nonneg 2 ((4 : ℝ)⁻¹ • ξ)
  have hU := lpCutoff_le_one 2 ((4 : ℝ)⁻¹ • ξ)
  have hL2 := lpCutoff_nonneg 2 ((2 : ℝ) • ξ)
  have hU2 := lpCutoff_le_one 2 ((2 : ℝ) • ξ)
  rw [abs_le]
  constructor <;> linarith

lemma enlargedAnnulusSchwartz_eq_one_of_mem {ξ : Plane} (h1 : 1 ≤ ‖ξ‖) (h4 : ‖ξ‖ ≤ 4) :
    enlargedAnnulusSchwartz ξ = 1 := by
  have hA : ‖(4 : ℝ)⁻¹ • ξ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
  have hB : 2 ≤ ‖(2 : ℝ) • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
  simp [enlargedAnnulusSchwartz_apply, enlargedAnnulusFn, lpCutoff_eq_one hA, lpCutoff_eq_zero hB]

lemma enlargedAnnulusSchwartz_notMem_zero :
    (0 : Plane) ∉ tsupport (enlargedAnnulusSchwartz : Plane → ℂ) := by
  intro h0
  have hDisj : Disjoint (ball (0 : Plane) (1 / 2 : ℝ)) (Function.support enlargedAnnulusFn) := by
    rw [Set.disjoint_left]
    intro ξ hξ hSupp
    have hlt : ‖ξ‖ < 1 / 2 := mem_ball_zero_iff.mp hξ
    have hA : ‖(4 : ℝ)⁻¹ • ξ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
    have hB : ‖(2 : ℝ) • ξ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
    exact hSupp (by simp [enlargedAnnulusFn, lpCutoff_eq_one hA, lpCutoff_eq_one hB])
  exact Set.disjoint_left.mp (hDisj.closure_right isOpen_ball)
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)) h0

/-- Tangential multi-index increment for `i : Fin 2`. -/
def bumpCoord (l : Fin 2 → ℕ) (i : Fin 2) : Fin 2 → ℕ :=
  Function.update l i (l i + 1)

lemma tractionMatrixEntry_bumpCoord (output : TractionComponent) (input : Fin 3)
    (θ : Plane → ℂ) (a η : ℝ) (j : ℕ) (l : Fin 2 → ℕ) (i : Fin 2) (y : ℝ) (ξ : Plane) :
    tractionMatrixEntry output input θ a η j (bumpCoord l i) y ξ =
      (Complex.I * (ξ i : ℂ)) * tractionMatrixEntry output input θ a η j l y ξ := by
  simp only [tractionMatrixEntry, cutoffDerivativeSymbol]
  by_cases hξ : ξ = 0
  · subst hξ
    simp
  · simp only [dite_eq_left hξ]
    have hFac : tangentialDerivativeFactor (ofCartesian ξ hξ) (bumpCoord l i) =
        (Complex.I * (ξ i : ℂ)) * tangentialDerivativeFactor (ofCartesian ξ hξ) l := by
      fin_cases i
      · simp only [Fin.zero_eta, tangentialDerivativeFactor, bumpCoord, Fin.prod_univ_two,
          Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
          ofCartesian_component, pow_succ']
        ring
      · simp only [Fin.mk_one, tangentialDerivativeFactor, bumpCoord, Fin.prod_univ_two,
          Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
          ofCartesian_component, pow_succ']
        ring
    rw [hFac]
    ring

private lemma contDiff_decayingMode (t : ℝ) (A B : ℂ) :
    ContDiff ℝ ∞ (decayingMode t A B) := by
  have hPoly : ContDiff ℝ ∞ (fun y : ℝ => A + (y : ℂ) * B) :=
    contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hExp : ContDiff ℝ ∞ (fun y : ℝ => ((Real.exp (-t * y) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (ContDiff.exp (contDiff_const.mul contDiff_id))
  exact hPoly.mul hExp

/-- Normal and tangential `HasFDerivAt` for the annular traction kernel `(y, z') ↦ K_j,l(y, z')`
at any point `(y₀, z₀') : ℝ × Plane`. -/
lemma tractionKernel_hasFDerivAt (output : TractionComponent) (input : Fin 3)
    {η a : ℝ} (hη : 0 < η) (ha : 0 < a) (j : ℕ) (l : Fin 2 → ℕ) (p₀ : ℝ × Plane) :
    HasFDerivAt
      (fun p : ℝ × Plane => angularInverse (tractionMatrixEntry output input (lpAnnulus 2) a η j l p.1) p.2)
      ((ContinuousLinearMap.fst ℝ ℝ Plane).smulRight
          (angularInverse (tractionMatrixEntry output input (lpAnnulus 2) a η (j + 1) l p₀.1) p₀.2) +
        (∑ i : Fin 2,
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp
              ((EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap.comp
                (ContinuousLinearMap.snd ℝ ℝ Plane))).smulRight
            (angularInverse (tractionMatrixEntry output input (lpAnnulus 2) a η j (bumpCoord l i) p₀.1)
              p₀.2)))
      p₀ := by
  let G0 : Fin 2 → ℂ := fun i => if i.val = input.val then 1 else 0
  let g0 : ℂ := if input.val = 2 then 1 else 0
  let K_freq : Set Plane := (fun ξ : Plane => a • ξ) '' annularRing
  have hK_freq : IsCompact K_freq := isCompact_annularRing.image (continuous_id.const_smul a)
  let F_int (p : ℝ × Plane) (ξ : Plane) : ℂ :=
    ((2 * Real.pi) ^ (2 : ℕ))⁻¹ •
      (Complex.exp (((inner ℝ ξ p.2 : ℝ) : ℂ) * Complex.I) *
        tractionMatrixEntry output input (lpAnnulus 2) a η j l p.1 ξ)
  let F' (p : ℝ × Plane) (ξ : Plane) : ℝ × Plane →L[ℝ] ℂ :=
    ((2 * Real.pi) ^ (2 : ℕ))⁻¹ •
      (Complex.exp (((inner ℝ ξ p.2 : ℝ) : ℂ) * Complex.I) •
        ((ContinuousLinearMap.fst ℝ ℝ Plane).smulRight
            (tractionMatrixEntry output input (lpAnnulus 2) a η (j + 1) l p.1 ξ) +
          ∑ i : Fin 2,
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp
                ((EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap.comp
                  (ContinuousLinearMap.snd ℝ ℝ Plane))).smulRight
              (Complex.I * (ξ i : ℂ) *
                tractionMatrixEntry output input (lpAnnulus 2) a η j l p.1 ξ)))
  have hF_eq (p : ℝ × Plane) :
      angularInverse (tractionMatrixEntry output input (lpAnnulus 2) a η j l p.1) p.2 =
        ∫ ξ : Plane, F_int p ξ := by
    simp only [angularInverse, F_int, integral_smul]
  have hExpCont (z' : Plane) :
      Continuous (fun ξ : Plane => Complex.exp (((inner ℝ ξ z' : ℝ) : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)
  have hInt_F (p : ℝ × Plane) : Integrable (F_int p) volume := by
    let hSch := tractionSchwartz output input hη ha j l p.1
    have hFunEq : F_int p = fun ξ => ((2 * Real.pi) ^ (2 : ℕ))⁻¹ •
        (Complex.exp (((inner ℝ ξ p.2 : ℝ) : ℂ) * Complex.I) * hSch ξ) := by
      ext ξ
      rfl
    rw [hFunEq]
    refine Integrable.smul (((2 * Real.pi) ^ (2 : ℕ))⁻¹ : ℝ) ?_
    refine (hSch.integrable.norm).mono'
      (((hExpCont p.2).mul hSch.continuous).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun ξ => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hDerivAt (p : ℝ × Plane) (ξ : Plane) : HasFDerivAt (fun q : ℝ × Plane => F_int q ξ) (F' p ξ) p := by
    by_cases hξ : ξ = 0
    · have hZero : ∀ q : ℝ × Plane, F_int q ξ = 0 := fun q => by
        simp [F_int, tractionMatrixEntry, cutoffDerivativeSymbol, hξ]
      have hF'zero : F' p ξ = 0 := by
        ext v <;> simp [F', tractionMatrixEntry, cutoffDerivativeSymbol, hξ]
      rw [hF'zero]
      exact (hasFDerivAt_const 0 p).congr_of_eventuallyEq (Eventually.of_forall hZero)
    · have hSym_deriv : HasDerivAt
          (fun y : ℝ => tractionMatrixEntry output input (lpAnnulus 2) a η j l y ξ)
          (tractionMatrixEntry output input (lpAnnulus 2) a η (j + 1) l p.1 ξ) p.1 := by
        simp only [tractionMatrixEntry, cutoffDerivativeSymbol, dite_eq_left hξ]
        have hDecay : HasDerivAt
            (fun y : ℝ => iteratedDeriv j (output.mode η (ofCartesian ξ hξ) G0 g0) y)
            (iteratedDeriv (j + 1) (output.mode η (ofCartesian ξ hξ) G0 g0) p.1) p.1 := by
          rw [iteratedDeriv_succ]
          have hCd : ContDiff ℝ ∞ (output.mode η (ofCartesian ξ hξ) G0 g0) := by
            cases output with
            | tangential i =>
              unfold TractionComponent.mode tangentialVelocity
              exact contDiff_decayingMode _ _ _
            | normal =>
              unfold TractionComponent.mode normalVelocity
              exact contDiff_decayingMode _ _ _
            | pressure =>
              unfold TractionComponent.mode Lemma05FlatModes.pressure
              exact contDiff_decayingMode _ _ _
          exact (hCd.differentiable_iteratedDeriv j
            (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)) p.1).hasDerivAt
        exact ((hDecay.const_mul _).const_mul _)
      have hSym_fderiv : HasFDerivAt
          (fun q : ℝ × Plane => tractionMatrixEntry output input (lpAnnulus 2) a η j l q.1 ξ)
          ((ContinuousLinearMap.fst ℝ ℝ Plane).smulRight
            (tractionMatrixEntry output input (lpAnnulus 2) a η (j + 1) l p.1 ξ)) p :=
        (hSym_deriv.hasFDerivAt).comp p (ContinuousLinearMap.fst ℝ ℝ Plane).hasFDerivAt
      have hExp_fderiv : HasFDerivAt
          (fun q : ℝ × Plane => Complex.exp (((inner ℝ ξ q.2 : ℝ) : ℂ) * Complex.I))
          (Complex.exp (((inner ℝ ξ p.2 : ℝ) : ℂ) * Complex.I) •
            (∑ i : Fin 2,
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp
                ((EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap.comp
                  (ContinuousLinearMap.snd ℝ ℝ Plane))).smulRight (Complex.I * (ξ i : ℂ)))) p := by
        have hLin : HasFDerivAt (fun q : ℝ × Plane => ((inner ℝ ξ q.2 : ℝ) : ℂ) * Complex.I)
            (∑ i : Fin 2,
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp
                ((EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap.comp
                  (ContinuousLinearMap.snd ℝ ℝ Plane))).smulRight (Complex.I * (ξ i : ℂ))) p := by
          have hCLM : (fun q : ℝ × Plane => ((inner ℝ ξ q.2 : ℝ) : ℂ) * Complex.I) =
              fun q => (∑ i : Fin 2,
                ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp
                  ((EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap.comp
                    (ContinuousLinearMap.snd ℝ ℝ Plane))).smulRight (Complex.I * (ξ i : ℂ))) q := by
            ext q
            simp [Fin.sum_univ_two, EuclideanSpace.inner_eq_star_dotProduct,
              dotProduct, Complex.real_smul]
            ring
          rw [hCLM]
          exact ContinuousLinearMap.hasFDerivAt _
        have hCe := (Complex.hasDerivAt_exp _).comp_hasFDerivAt p hLin
        refine hCe.congr_fderiv ?_
        refine ContinuousLinearMap.ext fun v => ?_
        simp [ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm]
      have hProd := (hExp_fderiv.mul hSym_fderiv).const_smul (((2 * Real.pi) ^ (2 : ℕ))⁻¹ : ℝ)
      refine hProd.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v => ?_
      simp [F', ContinuousLinearMap.smulRight_apply, Complex.real_smul]
      ring
  -- Joint continuity of `(y, ξ) ↦ tractionMatrixEntry ... j' l' y ξ`:
  have hCont_entry (j' : ℕ) (l' : Fin 2 → ℕ) :
      Continuous (fun p : ℝ × Plane =>
        tractionMatrixEntry output input (lpAnnulus 2) a η j' l' p.1 p.2) :=
    continuous_cutoffDerivativeSymbol output isCompact_annularRing tsupport_lpAnnulus_subset_annularRing
      (contDiff_lpAnnulus 2) hη ha zero_lt_one (fun _ h => h.1) G0 g0 j' l'
  have hK_box : IsCompact (Icc (p₀.1 - 1) (p₀.1 + 1) ×ˢ K_freq) :=
    isCompact_Icc.prod hK_freq
  have hNonempty_box : (Icc (p₀.1 - 1) (p₀.1 + 1) ×ˢ K_freq).Nonempty := by
    refine ⟨(p₀.1, a • (EuclideanSpace.single (0 : Fin 2) (2 : ℝ))),
      ⟨by linarith, by linarith⟩, ⟨EuclideanSpace.single (0 : Fin 2) (2 : ℝ), ?_, rfl⟩⟩
    simp only [annularRing, Set.mem_ofPred_eq, PiLp.norm_single, Real.norm_ofNat]
    norm_num
  obtain ⟨B1, hB1⟩ := hK_box.bddAbove_image
    ((hCont_entry (j + 1) l).norm.continuousOn)
  obtain ⟨B2, hB2⟩ := hK_box.bddAbove_image
    (((hCont_entry j l).norm.mul (continuous_norm.comp continuous_snd)).continuousOn)
  let B : ℝ := ((2 * Real.pi) ^ (2 : ℕ))⁻¹ * (max 0 B1 + 2 * max 0 B2 + 1)
  have hB : 0 ≤ B := by positivity
  have hBound_int : Integrable (K_freq.indicator fun _ : Plane => B) volume :=
    (integrableOn_const hK_freq.measure_ne_top).integrable_indicator hK_freq.measurableSet
  have hF_meas : ∀ᶠ q in 𝓝 p₀, AEStronglyMeasurable (F_int q) volume :=
    Eventually.of_forall fun q => (hInt_F q).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' p₀) volume := by
    have hContF' : Continuous (F' p₀) := by
      change Continuous (fun ξ : Plane => F' p₀ ξ)
      refine Continuous.const_smul (Continuous.smul (hExpCont p₀.2) ?_) (((2 * Real.pi) ^ (2 : ℕ))⁻¹ : ℝ)
      refine Continuous.add ?_ ?_
      · exact continuous_clm_apply.mpr fun v => by
          simp [ContinuousLinearMap.smulRight_apply, Complex.real_smul]
          exact continuous_const.mul ((hCont_entry (j + 1) l).comp
            (Continuous.prodMk continuous_const continuous_id))
      · refine continuous_finsetSum _ fun i _ => continuous_clm_apply.mpr fun v => by
          simp [ContinuousLinearMap.smulRight_apply, Complex.real_smul]
          exact continuous_const.mul ((continuous_const.mul
            (Complex.continuous_ofReal.comp (EuclideanSpace.proj i).continuous)).mul
            ((hCont_entry j l).comp (Continuous.prodMk continuous_const continuous_id)))
    exact hContF'.aestronglyMeasurable
  have hDom : ∀ᵐ ξ ∂volume, ∀ q ∈ Metric.ball p₀ 1,
      ‖F' q ξ‖ ≤ K_freq.indicator (fun _ : Plane => B) ξ := by
    refine Eventually.of_forall fun ξ q hq => ?_
    have hq1 : q.1 ∈ Icc (p₀.1 - 1) (p₀.1 + 1) := by
      have hd : |q.1 - p₀.1| < 1 := by
        calc |q.1 - p₀.1| = ‖(q - p₀).1‖ := rfl
          _ ≤ ‖q - p₀‖ := norm_fst_le (q - p₀)
          _ < 1 := mem_ball_iff_norm.mp hq
      rw [abs_lt] at hd
      exact ⟨by linarith, by linarith⟩
    by_cases hξK : ξ ∈ K_freq
    · rw [Set.indicator_of_mem hξK]
      have hM1 : ‖tractionMatrixEntry output input (lpAnnulus 2) a η (j + 1) l q.1 ξ‖ ≤ max 0 B1 :=
        (hB1 (mem_image_of_mem _ (⟨hq1, hξK⟩ : (q.1, ξ) ∈ Icc (p₀.1 - 1) (p₀.1 + 1) ×ˢ K_freq))).trans
          (le_max_right _ _)
      have hM2 : ‖tractionMatrixEntry output input (lpAnnulus 2) a η j l q.1 ξ‖ * ‖ξ‖ ≤ max 0 B2 :=
        (hB2 (mem_image_of_mem _ (⟨hq1, hξK⟩ : (q.1, ξ) ∈ Icc (p₀.1 - 1) (p₀.1 + 1) ×ˢ K_freq))).trans
          (le_max_right _ _)
      refine ContinuousLinearMap.opNorm_le_bound _ hB fun v => ?_
      have hV1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
      have hV2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
      have hF'v : F' q ξ v = ((2 * Real.pi) ^ (2 : ℕ))⁻¹ •
          (Complex.exp (((inner ℝ ξ q.2 : ℝ) : ℂ) * Complex.I) *
            (v.1 • tractionMatrixEntry output input (lpAnnulus 2) a η (j + 1) l q.1 ξ +
              ∑ i : Fin 2, v.2 i • (Complex.I * (ξ i : ℂ) *
                tractionMatrixEntry output input (lpAnnulus 2) a η j l q.1 ξ))) := by
        simp [F', ContinuousLinearMap.smulRight_apply, Complex.real_smul]
        ring
      rw [hF'v, norm_smul, Real.norm_of_nonneg (by positivity), norm_mul,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      dsimp only [B]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hT1 : ‖v.1 • tractionMatrixEntry output input (lpAnnulus 2) a η (j + 1) l q.1 ξ‖ ≤
          max 0 B1 * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul hM1 hV1 (abs_nonneg v.1) (le_max_left _ _)
      have hT2 (i : Fin 2) : ‖v.2 i • (Complex.I * (ξ i : ℂ) *
            tractionMatrixEntry output input (lpAnnulus 2) a η j l q.1 ξ)‖ ≤
          max 0 B2 * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs]
        have hVi : |v.2 i| ≤ ‖v‖ := (PiLp.norm_apply_le v.2 i).trans hV2
        have hXi : |ξ i| ≤ ‖ξ‖ := PiLp.norm_apply_le ξ i
        calc |v.2 i| * (|ξ i| * ‖tractionMatrixEntry output input (lpAnnulus 2) a η j l q.1 ξ‖)
            ≤ ‖v‖ * (‖ξ‖ * ‖tractionMatrixEntry output input (lpAnnulus 2) a η j l q.1 ξ‖) :=
              mul_le_mul hVi (mul_le_mul hXi le_rfl (norm_nonneg _) (norm_nonneg _))
                (by positivity) (norm_nonneg _)
          _ = (‖tractionMatrixEntry output input (lpAnnulus 2) a η j l q.1 ξ‖ * ‖ξ‖) * ‖v‖ := by ring
          _ ≤ max 0 B2 * ‖v‖ := mul_le_mul_of_nonneg_right hM2 (norm_nonneg _)
      calc
        ‖v.1 • tractionMatrixEntry output input (lpAnnulus 2) a η (j + 1) l q.1 ξ +
            ∑ i : Fin 2, v.2 i • (Complex.I * (ξ i : ℂ) *
              tractionMatrixEntry output input (lpAnnulus 2) a η j l q.1 ξ)‖
          ≤ ‖v.1 • tractionMatrixEntry output input (lpAnnulus 2) a η (j + 1) l q.1 ξ‖ +
              ∑ i : Fin 2, ‖v.2 i • (Complex.I * (ξ i : ℂ) *
                tractionMatrixEntry output input (lpAnnulus 2) a η j l q.1 ξ)‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
        _ ≤ max 0 B1 * ‖v‖ + (max 0 B2 * ‖v‖ + max 0 B2 * ‖v‖) := by
            refine add_le_add hT1 ?_
            rw [Fin.sum_univ_two]
            exact add_le_add (hT2 0) (hT2 1)
        _ ≤ (max 0 B1 + 2 * max 0 B2 + 1) * ‖v‖ := by
            linarith [norm_nonneg v]
    · rw [Set.indicator_of_notMem hξK]
      have hZero1 : tractionMatrixEntry output input (lpAnnulus 2) a η (j + 1) l q.1 ξ = 0 := by
        by_cases hξ0 : ξ = 0
        · subst ξ; simp [tractionMatrixEntry, cutoffDerivativeSymbol]
        · have hNot : lpAnnulus 2 (a⁻¹ • ξ) = 0 :=
            image_eq_zero_of_notMem_tsupport fun h =>
              hξK ⟨a⁻¹ • ξ, tsupport_lpAnnulus_subset_annularRing h, smul_inv_smul₀ ha.ne' ξ⟩
          simp [tractionMatrixEntry, cutoffDerivativeSymbol, hξ0, hNot]
      have hZero2 : tractionMatrixEntry output input (lpAnnulus 2) a η j l q.1 ξ = 0 := by
        by_cases hξ0 : ξ = 0
        · subst ξ; simp [tractionMatrixEntry, cutoffDerivativeSymbol]
        · have hNot : lpAnnulus 2 (a⁻¹ • ξ) = 0 :=
            image_eq_zero_of_notMem_tsupport fun h =>
              hξK ⟨a⁻¹ • ξ, tsupport_lpAnnulus_subset_annularRing h, smul_inv_smul₀ ha.ne' ξ⟩
          simp [tractionMatrixEntry, cutoffDerivativeSymbol, hξ0, hNot]
      have hF'0 : F' q ξ = 0 := by
        ext v <;> simp [F', hZero1, hZero2]
      rw [hF'0, norm_zero]
  have hDiff := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds p₀ zero_lt_one) hF_meas (hInt_F p₀)
    hF'_meas hDom hBound_int (Eventually.of_forall fun ξ q _ => hDerivAt q ξ)
  have hTarget : (∫ ξ : Plane, F' p₀ ξ) =
      ((ContinuousLinearMap.fst ℝ ℝ Plane).smulRight
          (angularInverse (tractionMatrixEntry output input (lpAnnulus 2) a η (j + 1) l p₀.1) p₀.2) +
        (∑ i : Fin 2,
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp
              ((EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap.comp
                (ContinuousLinearMap.snd ℝ ℝ Plane))).smulRight
            (angularInverse (tractionMatrixEntry output input (lpAnnulus 2) a η j (bumpCoord l i) p₀.1)
              p₀.2))) := by
    have hIntF' : Integrable (F' p₀) volume := by
      refine hBound_int.mono' hF'_meas ?_
      filter_upwards [hDom] with ξ hξ
      exact hξ p₀ (Metric.mem_ball_self zero_lt_one)
    have hI1 : Integrable (fun ξ : Plane => Complex.exp (((inner ℝ ξ p₀.2 : ℝ) : ℂ) * Complex.I) *
        tractionMatrixEntry output input (lpAnnulus 2) a η (j + 1) l p₀.1 ξ) volume := by
      let hSch := tractionSchwartz output input hη ha (j + 1) l p₀.1
      refine hSch.integrable.norm.mono'
        (((hExpCont p₀.2).mul hSch.continuous).aestronglyMeasurable)
        (Eventually.of_forall fun ξ => by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; rfl)
    have hI2 (i : Fin 2) : Integrable (fun ξ : Plane =>
        Complex.exp (((inner ℝ ξ p₀.2 : ℝ) : ℂ) * Complex.I) *
          tractionMatrixEntry output input (lpAnnulus 2) a η j (bumpCoord l i) p₀.1 ξ) volume := by
      let hSch := tractionSchwartz output input hη ha j (bumpCoord l i) p₀.1
      refine hSch.integrable.norm.mono'
        (((hExpCont p₀.2).mul hSch.continuous).aestronglyMeasurable)
        (Eventually.of_forall fun ξ => by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; rfl)
    refine ContinuousLinearMap.ext fun v => ?_
    rw [ContinuousLinearMap.integral_apply hIntF']
    have hPt (ξ : Plane) : F' p₀ ξ v = ((2 * Real.pi) ^ (2 : ℕ))⁻¹ •
        (v.1 • (Complex.exp (((inner ℝ ξ p₀.2 : ℝ) : ℂ) * Complex.I) *
            tractionMatrixEntry output input (lpAnnulus 2) a η (j + 1) l p₀.1 ξ) +
          ∑ i : Fin 2, v.2 i • (Complex.exp (((inner ℝ ξ p₀.2 : ℝ) : ℂ) * Complex.I) *
            tractionMatrixEntry output input (lpAnnulus 2) a η j (bumpCoord l i) p₀.1 ξ)) := by
      simp [F', ContinuousLinearMap.smulRight_apply, tractionMatrixEntry_bumpCoord,
        Complex.real_smul]
      ring
    have hIntA : Integrable (fun ξ : Plane => v.1 •
        (Complex.exp (((inner ℝ ξ p₀.2 : ℝ) : ℂ) * Complex.I) *
          tractionMatrixEntry output input (lpAnnulus 2) a η (j + 1) l p₀.1 ξ)) volume :=
      hI1.smul v.1
    have hI2v (i : Fin 2) : Integrable (fun ξ : Plane => v.2 i •
        (Complex.exp (((inner ℝ ξ p₀.2 : ℝ) : ℂ) * Complex.I) *
          tractionMatrixEntry output input (lpAnnulus 2) a η j (bumpCoord l i) p₀.1 ξ)) volume :=
      (hI2 i).smul (v.2 i)
    have hIntB : Integrable (fun ξ : Plane => ∑ i : Fin 2, v.2 i •
        (Complex.exp (((inner ℝ ξ p₀.2 : ℝ) : ℂ) * Complex.I) *
          tractionMatrixEntry output input (lpAnnulus 2) a η j (bumpCoord l i) p₀.1 ξ)) volume :=
      integrable_finsetSum Finset.univ fun i _ => hI2v i
    rw [integral_congr_ae (Eventually.of_forall hPt), integral_smul,
      integral_add hIntA hIntB, integral_smul,
      integral_finsetSum Finset.univ fun i _ => hI2v i]
    simp_rw [integral_smul]
    simp [ContinuousLinearMap.smulRight_apply, angularInverse, Complex.real_smul]
    ring
  rw [← funext hF_eq, hTarget] at hDiff
  exact hDiff

/-! ### Section 3b: Smoothness, iterated derivatives, and Hölder Schauder bounds -/

/-- Uniform spatial polynomial decay for `tractionMatrixEntry` kernels on any lower-bounded
half-line `y₀ ≤ y`. -/
lemma tractionKernel_decay_lower (output : TractionComponent) (input : Fin 3)
    {η a : ℝ} (hη : 0 < η) (ha : 0 < a) (j : ℕ) (l : Fin 2 → ℕ) (y₀ : ℝ)
    (N : ℕ) (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : ℝ), y₀ ≤ y → ∀ (z' : Plane),
      ‖angularInverse (tractionMatrixEntry output input (lpAnnulus 2) a η j l y) z'‖ ≤
        C / (1 + a * ‖z'‖) ^ N :=
  norm_annular_traction_entry_le_lower output input isCompact_annularRing
    tsupport_lpAnnulus_subset_annularRing (contDiff_lpAnnulus 2) hη zero_lt_one ha
    (fun _ h => h.1) j l y₀ N hN

private lemma integrable_one_add_scale_norm_pow_four {a : ℝ} (ha : 0 < a)
    (C : ℝ) (x₀' : Plane) :
    Integrable (fun w' : Plane => C / (1 + a * ‖x₀' - w'‖) ^ 4) volume := by
  have hBase : Integrable (fun z' : Plane => (1 + a * ‖z'‖)⁻¹ ^ (4 : ℕ)) volume := by
    have hDim : (Module.finrank ℝ Plane : ℝ) < (4 : ℝ) := by norm_num [Plane]
    have h1 : Integrable (fun z' : Plane => (1 + ‖z'‖) ^ (-(4 : ℝ))) volume :=
      integrable_one_add_norm (μ := (volume : Measure Plane)) hDim
    have h2 : Integrable (fun z' : Plane => (1 + ‖a • z'‖) ^ (-(4 : ℝ))) volume :=
      h1.comp_smul ha.ne'
    refine h2.congr (Eventually.of_forall fun z' => ?_)
    change (1 + ‖a • z'‖) ^ (-(4 : ℝ)) = (1 + a * ‖z'‖)⁻¹ ^ (4 : ℕ)
    rw [norm_smul, Real.norm_of_nonneg ha.le, Real.rpow_neg (by positivity), Real.rpow_ofNat, inv_pow]
  have hShift := (hBase.const_mul C).comp_sub_left x₀'
  refine hShift.congr (Eventually.of_forall fun w' => ?_)
  simp [div_eq_mul_inv, inv_pow]

/-- One dyadic annular traction block convolved with a planar scalar datum `G_c`. -/
def tractionScalarBlock (output : TractionComponent) (input : Fin 3)
    (n : ℤ) (η : ℝ) (j : ℕ) (l : Fin 2 → ℕ) (G_c : Plane → ℂ) (x : Cartesian) : ℂ :=
  planarConvolution
    (angularInverse (tractionMatrixEntry output input (lpAnnulus 2) ((2 : ℝ) ^ n) η j l (x 2)))
    G_c (projPlane x)

lemma tractionScalarBlock_eq_integral_shift (output : TractionComponent) (input : Fin 3)
    (n : ℤ) (η : ℝ) (j : ℕ) (l : Fin 2 → ℕ) (G_c : Plane → ℂ) (x : Cartesian) :
    tractionScalarBlock output input n η j l G_c x =
      ∫ w' : Plane,
        angularInverse (tractionMatrixEntry output input (lpAnnulus 2) ((2 : ℝ) ^ n) η j l (x 2))
          (projPlane x - w') * G_c w' := by
  unfold tractionScalarBlock planarConvolution
  rw [← integral_sub_left_eq_self _ volume (projPlane x)]
  refine integral_congr_ae (Eventually.of_forall fun w' => ?_)
  simp [sub_sub_cancel]

private def smulRightCLM (L : Cartesian →L[ℝ] ℝ) : ℂ →L[ℝ] (Cartesian →L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun c => L.smulRight c
      map_add' := fun c₁ c₂ => by
        refine ContinuousLinearMap.ext fun v => ?_
        simp [ContinuousLinearMap.smulRight_apply, smul_add]
      map_smul' := fun r c => by
        refine ContinuousLinearMap.ext fun v => ?_
        simp [ContinuousLinearMap.smulRight_apply, Complex.real_smul]
        ring }
    ‖L‖
    (fun c => ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg L) (norm_nonneg c))
      fun v => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.smulRight_apply,
          norm_smul, Real.norm_eq_abs]
        calc |L v| * ‖c‖ ≤ (‖L‖ * ‖v‖) * ‖c‖ :=
              mul_le_mul_of_nonneg_right (L.le_opNorm v) (norm_nonneg c)
          _ = ‖L‖ * ‖c‖ * ‖v‖ := by ring)

@[simp] private lemma smulRightCLM_apply (L : Cartesian →L[ℝ] ℝ) (c : ℂ) :
    smulRightCLM L c = L.smulRight c := rfl

/-- Smoothness and Fréchet derivative of a single dyadic traction block for bounded measurable `G_c`. -/
lemma tractionScalarBlock_hasFDerivAt (output : TractionComponent) (input : Fin 3)
    (n : ℤ) {η B_G : ℝ} (hη : 0 < η) (hB_G : 0 ≤ B_G)
    (j : ℕ) (l : Fin 2 → ℕ) {G_c : Plane → ℂ}
    (hGm : AEStronglyMeasurable G_c volume) (hGb : ∀ w' : Plane, ‖G_c w'‖ ≤ B_G)
    (x₀ : Cartesian) :
    HasFDerivAt (tractionScalarBlock output input n η j l G_c)
      ((coordProjCLM 2).smulRight (tractionScalarBlock output input n η (j + 1) l G_c x₀) +
        ∑ i : Fin 2, (coordProjCLM i.castSucc).smulRight
          (tractionScalarBlock output input n η j (bumpCoord l i) G_c x₀))
      x₀ := by
  let a : ℝ := (2 : ℝ) ^ n
  have ha : 0 < a := zpow_pos (by norm_num) _
  let δ : ℝ := min 1 a⁻¹
  have hδ : 0 < δ := lt_min zero_lt_one (inv_pos.mpr ha)
  let Kfn (j' : ℕ) (l' : Fin 2 → ℕ) (p : ℝ × Plane) : ℂ :=
    angularInverse (tractionMatrixEntry output input (lpAnnulus 2) a η j' l' p.1) p.2
  let F_int (x : Cartesian) (w' : Plane) : ℂ :=
    Kfn j l (x 2, projPlane x - w') * G_c w'
  let L_pair : Cartesian →L[ℝ] ℝ × Plane :=
    (coordProjCLM 2).prod projPlaneCLM
  let F' (x : Cartesian) (w' : Plane) : Cartesian →L[ℝ] ℂ :=
    (G_c w') •
      (((coordProjCLM 2).smulRight (Kfn (j + 1) l (x 2, projPlane x - w')) +
        ∑ i : Fin 2, (coordProjCLM i.castSucc).smulRight
          (Kfn j (bumpCoord l i) (x 2, projPlane x - w'))))
  have hEq : tractionScalarBlock output input n η j l G_c = fun x => ∫ w' : Plane, F_int x w' := by
    ext x
    exact tractionScalarBlock_eq_integral_shift output input n η j l G_c x
  have hK_decay (j' : ℕ) (l' : Fin 2 → ℕ) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : ℝ), x₀ 2 - 1 ≤ y → ∀ (z' : Plane),
        ‖Kfn j' l' (y, z')‖ ≤ C / (1 + a * ‖z'‖) ^ 4 :=
    tractionKernel_decay_lower output input hη ha j' l' (x₀ 2 - 1) 4 (by decide)
  obtain ⟨C0, hC0, hBd0⟩ := hK_decay j l
  obtain ⟨C1, hC1, hBd1⟩ := hK_decay (j + 1) l
  obtain ⟨C2_0, hC2_0, hBd2_0⟩ := hK_decay j (bumpCoord l 0)
  obtain ⟨C2_1, hC2_1, hBd2_1⟩ := hK_decay j (bumpCoord l 1)
  let C_dom : ℝ := 16 * (C1 + C2_0 + C2_1 + 1) * B_G
  have hC_dom : 0 ≤ C_dom := by positivity
  have hInt_weight : Integrable (fun w' : Plane => C_dom / (1 + a * ‖projPlane x₀ - w'‖) ^ 4) volume :=
    integrable_one_add_scale_norm_pow_four ha C_dom (projPlane x₀)
  have hK_cont (j' : ℕ) (l' : Fin 2 → ℕ) : Continuous (Kfn j' l') :=
    continuous_iff_continuousAt.mpr fun p =>
      (tractionKernel_hasFDerivAt output input hη ha j' l' p).continuousAt
  have hInt_F (x : Cartesian) : Integrable (F_int x) volume := by
    obtain ⟨Cx, hCx, hBdx⟩ := tractionKernel_decay_lower output input hη ha j l (x 2) 4 (by decide)
    have hSub_meas : AEStronglyMeasurable (fun w' : Plane => Kfn j l (x 2, projPlane x - w')) volume :=
      ((hK_cont j l).comp (Continuous.prodMk continuous_const
        (continuous_const.sub continuous_id))).aestronglyMeasurable
    have hBase0 : Integrable (fun w' : Plane => (Cx * B_G) / (1 + a * ‖projPlane x - w'‖) ^ 4) volume :=
      integrable_one_add_scale_norm_pow_four ha (Cx * B_G) (projPlane x)
    refine hBase0.mono' (hSub_meas.mul hGm) (Eventually.of_forall fun w' => ?_)
    rw [norm_mul]
    calc ‖Kfn j l (x 2, projPlane x - w')‖ * ‖G_c w'‖
        ≤ (Cx / (1 + a * ‖projPlane x - w'‖) ^ 4) * B_G :=
          mul_le_mul (hBdx (x 2) le_rfl _) (hGb w') (norm_nonneg _) (div_nonneg hCx (by positivity))
      _ = (Cx * B_G) / (1 + a * ‖projPlane x - w'‖) ^ 4 := by ring
  have hDerivAt (x : Cartesian) (w' : Plane) :
      HasFDerivAt (fun q : Cartesian => F_int q w') (F' x w') x := by
    let p_map : Cartesian → ℝ × Plane := fun q => (q 2, projPlaneCLM q - w')
    have hp_deriv : HasFDerivAt p_map L_pair x := by
      have hSub : HasFDerivAt (fun q : Cartesian => projPlaneCLM q - w') projPlaneCLM x :=
        ((projPlaneCLM.hasFDerivAt).sub (hasFDerivAt_const w' x)).congr_fderiv (sub_zero _)
      exact ((coordProjCLM 2).hasFDerivAt).prodMk hSub
    have hK_d := (tractionKernel_hasFDerivAt output input hη ha j l (p_map x)).comp x hp_deriv
    have hMul := hK_d.mul_const (G_c w')
    have hF_eq_pt : (fun q : Cartesian => F_int q w') = fun q => Kfn j l (p_map q) * G_c w' := by
      ext q; simp [F_int, p_map]
    rw [hF_eq_pt]
    refine hMul.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp [F', L_pair, Kfn, ContinuousLinearMap.smulRight_apply, Complex.real_smul, p_map,
      Fin.sum_univ_two, projPlane]
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F_int x) volume :=
    Eventually.of_forall fun x => (hInt_F x).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume := by
    have hSub_meas (j' : ℕ) (l' : Fin 2 → ℕ) :
        AEStronglyMeasurable (fun w' : Plane => Kfn j' l' (x₀ 2, projPlane x₀ - w')) volume :=
      ((hK_cont j' l').comp (Continuous.prodMk continuous_const
        (continuous_const.sub continuous_id))).aestronglyMeasurable
    have hT0_m : AEStronglyMeasurable
        (fun w' : Plane => (smulRightCLM (coordProjCLM 2)) (Kfn (j + 1) l (x₀ 2, projPlane x₀ - w')))
        volume :=
      (smulRightCLM (coordProjCLM 2)).continuous.comp_aestronglyMeasurable (hSub_meas (j + 1) l)
    have hTi_m (i : Fin 2) : AEStronglyMeasurable
        (fun w' : Plane => (smulRightCLM (coordProjCLM i.castSucc))
          (Kfn j (bumpCoord l i) (x₀ 2, projPlane x₀ - w')))
        volume :=
      (smulRightCLM (coordProjCLM i.castSucc)).continuous.comp_aestronglyMeasurable
        (hSub_meas j (bumpCoord l i))
    have hEq_F' : F' x₀ = fun w' => G_c w' •
        ((smulRightCLM (coordProjCLM 2)) (Kfn (j + 1) l (x₀ 2, projPlane x₀ - w')) +
          ((smulRightCLM (coordProjCLM (0 : Fin 2).castSucc))
              (Kfn j (bumpCoord l 0) (x₀ 2, projPlane x₀ - w')) +
            (smulRightCLM (coordProjCLM (1 : Fin 2).castSucc))
              (Kfn j (bumpCoord l 1) (x₀ 2, projPlane x₀ - w')))) := by
      ext w' v
      simp [F', Fin.sum_univ_two, smulRightCLM_apply]
    rw [hEq_F']
    exact hGm.smul (hT0_m.add ((hTi_m 0).add (hTi_m 1)))
  have hDom : ∀ᵐ w' ∂volume, ∀ x ∈ Metric.ball x₀ δ,
      ‖F' x w'‖ ≤ C_dom / (1 + a * ‖projPlane x₀ - w'‖) ^ 4 := by
    refine Eventually.of_forall fun w' x hx => ?_
    have hDist : ‖x - x₀‖ < δ := mem_ball_iff_norm.mp hx
    have hx2 : x₀ 2 - 1 ≤ x 2 := by
      have hAbs : |x 2 - x₀ 2| ≤ ‖x - x₀‖ := PiLp.norm_apply_le (x - x₀) 2
      have hLe : |x 2 - x₀ 2| < 1 := hAbs.trans_lt (hDist.trans_le (min_le_left _ _))
      rw [abs_lt] at hLe
      linarith
    have haProj : a * ‖projPlane x - projPlane x₀‖ ≤ 1 := by
      have hP : ‖projPlane x - projPlane x₀‖ ≤ ‖x - x₀‖ := by
        rw [← projPlaneCLM_apply, ← projPlaneCLM_apply, ← map_sub,
          EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt ?_
        rw [Fin.sum_univ_two, Fin.sum_univ_three]
        simp only [projPlaneCLM_apply, projPlane, PiLp.toLp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg ((x - x₀) 2)]
      have hlt : ‖x - x₀‖ ≤ a⁻¹ := (hDist.trans_le (min_le_right _ _)).le
      calc a * ‖projPlane x - projPlane x₀‖ ≤ a * ‖x - x₀‖ := mul_le_mul_of_nonneg_left hP ha.le
        _ ≤ a * a⁻¹ := mul_le_mul_of_nonneg_left hlt ha.le
        _ = 1 := mul_inv_cancel₀ ha.ne'
    have hPeetre : 1 + a * ‖projPlane x₀ - w'‖ ≤ 2 * (1 + a * ‖projPlane x - w'‖) := by
      have hTri : ‖projPlane x₀ - w'‖ ≤ ‖projPlane x - w'‖ + ‖projPlane x - projPlane x₀‖ := by
        calc ‖projPlane x₀ - w'‖ = ‖(projPlane x - w') - (projPlane x - projPlane x₀)‖ := by
              congr 1; abel
          _ ≤ ‖projPlane x - w'‖ + ‖projPlane x - projPlane x₀‖ := norm_sub_le _ _
      have hMul : a * ‖projPlane x₀ - w'‖ ≤ a * ‖projPlane x - w'‖ + a * ‖projPlane x - projPlane x₀‖ := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left hTri ha.le
      linarith [mul_nonneg ha.le (norm_nonneg (projPlane x - w'))]
    have hInv4 (C' : ℝ) (hC' : 0 ≤ C') :
        C' / (1 + a * ‖projPlane x - w'‖) ^ 4 ≤ 16 * C' / (1 + a * ‖projPlane x₀ - w'‖) ^ 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hPow := pow_le_pow_left₀ (by positivity) hPeetre 4
      calc C' * (1 + a * ‖projPlane x₀ - w'‖) ^ 4
          ≤ C' * (2 * (1 + a * ‖projPlane x - w'‖)) ^ 4 := mul_le_mul_of_nonneg_left hPow hC'
        _ = (16 * C') * (1 + a * ‖projPlane x - w'‖) ^ 4 := by ring
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv0 : |v 0| ≤ ‖v‖ := PiLp.norm_apply_le v 0
    have hv1 : |v 1| ≤ ‖v‖ := PiLp.norm_apply_le v 1
    have hv2 : |v 2| ≤ ‖v‖ := PiLp.norm_apply_le v 2
    have hFv : ‖F' x w' v‖ ≤ ‖G_c w'‖ * (‖v 2 • Kfn (j + 1) l (x 2, projPlane x - w')‖ +
        ‖v 0 • Kfn j (bumpCoord l 0) (x 2, projPlane x - w')‖ +
        ‖v 1 • Kfn j (bumpCoord l 1) (x 2, projPlane x - w')‖) := by
      have hEqFv : F' x w' v = G_c w' *
          (v 2 • Kfn (j + 1) l (x 2, projPlane x - w') +
            (v 0 • Kfn j (bumpCoord l 0) (x 2, projPlane x - w') +
              v 1 • Kfn j (bumpCoord l 1) (x 2, projPlane x - w'))) := by
        simp [F', ContinuousLinearMap.smulRight_apply, Fin.sum_univ_two, smul_eq_mul]
        ring
      rw [hEqFv, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _)) |>.trans_eq (by ring)
    have hT0 : ‖v 2 • Kfn (j + 1) l (x 2, projPlane x - w')‖ ≤
        (16 * C1 / (1 + a * ‖projPlane x₀ - w'‖) ^ 4) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul ((hBd1 (x 2) hx2 _).trans (hInv4 C1 hC1)) hv2 (abs_nonneg _) (by positivity)
    have hT1 : ‖v 0 • Kfn j (bumpCoord l 0) (x 2, projPlane x - w')‖ ≤
        (16 * C2_0 / (1 + a * ‖projPlane x₀ - w'‖) ^ 4) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul ((hBd2_0 (x 2) hx2 _).trans (hInv4 C2_0 hC2_0)) hv0 (abs_nonneg _) (by positivity)
    have hT2 : ‖v 1 • Kfn j (bumpCoord l 1) (x 2, projPlane x - w')‖ ≤
        (16 * C2_1 / (1 + a * ‖projPlane x₀ - w'‖) ^ 4) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul ((hBd2_1 (x 2) hx2 _).trans (hInv4 C2_1 hC2_1)) hv1 (abs_nonneg _) (by positivity)
    calc ‖F' x w' v‖
        ≤ B_G * ((16 * C1 / (1 + a * ‖projPlane x₀ - w'‖) ^ 4) * ‖v‖ +
            (16 * C2_0 / (1 + a * ‖projPlane x₀ - w'‖) ^ 4) * ‖v‖ +
            (16 * C2_1 / (1 + a * ‖projPlane x₀ - w'‖) ^ 4) * ‖v‖) := by
          refine hFv.trans (mul_le_mul (hGb w') ?_ (by positivity) hB_G)
          exact add_le_add (add_le_add hT0 hT1) hT2
      _ ≤ (C_dom / (1 + a * ‖projPlane x₀ - w'‖) ^ 4) * ‖v‖ := by
          dsimp only [C_dom]
          have hPos : 0 ≤ 16 * 1 * B_G / (1 + a * ‖projPlane x₀ - w'‖) ^ 4 * ‖v‖ := by positivity
          have hEqR : B_G * ((16 * C1 / (1 + a * ‖projPlane x₀ - w'‖) ^ 4) * ‖v‖ +
              (16 * C2_0 / (1 + a * ‖projPlane x₀ - w'‖) ^ 4) * ‖v‖ +
              (16 * C2_1 / (1 + a * ‖projPlane x₀ - w'‖) ^ 4) * ‖v‖) +
              16 * 1 * B_G / (1 + a * ‖projPlane x₀ - w'‖) ^ 4 * ‖v‖ =
            (16 * (C1 + C2_0 + C2_1 + 1) * B_G / (1 + a * ‖projPlane x₀ - w'‖) ^ 4) * ‖v‖ := by ring
          linarith
  have hDiff := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds x₀ hδ) hF_meas (hInt_F x₀)
    hF'_meas hDom hInt_weight (Eventually.of_forall fun w' x _ => hDerivAt x w')
  rw [← hEq] at hDiff
  refine hDiff.congr_fderiv ?_
  have hIntF' : Integrable (F' x₀) volume := by
    refine hInt_weight.mono' hF'_meas ?_
    filter_upwards [hDom] with w' hw'
    exact hw' x₀ (Metric.mem_ball_self hδ)
  have hI (j' : ℕ) (l' : Fin 2 → ℕ) :
      Integrable (fun w' : Plane => G_c w' * Kfn j' l' (x₀ 2, projPlane x₀ - w')) volume := by
    obtain ⟨Cj, hCj, hBdj⟩ := hK_decay j' l'
    have hSub : Integrable (fun w' : Plane => (Cj * B_G) / (1 + a * ‖projPlane x₀ - w'‖) ^ 4) volume :=
      integrable_one_add_scale_norm_pow_four ha (Cj * B_G) (projPlane x₀)
    have hMeas_k : AEStronglyMeasurable (fun w' : Plane => Kfn j' l' (x₀ 2, projPlane x₀ - w')) volume :=
      ((hK_cont j' l').comp (Continuous.prodMk continuous_const
        (continuous_const.sub continuous_id))).aestronglyMeasurable
    refine hSub.mono' (hGm.mul hMeas_k) (Eventually.of_forall fun w' => ?_)
    rw [norm_mul]
    calc ‖G_c w'‖ * ‖Kfn j' l' (x₀ 2, projPlane x₀ - w')‖
        ≤ B_G * (Cj / (1 + a * ‖projPlane x₀ - w'‖) ^ 4) :=
          mul_le_mul (hGb w') (hBdj (x₀ 2) (by linarith) _) (norm_nonneg _) hB_G
      _ = (Cj * B_G) / (1 + a * ‖projPlane x₀ - w'‖) ^ 4 := by ring
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.integral_apply hIntF']
  have hPt (w' : Plane) : F' x₀ w' v =
      v 2 • (G_c w' * Kfn (j + 1) l (x₀ 2, projPlane x₀ - w')) +
        ((v 0 • (G_c w' * Kfn j (bumpCoord l 0) (x₀ 2, projPlane x₀ - w'))) +
          (v 1 • (G_c w' * Kfn j (bumpCoord l 1) (x₀ 2, projPlane x₀ - w')))) := by
    simp [F', ContinuousLinearMap.smulRight_apply, Fin.sum_univ_two, Complex.real_smul]
    ring
  have hA0 : Integrable (fun w' => v 2 • (G_c w' * Kfn (j + 1) l (x₀ 2, projPlane x₀ - w'))) volume :=
    (hI (j + 1) l).smul (v 2)
  have hA1 : Integrable (fun w' => v 0 • (G_c w' * Kfn j (bumpCoord l 0) (x₀ 2, projPlane x₀ - w'))) volume :=
    (hI j (bumpCoord l 0)).smul (v 0)
  have hA2 : Integrable (fun w' => v 1 • (G_c w' * Kfn j (bumpCoord l 1) (x₀ 2, projPlane x₀ - w'))) volume :=
    (hI j (bumpCoord l 1)).smul (v 1)
  have hA12 : Integrable (fun w' => v 0 • (G_c w' * Kfn j (bumpCoord l 0) (x₀ 2, projPlane x₀ - w')) +
      v 1 • (G_c w' * Kfn j (bumpCoord l 1) (x₀ 2, projPlane x₀ - w'))) volume := hA1.add hA2
  rw [integral_congr_ae (Eventually.of_forall hPt), integral_add hA0 hA12,
    integral_add hA1 hA2, integral_smul, integral_smul, integral_smul]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    coordProjCLM_apply, Fin.sum_univ_two, tractionScalarBlock_eq_integral_shift]
  have hComm (j' : ℕ) (l' : Fin 2 → ℕ) :
      (∫ w' : Plane, G_c w' * Kfn j' l' (x₀ 2, projPlane x₀ - w')) =
        ∫ w' : Plane, Kfn j' l' (x₀ 2, projPlane x₀ - w') * G_c w' :=
    integral_congr_ae (Eventually.of_forall fun w' => mul_comm _ _)
  rw [hComm (j + 1) l, hComm j (bumpCoord l 0), hComm j (bumpCoord l 1)]
  rfl

lemma contDiff_tractionScalarBlock_of_nat (output : TractionComponent) (input : Fin 3)
    (n : ℤ) {η B_G : ℝ} (hη : 0 < η) (hB_G : 0 ≤ B_G)
    {G_c : Plane → ℂ} (hGm : AEStronglyMeasurable G_c volume) (hGb : ∀ w' : Plane, ‖G_c w'‖ ≤ B_G) :
    ∀ (m : ℕ) (j : ℕ) (l : Fin 2 → ℕ),
      ContDiff ℝ m (tractionScalarBlock output input n η j l G_c)
  | 0, j, l => by
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x =>
      (tractionScalarBlock_hasFDerivAt output input n hη hB_G j l hGm hGb x).continuousAt
  | m + 1, j, l => by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (tractionScalarBlock_hasFDerivAt output input n hη hB_G j l hGm hGb x).differentiableAt,
      by simp, ?_⟩
    have hfEq : fderiv ℝ (tractionScalarBlock output input n η j l G_c) =
        fun x => (coordProjCLM 2).smulRight (tractionScalarBlock output input n η (j + 1) l G_c x) +
          ∑ i : Fin 2, (coordProjCLM i.castSucc).smulRight
            (tractionScalarBlock output input n η j (bumpCoord l i) G_c x) := by
      ext1 x
      exact (tractionScalarBlock_hasFDerivAt output input n hη hB_G j l hGm hGb x).fderiv
    rw [hfEq]
    refine ContDiff.add ?_ ?_
    · exact ((smulRightCLM (coordProjCLM 2)).contDiff).comp
        (contDiff_tractionScalarBlock_of_nat output input n hη hB_G hGm hGb m (j + 1) l)
    · exact ContDiff.sum fun i _ =>
        ((smulRightCLM (coordProjCLM i.castSucc)).contDiff).comp
          (contDiff_tractionScalarBlock_of_nat output input n hη hB_G hGm hGb m j (bumpCoord l i))

lemma contDiff_tractionScalarBlock (output : TractionComponent) (input : Fin 3)
    (n : ℤ) {η B_G : ℝ} (hη : 0 < η) (hB_G : 0 ≤ B_G)
    (j : ℕ) (l : Fin 2 → ℕ) {G_c : Plane → ℂ}
    (hGm : AEStronglyMeasurable G_c volume) (hGb : ∀ w' : Plane, ‖G_c w'‖ ≤ B_G) :
    ContDiff ℝ ∞ (tractionScalarBlock output input n η j l G_c) :=
  contDiff_infty.mpr fun m =>
    contDiff_tractionScalarBlock_of_nat output input n hη hB_G hGm hGb m j l

def normalCount {m : ℕ} (γ : Fin m → Fin 3) : ℕ :=
  (Finset.univ.filter fun r : Fin m => γ r = 2).card

def tangCount {m : ℕ} (γ : Fin m → Fin 3) (i : Fin 2) : ℕ :=
  (Finset.univ.filter fun r : Fin m => γ r = i.castSucc).card

lemma normalCount_add_tangCount {m : ℕ} (γ : Fin m → Fin 3) :
    normalCount γ + ∑ i : Fin 2, tangCount γ i = m := by
  have hDisj : Disjoint (Finset.univ.filter fun r : Fin m => γ r = 2)
      ((Finset.univ.filter fun r : Fin m => γ r = 0) ∪
        (Finset.univ.filter fun r : Fin m => γ r = 1)) := by
    rw [Finset.disjoint_left]
    intro r hr h01
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hr h01
    rcases h01 with h0 | h1 <;> omega
  have hDisj01 : Disjoint (Finset.univ.filter fun r : Fin m => γ r = 0)
      (Finset.univ.filter fun r : Fin m => γ r = 1) := by
    rw [Finset.disjoint_left]
    intro r h0 h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    omega
  have hUnion : Finset.univ.filter (fun r : Fin m => γ r = 2) ∪
      ((Finset.univ.filter fun r : Fin m => γ r = 0) ∪
        (Finset.univ.filter fun r : Fin m => γ r = 1)) = (Finset.univ : Finset (Fin m)) := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    generalize γ r = c
    fin_cases c <;> simp
  unfold normalCount tangCount
  rw [Fin.sum_univ_two]
  change (Finset.univ.filter fun r : Fin m => γ r = 2).card +
      ((Finset.univ.filter fun r : Fin m => γ r = 0).card +
        (Finset.univ.filter fun r : Fin m => γ r = 1).card) = m
  rw [← Finset.card_union_of_disjoint hDisj01, ← Finset.card_union_of_disjoint hDisj, hUnion,
    Finset.card_fin]

lemma iteratedFDeriv_tractionScalarBlock (output : TractionComponent) (input : Fin 3)
    (n : ℤ) {η B_G : ℝ} (hη : 0 < η) (hB_G : 0 ≤ B_G)
    {G_c : Plane → ℂ} (hGm : AEStronglyMeasurable G_c volume) (hGb : ∀ w' : Plane, ‖G_c w'‖ ≤ B_G) :
    ∀ (m : ℕ) (j₀ : ℕ) (l₀ : Fin 2 → ℕ) (x : Cartesian) (v : Fin m → Cartesian),
      iteratedFDeriv ℝ m (tractionScalarBlock output input n η j₀ l₀ G_c) x v =
        ∑ γ : Fin m → Fin 3, (∏ r : Fin m, (v r (γ r) : ℝ)) •
          tractionScalarBlock output input n η (j₀ + normalCount γ) (fun i => l₀ i + tangCount γ i) G_c x
  | 0, j₀, l₀, x, v => by
    rw [iteratedFDeriv_zero_apply]
    simp [normalCount, tangCount]
  | m + 1, j₀, l₀, x, v => by
    rw [iteratedFDeriv_succ_apply_left]
    let eval := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Cartesian) ℂ (Fin.tail v)
    have hFun : (fun y : Cartesian =>
          iteratedFDeriv ℝ m (tractionScalarBlock output input n η j₀ l₀ G_c) y (Fin.tail v)) =
        fun y : Cartesian => ∑ γ : Fin m → Fin 3, (∏ r : Fin m, (v r.succ (γ r) : ℝ)) •
          tractionScalarBlock output input n η (j₀ + normalCount γ)
            (fun i => l₀ i + tangCount γ i) G_c y := by
      ext y
      exact iteratedFDeriv_tractionScalarBlock output input n hη hB_G hGm hGb m j₀ l₀ y (Fin.tail v)
    have hEval : HasFDerivAt (fun y : Cartesian =>
          iteratedFDeriv ℝ m (tractionScalarBlock output input n η j₀ l₀ G_c) y (Fin.tail v))
        (eval.comp (fderiv ℝ (iteratedFDeriv ℝ m (tractionScalarBlock output input n η j₀ l₀ G_c)) x)) x := by
      have hf_diff : DifferentiableAt ℝ
          (iteratedFDeriv ℝ m (tractionScalarBlock output input n η j₀ l₀ G_c)) x :=
        (contDiff_tractionScalarBlock output input n hη hB_G j₀ l₀ hGm hGb).differentiable_iteratedFDeriv
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)) x
      exact (ContinuousLinearMap.hasFDerivAt eval).comp x hf_diff.hasFDerivAt
    have hTerm (γ : Fin m → Fin 3) : HasFDerivAt (fun y : Cartesian =>
          (∏ r : Fin m, (v r.succ (γ r) : ℝ)) •
            tractionScalarBlock output input n η (j₀ + normalCount γ)
              (fun i => l₀ i + tangCount γ i) G_c y)
        ((∏ r : Fin m, (v r.succ (γ r) : ℝ)) •
          ((coordProjCLM 2).smulRight (tractionScalarBlock output input n η (j₀ + normalCount γ + 1)
              (fun i => l₀ i + tangCount γ i) G_c x) +
            ∑ i : Fin 2, (coordProjCLM i.castSucc).smulRight
              (tractionScalarBlock output input n η (j₀ + normalCount γ)
                (bumpCoord (fun i' => l₀ i' + tangCount γ i') i) G_c x))) x :=
      (tractionScalarBlock_hasFDerivAt output input n hη hB_G (j₀ + normalCount γ)
        (fun i => l₀ i + tangCount γ i) hGm hGb x).const_smul
        (∏ r : Fin m, (v r.succ (γ r) : ℝ))
    have hSum : HasFDerivAt (fun y : Cartesian => ∑ γ : Fin m → Fin 3,
          (∏ r : Fin m, (v r.succ (γ r) : ℝ)) •
            tractionScalarBlock output input n η (j₀ + normalCount γ)
              (fun i => l₀ i + tangCount γ i) G_c y)
        (∑ γ : Fin m → Fin 3, (∏ r : Fin m, (v r.succ (γ r) : ℝ)) •
          ((coordProjCLM 2).smulRight (tractionScalarBlock output input n η (j₀ + normalCount γ + 1)
              (fun i => l₀ i + tangCount γ i) G_c x) +
            ∑ i : Fin 2, (coordProjCLM i.castSucc).smulRight
              (tractionScalarBlock output input n η (j₀ + normalCount γ)
                (bumpCoord (fun i' => l₀ i' + tangCount γ i') i) G_c x))) x :=
      HasFDerivAt.fun_sum fun γ _ => hTerm γ
    rw [hFun] at hEval
    have hDerivEq := hEval.unique hSum
    have hLHS : ((fderiv ℝ (iteratedFDeriv ℝ m
          (tractionScalarBlock output input n η j₀ l₀ G_c)) x) (v 0)) (Fin.tail v) =
        (eval.comp (fderiv ℝ (iteratedFDeriv ℝ m
          (tractionScalarBlock output input n η j₀ l₀ G_c)) x)) (v 0) := rfl
    rw [hLHS, hDerivEq]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
      add_apply, ContinuousLinearMap.smulRight_apply, coordProjCLM_apply]
    let e : (Fin (m + 1) → Fin 3) ≃ Fin 3 × (Fin m → Fin 3) :=
      { toFun := fun γ => (γ 0, Fin.tail γ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun γ => Fin.cons_self_tail γ
        right_inv := fun p => Prod.ext (by simp) (by simp) }
    have hReindex :
        (∑ γ : Fin (m + 1) → Fin 3, (∏ r : Fin (m + 1), (v r (γ r) : ℝ)) •
          tractionScalarBlock output input n η (j₀ + normalCount γ)
            (fun i => l₀ i + tangCount γ i) G_c x) =
        ∑ γ : Fin m → Fin 3, ∑ a : Fin 3,
          (∏ r : Fin (m + 1), (v r ((Fin.cons (α := fun _ => Fin 3) a γ) r) : ℝ)) •
          tractionScalarBlock output input n η
            (j₀ + normalCount (Fin.cons (α := fun _ => Fin 3) a γ))
            (fun i => l₀ i + tangCount (Fin.cons (α := fun _ => Fin 3) a γ) i) G_c x := by
      have h1 :
          (∑ γ : Fin (m + 1) → Fin 3, (∏ r : Fin (m + 1), (v r (γ r) : ℝ)) •
            tractionScalarBlock output input n η (j₀ + normalCount γ)
              (fun i => l₀ i + tangCount γ i) G_c x) =
          ∑ p : Fin 3 × (Fin m → Fin 3),
            (∏ r : Fin (m + 1), (v r ((Fin.cons (α := fun _ => Fin 3) p.1 p.2) r) : ℝ)) •
              tractionScalarBlock output input n η
                (j₀ + normalCount (Fin.cons (α := fun _ => Fin 3) p.1 p.2))
                (fun i => l₀ i + tangCount (Fin.cons (α := fun _ => Fin 3) p.1 p.2) i) G_c x :=
        Fintype.sum_equiv e _ _ fun γ => by
          have hγ : Fin.cons (α := fun _ => Fin 3) (e γ).1 (e γ).2 = γ := Fin.cons_self_tail γ
          simp only [hγ]
      rw [h1, Fintype.sum_prod_type, Finset.sum_comm]
    rw [hReindex]
    have hSplit : ∀ γ : Fin m → Fin 3,
        (∑ a : Fin 3, (∏ r : Fin (m + 1),
              (v r ((Fin.cons (α := fun _ => Fin 3) a γ) r) : ℝ)) •
            tractionScalarBlock output input n η
              (j₀ + normalCount (Fin.cons (α := fun _ => Fin 3) a γ))
              (fun i => l₀ i + tangCount (Fin.cons (α := fun _ => Fin 3) a γ) i) G_c x) =
        (∏ r : Fin m, (v r.succ (γ r) : ℝ)) •
          (v 0 2 • tractionScalarBlock output input n η (j₀ + normalCount γ + 1)
              (fun i => l₀ i + tangCount γ i) G_c x +
            ∑ i : Fin 2, v 0 i.castSucc • tractionScalarBlock output input n η (j₀ + normalCount γ)
              (bumpCoord (fun i' => l₀ i' + tangCount γ i') i) G_c x) := by
      intro γ
      rw [Fin.sum_univ_three]
      have hProd (a : Fin 3) :
          (∏ r : Fin (m + 1), (v r ((Fin.cons (α := fun _ => Fin 3) a γ) r) : ℝ)) =
            (v 0 a) * ∏ r : Fin m, (v r.succ (γ r) : ℝ) := by
        rw [Fin.prod_univ_succ]
        simp
      have hNorm2 : normalCount (Fin.cons (2 : Fin 3) γ) = normalCount γ + 1 := by
        unfold normalCount
        rw [Fin.card_filter_univ_succ]
        simp
      have hNorm0 : normalCount (Fin.cons (0 : Fin 3) γ) = normalCount γ := by
        unfold normalCount
        rw [Fin.card_filter_univ_succ]
        simp
      have hNorm1 : normalCount (Fin.cons (1 : Fin 3) γ) = normalCount γ := by
        unfold normalCount
        rw [Fin.card_filter_univ_succ]
        simp
      have hTang2 (i : Fin 2) : tangCount (Fin.cons (2 : Fin 3) γ) i = tangCount γ i := by
        unfold tangCount
        rw [Fin.card_filter_univ_succ]
        have hne : (2 : Fin 3) ≠ i.castSucc := by fin_cases i <;> decide
        simp [hne]
      have hTang0 : (fun i => l₀ i + tangCount (Fin.cons (0 : Fin 3) γ) i) =
          bumpCoord (fun i' => l₀ i' + tangCount γ i') 0 := by
        ext i; fin_cases i <;> (simp [tangCount, bumpCoord, Fin.card_filter_univ_succ]; try ring)
      have hTang1 : (fun i => l₀ i + tangCount (Fin.cons (1 : Fin 3) γ) i) =
          bumpCoord (fun i' => l₀ i' + tangCount γ i') 1 := by
        ext i; fin_cases i <;> (simp [tangCount, bumpCoord, Fin.card_filter_univ_succ]; try ring)
      rw [hProd 0, hProd 1, hProd 2, hNorm0, hNorm1, hNorm2, hTang0, hTang1]
      have hT2fun : (fun i => l₀ i + tangCount (Fin.cons (2 : Fin 3) γ) i) =
          fun i => l₀ i + tangCount γ i := funext fun i => by rw [hTang2 i]
      rw [hT2fun, Fin.sum_univ_two]
      simp only [Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one, add_assoc]
      rw [mul_smul, mul_smul, mul_smul, smul_add, smul_add]
      rw [smul_comm ((v 0).ofLp 0), smul_comm ((v 0).ofLp 1), smul_comm ((v 0).ofLp 2)]
      abel
    refine Finset.sum_congr rfl fun γ _ => ?_
    exact (hSplit γ).symm

lemma norm_iteratedFDerivWithin_tractionScalarBlock_le (output : TractionComponent) (input : Fin 3)
    (n : ℤ) {η B_G : ℝ} (hη : 0 < η) (hB_G : 0 ≤ B_G)
    {G_c : Plane → ℂ} (hGm : AEStronglyMeasurable G_c volume) (hGb : ∀ w' : Plane, ‖G_c w'‖ ≤ B_G)
    (m : ℕ) {x : Cartesian} (hx : x ∈ closedHalfSpace) :
    ‖iteratedFDerivWithin ℝ m (tractionScalarBlock output input n η 0 0 G_c) closedHalfSpace x‖ ≤
      ∑ γ : Fin m → Fin 3,
        ‖tractionScalarBlock output input n η (normalCount γ) (tangCount γ) G_c x‖ := by
  rw [iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_closedHalfSpace
    ((contDiff_tractionScalarBlock_of_nat output input n hη hB_G hGm hGb m 0 0).contDiffAt) hx]
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  rw [iteratedFDeriv_tractionScalarBlock output input n hη hB_G hGm hGb m 0 0 x v]
  simp only [Nat.zero_add, Pi.zero_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun γ _ => ?_
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_
    (norm_nonneg (tractionScalarBlock output input n η (normalCount γ) (tangCount γ) G_c x))
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod (fun r _ => abs_nonneg (v r (γ r))) fun r _ => by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (v r) (γ r)

private def tractionKernel (output : TractionComponent) (input : Fin 3)
    (a η : ℝ) (j : ℕ) (l : Fin 2 → ℕ) (p : ℝ × Plane) : ℂ :=
  angularInverse (tractionMatrixEntry output input (lpAnnulus 2) a η j l p.1) p.2

private lemma tractionKernel_hasFDerivAt' (output : TractionComponent) (input : Fin 3)
    {η a : ℝ} (hη : 0 < η) (ha : 0 < a) (j : ℕ) (l : Fin 2 → ℕ) (p₀ : ℝ × Plane) :
    HasFDerivAt (tractionKernel output input a η j l)
      ((ContinuousLinearMap.fst ℝ ℝ Plane).smulRight
          (tractionKernel output input a η (j + 1) l p₀) +
        (∑ i : Fin 2,
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp
              ((EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap.comp
                (ContinuousLinearMap.snd ℝ ℝ Plane))).smulRight
            (tractionKernel output input a η j (bumpCoord l i) p₀)))
      p₀ :=
  tractionKernel_hasFDerivAt output input hη ha j l p₀

private lemma tractionKernel_continuous (output : TractionComponent) (input : Fin 3)
    {η a : ℝ} (hη : 0 < η) (ha : 0 < a) (j : ℕ) (l : Fin 2 → ℕ) :
    Continuous (tractionKernel output input a η j l) :=
  continuous_iff_continuousAt.mpr fun p =>
    (tractionKernel_hasFDerivAt' output input hη ha j l p).continuousAt

private lemma integral_deriv_eq_zero_of_tendsto {F F' : ℝ → ℂ}
    (hDeriv : ∀ s : ℝ, HasDerivAt F (F' s) s) (hInt : Integrable F' volume)
    (hBot : Tendsto F atBot (nhds 0)) (hTop : Tendsto F atTop (nhds 0)) :
    ∫ s : ℝ, F' s = 0 := by
  rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hDeriv hInt hBot hTop, sub_self]

def basisPlane (i : Fin 2) : Plane := EuclideanSpace.single i (1 : ℝ)

@[simp] lemma norm_basisPlane (i : Fin 2) : ‖basisPlane i‖ = 1 := by
  simp [basisPlane, PiLp.norm_single]

private lemma tractionScalarBlock_eq_tractionKernel (output : TractionComponent) (input : Fin 3)
    (n : ℤ) (η : ℝ) (j : ℕ) (l : Fin 2 → ℕ) (G_c : Plane → ℂ) (x : Cartesian) :
    tractionScalarBlock output input n η j l G_c x =
      ∫ z' : Plane, tractionKernel output input ((2 : ℝ) ^ n) η j l (x 2, z') *
        G_c (projPlane x - z') := rfl

private lemma tractionKernel_ibp_line (output : TractionComponent) (input : Fin 3)
    {a η B_G : ℝ} (hη : 0 < η) (ha : 0 < a) (hB_G : 0 ≤ B_G)
    (j : ℕ) (l : Fin 2 → ℕ) (i : Fin 2) (y₀ : ℝ) (x₀' u : Plane) (hu : u i = 0)
    {G_c : Plane → ℂ} (hG_cd : ContDiff ℝ 1 G_c) (hGb : ∀ z' : Plane, ‖G_c z'‖ ≤ B_G)
    (hInt_line : Integrable (fun s : ℝ =>
      tractionKernel output input a η j (bumpCoord l i) (y₀, s • basisPlane i + u) *
          G_c (x₀' - (s • basisPlane i + u)) -
        tractionKernel output input a η j l (y₀, s • basisPlane i + u) *
          fderiv ℝ G_c (x₀' - (s • basisPlane i + u)) (basisPlane i)) volume) :
    ∫ s : ℝ,
      (tractionKernel output input a η j (bumpCoord l i) (y₀, s • basisPlane i + u) *
          G_c (x₀' - (s • basisPlane i + u)) -
        tractionKernel output input a η j l (y₀, s • basisPlane i + u) *
          fderiv ℝ G_c (x₀' - (s • basisPlane i + u)) (basisPlane i)) = 0 := by
  obtain ⟨C0, hC0, hBd0⟩ := tractionKernel_decay_lower output input hη ha j l y₀ 4 (Nat.succ_pos 3)
  let φ (s : ℝ) : ℂ :=
    tractionKernel output input a η j l (y₀, s • basisPlane i + u) *
      G_c (x₀' - (s • basisPlane i + u))
  have hDeriv_s (s : ℝ) : HasDerivAt φ
      (tractionKernel output input a η j (bumpCoord l i) (y₀, s • basisPlane i + u) *
          G_c (x₀' - (s • basisPlane i + u)) -
        tractionKernel output input a η j l (y₀, s • basisPlane i + u) *
          fderiv ℝ G_c (x₀' - (s • basisPlane i + u)) (basisPlane i)) s := by
    have hLine0 : HasDerivAt (fun s' : ℝ => s' • basisPlane i + u) (basisPlane i) s := by
      have hL1 : HasDerivAt (fun s' : ℝ => s' • basisPlane i + u) ((1 : ℝ) • basisPlane i) s :=
        ((hasDerivAt_id s).smul_const (basisPlane i)).add_const u
      exact hL1.congr_deriv (one_smul _ _)
    have hLine : HasDerivAt (fun s' : ℝ => (y₀, s' • basisPlane i + u))
        ((0 : ℝ), basisPlane i) s :=
      (hasDerivAt_const s y₀).prodMk hLine0
    have hK_d := (tractionKernel_hasFDerivAt' output input hη ha j l
      (y₀, s • basisPlane i + u)).comp_hasDerivAt s hLine
    have hK_d' : HasDerivAt
        (fun s' : ℝ => tractionKernel output input a η j l (y₀, s' • basisPlane i + u))
        (tractionKernel output input a η j (bumpCoord l i) (y₀, s • basisPlane i + u)) s := by
      refine hK_d.congr_deriv ?_
      simp only [add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', zero_smul, FunLike.coe_sum,
        Finset.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
      fin_cases i <;> simp [basisPlane, EuclideanSpace.single]
    have hArg : HasDerivAt (fun s' : ℝ => x₀' - (s' • basisPlane i + u))
        (-basisPlane i) s := by
      have hSub := (hasDerivAt_const s x₀').sub hLine0
      exact hSub.congr_deriv (zero_sub _)
    have hG_d : HasDerivAt (fun s' : ℝ => G_c (x₀' - (s' • basisPlane i + u)))
        (-(fderiv ℝ G_c (x₀' - (s • basisPlane i + u)) (basisPlane i))) s := by
      have h1 := ((hG_cd.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt s hArg
      refine h1.congr_deriv ?_
      simp [ContinuousLinearMap.map_neg]
    have hProd := hK_d'.mul hG_d
    refine hProd.congr_deriv ?_
    ring
  have hNorm_ge (s : ℝ) : |s| ≤ ‖s • basisPlane i + u‖ := by
    rw [EuclideanSpace.norm_eq]
    have hTerm : (s • basisPlane i + u) i = s := by
      simp [basisPlane, EuclideanSpace.single, hu]
    have hSq : s ^ 2 ≤ ∑ k : Fin 2, ‖(s • basisPlane i + u) k‖ ^ 2 := by
      have hSingle := Finset.single_le_sum (f := fun k : Fin 2 => ‖(s • basisPlane i + u) k‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rwa [hTerm, Real.norm_eq_abs, sq_abs] at hSingle
    calc |s| = Real.sqrt (s ^ 2) := (Real.sqrt_sq_eq_abs s).symm
      _ ≤ Real.sqrt (∑ k : Fin 2, ‖(s • basisPlane i + u) k‖ ^ 2) := Real.sqrt_le_sqrt hSq
  have hBound_φ (s : ℝ) : ‖φ s‖ ≤ (C0 * B_G) / (1 + a * |s|) ^ 4 := by
    rw [norm_mul]
    have hDen : (1 + a * |s|) ^ 4 ≤ (1 + a * ‖s • basisPlane i + u‖) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith [mul_le_mul_of_nonneg_left (hNorm_ge s) ha.le]) 4
    calc ‖tractionKernel output input a η j l (y₀, s • basisPlane i + u)‖ *
          ‖G_c (x₀' - (s • basisPlane i + u))‖
        ≤ (C0 / (1 + a * ‖s • basisPlane i + u‖) ^ 4) * B_G :=
          mul_le_mul (hBd0 y₀ le_rfl _) (hGb _) (norm_nonneg _) (div_nonneg hC0 (by positivity))
      _ ≤ (C0 / (1 + a * |s|) ^ 4) * B_G :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hC0 (by positivity) hDen) hB_G
      _ = (C0 * B_G) / (1 + a * |s|) ^ 4 := by ring
  have hTend_top : Tendsto φ atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have h0 : Tendsto (fun s : ℝ => (C0 * B_G) / (1 + a * |s|) ^ 4) atTop (nhds 0) := by
      have hBase : Tendsto (fun s : ℝ => a * |s| + (1 : ℝ)) atTop atTop :=
        (Filter.Tendsto.const_mul_atTop ha tendsto_abs_atTop_atTop).atTop_add
          (tendsto_const_nhds (x := (1 : ℝ)))
      have hInf : Tendsto (fun s : ℝ => (1 + a * |s|) ^ 4) atTop atTop :=
        (tendsto_pow_atTop (Nat.succ_ne_zero 3)).comp (hBase.congr fun s => add_comm _ _)
      exact tendsto_const_nhds.div_atTop hInf
    exact squeeze_zero (fun s => norm_nonneg _) hBound_φ h0
  have hTend_bot : Tendsto φ atBot (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have h0 : Tendsto (fun s : ℝ => (C0 * B_G) / (1 + a * |s|) ^ 4) atBot (nhds 0) := by
      have hBase : Tendsto (fun s : ℝ => a * |s| + (1 : ℝ)) atBot atTop :=
        (Filter.Tendsto.const_mul_atTop ha tendsto_abs_atBot_atTop).atTop_add
          (tendsto_const_nhds (x := (1 : ℝ)))
      have hInf : Tendsto (fun s : ℝ => (1 + a * |s|) ^ 4) atBot atTop :=
        (tendsto_pow_atTop (Nat.succ_ne_zero 3)).comp (hBase.congr fun s => add_comm _ _)
      exact tendsto_const_nhds.div_atTop hInf
    exact squeeze_zero (fun s => norm_nonneg _) hBound_φ h0
  exact integral_deriv_eq_zero_of_tendsto hDeriv_s hInt_line hTend_bot hTend_top

private lemma plane_integral_eq_zero_of_lines (i : Fin 2) (F : Plane → ℂ)
    (hInt : Integrable F volume)
    (hLines : ∀ t : ℝ, Integrable (fun s : ℝ => F (s • basisPlane i + t • basisPlane (1 - i))) volume →
      ∫ s : ℝ, F (s • basisPlane i + t • basisPlane (1 - i)) = 0) :
    ∫ z' : Plane, F z' = 0 := by
  let e_plane : Plane ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo fun _ => ℝ)
  have he_mp : MeasurePreserving e_plane volume volume :=
    (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).comp
      (PiLp.volume_preserving_ofLp (Fin 2))
  let e_dir : Plane ≃ᵐ ℝ × ℝ := match i with
    | 0 => e_plane
    | 1 => e_plane.trans MeasurableEquiv.prodComm
  have he_dir_mp : MeasurePreserving e_dir volume (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    fin_cases i
    · exact he_mp
    · exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ))).comp he_mp
  have hpt (s t : ℝ) : e_dir.symm (s, t) = s • basisPlane i + t • basisPlane (1 - i) := by
    fin_cases i
    · ext k; fin_cases k <;>
        simp [e_dir, e_plane, basisPlane, EuclideanSpace.single]
    · ext k; fin_cases k <;>
        simp [e_dir, e_plane, basisPlane, EuclideanSpace.single, MeasurableEquiv.prodComm]
  have hInt_prod : Integrable (fun p : ℝ × ℝ => F (e_dir.symm p)) (volume.prod volume) :=
    (he_dir_mp.symm.integrable_comp_emb e_dir.symm.measurableEmbedding).mpr hInt
  rw [← he_dir_mp.symm.integral_comp' F, MeasureTheory.integral_prod_symm _ hInt_prod]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hInt_prod.prod_left_ae] with t ht
  have hEq_s : (fun s : ℝ => F (e_dir.symm (s, t))) =
      fun s : ℝ => F (s • basisPlane i + t • basisPlane (1 - i)) := funext fun s => by rw [hpt]
  change ∫ s : ℝ, F (e_dir.symm (s, t)) = 0
  rw [hEq_s]
  exact hLines t (by rw [← hEq_s]; exact ht)

private lemma tractionKernel_ibp_zero (output : TractionComponent) (input : Fin 3)
    {a η B_G B_G' : ℝ} (hη : 0 < η) (ha : 0 < a) (hB_G : 0 ≤ B_G) (hB_G' : 0 ≤ B_G')
    (j : ℕ) (l : Fin 2 → ℕ) (i : Fin 2) (y₀ : ℝ) (x₀' : Plane) {G_c : Plane → ℂ}
    (hG_cd : ContDiff ℝ 1 G_c) (hGb : ∀ z' : Plane, ‖G_c z'‖ ≤ B_G)
    (hG'b : ∀ z' : Plane, ‖fderiv ℝ G_c z'‖ ≤ B_G') :
    (∫ z' : Plane, tractionKernel output input a η j (bumpCoord l i) (y₀, z') * G_c (x₀' - z')) =
      ∫ z' : Plane, tractionKernel output input a η j l (y₀, z') *
        fderiv ℝ G_c (x₀' - z') (basisPlane i) := by
  obtain ⟨C0, hC0, hBd0⟩ := tractionKernel_decay_lower output input hη ha j l y₀ 4 (Nat.succ_pos 3)
  obtain ⟨C1, hC1, hBd1⟩ := tractionKernel_decay_lower output input hη ha j (bumpCoord l i) y₀ 4 (Nat.succ_pos 3)
  have hG_cont : Continuous G_c := hG_cd.continuous
  have hG'_cont : Continuous (fun z' : Plane => fderiv ℝ G_c z' (basisPlane i)) :=
    ((hG_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hG'b_dir (z' : Plane) : ‖fderiv ℝ G_c z' (basisPlane i)‖ ≤ B_G' := by
    calc ‖fderiv ℝ G_c z' (basisPlane i)‖ ≤ ‖fderiv ℝ G_c z'‖ * ‖basisPlane i‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ B_G' * 1 := mul_le_mul (hG'b z') (by rw [norm_basisPlane]) (norm_nonneg _) hB_G'
      _ = B_G' := mul_one _
  have hK_cont (l' : Fin 2 → ℕ) :
      Continuous (fun z' : Plane => tractionKernel output input a η j l' (y₀, z')) :=
    (tractionKernel_continuous output input hη ha j l').comp
      (Continuous.prodMk continuous_const continuous_id)
  have hInt1 : Integrable (fun z' : Plane =>
      tractionKernel output input a η j (bumpCoord l i) (y₀, z') * G_c (x₀' - z')) volume := by
    refine (integrable_one_add_scale_norm_pow_four ha (C1 * B_G) 0).mono' ?_ ?_
    · exact ((hK_cont (bumpCoord l i)).mul
        (hG_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · refine Eventually.of_forall fun z' => ?_
      rw [norm_mul, zero_sub, norm_neg]
      calc ‖tractionKernel output input a η j (bumpCoord l i) (y₀, z')‖ * ‖G_c (x₀' - z')‖
          ≤ (C1 / (1 + a * ‖z'‖) ^ 4) * B_G :=
            mul_le_mul (hBd1 y₀ le_rfl z') (hGb _) (norm_nonneg _) (div_nonneg hC1 (by positivity))
        _ = C1 * B_G / (1 + a * ‖z'‖) ^ 4 := by ring
  have hInt2 : Integrable (fun z' : Plane =>
      tractionKernel output input a η j l (y₀, z') *
        fderiv ℝ G_c (x₀' - z') (basisPlane i)) volume := by
    refine (integrable_one_add_scale_norm_pow_four ha (C0 * B_G') 0).mono' ?_ ?_
    · exact ((hK_cont l).mul
        (hG'_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · refine Eventually.of_forall fun z' => ?_
      rw [norm_mul, zero_sub, norm_neg]
      calc ‖tractionKernel output input a η j l (y₀, z')‖ *
            ‖fderiv ℝ G_c (x₀' - z') (basisPlane i)‖
          ≤ (C0 / (1 + a * ‖z'‖) ^ 4) * B_G' :=
            mul_le_mul (hBd0 y₀ le_rfl z') (hG'b_dir _) (norm_nonneg _)
              (div_nonneg hC0 (by positivity))
        _ = C0 * B_G' / (1 + a * ‖z'‖) ^ 4 := by ring
  have hZero : ∫ z' : Plane,
      (tractionKernel output input a η j (bumpCoord l i) (y₀, z') * G_c (x₀' - z') -
        tractionKernel output input a η j l (y₀, z') *
          fderiv ℝ G_c (x₀' - z') (basisPlane i)) = 0 :=
    plane_integral_eq_zero_of_lines i _ (hInt1.sub hInt2) fun t hInt_line =>
      tractionKernel_ibp_line output input hη ha hB_G j l i y₀ x₀'
        (t • basisPlane (1 - i)) (by fin_cases i <;> simp [basisPlane, EuclideanSpace.single])
        hG_cd hGb hInt_line
  rw [integral_sub hInt1 hInt2, sub_eq_zero] at hZero
  exact hZero

/-- One tangential integration by parts step shifting `bumpCoord l i` from the kernel onto `G_c`. -/
lemma tractionScalarBlock_ibp (output : TractionComponent) (input : Fin 3)
    (n : ℤ) {η B_G B_G' : ℝ} (hη : 0 < η) (hB_G : 0 ≤ B_G) (hB_G' : 0 ≤ B_G')
    (j : ℕ) (l : Fin 2 → ℕ) (i : Fin 2) {G_c : Plane → ℂ}
    (hG_cd : ContDiff ℝ 1 G_c) (hGb : ∀ z' : Plane, ‖G_c z'‖ ≤ B_G)
    (hG'b : ∀ z' : Plane, ‖fderiv ℝ G_c z'‖ ≤ B_G')
    {x : Cartesian} (_hx : 0 ≤ x 2) :
    tractionScalarBlock output input n η j (bumpCoord l i) G_c x =
      tractionScalarBlock output input n η j l (fun z' => fderiv ℝ G_c z' (basisPlane i)) x := by
  rw [tractionScalarBlock_eq_tractionKernel, tractionScalarBlock_eq_tractionKernel]
  exact tractionKernel_ibp_zero output input hη (zpow_pos (by norm_num) _) hB_G hB_G'
    j l i (x 2) (projPlane x) hG_cd hGb hG'b

/-! ### Section 3b.3: High/low frequency Schauder bounds and dyadic synthesis -/

private def targetOrder : TractionComponent → ℕ → ℕ
  | .pressure, k => k
  | _, k => k + 1

private lemma iteratedFDeriv_apply_eq_append (r : ℕ) :
    ∀ (l : ℕ) {f : Plane → ℂ}, ContDiff ℝ (l + r) f →
      ∀ (v : Fin r → Plane) (x : Plane) (u : Fin l → Plane),
        iteratedFDeriv ℝ l (fun z' => iteratedFDeriv ℝ r f z' v) x u =
          iteratedFDeriv ℝ (l + r) f x (Fin.append u v) := by
  induction r with
  | zero =>
    intro l f _ v x u
    have hEq : (fun z' => iteratedFDeriv ℝ 0 f z' v) = f := by
      ext z'
      simp [iteratedFDeriv_zero_apply]
    have hApp : Fin.append u v = u := funext fun i => Fin.append_left u v i
    rw [hEq, hApp]
    rfl
  | succ r ih =>
    intro l f hf v x u
    let wLast : Plane := v (Fin.last r)
    let evalLast : (Plane →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ wLast
    let f1 : Plane → ℂ := fun y => fderiv ℝ f y wLast
    have hf_fderiv : ContDiff ℝ (l + r) (fderiv ℝ f) :=
      hf.fderiv_right (by exact_mod_cast le_rfl)
    have hf1 : ContDiff ℝ (l + r) f1 := evalLast.contDiff.comp hf_fderiv
    have hFun : (fun z' => iteratedFDeriv ℝ (r + 1) f z' v) =
        fun z' => iteratedFDeriv ℝ r f1 z' (Fin.init v) := by
      ext z'
      have hcd_r : ContDiffAt ℝ r (fderiv ℝ f) z' :=
        (hf.fderiv_right (by exact_mod_cast (by omega : r + 1 ≤ l + (r + 1)))).contDiffAt
      have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_left evalLast hcd_r (i := r) le_rfl
      rw [iteratedFDeriv_succ_apply_right]
      change (evalLast.compContinuousMultilinearMap (iteratedFDeriv ℝ r (fderiv ℝ f) z'))
          (Fin.init v) = iteratedFDeriv ℝ r (⇑evalLast ∘ fderiv ℝ f) z' (Fin.init v)
      rw [← hcomp]
    have hInd := ih l hf1 (Fin.init v) x u
    have hcd_lr : ContDiffAt ℝ (l + r) (fderiv ℝ f) x := hf_fderiv.contDiffAt
    have hcomp_lr := ContinuousLinearMap.iteratedFDeriv_comp_left evalLast hcd_lr
      (i := l + r) le_rfl
    have hL : iteratedFDeriv ℝ (l + r) f1 x (Fin.append u (Fin.init v)) =
        ((iteratedFDeriv ℝ (l + r) (fderiv ℝ f) x) (Fin.append u (Fin.init v))) wLast := by
      change (iteratedFDeriv ℝ (l + r) (⇑evalLast ∘ fderiv ℝ f) x) (Fin.append u (Fin.init v)) = _
      rw [hcomp_lr]
      rfl
    rw [hFun, hInd, hL]
    have hInit : Fin.init (n := l + r) (Fin.append (m := l) (n := r + 1) u v) =
        Fin.append u (Fin.init v) := by
      funext ⟨k, hk⟩
      rcases lt_or_ge k l with hkl | hlk
      · have hk1 : k < l := hkl
        have hk2 : k < l + (r + 1) := by omega
        calc
          Fin.init (n := l + r) (Fin.append (m := l) (n := r + 1) u v) ⟨k, hk⟩
              = Fin.append (m := l) (n := r + 1) u v ⟨k, hk2⟩ := rfl
          _ = u ⟨k, hk1⟩ := Fin.append_left u v ⟨k, hk1⟩
          _ = Fin.append u (Fin.init v) ⟨k, hk⟩ := (Fin.append_left u (Fin.init v) ⟨k, hk1⟩).symm
      · have hkr : k - l < r := by omega
        have hk1 : k < l + (r + 1) := by omega
        have hRight1 : Fin.append (m := l) (n := r + 1) u v ⟨k, hk1⟩ = v ⟨k - l, by omega⟩ := by
          have h := Fin.append_right u v ⟨k - l, by omega⟩
          convert h using 2
          ext; dsimp; omega
        have hRight2 : Fin.append u (Fin.init v) ⟨k, hk⟩ = Fin.init v ⟨k - l, hkr⟩ := by
          have h := Fin.append_right u (Fin.init v) ⟨k - l, hkr⟩
          convert h using 2
          ext; dsimp; omega
        calc
          Fin.init (n := l + r) (Fin.append (m := l) (n := r + 1) u v) ⟨k, hk⟩
              = Fin.append (m := l) (n := r + 1) u v ⟨k, hk1⟩ := rfl
          _ = v ⟨k - l, by omega⟩ := hRight1
          _ = Fin.init v ⟨k - l, hkr⟩ := rfl
          _ = Fin.append u (Fin.init v) ⟨k, hk⟩ := hRight2.symm
    have hLast : Fin.append (m := l) (n := r + 1) u v (Fin.last (l + r)) = wLast := by
      dsimp [wLast]
      have h := Fin.append_right u v (Fin.last r)
      convert h using 2
      ext
      simp
    have hEqR := (iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := f) (x := x) (n := l + r)
      (Fin.append (m := l) (n := r + 1) u v)).symm
    rw [hInit, hLast] at hEqR
    exact hEqR

private lemma norm_iteratedFDeriv_apply_le {r l : ℕ} {f : Plane → ℂ}
    (hf : ContDiff ℝ (l + r) f) (v : Fin r → Plane) (x : Plane) :
    ‖iteratedFDeriv ℝ l (fun z' => iteratedFDeriv ℝ r f z' v) x‖ ≤
      ‖iteratedFDeriv ℝ (l + r) f x‖ * ∏ p : Fin r, ‖v p‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)) fun u => ?_
  rw [iteratedFDeriv_apply_eq_append r l hf v x u]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  ring

private lemma norm_iteratedFDeriv_apply_sub_le {r l : ℕ} {f : Plane → ℂ}
    (hf : ContDiff ℝ (l + r) f) (v : Fin r → Plane) (a b : Plane) :
    ‖iteratedFDeriv ℝ l (fun z' => iteratedFDeriv ℝ r f z' v) a -
        iteratedFDeriv ℝ l (fun z' => iteratedFDeriv ℝ r f z' v) b‖ ≤
      ‖iteratedFDeriv ℝ (l + r) f a - iteratedFDeriv ℝ (l + r) f b‖ * ∏ p : Fin r, ‖v p‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)) fun u => ?_
  change ‖iteratedFDeriv ℝ l (fun z' => iteratedFDeriv ℝ r f z' v) a u -
      iteratedFDeriv ℝ l (fun z' => iteratedFDeriv ℝ r f z' v) b u‖ ≤ _
  rw [iteratedFDeriv_apply_eq_append r l hf v a u, iteratedFDeriv_apply_eq_append r l hf v b u]
  change ‖(iteratedFDeriv ℝ (l + r) f a - iteratedFDeriv ℝ (l + r) f b) (Fin.append u v)‖ ≤ _
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  ring

private lemma norm_iteratedFDeriv_sub_cast {a b : ℕ} (hab : a = b) (f : Plane → ℂ) (x y : Plane) :
    ‖iteratedFDeriv ℝ a f x - iteratedFDeriv ℝ a f y‖ =
      ‖iteratedFDeriv ℝ b f x - iteratedFDeriv ℝ b f y‖ := by
  subst hab
  rfl

private lemma tractionScalarBlock_ibp_seq (output : TractionComponent) (input : Fin 3)
    (n : ℤ) {η B_G : ℝ} (hη : 0 < η) (hB_G : 0 ≤ B_G) :
    ∀ (r : ℕ) (j : ℕ) (l : Fin 2 → ℕ) {G_c : Plane → ℂ},
      ContDiff ℝ r G_c →
      (∀ s ≤ r, ∀ z' : Plane, ‖iteratedFDeriv ℝ s G_c z'‖ ≤ B_G) →
      r ≤ l 0 + l 1 →
      ∃ (l' : Fin 2 → ℕ) (v : Fin r → Fin 2),
        l' 0 + l' 1 + r = l 0 + l 1 ∧
        ∀ {x : Cartesian}, 0 ≤ x 2 →
          tractionScalarBlock output input n η j l G_c x =
            tractionScalarBlock output input n η j l'
              (fun z' => iteratedFDeriv ℝ r G_c z' (fun p => basisPlane (v p))) x := by
  intro r
  induction r with
  | zero =>
    intro j l G_c _ _ _
    refine ⟨l, Fin.elim0, by omega, fun {x} _ => ?_⟩
    simp [iteratedFDeriv_zero_apply]
  | succ r ih =>
    intro j l G_c hG_cd hG_bd hrl
    have hl_pos : 0 < l 0 + l 1 := by omega
    have hPeel : ∃ (l₁ : Fin 2 → ℕ) (i₀ : Fin 2), l = bumpCoord l₁ i₀ ∧ r ≤ l₁ 0 + l₁ 1 := by
      by_cases h0 : 0 < l 0
      · refine ⟨fun i => if i = 0 then l 0 - 1 else l 1, 0, ?_, ?_⟩
        · ext i; fin_cases i <;> (simp [bumpCoord]; try omega)
        · simp; omega
      · refine ⟨fun i => if i = 1 then l 1 - 1 else l 0, 1, ?_, ?_⟩
        · ext i; fin_cases i <;> (simp [bumpCoord]; try omega)
        · simp; omega
    obtain ⟨l₁, i₀, hl_eq, hr₁⟩ := hPeel
    let eval₀ : (Plane →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (basisPlane i₀)
    let G₁ : Plane → ℂ := fun z' => fderiv ℝ G_c z' (basisPlane i₀)
    have hG₁_cd : ContDiff ℝ r G₁ :=
      eval₀.contDiff.comp (hG_cd.fderiv_right (by exact_mod_cast le_rfl))
    have hG₁_bd : ∀ s ≤ r, ∀ z' : Plane, ‖iteratedFDeriv ℝ s G₁ z'‖ ≤ B_G := by
      intro s hs z'
      have hcd_s : ContDiffAt ℝ s (fderiv ℝ G_c) z' :=
        (hG_cd.fderiv_right (by exact_mod_cast (by omega : s + 1 ≤ r + 1))).contDiffAt
      have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_left eval₀ hcd_s (i := s) le_rfl
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u => ?_
      change ‖iteratedFDeriv ℝ s (⇑eval₀ ∘ fderiv ℝ G_c) z' u‖ ≤ _
      rw [hcomp]
      change ‖((iteratedFDeriv ℝ s (fderiv ℝ G_c) z') u) (basisPlane i₀)‖ ≤ _
      have hL := (iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := G_c) (x := z') (n := s)
          (Fin.snoc (α := fun _ => Plane) u (basisPlane i₀))).symm
      simp only [Fin.init_snoc, Fin.snoc_last] at hL
      rw [hL]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      have hProd : (∏ i : Fin (s + 1), ‖Fin.snoc (α := fun _ => Plane) u (basisPlane i₀) i‖) =
          (∏ i : Fin s, ‖u i‖) * 1 := by
        rw [Fin.prod_univ_castSucc]
        have hLastNorm : ‖Fin.snoc (α := fun _ => Plane) u (basisPlane i₀) (Fin.last s)‖ = 1 := by
          rw [Fin.snoc_last, norm_basisPlane]
        have hCast : (∏ i : Fin s, ‖Fin.snoc (α := fun _ => Plane) u (basisPlane i₀) i.castSucc‖) =
            ∏ i : Fin s, ‖u i‖ := by
          congr 1; ext i; rw [Fin.snoc_castSucc]
        rw [hCast, hLastNorm]
      rw [hProd, mul_one]
      exact mul_le_mul_of_nonneg_right (hG_bd (s + 1) (by omega) z')
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    obtain ⟨l', v₁, hl'sum, hIBP₁⟩ := ih j l₁ hG₁_cd hG₁_bd hr₁
    have hl_sum_eq : l 0 + l 1 = l₁ 0 + l₁ 1 + 1 := by
      rw [hl_eq]
      fin_cases i₀ <;> simp [bumpCoord] <;> omega
    refine ⟨l', Fin.snoc (α := fun _ => Fin 2) v₁ i₀, by omega, fun {x} hx => ?_⟩
    have h1_le : (1 : ℕ) ≤ r + 1 := Nat.le_add_left 1 r
    have hG_cd1 : ContDiff ℝ 1 G_c := hG_cd.of_le (by exact_mod_cast h1_le)
    have hGb : ∀ z' : Plane, ‖G_c z'‖ ≤ B_G := fun z' => by
      simpa [norm_iteratedFDeriv_zero] using hG_bd 0 (Nat.zero_le _) z'
    have hG'b : ∀ z' : Plane, ‖fderiv ℝ G_c z'‖ ≤ B_G := fun z' => by
      simpa [norm_iteratedFDeriv_one] using hG_bd 1 h1_le z'
    rw [hl_eq, tractionScalarBlock_ibp output input n hη hB_G hB_G j l₁ i₀ hG_cd1 hGb hG'b hx]
    rw [hIBP₁ hx]
    congr 1
    ext z'
    have hcd_r : ContDiffAt ℝ r (fderiv ℝ G_c) z' :=
      (hG_cd.fderiv_right (by exact_mod_cast le_rfl)).contDiffAt
    have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_left eval₀ hcd_r (i := r) le_rfl
    change iteratedFDeriv ℝ r (⇑eval₀ ∘ fderiv ℝ G_c) z' (fun p => basisPlane (v₁ p)) = _
    rw [hcomp]
    change ((iteratedFDeriv ℝ r (fderiv ℝ G_c) z') (fun p => basisPlane (v₁ p))) (basisPlane i₀) = _
    let wAll : Fin (r + 1) → Plane := fun p => basisPlane (Fin.snoc (α := fun _ => Fin 2) v₁ i₀ p)
    have hEq := (iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := G_c) (x := z') (n := r) wAll).symm
    have hInit : Fin.init wAll = fun p => basisPlane (v₁ p) := by
      ext p
      simp [wAll, Fin.init_def, Fin.snoc_castSucc]
    have hLast : wAll (Fin.last r) = basisPlane i₀ := by
      simp [wAll, Fin.snoc_last]
    rw [hInit, hLast] at hEq
    exact hEq

private lemma rpow_zpow_sub_le_neg_beta {n : ℕ} {q : ℤ} {β : ℝ} (hq : q ≤ 0) :
    ((2 : ℝ) ^ (n : ℤ)) ^ ((q : ℝ) - β) ≤ ((2 : ℝ) ^ (-β)) ^ n := by
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (n : ℤ) := by
    rw [zpow_natCast]
    exact one_le_pow₀ (by norm_num)
  have hExp : (q : ℝ) - β ≤ -β := by
    have : (q : ℝ) ≤ 0 := by exact_mod_cast hq
    linarith
  calc
    ((2 : ℝ) ^ (n : ℤ)) ^ ((q : ℝ) - β)
        ≤ ((2 : ℝ) ^ (n : ℤ)) ^ (-β) := Real.rpow_le_rpow_of_exponent_le h2 hExp
    _ = ((2 : ℝ) ^ (-β)) ^ n := by
        rw [zpow_natCast, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num),
          mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]

private lemma rpow_zpow_one_sub_beta_eq {n : ℕ} {β : ℝ} :
    ((2 : ℝ) ^ (n : ℤ)) ^ ((1 : ℝ) - β) = ((2 : ℝ) ^ (-β)) ^ n * (2 : ℝ) ^ n := by
  rw [zpow_natCast, sub_eq_neg_add, Real.rpow_add (pow_pos (by norm_num) n), Real.rpow_one]
  congr 1
  rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num), mul_comm,
    Real.rpow_mul (by norm_num), Real.rpow_natCast]

private lemma tractionBlock_high_bound (output : TractionComponent) (k : ℕ) {η β : ℝ}
    (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ C_hi : ℝ, 0 ≤ C_hi ∧
      ∀ (input : Fin 3) {B_G H : ℝ}, 0 ≤ B_G → 0 ≤ H →
        ∀ {G_c : Plane → ℂ}, ContDiff ℝ k G_c →
          (∀ s ≤ k, ∀ z' : Plane, ‖iteratedFDeriv ℝ s G_c z'‖ ≤ B_G) →
          (∀ a b : Plane, ‖iteratedFDeriv ℝ k G_c a - iteratedFDeriv ℝ k G_c b‖ ≤ H * dist a b ^ β) →
          ∀ (m : ℕ), m ≤ targetOrder output k + 1 →
          ∀ (n : ℕ) {x : Cartesian}, x ∈ closedHalfSpace →
            ‖iteratedFDerivWithin ℝ m (tractionScalarBlock output input (n : ℤ) η 0 0 G_c)
                closedHalfSpace x‖ ≤
              C_hi * H *
                (if m ≤ targetOrder output k then ((2 : ℝ) ^ (-β)) ^ n
                else ((2 : ℝ) ^ (-β)) ^ n * (2 : ℝ) ^ n) := by
  obtain ⟨C_K, hCK_nn, hCK⟩ := tractionKernel_decay_uniform (k + 2) hη (2 + k + 2) (by omega)
  let I_dom : ℝ := ∫ z : Plane, (1 + ‖z‖)⁻¹ ^ (2 + 1)
  have hI_nn : 0 ≤ I_dom := integral_nonneg fun z => by positivity
  let C_hi : ℝ := (3 : ℝ) ^ (targetOrder output k + 1) * (I_dom * C_K)
  refine ⟨C_hi, by positivity, fun input {B_G H} hBG hH {G_c} hG_cd hG_bd hG_hold m hm n {x} hx => ?_⟩
  have hx2 : 0 ≤ x 2 := hx
  have hGm : AEStronglyMeasurable G_c volume := hG_cd.continuous.aestronglyMeasurable
  have hGb0 : ∀ z' : Plane, ‖G_c z'‖ ≤ B_G := fun z' => by
    simpa [norm_iteratedFDeriv_zero] using hG_bd 0 (Nat.zero_le _) z'
  have hNorm := norm_iteratedFDerivWithin_tractionScalarBlock_le output input (n : ℤ)
    hη hBG hGm hGb0 m hx
  have hEntry : ∀ γ : Fin m → Fin 3,
      ‖tractionScalarBlock output input (n : ℤ) η (normalCount γ) (tangCount γ) G_c x‖ ≤
        I_dom * C_K * H *
          (if m ≤ targetOrder output k then ((2 : ℝ) ^ (-β)) ^ n
          else ((2 : ℝ) ^ (-β)) ^ n * (2 : ℝ) ^ n) := by
    intro γ
    let j : ℕ := normalCount γ
    let l : Fin 2 → ℕ := tangCount γ
    have hSumM : j + (l 0 + l 1) = m := by
      simpa [j, l, Fin.sum_univ_two] using normalCount_add_tangCount γ
    let r : ℕ := min k (l 0 + l 1)
    have hrk : r ≤ k := min_le_left _ _
    have hrl : r ≤ l 0 + l 1 := min_le_right _ _
    have hG_cd_r : ContDiff ℝ r G_c := hG_cd.of_le (by exact_mod_cast hrk)
    have hG_bd_r : ∀ s ≤ r, ∀ z' : Plane, ‖iteratedFDeriv ℝ s G_c z'‖ ≤ B_G :=
      fun s hs => hG_bd s (hs.trans hrk)
    obtain ⟨l', v, hl'sum, hIBP⟩ :=
      tractionScalarBlock_ibp_seq output input (n : ℤ) hη hBG r j l hG_cd_r hG_bd_r hrl
    rw [hIBP hx2]
    let l_tay : ℕ := k - r
    have hltay_r : l_tay + r = k := Nat.sub_add_cancel hrk
    let G_r : Plane → ℂ := fun z' => iteratedFDeriv ℝ r G_c z' (fun p => basisPlane (v p))
    have ha : (0 : ℝ) < (2 : ℝ) ^ (n : ℤ) := zpow_pos (by norm_num) _
    let K : Plane → ℂ :=
      angularInverse (tractionMatrixEntry output input (lpAnnulus 2) ((2 : ℝ) ^ (n : ℤ)) η j l' (x 2))
    have hK_meas : AEStronglyMeasurable K volume :=
      (integrable_angularInverse (tractionSchwartz output input hη ha j l' (x 2))).aestronglyMeasurable
    have hOrder' : j + ∑ i, l' i ≤ k + 2 := by
      have h1 : j + (l' 0 + l' 1) + r = m := by omega
      have hm_le : m ≤ k + 2 := by
        cases output <;> simp only [targetOrder] at hm <;> omega
      rw [Fin.sum_univ_two]
      omega
    have hK_decay : ∀ y : Plane, ‖K y‖ ≤
        C_K * ((2 : ℝ) ^ (n : ℤ)) ^ ((2 : ℤ) + output.degree j l') /
          (1 + (2 : ℝ) ^ (n : ℤ) * ‖y‖) ^ (2 + l_tay + 2) := by
      intro y
      have hRaw := hCK output input j l' hOrder' ha (x 2) hx2 y
      have hExp : Real.exp (-(1 / 2 : ℝ) * ((2 : ℝ) ^ (n : ℤ) * x 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_nonneg ha.le hx2))
      have hBase1 : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ (n : ℤ) * ‖y‖ :=
        le_add_of_nonneg_right (mul_nonneg ha.le (norm_nonneg y))
      have hDen : (1 + (2 : ℝ) ^ (n : ℤ) * ‖y‖) ^ (2 + l_tay + 2) ≤
          (1 + (2 : ℝ) ^ (n : ℤ) * ‖y‖) ^ (2 + k + 2) :=
        pow_le_pow_right₀ hBase1 (by omega)
      have hDenPos : 0 < (1 + (2 : ℝ) ^ (n : ℤ) * ‖y‖) ^ (2 + l_tay + 2) :=
        pow_pos (by linarith) _
      have hNum : C_K * Real.exp (-(1 / 2 : ℝ) * ((2 : ℝ) ^ (n : ℤ) * x 2)) *
            ((2 : ℝ) ^ (n : ℤ)) ^ ((2 : ℤ) + output.degree j l') ≤
          C_K * ((2 : ℝ) ^ (n : ℤ)) ^ ((2 : ℤ) + output.degree j l') := by
        rw [mul_assoc, mul_comm (Real.exp _) _, ← mul_assoc]
        exact mul_le_of_le_one_right (mul_nonneg hCK_nn (zpow_nonneg ha.le _)) hExp
      exact hRaw.trans (div_le_div₀ (mul_nonneg hCK_nn (zpow_nonneg ha.le _)) hNum hDenPos hDen)
    have hMom : ∀ j' ≤ l_tay, ∀ v' : Fin j' → Plane,
        Integrable (fun y : Plane => (∏ s, inner ℝ y (v' s)) • K y) volume ∧
          (∫ y : Plane, (∏ s, inner ℝ y (v' s)) • K y) = 0 :=
      fun j' _ v' => tractionKernel_angular_moment output input hη ha j l' (x 2) v'
    have hGr_cd : ContDiff ℝ l_tay G_r := by
      let eval_r := ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Plane) ℂ
        (fun p => basisPlane (v p))
      exact eval_r.contDiff.comp (hG_cd.iteratedFDeriv_right (by exact_mod_cast hltay_r.le))
    have hGr_meas : AEStronglyMeasurable G_r volume := hGr_cd.continuous.aestronglyMeasurable
    have hProdV : (∏ p : Fin r, ‖basisPlane (v p)‖) = 1 := by
      simp [norm_basisPlane]
    have hGr_bd : ∀ y : Plane, ‖G_r y‖ ≤ B_G := fun y => by
      dsimp [G_r]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      rw [hProdV, mul_one]
      exact hG_bd r hrk y
    have hGr_hold : ∀ a b : Plane,
        ‖iteratedFDeriv ℝ l_tay G_r a - iteratedFDeriv ℝ l_tay G_r b‖ ≤ H * dist a b ^ β := by
      intro a b
      have hSub := norm_iteratedFDeriv_apply_sub_le (hG_cd.of_le (by exact_mod_cast hltay_r.le))
        (fun p => basisPlane (v p)) a b
      rw [hProdV, mul_one] at hSub
      refine hSub.trans ?_
      rw [norm_iteratedFDeriv_sub_cast hltay_r]
      exact hG_hold a b
    obtain ⟨_, hConv⟩ := convolution_le_of_decay_of_moments (d := 2) (l := l_tay)
      (by omega) hβ₀.le hβ₁.le ha hCK_nn hBG hH hK_meas hK_decay hMom hGr_cd hGr_meas
      hGr_bd hGr_hold (projPlane x)
    have hBlockEq : tractionScalarBlock output input (n : ℤ) η j l' G_r x =
        ∫ y : Plane, K y * G_r (projPlane x - y) := rfl
    rw [hBlockEq]
    refine hConv.trans ?_
    have hPow : ((2 : ℝ) ^ (n : ℤ)) ^ ((output.degree j l' : ℝ) - (l_tay : ℝ) - β) ≤
        (if m ≤ targetOrder output k then ((2 : ℝ) ^ (-β)) ^ n
        else ((2 : ℝ) ^ (-β)) ^ n * (2 : ℝ) ^ n) := by
      by_cases hm_le : m ≤ targetOrder output k
      · simp only [hm_le, ↓reduceIte]
        have hq : output.degree j l' - (l_tay : ℤ) ≤ 0 := by
          cases output with
          | tangential _ | normal =>
            simp only [TractionComponent.degree]
            simp only [targetOrder] at hm_le
            have : j + (l' 0 + l' 1) + r = m := by omega
            simp only [Fin.sum_univ_two]
            omega
          | pressure =>
            simp only [TractionComponent.degree]
            simp only [targetOrder] at hm_le
            have : j + (l' 0 + l' 1) + r = m := by omega
            simp only [Fin.sum_univ_two]
            omega
        have hEqExp : (output.degree j l' : ℝ) - (l_tay : ℝ) - β =
            ((output.degree j l' - (l_tay : ℤ) : ℤ) : ℝ) - β := by push_cast; ring
        rw [hEqExp]
        exact rpow_zpow_sub_le_neg_beta hq
      · simp only [hm_le, ↓reduceIte]
        have hm_eq : m = targetOrder output k + 1 := by omega
        have hq : output.degree j l' - (l_tay : ℤ) = 1 := by
          cases output with
          | tangential _ | normal =>
            simp only [TractionComponent.degree]
            simp only [targetOrder] at hm_eq
            have : j + (l' 0 + l' 1) + r = m := by omega
            simp only [Fin.sum_univ_two]
            omega
          | pressure =>
            simp only [TractionComponent.degree]
            simp only [targetOrder] at hm_eq
            have : j + (l' 0 + l' 1) + r = m := by omega
            simp only [Fin.sum_univ_two]
            omega
        have hEqExp : (output.degree j l' : ℝ) - (l_tay : ℝ) - β = (1 : ℝ) - β := by
          have : (output.degree j l' : ℝ) - (l_tay : ℝ) = ((output.degree j l' - (l_tay : ℤ) : ℤ) : ℝ) := by
            push_cast; ring
          rw [this, hq]; push_cast; ring
        rw [hEqExp, rpow_zpow_one_sub_beta_eq]
    have hPref_nn : 0 ≤ I_dom * C_K * H := by positivity
    simpa [I_dom, mul_assoc] using mul_le_mul_of_nonneg_left hPow hPref_nn
  refine hNorm.trans ?_
  calc
    ∑ γ : Fin m → Fin 3,
        ‖tractionScalarBlock output input (n : ℤ) η (normalCount γ) (tangCount γ) G_c x‖
        ≤ ∑ _γ : Fin m → Fin 3, I_dom * C_K * H *
            (if m ≤ targetOrder output k then ((2 : ℝ) ^ (-β)) ^ n
            else ((2 : ℝ) ^ (-β)) ^ n * (2 : ℝ) ^ n) :=
          Finset.sum_le_sum fun γ _ => hEntry γ
    _ = ((3 : ℕ) : ℝ) ^ m * (I_dom * C_K * H *
            (if m ≤ targetOrder output k then ((2 : ℝ) ^ (-β)) ^ n
            else ((2 : ℝ) ^ (-β)) ^ n * (2 : ℝ) ^ n)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ C_hi * H *
            (if m ≤ targetOrder output k then ((2 : ℝ) ^ (-β)) ^ n
            else ((2 : ℝ) ^ (-β)) ^ n * (2 : ℝ) ^ n) := by
          have hPow3 : ((3 : ℕ) : ℝ) ^ m ≤ (3 : ℝ) ^ (targetOrder output k + 1) := by
            norm_num
            exact pow_le_pow_right₀ (by norm_num) hm
          have hRest_nn : 0 ≤ I_dom * C_K * H *
              (if m ≤ targetOrder output k then ((2 : ℝ) ^ (-β)) ^ n
              else ((2 : ℝ) ^ (-β)) ^ n * (2 : ℝ) ^ n) := by
            split_ifs <;> positivity
          have h1 := mul_le_mul_of_nonneg_right hPow3 hRest_nn
          refine h1.trans_eq ?_
          dsimp [C_hi]; ring

private lemma angularInverse_convolution (m₁ m₂ : Symbol) (x : Plane) :
    planarConvolution (angularInverse (m₁ : Plane → ℂ)) (angularInverse (m₂ : Plane → ℂ)) x =
      angularInverse (fun ξ => m₁ ξ * m₂ ξ) x := by
  let scale : Plane → Plane := fun ξ => (2 * Real.pi) • ξ
  have hScale : scale.HasTemperateGrowth := by
    have : scale = (2 * Real.pi) • ContinuousLinearMap.id ℝ Plane := rfl
    rw [this]; fun_prop
  have hUpper : ∃ (k : ℕ) (C : ℝ), ∀ z : Plane, ‖z‖ ≤ C * (1 + ‖scale z‖) ^ k :=
    ⟨1, 1, fun z => by
      rw [pow_one, one_mul]
      have h1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      calc
        ‖z‖ ≤ (2 * Real.pi) * ‖z‖ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (norm_nonneg z)
        _ = ‖scale z‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ 1 + ‖scale z‖ := le_add_of_nonneg_left zero_le_one⟩
  let m12 : Symbol := (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)) m₁ m₂
  let mT1 : Symbol := SchwartzMap.compCLM ℂ hScale hUpper m₁
  let mT2 : Symbol := SchwartzMap.compCLM ℂ hScale hUpper m₂
  let mT12 : Symbol := SchwartzMap.compCLM ℂ hScale hUpper m12
  let K₁ : Symbol := 𝓕⁻ mT1
  let K₂ : Symbol := 𝓕⁻ mT2
  let K₁₂ : Symbol := 𝓕⁻ mT12
  have hK₁ (y : Plane) : K₁ y = angularInverse (m₁ : Plane → ℂ) y := by
    rw [angularInverse_eq_inverse_frequency_dilate, SchwartzMap.fourierInv_coe]; rfl
  have hK₂ (y : Plane) : K₂ y = angularInverse (m₂ : Plane → ℂ) y := by
    rw [angularInverse_eq_inverse_frequency_dilate, SchwartzMap.fourierInv_coe]; rfl
  have hK₁₂ (y : Plane) : K₁₂ y = angularInverse (fun ξ => m₁ ξ * m₂ ξ) y := by
    rw [angularInverse_eq_inverse_frequency_dilate, SchwartzMap.fourierInv_coe]; rfl
  let S : Symbol := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) K₁ K₂
  have hFS : 𝓕 S = 𝓕 K₁₂ := by
    rw [SchwartzMap.fourier_convolution]
    ext ξ
    simp only [K₁, K₂, K₁₂, FourierTransform.fourier_fourierInv_eq,
      SchwartzMap.pairing_apply, ContinuousLinearMap.mul_apply']
    rfl
  have hS_eq : S = K₁₂ := by
    calc
      S = 𝓕⁻ (𝓕 S) := (FourierTransform.fourierInv_fourier_eq S).symm
      _ = 𝓕⁻ (𝓕 K₁₂) := by rw [hFS]
      _ = K₁₂ := FourierTransform.fourierInv_fourier_eq K₁₂
  have hx := congrArg (fun f : Symbol => f x) hS_eq
  rw [SchwartzMap.convolution_apply] at hx
  change planarConvolution (K₁ : Plane → ℂ) (K₂ : Plane → ℂ) x = K₁₂ x at hx
  rw [hK₁₂] at hx
  calc
    planarConvolution (angularInverse (m₁ : Plane → ℂ)) (angularInverse (m₂ : Plane → ℂ)) x
        = planarConvolution (K₁ : Plane → ℂ) (K₂ : Plane → ℂ) x := by
          unfold planarConvolution convolution
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          change (angularInverse (m₁ : Plane → ℂ) z) * (angularInverse (m₂ : Plane → ℂ) (x - z)) =
            (K₁ z) * (K₂ (x - z))
          rw [hK₁, hK₂]
    _ = angularInverse (fun ξ => m₁ ξ * m₂ ξ) x := hx

private lemma planarConvolution_assoc_schwartz_memLp (m₁ m₂ : Symbol) {G : Plane → ℂ}
    (hG : MemLp G conjugateDataExponent volume) (z : Plane) :
    planarConvolution (angularInverse (m₁ : Plane → ℂ))
        (planarConvolution (angularInverse (m₂ : Plane → ℂ)) G) z =
      planarConvolution (angularInverse (fun ξ => m₁ ξ * m₂ ξ)) G z := by
  let K₁ : Plane → ℂ := angularInverse (m₁ : Plane → ℂ)
  let K₂ : Plane → ℂ := angularInverse (m₂ : Plane → ℂ)
  have hK₁_int : Integrable K₁ volume := integrable_angularInverse m₁
  have hK₂_mem6 : MemLp K₂ convolutionKernelExponent volume :=
    memLp_angularInverse m₂ convolutionKernelExponent
  let F : Plane → Plane → ℂ := fun u v => K₁ u * (K₂ (z - u - v) * G v)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) := by
    have hSub : Continuous (fun p : Plane × Plane => z - p.1 - p.2) :=
      (continuous_const.sub continuous_fst).sub continuous_snd
    have hK₁m : AEStronglyMeasurable (fun p : Plane × Plane => K₁ p.1) (volume.prod volume) :=
      hK₁_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hK₂_cont : Continuous K₂ := by
      have hEq : K₂ = fun y => ((2 * Real.pi) ^ (2 : ℕ))⁻¹ • (𝓕⁻ m₂) ((2 * Real.pi)⁻¹ • y) := by
        ext y
        dsimp only [K₂]
        rw [angularInverse_eq_scaled_inverse (m₂ : Plane → ℂ) y, SchwartzMap.fourierInv_coe]
      rw [hEq]
      exact Continuous.const_smul
        ((𝓕⁻ m₂).continuous.comp (continuous_const_smul ((2 * Real.pi)⁻¹)))
        (((2 * Real.pi) ^ (2 : ℕ))⁻¹)
    have hK₂m : AEStronglyMeasurable (fun p : Plane × Plane => K₂ (z - p.1 - p.2))
        (volume.prod volume) := (hK₂_cont.comp hSub).aestronglyMeasurable
    have hGm : AEStronglyMeasurable (fun p : Plane × Plane => G p.2) (volume.prod volume) :=
      hG.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact hK₁m.mul (hK₂m.mul hGm)
  have hInner_mem6 (w : Plane) : MemLp (fun v : Plane => K₂ (w - v)) convolutionKernelExponent volume :=
    hK₂_mem6.comp_measurePreserving ((volume : Measure Plane).measurePreserving_sub_left w)
  have hInner_int (u : Plane) :
      Integrable (fun v : Plane => K₂ (z - u - v) * G v) volume := by
    let _ : ENNReal.HolderTriple convolutionKernelExponent conjugateDataExponent 1 :=
      (by constructor <;> norm_num : (6 : ℝ).HolderConjugate (6 / 5)).ennrealOfReal
    exact (hInner_mem6 (z - u)).integrable_mul hG
  let K₂_n : Plane → ℂ := fun w => ((‖K₂ w‖ : ℝ) : ℂ)
  let G_n : Plane → ℂ := fun v => ((‖G v‖ : ℝ) : ℂ)
  have hK₂n_mem : MemLp K₂_n convolutionKernelExponent volume := by
    refine ⟨Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hK₂_mem6.aestronglyMeasurable.norm, ?_⟩
    exact hK₂_mem6.eLpNorm_lt_top.trans_le' (eLpNorm_mono_enorm fun w => by
      have hn : ‖K₂_n w‖ = ‖K₂ w‖ := by
        dsimp [K₂_n]
        rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      calc
        ‖K₂_n w‖ₑ = ENNReal.ofReal ‖K₂_n w‖ := (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal ‖K₂ w‖ := ENNReal.ofReal_le_ofReal hn.le
        _ = ‖K₂ w‖ₑ := ofReal_norm _)
  have hGn_mem : MemLp G_n conjugateDataExponent volume := by
    refine ⟨Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hG.aestronglyMeasurable.norm, ?_⟩
    exact hG.eLpNorm_lt_top.trans_le' (eLpNorm_mono_enorm fun v => by
      have hn : ‖G_n v‖ = ‖G v‖ := by
        dsimp [G_n]
        rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      calc
        ‖G_n v‖ₑ = ENNReal.ofReal ‖G_n v‖ := (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal ‖G v‖ := ENNReal.ofReal_le_ofReal hn.le
        _ = ‖G v‖ₑ := ofReal_norm _)
  have hK₂n_norm : lpNorm K₂_n convolutionKernelExponent volume =
      lpNorm K₂ convolutionKernelExponent volume := by
    simp only [lpNorm, hK₂n_mem.aestronglyMeasurable, hK₂_mem6.aestronglyMeasurable, ↓reduceIte]
    congr 1
    exact eLpNorm_congr_norm_ae (Eventually.of_forall fun w => by
      dsimp [K₂_n]; rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)])
  have hGn_norm : lpNorm G_n conjugateDataExponent volume =
      lpNorm G conjugateDataExponent volume := by
    simp only [lpNorm, hGn_mem.aestronglyMeasurable, hG.aestronglyMeasurable, ↓reduceIte]
    congr 1
    exact eLpNorm_congr_norm_ae (Eventually.of_forall fun v => by
      dsimp [G_n]; rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)])
  have hInner_bound (u : Plane) :
      ∫ v : Plane, ‖F u v‖ ≤ ‖K₁ u‖ * (lpNorm K₂ convolutionKernelExponent volume *
        lpNorm G conjugateDataExponent volume) := by
    have hMul : (fun v => ‖F u v‖) = fun v => ‖K₁ u‖ * (‖K₂ (z - u - v)‖ * ‖G v‖) := by
      ext v
      simp only [F, norm_mul]
    rw [hMul, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hConvPt := (convolution_exists_and_point_bound hK₂n_mem hGn_mem (z - u)).2
    rw [hK₂n_norm, hGn_norm] at hConvPt
    refine le_trans ?_ hConvPt
    have hEqInt : ∫ v : Plane, ‖K₂ (z - u - v)‖ * ‖G v‖ =
        ‖planarConvolution K₂_n G_n (z - u)‖ := by
      have hNonneg : 0 ≤ ∫ v : Plane, ‖K₂ (z - u - v)‖ * ‖G v‖ :=
        integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hCeq : planarConvolution K₂_n G_n (z - u) =
          ((∫ v : Plane, ‖K₂ (z - u - v)‖ * ‖G v‖ : ℝ) : ℂ) := by
        unfold planarConvolution convolution
        rw [← integral_sub_left_eq_self _ volume (z - u)]
        refine (integral_congr_ae (Eventually.of_forall fun v => ?_)).trans integral_ofReal
        change K₂_n ((z - u) - v) * G_n ((z - u) - ((z - u) - v)) =
          (((‖K₂ ((z - u) - v)‖ * ‖G v‖ : ℝ) : ℂ))
        simp [K₂_n, G_n]
      rw [hCeq, Complex.norm_real, Real.norm_of_nonneg hNonneg]
    exact hEqInt.le
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨Eventually.of_forall fun u => (hInner_int u).const_mul (K₁ u), ?_⟩
    have hBoundInt : Integrable (fun u : Plane => ‖K₁ u‖ *
        (lpNorm K₂ convolutionKernelExponent volume * lpNorm G conjugateDataExponent volume))
        volume := hK₁_int.norm.mul_const _
    refine hBoundInt.mono' ?_ (Eventually.of_forall fun u => ?_)
    · exact ((AEStronglyMeasurable.integral_prod_right' hF_meas.norm).congr
        (Eventually.of_forall fun u => rfl))
    · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hInner_bound u
  have hL : planarConvolution K₁ (planarConvolution K₂ G) z =
      ∫ u : Plane, ∫ v : Plane, F u v := by
    unfold planarConvolution convolution
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    change K₁ u * ∫ v : Plane, K₂ v * G (z - u - v) = ∫ v : Plane, F u v
    rw [← integral_sub_left_eq_self (fun v => K₂ v * G (z - u - v)) volume (z - u),
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp [F]
  have hR : planarConvolution (angularInverse (fun ξ => m₁ ξ * m₂ ξ)) G z =
      ∫ v : Plane, ∫ u : Plane, F u v := by
    unfold planarConvolution convolution
    rw [← integral_sub_left_eq_self _ volume z]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have hConvPt := angularInverse_convolution m₁ m₂ (z - v)
    change (angularInverse (fun ξ => m₁ ξ * m₂ ξ) (z - v)) * G (z - (z - v)) = _
    rw [sub_sub_cancel, ← hConvPt]
    unfold planarConvolution convolution
    change (∫ u : Plane, ((ContinuousLinearMap.mul ℂ ℂ) (K₁ u)) (K₂ (z - v - u))) * G v =
      ∫ u : Plane, F u v
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    change K₁ u * K₂ (z - v - u) * G v = K₁ u * (K₂ (z - u - v) * G v)
    have hZ : z - v - u = z - u - v := by abel
    rw [hZ, mul_assoc]
  rw [hL, hR, integral_integral_swap hF_int]

private lemma dilated_enlargedAnnulus_mul_traction (output : TractionComponent) (input : Fin 3)
    {η a : ℝ} (_hη : 0 < η) (_ha : 0 < a) (j : ℕ) (l : Fin 2 → ℕ) (y : ℝ) (ξ : Plane) :
    tractionMatrixEntry output input (lpAnnulus 2) a η j l y ξ *
        enlargedAnnulusSchwartz (a⁻¹ • ξ) =
      tractionMatrixEntry output input (lpAnnulus 2) a η j l y ξ := by
  by_cases hLow : ‖a⁻¹ • ξ‖ ≤ 1
  · have hAnn : lpAnnulus 2 (a⁻¹ • ξ) = 0 := lpAnnulus_eq_zero_of_norm_le hLow
    simp [tractionMatrixEntry, cutoffDerivativeSymbol, hAnn]
  · by_cases hHigh : (4 : ℝ) ≤ ‖a⁻¹ • ξ‖
    · have hAnn : lpAnnulus 2 (a⁻¹ • ξ) = 0 := lpAnnulus_eq_zero_of_le_norm hHigh
      simp [tractionMatrixEntry, cutoffDerivativeSymbol, hAnn]
    · have hEnv : enlargedAnnulusSchwartz (a⁻¹ • ξ) = 1 :=
        enlargedAnnulusSchwartz_eq_one_of_mem (le_of_not_ge hLow) (le_of_not_ge hHigh)
      rw [hEnv, mul_one]

private noncomputable def dilatedEnlargedAnnulusSchwartz {a : ℝ} (ha : 0 < a) : Symbol :=
  let L : Plane ≃L[ℝ] Plane :=
    ContinuousLinearEquiv.equivOfInverse
      (a⁻¹ • ContinuousLinearMap.id ℝ Plane)
      (a • ContinuousLinearMap.id ℝ Plane)
      (fun x => by simp [smul_smul]; rw [inv_mul_cancel₀ ha.ne', one_smul])
      (fun x => by simp [smul_smul]; rw [mul_inv_cancel₀ ha.ne', one_smul])
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L enlargedAnnulusSchwartz

private lemma tractionScalarBlock_eq_dataBlock_env (output : TractionComponent) (input : Fin 3)
    (n : ℤ) {η : ℝ} (hη : 0 < η) (j : ℕ) (l : Fin 2 → ℕ) {G_c : Plane → ℂ}
    (hG : MemLp G_c conjugateDataExponent volume) (x : Cartesian) :
    tractionScalarBlock output input n η j l G_c x =
      tractionScalarBlock output input n η j l (dataBlock enlargedAnnulusSchwartz n G_c) x := by
  have ha : (0 : ℝ) < (2 : ℝ) ^ n := zpow_pos (by norm_num) _
  let m₁ : Symbol := tractionSchwartz output input hη ha j l (x 2)
  let m₂ : Symbol := dilatedEnlargedAnnulusSchwartz ha
  have hm2 (ξ : Plane) : m₂ ξ = enlargedAnnulusSchwartz (((2 : ℝ) ^ n)⁻¹ • ξ) := rfl
  have hm12 (ξ : Plane) : m₁ ξ * m₂ ξ = m₁ ξ := by
    rw [hm2, tractionSchwartz_apply]
    exact dilated_enlargedAnnulus_mul_traction output input hη ha j l (x 2) ξ
  have hAssoc := planarConvolution_assoc_schwartz_memLp m₁ m₂ hG (projPlane x)
  have hKeq : angularInverse (fun ξ => m₁ ξ * m₂ ξ) = angularInverse (m₁ : Plane → ℂ) := by
    ext z
    congr 1
    exact funext hm12
  rw [hKeq] at hAssoc
  change planarConvolution (angularInverse (m₁ : Plane → ℂ)) G_c (projPlane x) =
    planarConvolution (angularInverse (m₁ : Plane → ℂ)) (dataBlock enlargedAnnulusSchwartz n G_c)
      (projPlane x)
  rw [← hAssoc]
  rfl

private lemma tractionBlock_low_bound (output : TractionComponent) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C_lo : ℝ, 0 ≤ C_lo ∧
      ∀ (input : Fin 3) {G_c : Plane → ℂ},
        MemLp G_c conjugateDataExponent volume →
        ∀ (m : ℕ), m ≤ targetOrder output k + 1 →
        ∀ (n : ℕ) {x : Cartesian}, x ∈ closedHalfSpace →
          ‖iteratedFDerivWithin ℝ m
              (tractionScalarBlock output input (-((n : ℤ) + 1)) η 0 0 G_c)
              closedHalfSpace x‖ ≤
            C_lo * ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ n * lpNorm G_c conjugateDataExponent volume := by
  have hL1_exists : ∀ m : ℕ, m ≤ k + 2 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (input : Fin 3) (j : ℕ) (l : Fin 2 → ℕ), j + ∑ i, l i = m →
        ∀ (n_z : ℤ) (y : ℝ), 0 ≤ y →
          (∫ z' : Plane, ‖angularInverse (tractionMatrixEntry output input (lpAnnulus 2)
            ((2 : ℝ) ^ n_z) η j l y) z'‖) ≤
          C * (2 : ℝ) ^ (output.degree j l * n_z) * Real.exp (-(1 / 2 : ℝ) * ((2 : ℝ) ^ n_z * y)) := by
    intro m _
    obtain ⟨C, hC_nn, hC⟩ := tractionKernel_l1_le m hη
    exact ⟨C, hC_nn, fun input j l hjl n_z y hy => hC output input j l hjl n_z y hy⟩
  choose C_ord hC_ord_nn hC_ord using hL1_exists
  let C_max : ℝ := ∑ m ∈ Finset.range (k + 3),
    if hm : m ≤ k + 2 then C_ord m hm else 0
  have hC_max_nn : 0 ≤ C_max := Finset.sum_nonneg fun m _ => by
    split_ifs with hm
    · exact hC_ord_nn m hm
    · exact le_rfl
  have hC_ord_le : ∀ m (hm : m ≤ k + 2), C_ord m hm ≤ C_max := fun m hm => by
    have hMem : m ∈ Finset.range (k + 3) := Finset.mem_range.mpr (by omega)
    have hSum := Finset.single_le_sum (f := fun m' => if hm' : m' ≤ k + 2 then C_ord m' hm' else 0)
      (fun m' _ => by split_ifs with hm' <;> [exact hC_ord_nn m' hm'; exact le_rfl]) hMem
    simpa [hm] using hSum
  let C_env : ℝ := lpNorm (angularInverse (enlargedAnnulusSchwartz : Plane → ℂ))
    convolutionKernelExponent volume
  have hC_env_nn : 0 ≤ C_env := lpNorm_nonneg
  let C_lo : ℝ := (3 : ℝ) ^ (k + 2) * (C_max * C_env)
  refine ⟨C_lo, by positivity, fun input {G_c} hG m hm n {x} hx => ?_⟩
  let n_z : ℤ := -((n : ℤ) + 1)
  have ha : (0 : ℝ) < (2 : ℝ) ^ n_z := zpow_pos (by norm_num) _
  let H_n : Plane → ℂ := dataBlock enlargedAnnulusSchwartz n_z G_c
  let m₂ : Symbol := dilatedEnlargedAnnulusSchwartz ha
  have hm2_mem : MemLp (angularInverse (m₂ : Plane → ℂ)) convolutionKernelExponent volume :=
    memLp_angularInverse m₂ convolutionKernelExponent
  have hH_meas : AEStronglyMeasurable H_n volume :=
    (hm2_mem.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ)
      hG.aestronglyMeasurable).integral_prod_right'
  have hm2_norm : lpNorm (angularInverse (m₂ : Plane → ℂ)) convolutionKernelExponent volume =
      ((2 : ℝ) ^ n_z) ^ (5 / 3 : ℝ) * C_env := by
    have hEq : (m₂ : Plane → ℂ) = fun ξ => enlargedAnnulusSchwartz (((2 : ℝ) ^ n_z)⁻¹ • ξ) := rfl
    rw [hEq]
    exact lpNorm6_angularInverse_dilate ha (memLp_angularInverse enlargedAnnulusSchwartz convolutionKernelExponent)
  let B_H : ℝ := ((2 : ℝ) ^ n_z) ^ (5 / 3 : ℝ) * C_env * lpNorm G_c conjugateDataExponent volume
  have hBH_nn : 0 ≤ B_H := mul_nonneg (mul_nonneg (by positivity) hC_env_nn) lpNorm_nonneg
  have hH_bd : ∀ w' : Plane, ‖H_n w'‖ ≤ B_H := fun w' => by
    have hPt := (convolution_exists_and_point_bound hm2_mem hG w').2
    refine hPt.trans_eq ?_
    rw [hm2_norm]
  have hBlockFun : tractionScalarBlock output input n_z η 0 0 G_c =
      tractionScalarBlock output input n_z η 0 0 H_n := by
    ext z
    exact tractionScalarBlock_eq_dataBlock_env output input n_z hη 0 0 hG z
  rw [hBlockFun]
  have hNorm := norm_iteratedFDerivWithin_tractionScalarBlock_le output input n_z hη hBH_nn
    hH_meas hH_bd m hx
  have hm_k2 : m ≤ k + 2 := by
    cases output <;> simp [targetOrder] at hm <;> omega
  have hx2 : 0 ≤ x 2 := hx
  have hEntry : ∀ γ : Fin m → Fin 3,
      ‖tractionScalarBlock output input n_z η (normalCount γ) (tangCount γ) H_n x‖ ≤
        C_max * C_env * ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ n * lpNorm G_c conjugateDataExponent volume := by
    intro γ
    let j : ℕ := normalCount γ
    let l : Fin 2 → ℕ := tangCount γ
    have hSumM : j + ∑ i, l i = m := normalCount_add_tangCount γ
    let K : Plane → ℂ :=
      angularInverse (tractionMatrixEntry output input (lpAnnulus 2) ((2 : ℝ) ^ n_z) η j l (x 2))
    have hK_int : Integrable K volume :=
      integrable_angularInverse (tractionSchwartz output input hη ha j l (x 2))
    have hInt_norm : ‖tractionScalarBlock output input n_z η j l H_n x‖ ≤
        (∫ z' : Plane, ‖K z'‖) * B_H := by
      rw [tractionScalarBlock_eq_integral_shift]
      calc
        ‖∫ w' : Plane, K (projPlane x - w') * H_n w'‖
            ≤ ∫ w' : Plane, ‖K (projPlane x - w') * H_n w'‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ w' : Plane, ‖K (projPlane x - w')‖ * B_H := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (((hK_int.comp_sub_left (projPlane x)).norm).mul_const B_H)
            (Eventually.of_forall fun w' => ?_)
          change ‖K (projPlane x - w') * H_n w'‖ ≤ ‖K (projPlane x - w')‖ * B_H
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hH_bd w') (norm_nonneg _)
        _ = (∫ w' : Plane, ‖K (projPlane x - w')‖) * B_H := integral_mul_const _ _
        _ = (∫ z' : Plane, ‖K z'‖) * B_H := by
          rw [integral_sub_left_eq_self (fun z' => ‖K z'‖) volume (projPlane x)]
    have hL1 := hC_ord m hm_k2 input j l hSumM n_z (x 2) hx2
    have hExp : Real.exp (-(1 / 2 : ℝ) * ((2 : ℝ) ^ n_z * x 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_nonneg ha.le hx2))
    have hDeg_ge : (-1 : ℤ) ≤ output.degree j l := by
      cases output <;> simp [TractionComponent.degree] <;> omega
    have ha_le_one : (2 : ℝ) ^ n_z ≤ 1 := by
      have hnz : n_z ≤ 0 := by omega
      exact zpow_le_one_of_nonpos₀ (by norm_num) hnz
    have hPow_le : (2 : ℝ) ^ (output.degree j l * n_z) ≤ (2 : ℝ) ^ ((-1 : ℤ) * n_z) := by
      have hExp_le : output.degree j l * n_z ≤ (-1 : ℤ) * n_z := by
        have : n_z ≤ 0 := by omega
        nlinarith
      exact zpow_le_zpow_right₀ (by norm_num) hExp_le
    have hL1_le : (∫ z' : Plane, ‖K z'‖) ≤ C_max * (2 : ℝ) ^ ((-1 : ℤ) * n_z) := by
      refine hL1.trans ?_
      have h1 : C_ord m hm_k2 * (2 : ℝ) ^ (output.degree j l * n_z) *
            Real.exp (-(1 / 2 : ℝ) * ((2 : ℝ) ^ n_z * x 2)) ≤
          C_ord m hm_k2 * (2 : ℝ) ^ (output.degree j l * n_z) := by
        have hP : 0 ≤ C_ord m hm_k2 * (2 : ℝ) ^ (output.degree j l * n_z) :=
          mul_nonneg (hC_ord_nn m hm_k2) (zpow_nonneg (by norm_num) _)
        exact mul_le_of_le_one_right hP hExp
      refine h1.trans ?_
      exact mul_le_mul (hC_ord_le m hm_k2) hPow_le (by positivity) hC_max_nn
    refine hInt_norm.trans ?_
    calc
      (∫ z' : Plane, ‖K z'‖) * B_H
          ≤ (C_max * (2 : ℝ) ^ ((-1 : ℤ) * n_z)) * B_H :=
            mul_le_mul_of_nonneg_right hL1_le hBH_nn
      _ = C_max * C_env * (((2 : ℝ) ^ ((-1 : ℤ) * n_z)) * ((2 : ℝ) ^ n_z) ^ (5 / 3 : ℝ)) *
            lpNorm G_c conjugateDataExponent volume := by
          dsimp [B_H]; ring
      _ ≤ C_max * C_env * ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ n *
            lpNorm G_c conjugateDataExponent volume := by
          have hPre_nn : 0 ≤ C_max * C_env := by positivity
          have hLp_nn : 0 ≤ lpNorm G_c conjugateDataExponent volume := lpNorm_nonneg
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hPre_nn) hLp_nn
          have h2eq : (2 : ℝ) ^ ((-1 : ℤ) * n_z) * ((2 : ℝ) ^ n_z) ^ (5 / 3 : ℝ) =
              ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ (n + 1) := by
            rw [← Real.rpow_intCast (2 : ℝ) ((-1 : ℤ) * n_z),
              ← Real.rpow_intCast (2 : ℝ) n_z, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_add (by norm_num)]
            have hExpEq : (((-1 : ℤ) * n_z : ℤ) : ℝ) + (n_z : ℝ) * (5 / 3 : ℝ) =
                (-(2 / 3 : ℝ)) * ((n + 1 : ℕ) : ℝ) := by
              dsimp [n_z]; push_cast; ring
            rw [hExpEq, Real.rpow_mul (by norm_num), Real.rpow_natCast]
          rw [h2eq]
          have hBase1 : (2 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
          exact pow_le_pow_of_le_one (by positivity) hBase1 (Nat.le_succ n)
  refine hNorm.trans ?_
  calc
    ∑ γ : Fin m → Fin 3,
        ‖tractionScalarBlock output input n_z η (normalCount γ) (tangCount γ) H_n x‖
        ≤ ∑ _γ : Fin m → Fin 3,
            C_max * C_env * ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ n *
              lpNorm G_c conjugateDataExponent volume :=
          Finset.sum_le_sum fun γ _ => hEntry γ
    _ = ((3 : ℕ) : ℝ) ^ m *
          (C_max * C_env * ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ n *
            lpNorm G_c conjugateDataExponent volume) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ C_lo * ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ n * lpNorm G_c conjugateDataExponent volume := by
          have hPow3 : ((3 : ℕ) : ℝ) ^ m ≤ (3 : ℝ) ^ (k + 2) := by
            norm_num
            exact pow_le_pow_right₀ (by norm_num) hm_k2
          have hRest_nn : 0 ≤ C_max * C_env * ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ n *
              lpNorm G_c conjugateDataExponent volume := by
            have := lpNorm_nonneg (f := G_c) (p := conjugateDataExponent) (μ := (volume : Measure Plane))
            positivity
          refine (mul_le_mul_of_nonneg_right hPow3 hRest_nn).trans_eq ?_
          dsimp [C_lo]; ring

/-- Scalar half-space traction solution component summed over all positive and negative dyadic annuli. -/
noncomputable def halfSpaceTractionScalar (output : TractionComponent) (input : Fin 3)
    (η : ℝ) (G_c : Plane → ℂ) (x : Cartesian) : ℂ :=
  (∑' n : ℕ, tractionScalarBlock output input (n : ℤ) η 0 0 G_c x) +
    ∑' n : ℕ, tractionScalarBlock output input (-((n : ℤ) + 1)) η 0 0 G_c x

lemma halfSpaceTractionScalar_schauder (output : TractionComponent) (k : ℕ) {η β : ℝ}
    (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (input : Fin 3) {B_G H M_65 : ℝ}, 0 ≤ B_G → 0 ≤ H → 0 ≤ M_65 →
        ∀ {G_c : Plane → ℂ}, ContDiff ℝ k G_c →
          (∀ s ≤ k, ∀ z' : Plane, ‖iteratedFDeriv ℝ s G_c z'‖ ≤ B_G) →
          (∀ a b : Plane, ‖iteratedFDeriv ℝ k G_c a - iteratedFDeriv ℝ k G_c b‖ ≤ H * dist a b ^ β) →
          MemLp G_c conjugateDataExponent volume →
          lpNorm G_c conjugateDataExponent volume ≤ M_65 →
          let w := halfSpaceTractionScalar output input η G_c
          ContDiffOn ℝ (targetOrder output k) w closedHalfSpace ∧
            (∀ j ≤ targetOrder output k, ∀ x ∈ closedHalfSpace,
              ‖iteratedFDerivWithin ℝ j w closedHalfSpace x‖ ≤ C * (H + M_65)) ∧
            (∀ x ∈ closedHalfSpace, ∀ y ∈ closedHalfSpace,
              ‖iteratedFDerivWithin ℝ (targetOrder output k) w closedHalfSpace x -
                  iteratedFDerivWithin ℝ (targetOrder output k) w closedHalfSpace y‖ ≤
                C * (H + M_65) * dist x y ^ β) := by
  obtain ⟨C_hi, hChi_nn, hHi⟩ := tractionBlock_high_bound output k hη hβ₀ hβ₁
  obtain ⟨C_lo, hClo_nn, hLo⟩ := tractionBlock_low_bound output k hη
  let qLow : ℝ := (2 : ℝ) ^ (-(2 / 3 : ℝ))
  have hqLow : 0 ≤ qLow := by positivity
  have hqLow1 : qLow < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hqHi : (2 : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hβ₀)
  let C_hi_pref : ℝ := (1 - (2 : ℝ) ^ (-β))⁻¹
  let C_lo_pref : ℝ := (1 - qLow)⁻¹
  have hChi_pref_nn : 0 ≤ C_hi_pref := inv_nonneg.mpr (sub_nonneg.mpr hqHi.le)
  have hClo_pref_nn : 0 ≤ C_lo_pref := inv_nonneg.mpr (sub_nonneg.mpr hqLow1.le)
  let C_total : ℝ := max (C_hi * max C_hi_pref (2 * ((1 - (2 : ℝ) ^ (-β))⁻¹ + (1 - (2 : ℝ) ^ (β - 1))⁻¹)))
    (C_lo * max C_lo_pref (2 * C_lo_pref))
  refine ⟨C_total, by positivity, fun input {B_G H M_65} hBG hH hM65 {G_c} hG_cd hG_bd hG_hold
      hG_mem hG_lp => ?_⟩
  let hi : ℕ → Cartesian → ℂ := fun n x => tractionScalarBlock output input (n : ℤ) η 0 0 G_c x
  let lo : ℕ → Cartesian → ℂ := fun n x => tractionScalarBlock output input (-((n : ℤ) + 1)) η 0 0 G_c x
  have hGm : AEStronglyMeasurable G_c volume := hG_cd.continuous.aestronglyMeasurable
  have hGb0 : ∀ z' : Plane, ‖G_c z'‖ ≤ B_G := fun z' => by
    simpa [norm_iteratedFDeriv_zero] using hG_bd 0 (Nat.zero_le _) z'
  have hHi_cd : ∀ n : ℕ, ContDiffOn ℝ ((targetOrder output k + 1 : ℕ)) (hi n) closedHalfSpace := fun n =>
    (contDiff_tractionScalarBlock_of_nat output input (n : ℤ) hη hBG hGm hGb0
      (targetOrder output k + 1) 0 0).contDiffOn
  have hLo_cd : ∀ n : ℕ, ContDiffOn ℝ ((targetOrder output k + 1 : ℕ)) (lo n) closedHalfSpace := by
    intro n
    let n_z : ℤ := -((n : ℤ) + 1)
    have ha : (0 : ℝ) < (2 : ℝ) ^ n_z := zpow_pos (by norm_num) _
    let m₂ : Symbol := dilatedEnlargedAnnulusSchwartz ha
    let H_n : Plane → ℂ := dataBlock enlargedAnnulusSchwartz n_z G_c
    have hm2_mem : MemLp (angularInverse (m₂ : Plane → ℂ)) convolutionKernelExponent volume :=
      memLp_angularInverse m₂ convolutionKernelExponent
    have hH_meas : AEStronglyMeasurable H_n volume :=
      (hm2_mem.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ)
        hG_mem.aestronglyMeasurable).integral_prod_right'
    let B_H : ℝ := lpNorm (angularInverse (m₂ : Plane → ℂ)) convolutionKernelExponent volume *
        lpNorm G_c conjugateDataExponent volume
    have hBH_nn : 0 ≤ B_H := mul_nonneg lpNorm_nonneg lpNorm_nonneg
    have hH_bd : ∀ w' : Plane, ‖H_n w'‖ ≤ B_H := fun w' =>
      (convolution_exists_and_point_bound hm2_mem hG_mem w').2
    have hEq : lo n = tractionScalarBlock output input n_z η 0 0 H_n := by
      ext z; exact tractionScalarBlock_eq_dataBlock_env output input n_z hη 0 0 hG_mem z
    rw [hEq]
    exact (contDiff_tractionScalarBlock_of_nat output input n_z hη hBH_nn hH_meas hH_bd
      (targetOrder output k + 1) 0 0).contDiffOn
  have hHi_jet : ∀ j ≤ targetOrder output k, ∀ n x, x ∈ closedHalfSpace →
      ‖iteratedFDerivWithin ℝ j (hi n) closedHalfSpace x‖ ≤ (C_hi * H) * ((2 : ℝ) ^ (-β)) ^ n := by
    intro j hj n x hx
    have hB := hHi input hBG hH hG_cd hG_bd hG_hold j (hj.trans (Nat.le_succ _)) n hx
    simpa [hj] using hB
  have hHi_next : ∀ n x, x ∈ closedHalfSpace →
      ‖iteratedFDerivWithin ℝ (targetOrder output k + 1) (hi n) closedHalfSpace x‖ ≤
        (C_hi * H) * ((2 : ℝ) ^ (-β)) ^ n * (2 : ℝ) ^ n := by
    intro n x hx
    have hB := hHi input hBG hH hG_cd hG_bd hG_hold (targetOrder output k + 1) le_rfl n hx
    have hNot : ¬ (targetOrder output k + 1 ≤ targetOrder output k) := by omega
    simpa [hNot, mul_assoc] using hB
  have hLo_jet : ∀ j ≤ targetOrder output k + 1, ∀ n x, x ∈ closedHalfSpace →
      ‖iteratedFDerivWithin ℝ j (lo n) closedHalfSpace x‖ ≤ (C_lo * M_65) * qLow ^ n := by
    intro j hj n x hx
    have hB := hLo input hG_mem j hj n hx
    refine hB.trans ?_
    have hPow_nn : 0 ≤ C_lo * qLow ^ n := by positivity
    calc
      C_lo * qLow ^ n * lpNorm G_c conjugateDataExponent volume
          ≤ C_lo * qLow ^ n * M_65 := mul_le_mul_of_nonneg_left hG_lp hPow_nn
      _ = (C_lo * M_65) * qLow ^ n := by ring
  obtain ⟨hCont, hJetBd, hHold⟩ := holder_of_dyadic_blocks convex_closedHalfSpace
    uniqueDiffOn_closedHalfSpace (targetOrder output k) hβ₀ hβ₁ (mul_nonneg hChi_nn hH)
    (mul_nonneg hClo_nn hM65) hqLow hqLow1 hi lo hHi_cd hLo_cd hHi_jet hHi_next hLo_jet
  have hJetLe : (C_hi * H) * C_hi_pref + (C_lo * M_65) * C_lo_pref ≤ C_total * (H + M_65) := by
    have h1 : C_hi * C_hi_pref ≤ C_total :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hChi_nn).trans (le_max_left _ _)
    have h2 : C_lo * C_lo_pref ≤ C_total :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hClo_nn).trans (le_max_right _ _)
    calc
      (C_hi * H) * C_hi_pref + (C_lo * M_65) * C_lo_pref
          = (C_hi * C_hi_pref) * H + (C_lo * C_lo_pref) * M_65 := by ring
      _ ≤ C_total * H + C_total * M_65 :=
        add_le_add (mul_le_mul_of_nonneg_right h1 hH) (mul_le_mul_of_nonneg_right h2 hM65)
      _ = C_total * (H + M_65) := by ring
  have hHoldLe : (2 * (C_hi * H)) * ((2 : ℝ) ^ (1 - β) / ((2 : ℝ) ^ (1 - β) - 1) +
        (1 - (2 : ℝ) ^ (-β))⁻¹) + (2 * (C_lo * M_65)) * C_lo_pref ≤ C_total * (H + M_65) := by
    have hFrac : (2 : ℝ) ^ (1 - β) / ((2 : ℝ) ^ (1 - β) - 1) = (1 - (2 : ℝ) ^ (β - 1))⁻¹ := by
      have h1 : (2 : ℝ) ^ (1 - β) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have hPow : (2 : ℝ) ^ (1 - β) * (2 : ℝ) ^ (β - 1) = 1 := by
        rw [← Real.rpow_add (by norm_num)]
        norm_num
      have hDen1 : (2 : ℝ) ^ (1 - β) - 1 ≠ 0 :=
        sub_ne_zero.mpr (Real.one_lt_rpow (by norm_num) (sub_pos.mpr hβ₁)).ne'
      have hDen2 : 1 - (2 : ℝ) ^ (β - 1) ≠ 0 :=
        sub_ne_zero.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hβ₁)).ne'
      field_simp [hDen1, hDen2]
      linarith [hPow]
    rw [hFrac]
    have h1 : C_hi * (2 * ((1 - (2 : ℝ) ^ (-β))⁻¹ + (1 - (2 : ℝ) ^ (β - 1))⁻¹)) ≤ C_total :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hChi_nn).trans (le_max_left _ _)
    have h2 : C_lo * (2 * C_lo_pref) ≤ C_total :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hClo_nn).trans (le_max_right _ _)
    calc
      (2 * (C_hi * H)) * ((1 - (2 : ℝ) ^ (β - 1))⁻¹ + (1 - (2 : ℝ) ^ (-β))⁻¹) +
          (2 * (C_lo * M_65)) * C_lo_pref
          = (C_hi * (2 * ((1 - (2 : ℝ) ^ (-β))⁻¹ + (1 - (2 : ℝ) ^ (β - 1))⁻¹))) * H +
              (C_lo * (2 * C_lo_pref)) * M_65 := by ring
      _ ≤ C_total * H + C_total * M_65 :=
        add_le_add (mul_le_mul_of_nonneg_right h1 hH) (mul_le_mul_of_nonneg_right h2 hM65)
      _ = C_total * (H + M_65) := by ring
  refine ⟨hCont, fun j hj x hx => (hJetBd j hj x hx).trans hJetLe, fun x hx y hy => ?_⟩
  refine (hHold x hx y hy).trans ?_
  calc
    (2 * (C_hi * H) * ((2 : ℝ) ^ (1 - β) / ((2 : ℝ) ^ (1 - β) - 1) + (1 - (2 : ℝ) ^ (-β))⁻¹) +
        2 * (C_lo * M_65) * (1 - qLow)⁻¹) * dist x y ^ β
        = ((2 * (C_hi * H)) * ((2 : ℝ) ^ (1 - β) / ((2 : ℝ) ^ (1 - β) - 1) +
            (1 - (2 : ℝ) ^ (-β))⁻¹) + (2 * (C_lo * M_65)) * C_lo_pref) * dist x y ^ β := by ring
    _ ≤ C_total * (H + M_65) * dist x y ^ β :=
        mul_le_mul_of_nonneg_right hHoldLe (Real.rpow_nonneg dist_nonneg β)

private lemma real_coord_schauder_prop {k : ℕ} {β B_G H M_65 : ℝ} (_hB_G : 0 ≤ B_G)
    {g : Plane → Cartesian} (hg_cd : ContDiff ℝ k g)
    (hg_bd : ∀ s ≤ k, ∀ z' : Plane, ‖iteratedFDeriv ℝ s g z'‖ ≤ B_G)
    (hg_hold : ∀ a b : Plane, ‖iteratedFDeriv ℝ k g a - iteratedFDeriv ℝ k g b‖ ≤ H * dist a b ^ β)
    (hg_mem : MemLp g conjugateDataExponent volume)
    (hg_lp : lpNorm g conjugateDataExponent volume ≤ M_65) (input : Fin 3) :
    let g_c : Plane → ℂ := fun w' => ((g w' input : ℝ) : ℂ)
    ContDiff ℝ k g_c ∧
      (∀ s ≤ k, ∀ z' : Plane, ‖iteratedFDeriv ℝ s g_c z'‖ ≤ B_G) ∧
      (∀ a b : Plane, ‖iteratedFDeriv ℝ k g_c a - iteratedFDeriv ℝ k g_c b‖ ≤ H * dist a b ^ β) ∧
      MemLp g_c conjugateDataExponent volume ∧
      lpNorm g_c conjugateDataExponent volume ≤ M_65 := by
  let compCLM : Cartesian →L[ℝ] ℂ := Complex.ofRealCLM.comp (coordProjCLM input)
  have hCompOp : ‖compCLM‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simp only [compCLM, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      coordProjCLM_apply, Complex.norm_real, Real.norm_eq_abs, one_mul]
    exact PiLp.norm_apply_le v input
  have hEq : (fun w' => ((g w' input : ℝ) : ℂ)) = compCLM ∘ g := rfl
  have hg_c_mem : MemLp (fun w' => ((g w' input : ℝ) : ℂ)) conjugateDataExponent volume := by
    change MemLp (compCLM ∘ g) conjugateDataExponent volume
    exact compCLM.comp_memLp' hg_mem
  refine ⟨compCLM.contDiff.comp hg_cd, ?_, ?_, hg_c_mem, ?_⟩
  · intro s hs z'
    have hcomp := compCLM.iteratedFDeriv_comp_left (hg_cd.contDiffAt (x := z')) (i := s)
      (by exact_mod_cast hs)
    rw [hEq, hcomp]
    refine (compCLM.norm_compContinuousMultilinearMap_le _).trans ?_
    calc
      ‖compCLM‖ * ‖iteratedFDeriv ℝ s g z'‖ ≤ 1 * B_G :=
        mul_le_mul hCompOp (hg_bd s hs z') (norm_nonneg _) zero_le_one
      _ = B_G := one_mul _
  · intro a b
    have hcompA := compCLM.iteratedFDeriv_comp_left (hg_cd.contDiffAt (x := a)) (i := k) le_rfl
    have hcompB := compCLM.iteratedFDeriv_comp_left (hg_cd.contDiffAt (x := b)) (i := k) le_rfl
    have hSub : compCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ k g a) -
        compCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ k g b) =
        compCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ k g a - iteratedFDeriv ℝ k g b) :=
      ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => Plane)
        Cartesian ℂ compCLM).map_sub _ _).symm
    rw [hEq, hcompA, hcompB, hSub]
    refine (compCLM.norm_compContinuousMultilinearMap_le _).trans ?_
    calc
      ‖compCLM‖ * ‖iteratedFDeriv ℝ k g a - iteratedFDeriv ℝ k g b‖
          ≤ 1 * (H * dist a b ^ β) :=
        mul_le_mul hCompOp (hg_hold a b) (norm_nonneg _) zero_le_one
      _ = H * dist a b ^ β := one_mul _
  · have hNormLe : lpNorm (fun w' => ((g w' input : ℝ) : ℂ)) conjugateDataExponent volume ≤
        lpNorm g conjugateDataExponent volume := by
      simp only [lpNorm, hg_c_mem.aestronglyMeasurable, hg_mem.aestronglyMeasurable, ↓reduceIte]
      refine ENNReal.toReal_mono hg_mem.eLpNorm_ne_top ?_
      refine eLpNorm_mono_enorm fun z' => ?_
      have hLe : ‖compCLM (g z')‖ ≤ ‖g z'‖ :=
        (compCLM.le_opNorm (g z')).trans (mul_le_of_le_one_left (norm_nonneg _) hCompOp)
      calc
        ‖compCLM (g z')‖ₑ = ENNReal.ofReal ‖compCLM (g z')‖ := (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal ‖g z'‖ := ENNReal.ofReal_le_ofReal hLe
        _ = ‖g z'‖ₑ := ofReal_norm _
    exact hNormLe.trans hg_lp

private lemma realSum3_schauder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {β M : ℝ} (_hM : 0 ≤ M) (L : Fin 3 → (ℂ →L[ℝ] F)) (hL : ∀ a, ‖L a‖ ≤ 1)
    {u_c : Fin 3 → Cartesian → ℂ}
    (hu : ∀ input : Fin 3,
      ContDiffOn ℝ n (u_c input) closedHalfSpace ∧
      (∀ j ≤ n, ∀ x ∈ closedHalfSpace,
        ‖iteratedFDerivWithin ℝ j (u_c input) closedHalfSpace x‖ ≤ M) ∧
      (∀ x ∈ closedHalfSpace, ∀ y ∈ closedHalfSpace,
        ‖iteratedFDerivWithin ℝ n (u_c input) closedHalfSpace x -
            iteratedFDerivWithin ℝ n (u_c input) closedHalfSpace y‖ ≤ M * dist x y ^ β)) :
    let f : Cartesian → F := fun x => ∑ input : Fin 3, L input (u_c input x)
    ContDiffOn ℝ n f closedHalfSpace ∧
      (∀ j ≤ n, ∀ x ∈ closedHalfSpace,
        ‖iteratedFDerivWithin ℝ j f closedHalfSpace x‖ ≤ 3 * M) ∧
      (∀ x ∈ closedHalfSpace, ∀ y ∈ closedHalfSpace,
        ‖iteratedFDerivWithin ℝ n f closedHalfSpace x -
            iteratedFDerivWithin ℝ n f closedHalfSpace y‖ ≤ 3 * M * dist x y ^ β) := by
  let term : Fin 3 → Cartesian → F := fun input => (L input) ∘ (u_c input)
  let s12 : Cartesian → F := term 1 + term 2
  let s012 : Cartesian → F := term 0 + s12
  have hTerm_cd (input : Fin 3) : ContDiffOn ℝ n (term input) closedHalfSpace :=
    (L input).contDiff.comp_contDiffOn (hu input).1
  have hTerm_jet (input : Fin 3) {j : ℕ} (hj : j ≤ n) {x : Cartesian} (hx : x ∈ closedHalfSpace) :
      ‖iteratedFDerivWithin ℝ j (term input) closedHalfSpace x‖ ≤ M := by
    have hcomp := (L input).iteratedFDerivWithin_comp_left
      ((hu input).1 x hx) uniqueDiffOn_closedHalfSpace hx (by exact_mod_cast hj)
    dsimp [term]
    rw [hcomp]
    refine ((L input).norm_compContinuousMultilinearMap_le _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (hL input)).trans ((hu input).2.1 j hj x hx)
  have hTerm_hold (input : Fin 3) {x y : Cartesian} (hx : x ∈ closedHalfSpace)
      (hy : y ∈ closedHalfSpace) :
      ‖iteratedFDerivWithin ℝ n (term input) closedHalfSpace x -
          iteratedFDerivWithin ℝ n (term input) closedHalfSpace y‖ ≤ M * dist x y ^ β := by
    have hx_c := (L input).iteratedFDerivWithin_comp_left
      ((hu input).1 x hx) uniqueDiffOn_closedHalfSpace hx le_rfl
    have hy_c := (L input).iteratedFDerivWithin_comp_left
      ((hu input).1 y hy) uniqueDiffOn_closedHalfSpace hy le_rfl
    have hSub : (L input).compContinuousMultilinearMap
          (iteratedFDerivWithin ℝ n (u_c input) closedHalfSpace x) -
        (L input).compContinuousMultilinearMap
          (iteratedFDerivWithin ℝ n (u_c input) closedHalfSpace y) =
        (L input).compContinuousMultilinearMap
          (iteratedFDerivWithin ℝ n (u_c input) closedHalfSpace x -
            iteratedFDerivWithin ℝ n (u_c input) closedHalfSpace y) :=
      ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin n => Cartesian)
        ℂ F (L input)).map_sub _ _).symm
    dsimp [term]
    rw [hx_c, hy_c, hSub]
    refine ((L input).norm_compContinuousMultilinearMap_le _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (hL input)).trans ((hu input).2.2 x hx y hy)
  have hFunEq : (fun x => ∑ input : Fin 3, L input (u_c input x)) = s012 := by
    ext x
    rw [Fin.sum_univ_three, add_assoc]
    rfl
  have hTail_cd : ContDiffOn ℝ n s12 closedHalfSpace := (hTerm_cd 1).add (hTerm_cd 2)
  have hSum_cd : ContDiffOn ℝ n s012 closedHalfSpace := (hTerm_cd 0).add hTail_cd
  rw [hFunEq]
  refine ⟨hSum_cd, ?_, ?_⟩
  · intro j hj x hx
    have h0 : ContDiffWithinAt ℝ j (term 0) closedHalfSpace x :=
      (hTerm_cd 0 x hx).of_le (by exact_mod_cast hj)
    have h1 : ContDiffWithinAt ℝ j (term 1) closedHalfSpace x :=
      (hTerm_cd 1 x hx).of_le (by exact_mod_cast hj)
    have h2 : ContDiffWithinAt ℝ j (term 2) closedHalfSpace x :=
      (hTerm_cd 2 x hx).of_le (by exact_mod_cast hj)
    have h12 : ContDiffWithinAt ℝ j s12 closedHalfSpace x := h1.add h2
    change ‖iteratedFDerivWithin ℝ j (term 0 + s12) closedHalfSpace x‖ ≤ 3 * M
    rw [iteratedFDerivWithin_add_apply h0 h12 uniqueDiffOn_closedHalfSpace hx]
    change ‖iteratedFDerivWithin ℝ j (term 0) closedHalfSpace x +
        iteratedFDerivWithin ℝ j (term 1 + term 2) closedHalfSpace x‖ ≤ 3 * M
    rw [iteratedFDerivWithin_add_apply h1 h2 uniqueDiffOn_closedHalfSpace hx]
    refine (norm_add_le _ _).trans ((add_le_add (hTerm_jet 0 hj hx)
      ((norm_add_le _ _).trans (add_le_add (hTerm_jet 1 hj hx) (hTerm_jet 2 hj hx)))).trans_eq ?_)
    ring
  · intro x hx y hy
    have hSplit (z : Cartesian) (hz : z ∈ closedHalfSpace) :
        iteratedFDerivWithin ℝ n s012 closedHalfSpace z =
          iteratedFDerivWithin ℝ n (term 0) closedHalfSpace z +
            (iteratedFDerivWithin ℝ n (term 1) closedHalfSpace z +
              iteratedFDerivWithin ℝ n (term 2) closedHalfSpace z) := by
      change iteratedFDerivWithin ℝ n (term 0 + s12) closedHalfSpace z = _
      rw [iteratedFDerivWithin_add_apply (hTerm_cd 0 z hz) (hTail_cd z hz)
          uniqueDiffOn_closedHalfSpace hz]
      change iteratedFDerivWithin ℝ n (term 0) closedHalfSpace z +
          iteratedFDerivWithin ℝ n (term 1 + term 2) closedHalfSpace z = _
      rw [iteratedFDerivWithin_add_apply (hTerm_cd 1 z hz) (hTerm_cd 2 z hz)
          uniqueDiffOn_closedHalfSpace hz]
    rw [hSplit x hx, hSplit y hy]
    have hArr :
        (iteratedFDerivWithin ℝ n (term 0) closedHalfSpace x +
          (iteratedFDerivWithin ℝ n (term 1) closedHalfSpace x +
            iteratedFDerivWithin ℝ n (term 2) closedHalfSpace x)) -
        (iteratedFDerivWithin ℝ n (term 0) closedHalfSpace y +
          (iteratedFDerivWithin ℝ n (term 1) closedHalfSpace y +
            iteratedFDerivWithin ℝ n (term 2) closedHalfSpace y)) =
        (iteratedFDerivWithin ℝ n (term 0) closedHalfSpace x -
          iteratedFDerivWithin ℝ n (term 0) closedHalfSpace y) +
        ((iteratedFDerivWithin ℝ n (term 1) closedHalfSpace x -
          iteratedFDerivWithin ℝ n (term 1) closedHalfSpace y) +
        (iteratedFDerivWithin ℝ n (term 2) closedHalfSpace x -
          iteratedFDerivWithin ℝ n (term 2) closedHalfSpace y)) := by abel
    rw [hArr]
    refine (norm_add_le _ _).trans ((add_le_add (hTerm_hold 0 hx hy)
      ((norm_add_le _ _).trans (add_le_add (hTerm_hold 1 hx hy) (hTerm_hold 2 hx hy)))).trans_eq ?_)
    ring

private lemma norm_reCLM_le : ‖Complex.reCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    simpa only [Complex.reCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_re_le_norm z

private lemma norm_reCLM_smulRight_basisVec3_le (j : Fin 3) :
    ‖Complex.reCLM.smulRight (basisVec3 j)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    have hb : ‖basisVec3 j‖ = 1 := by
      unfold basisVec3
      simp [PiLp.norm_single]
    simp only [ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, norm_smul, hb,
      Real.norm_eq_abs, mul_one, one_mul]
    exact Complex.abs_re_le_norm z

/-- Real half-space traction velocity synthesis `w : Cartesian → Cartesian`. -/
noncomputable def halfSpaceTractionVelocity (η : ℝ) (g : Plane → Cartesian) (x : Cartesian) :
    Cartesian :=
  WithLp.toLp 2 ![
    ∑ input : Fin 3,
      (halfSpaceTractionScalar (.tangential 0) input η (fun w' => ((g w' input : ℝ) : ℂ)) x).re,
    ∑ input : Fin 3,
      (halfSpaceTractionScalar (.tangential 1) input η (fun w' => ((g w' input : ℝ) : ℂ)) x).re,
    ∑ input : Fin 3,
      (halfSpaceTractionScalar .normal input η (fun w' => ((g w' input : ℝ) : ℂ)) x).re]

/-- Real half-space traction pressure synthesis `q : Cartesian → ℝ`. -/
noncomputable def halfSpaceTractionPressure (η : ℝ) (g : Plane → Cartesian) (x : Cartesian) : ℝ :=
  ∑ input : Fin 3,
    (halfSpaceTractionScalar .pressure input η (fun w' => ((g w' input : ℝ) : ℂ)) x).re

theorem halfSpaceTraction_schauder (k : ℕ) {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {B_G H M_65 : ℝ}, 0 ≤ B_G → 0 ≤ H → 0 ≤ M_65 →
        ∀ {g : Plane → Cartesian}, ContDiff ℝ k g →
          (∀ s ≤ k, ∀ z' : Plane, ‖iteratedFDeriv ℝ s g z'‖ ≤ B_G) →
          (∀ a b : Plane, ‖iteratedFDeriv ℝ k g a - iteratedFDeriv ℝ k g b‖ ≤ H * dist a b ^ β) →
          MemLp g conjugateDataExponent volume →
          lpNorm g conjugateDataExponent volume ≤ M_65 →
          let w := halfSpaceTractionVelocity η g
          let q := halfSpaceTractionPressure η g
          ContDiffOn ℝ (k + 1 : ℕ) w closedHalfSpace ∧
            (∀ j ≤ k + 1, ∀ x ∈ closedHalfSpace,
              ‖iteratedFDerivWithin ℝ j w closedHalfSpace x‖ ≤ C * (H + M_65)) ∧
            (∀ x ∈ closedHalfSpace, ∀ y ∈ closedHalfSpace,
              ‖iteratedFDerivWithin ℝ (k + 1) w closedHalfSpace x -
                  iteratedFDerivWithin ℝ (k + 1) w closedHalfSpace y‖ ≤
                C * (H + M_65) * dist x y ^ β) ∧
            ContDiffOn ℝ k q closedHalfSpace ∧
            (∀ j ≤ k, ∀ x ∈ closedHalfSpace,
              ‖iteratedFDerivWithin ℝ j q closedHalfSpace x‖ ≤ C * (H + M_65)) ∧
            (∀ x ∈ closedHalfSpace, ∀ y ∈ closedHalfSpace,
              ‖iteratedFDerivWithin ℝ k q closedHalfSpace x -
                  iteratedFDerivWithin ℝ k q closedHalfSpace y‖ ≤
                C * (H + M_65) * dist x y ^ β) := by
  obtain ⟨C0, hC0_nn, hC0⟩ := halfSpaceTractionScalar_schauder (.tangential 0) k hη hβ₀ hβ₁
  obtain ⟨C1, hC1_nn, hC1⟩ := halfSpaceTractionScalar_schauder (.tangential 1) k hη hβ₀ hβ₁
  obtain ⟨C2, hC2_nn, hC2⟩ := halfSpaceTractionScalar_schauder .normal k hη hβ₀ hβ₁
  obtain ⟨Cp, hCp_nn, hCp⟩ := halfSpaceTractionScalar_schauder .pressure k hη hβ₀ hβ₁
  let C_vel : ℝ := 9 * (C0 + C1 + C2)
  let C_pres : ℝ := 3 * Cp
  refine ⟨max C_vel C_pres, by positivity,
    fun {B_G H M_65} hBG hH hM65 {g} hg_cd hg_bd hg_hold hg_mem hg_lp => ?_⟩
  let g_c : Fin 3 → Plane → ℂ := fun input w' => ((g w' input : ℝ) : ℂ)
  have hg_c_prop (input : Fin 3) :=
    real_coord_schauder_prop hBG hg_cd hg_bd hg_hold hg_mem hg_lp input
  let L_id : Fin 3 → (ℂ →L[ℝ] ℝ) := fun _ => Complex.reCLM
  have hS0 := realSum3_schauder (mul_nonneg hC0_nn (add_nonneg hH hM65)) L_id (fun _ => norm_reCLM_le)
    fun input => let hp := hg_c_prop input; hC0 input hBG hH hM65 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
  have hS1 := realSum3_schauder (mul_nonneg hC1_nn (add_nonneg hH hM65)) L_id (fun _ => norm_reCLM_le)
    fun input => let hp := hg_c_prop input; hC1 input hBG hH hM65 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
  have hS2 := realSum3_schauder (mul_nonneg hC2_nn (add_nonneg hH hM65)) L_id (fun _ => norm_reCLM_le)
    fun input => let hp := hg_c_prop input; hC2 input hBG hH hM65 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
  have hSp := realSum3_schauder (mul_nonneg hCp_nn (add_nonneg hH hM65)) L_id (fun _ => norm_reCLM_le)
    fun input => let hp := hg_c_prop input; hCp input hBG hH hM65 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
  let sComp : Fin 3 → Cartesian → ℝ := fun a x => match a with
    | 0 => ∑ input : Fin 3, (halfSpaceTractionScalar (.tangential 0) input η (g_c input) x).re
    | 1 => ∑ input : Fin 3, (halfSpaceTractionScalar (.tangential 1) input η (g_c input) x).re
    | 2 => ∑ input : Fin 3, (halfSpaceTractionScalar .normal input η (g_c input) x).re
  have hw_eq : halfSpaceTractionVelocity η g = fun x => ∑ a : Fin 3, sComp a x • basisVec3 a := by
    ext x i
    rw [Fin.sum_univ_three]
    change (halfSpaceTractionVelocity η g x) i =
      (sComp 0 x • basisVec3 0 + sComp 1 x • basisVec3 1 + sComp 2 x • basisVec3 2) i
    fin_cases i <;> simp [halfSpaceTractionVelocity, sComp, basisVec3, g_c, EuclideanSpace.single]
  have hTerm_cd (a : Fin 3) : ContDiffOn ℝ (k + 1 : ℕ) (fun x => sComp a x • basisVec3 a)
      closedHalfSpace := by
    fin_cases a
    · exact hS0.1.smul contDiffOn_const
    · exact hS1.1.smul contDiffOn_const
    · exact hS2.1.smul contDiffOn_const
  let L_vec : Fin 3 → (ℝ →L[ℝ] Cartesian) := fun a =>
    (ContinuousLinearMap.id ℝ ℝ).smulRight (basisVec3 a)
  let vTerm : Fin 3 → Cartesian → Cartesian := fun a => (L_vec a) ∘ (sComp a)
  let v12 : Cartesian → Cartesian := vTerm 1 + vTerm 2
  let v012 : Cartesian → Cartesian := vTerm 0 + v12
  have hL_vec (a : Fin 3) : ‖L_vec a‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by
      have hb : ‖basisVec3 a‖ = 1 := by
        unfold basisVec3
        simp [PiLp.norm_single]
      simp [L_vec, norm_smul, hb]
  have hS_a (a : Fin 3) :
      ContDiffOn ℝ (k + 1 : ℕ) (sComp a) closedHalfSpace ∧
      (∀ j ≤ k + 1, ∀ x ∈ closedHalfSpace,
        ‖iteratedFDerivWithin ℝ j (sComp a) closedHalfSpace x‖ ≤
          3 * (C0 + C1 + C2) * (H + M_65)) ∧
      (∀ x ∈ closedHalfSpace, ∀ y ∈ closedHalfSpace,
        ‖iteratedFDerivWithin ℝ (k + 1) (sComp a) closedHalfSpace x -
            iteratedFDerivWithin ℝ (k + 1) (sComp a) closedHalfSpace y‖ ≤
          3 * (C0 + C1 + C2) * (H + M_65) * dist x y ^ β) := by
    have h0le : 0 ≤ (H + M_65) := add_nonneg hH hM65
    fin_cases a
    · refine ⟨hS0.1,
        fun j hj x hx => (hS0.2.1 j hj x hx).trans (by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith [hC0_nn, hC1_nn, hC2_nn]) h0le),
        fun x hx y hy => (hS0.2.2 x hx y hy).trans (by
          rw [← mul_assoc (3 : ℝ) _ (H + M_65)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by linarith [hC0_nn, hC1_nn, hC2_nn]) h0le) (Real.rpow_nonneg dist_nonneg β))⟩
    · refine ⟨hS1.1,
        fun j hj x hx => (hS1.2.1 j hj x hx).trans (by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith [hC0_nn, hC1_nn, hC2_nn]) h0le),
        fun x hx y hy => (hS1.2.2 x hx y hy).trans (by
          rw [← mul_assoc (3 : ℝ) _ (H + M_65)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by linarith [hC0_nn, hC1_nn, hC2_nn]) h0le) (Real.rpow_nonneg dist_nonneg β))⟩
    · refine ⟨hS2.1,
        fun j hj x hx => (hS2.2.1 j hj x hx).trans (by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith [hC0_nn, hC1_nn, hC2_nn]) h0le),
        fun x hx y hy => (hS2.2.2 x hx y hy).trans (by
          rw [← mul_assoc (3 : ℝ) _ (H + M_65)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by linarith [hC0_nn, hC1_nn, hC2_nn]) h0le) (Real.rpow_nonneg dist_nonneg β))⟩
  have hv_eq : halfSpaceTractionVelocity η g = v012 := by
    rw [hw_eq]
    ext x
    rw [Fin.sum_univ_three, add_assoc]
    rfl
  have hVec_cd : ContDiffOn ℝ (k + 1 : ℕ) (halfSpaceTractionVelocity η g) closedHalfSpace := by
    rw [hw_eq]
    rw [show (fun x => ∑ a : Fin 3, sComp a x • basisVec3 a) =
        fun x => sComp 0 x • basisVec3 0 + (sComp 1 x • basisVec3 1 + sComp 2 x • basisVec3 2) from
        funext fun x => by rw [Fin.sum_univ_three, add_assoc]]
    exact (hTerm_cd 0).add ((hTerm_cd 1).add (hTerm_cd 2))
  have hVec_jet {j : ℕ} (hj : j ≤ k + 1) {x : Cartesian} (hx : x ∈ closedHalfSpace) :
      ‖iteratedFDerivWithin ℝ j (halfSpaceTractionVelocity η g) closedHalfSpace x‖ ≤
        C_vel * (H + M_65) := by
    rw [hv_eq]
    have hT (a : Fin 3) : ContDiffWithinAt ℝ j (vTerm a) closedHalfSpace x :=
      (((L_vec a).contDiff.comp_contDiffOn (hS_a a).1) x hx).of_le (by exact_mod_cast hj)
    have hT12 : ContDiffWithinAt ℝ j v12 closedHalfSpace x := (hT 1).add (hT 2)
    have hTJ (a : Fin 3) : ‖iteratedFDerivWithin ℝ j (vTerm a) closedHalfSpace x‖ ≤
        3 * (C0 + C1 + C2) * (H + M_65) := by
      have hcomp := (L_vec a).iteratedFDerivWithin_comp_left ((hS_a a).1 x hx)
        uniqueDiffOn_closedHalfSpace hx (by exact_mod_cast hj)
      dsimp [vTerm]
      rw [hcomp]
      exact ((L_vec a).norm_compContinuousMultilinearMap_le _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (hL_vec a)).trans ((hS_a a).2.1 j hj x hx))
    change ‖iteratedFDerivWithin ℝ j (vTerm 0 + v12) closedHalfSpace x‖ ≤ _
    rw [iteratedFDerivWithin_add_apply (hT 0) hT12 uniqueDiffOn_closedHalfSpace hx]
    change ‖iteratedFDerivWithin ℝ j (vTerm 0) closedHalfSpace x +
        iteratedFDerivWithin ℝ j (vTerm 1 + vTerm 2) closedHalfSpace x‖ ≤ _
    rw [iteratedFDerivWithin_add_apply (hT 1) (hT 2) uniqueDiffOn_closedHalfSpace hx]
    refine (norm_add_le _ _).trans ((add_le_add (hTJ 0)
      ((norm_add_le _ _).trans (add_le_add (hTJ 1) (hTJ 2)))).trans_eq ?_)
    dsimp [C_vel]; ring
  have hVec_hold {x y : Cartesian} (hx : x ∈ closedHalfSpace) (hy : y ∈ closedHalfSpace) :
      ‖iteratedFDerivWithin ℝ (k + 1) (halfSpaceTractionVelocity η g) closedHalfSpace x -
          iteratedFDerivWithin ℝ (k + 1) (halfSpaceTractionVelocity η g) closedHalfSpace y‖ ≤
        C_vel * (H + M_65) * dist x y ^ β := by
    rw [hv_eq]
    have hT (a : Fin 3) (z : Cartesian) (hz : z ∈ closedHalfSpace) :
        ContDiffWithinAt ℝ (k + 1 : ℕ) (vTerm a) closedHalfSpace z :=
      (L_vec a).contDiff.comp_contDiffOn (hS_a a).1 z hz
    have hTH (a : Fin 3) :
        ‖iteratedFDerivWithin ℝ (k + 1) (vTerm a) closedHalfSpace x -
            iteratedFDerivWithin ℝ (k + 1) (vTerm a) closedHalfSpace y‖ ≤
          3 * (C0 + C1 + C2) * (H + M_65) * dist x y ^ β := by
      have hx_c := (L_vec a).iteratedFDerivWithin_comp_left ((hS_a a).1 x hx)
        uniqueDiffOn_closedHalfSpace hx le_rfl
      have hy_c := (L_vec a).iteratedFDerivWithin_comp_left ((hS_a a).1 y hy)
        uniqueDiffOn_closedHalfSpace hy le_rfl
      have hSub : (L_vec a).compContinuousMultilinearMap
            (iteratedFDerivWithin ℝ (k + 1) (sComp a) closedHalfSpace x) -
          (L_vec a).compContinuousMultilinearMap
            (iteratedFDerivWithin ℝ (k + 1) (sComp a) closedHalfSpace y) =
          (L_vec a).compContinuousMultilinearMap
            (iteratedFDerivWithin ℝ (k + 1) (sComp a) closedHalfSpace x -
              iteratedFDerivWithin ℝ (k + 1) (sComp a) closedHalfSpace y) :=
        ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin (k + 1) => Cartesian)
          ℝ Cartesian (L_vec a)).map_sub _ _).symm
      dsimp [vTerm]
      rw [hx_c, hy_c, hSub]
      exact ((L_vec a).norm_compContinuousMultilinearMap_le _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (hL_vec a)).trans ((hS_a a).2.2 x hx y hy))
    have hSplit (z : Cartesian) (hz : z ∈ closedHalfSpace) :
        iteratedFDerivWithin ℝ (k + 1) v012 closedHalfSpace z =
          iteratedFDerivWithin ℝ (k + 1) (vTerm 0) closedHalfSpace z +
            (iteratedFDerivWithin ℝ (k + 1) (vTerm 1) closedHalfSpace z +
              iteratedFDerivWithin ℝ (k + 1) (vTerm 2) closedHalfSpace z) := by
      have hT12 : ContDiffWithinAt ℝ (k + 1 : ℕ) v12 closedHalfSpace z := (hT 1 z hz).add (hT 2 z hz)
      change iteratedFDerivWithin ℝ (k + 1) (vTerm 0 + v12) closedHalfSpace z = _
      rw [iteratedFDerivWithin_add_apply (hT 0 z hz) hT12 uniqueDiffOn_closedHalfSpace hz]
      change iteratedFDerivWithin ℝ (k + 1) (vTerm 0) closedHalfSpace z +
          iteratedFDerivWithin ℝ (k + 1) (vTerm 1 + vTerm 2) closedHalfSpace z = _
      rw [iteratedFDerivWithin_add_apply (hT 1 z hz) (hT 2 z hz) uniqueDiffOn_closedHalfSpace hz]
    rw [hSplit x hx, hSplit y hy]
    have hArr :
        (iteratedFDerivWithin ℝ (k + 1) (vTerm 0) closedHalfSpace x +
          (iteratedFDerivWithin ℝ (k + 1) (vTerm 1) closedHalfSpace x +
            iteratedFDerivWithin ℝ (k + 1) (vTerm 2) closedHalfSpace x)) -
        (iteratedFDerivWithin ℝ (k + 1) (vTerm 0) closedHalfSpace y +
          (iteratedFDerivWithin ℝ (k + 1) (vTerm 1) closedHalfSpace y +
            iteratedFDerivWithin ℝ (k + 1) (vTerm 2) closedHalfSpace y)) =
        (iteratedFDerivWithin ℝ (k + 1) (vTerm 0) closedHalfSpace x -
          iteratedFDerivWithin ℝ (k + 1) (vTerm 0) closedHalfSpace y) +
        ((iteratedFDerivWithin ℝ (k + 1) (vTerm 1) closedHalfSpace x -
          iteratedFDerivWithin ℝ (k + 1) (vTerm 1) closedHalfSpace y) +
        (iteratedFDerivWithin ℝ (k + 1) (vTerm 2) closedHalfSpace x -
          iteratedFDerivWithin ℝ (k + 1) (vTerm 2) closedHalfSpace y)) := by abel
    rw [hArr]
    refine (norm_add_le _ _).trans ((add_le_add (hTH 0)
      ((norm_add_le _ _).trans (add_le_add (hTH 1) (hTH 2)))).trans_eq ?_)
    dsimp [C_vel]; ring
  have hHM_nn : 0 ≤ H + M_65 := add_nonneg hH hM65
  refine ⟨hVec_cd, fun j hj x hx => (hVec_jet hj hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hHM_nn),
    fun x hx y hy => (hVec_hold hx hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hHM_nn) (Real.rpow_nonneg dist_nonneg β)),
    hSp.1,
    fun j hj x hx => ((hSp.2.1 j hj x hx).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (le_max_right C_vel C_pres) hHM_nn),
    fun x hx y hy => ((hSp.2.2 x hx y hy).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C_vel C_pres) hHM_nn)
        (Real.rpow_nonneg dist_nonneg β))⟩

/-! ### Section 4a: Energy norms (`L⁶(H_+)` velocity and `L²(H_+)` gradient/pressure) -/

private noncomputable def toHalfSpaceME : Cartesian ≃ᵐ Plane × ℝ :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2))).trans
    (((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))).trans
      MeasurableEquiv.prodComm)

@[simp] private lemma toHalfSpaceME_symm_apply (p : Plane × ℝ) :
    toHalfSpaceME.symm p = toHalfSpace p.1 p.2 := by
  ext i
  fin_cases i
  · change Fin.succAboveCases (Fin.last 2) p.2 (fun j : Fin 2 => p.1 j) 0 = p.1 0; rfl
  · change Fin.succAboveCases (Fin.last 2) p.2 (fun j : Fin 2 => p.1 j) 1 = p.1 1; rfl
  · change Fin.succAboveCases (Fin.last 2) p.2 (fun j : Fin 2 => p.1 j) 2 = p.2; rfl

private lemma measurePreserving_toHalfSpaceME :
    MeasurePreserving toHalfSpaceME volume volume := by
  have h1 : MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2))) volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)).comp
      (PiLp.volume_preserving_ofLp (Fin 3))
  have h2 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) volume volume :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))
  have h3 : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × Plane → Plane × ℝ) volume volume :=
    Measure.measurePreserving_swap
  exact h3.comp (h2.comp h1)

private lemma planarConvolution_young_le {p q r : ℝ}
    (hp1 : 1 < p) (hq1 : 1 < q) (hr1 : 1 < r) (hpr : p < r) (hqr : q < r)
    (hYoung : p⁻¹ + q⁻¹ = 1 + r⁻¹) {K G : Plane → ℂ}
    (hK : MemLp K (ENNReal.ofReal p) volume) (hG : MemLp G (ENNReal.ofReal q) volume) :
    MemLp (planarConvolution K G) (ENNReal.ofReal r) volume ∧
      eLpNorm (planarConvolution K G) (ENNReal.ofReal r) volume ≤
        eLpNorm K (ENNReal.ofReal p) volume * eLpNorm G (ENNReal.ofReal q) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hMeas : AEStronglyMeasurable (planarConvolution K G) volume :=
    (hK.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ)
      hG.aestronglyMeasurable).integral_prod_right'
  let t : ℝ := (1 - r⁻¹)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hr1))
  have hrt : r.HolderConjugate t := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr1, ?_⟩
    have hDen : 1 - r⁻¹ ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hr1)).ne'
    change r⁻¹ + ((1 - r⁻¹)⁻¹)⁻¹ = 1
    rw [inv_inv]
    ring
  let α : ℝ := p / (t * (1 - p / r))
  let β : ℝ := q / (t * (1 - q / r))
  have hp_div_r : p / r < 1 := (div_lt_one hr0).mpr hpr
  have hq_div_r : q / r < 1 := (div_lt_one hr0).mpr hqr
  have hα_pos : 0 < α := div_pos hp0 (mul_pos ht_pos (sub_pos.mpr hp_div_r))
  have hβ_pos : 0 < β := div_pos hq0 (mul_pos ht_pos (sub_pos.mpr hq_div_r))
  have hαβ_sum : α⁻¹ + β⁻¹ = 1 := by
    have ht1 : t * (1 - r⁻¹) = 1 := inv_mul_cancel₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hr1)).ne'
    have h1 : (1 - p / r) / p = p⁻¹ - r⁻¹ := by field_simp [hp0.ne', hr0.ne']
    have h2 : (1 - q / r) / q = q⁻¹ - r⁻¹ := by field_simp [hq0.ne', hr0.ne']
    calc
      α⁻¹ + β⁻¹ = (t * (1 - p / r)) / p + (t * (1 - q / r)) / q := by
            dsimp [α, β]; rw [inv_div, inv_div]
      _ = t * ((1 - p / r) / p) + t * ((1 - q / r) / q) := by
            rw [mul_div_assoc, mul_div_assoc]
      _ = t * (p⁻¹ + q⁻¹ - r⁻¹ - r⁻¹) := by rw [h1, h2]; ring
      _ = t * (1 - r⁻¹) := by rw [hYoung]; ring
      _ = 1 := ht1
  have hα1 : 1 < α := by
    have hα_inv_lt : α⁻¹ < 1 := by linarith [inv_pos.mpr hβ_pos]
    simpa only [inv_inv] using one_lt_inv_iff₀.mpr ⟨inv_pos.mpr hα_pos, hα_inv_lt⟩
  have hαβ : α.HolderConjugate β := Real.holderConjugate_iff.mpr ⟨hα1, hαβ_sum⟩
  let EK : ℝ≥0∞ := ∫⁻ y : Plane, ‖K y‖ₑ ^ p
  let EG : ℝ≥0∞ := ∫⁻ y : Plane, ‖G y‖ₑ ^ q
  have hK_aem : AEMeasurable (fun y : Plane => ‖K y‖ₑ) volume :=
    hK.aestronglyMeasurable.enorm
  have hG_aem : AEMeasurable (fun y : Plane => ‖G y‖ₑ) volume :=
    hG.aestronglyMeasurable.enorm
  have hG_sub_aem (x : Plane) : AEMeasurable (fun y : Plane => ‖G (x - y)‖ₑ) volume :=
    hG_aem.comp_quasiMeasurePreserving ((volume : Measure Plane).measurePreserving_sub_left x).quasiMeasurePreserving
  have hG_sub_eq (x : Plane) : (∫⁻ y : Plane, ‖G (x - y)‖ₑ ^ q) = EG := by
    have hEq := ((volume : Measure Plane).measurePreserving_sub_left x).lintegral_comp_emb
      (MeasurableEquiv.subLeft x).measurableEmbedding (fun y : Plane => ‖G y‖ₑ ^ q)
    simpa [EG] using hEq
  have hPoint (x : Plane) :
      (∫⁻ y : Plane, ‖K y‖ₑ * ‖G (x - y)‖ₑ) ^ r ≤
        EK ^ (r * (p⁻¹ - r⁻¹)) * EG ^ (r * (q⁻¹ - r⁻¹)) *
          ∫⁻ y : Plane, ‖K y‖ₑ ^ p * ‖G (x - y)‖ₑ ^ q := by
    let A : Plane → ℝ≥0∞ := fun y => ‖K y‖ₑ ^ (p / r) * ‖G (x - y)‖ₑ ^ (q / r)
    let B : Plane → ℝ≥0∞ := fun y => ‖K y‖ₑ ^ (1 - p / r)
    let C : Plane → ℝ≥0∞ := fun y => ‖G (x - y)‖ₑ ^ (1 - q / r)
    have hABC (y : Plane) : ‖K y‖ₑ * ‖G (x - y)‖ₑ = A y * (B y * C y) := by
      have hk : ‖K y‖ₑ ^ (p / r) * ‖K y‖ₑ ^ (1 - p / r) = ‖K y‖ₑ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (sub_nonneg.mpr hp_div_r.le)]
        simp
      have hg : ‖G (x - y)‖ₑ ^ (q / r) * ‖G (x - y)‖ₑ ^ (1 - q / r) = ‖G (x - y)‖ₑ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (sub_nonneg.mpr hq_div_r.le)]
        simp
      calc
        ‖K y‖ₑ * ‖G (x - y)‖ₑ
            = (‖K y‖ₑ ^ (p / r) * ‖K y‖ₑ ^ (1 - p / r)) *
                (‖G (x - y)‖ₑ ^ (q / r) * ‖G (x - y)‖ₑ ^ (1 - q / r)) := by rw [hk, hg]
        _ = A y * (B y * C y) := by dsimp [A, B, C]; ring
    have hA_aem : AEMeasurable A volume :=
      (hK_aem.pow_const _).mul ((hG_sub_aem x).pow_const _)
    have hBC_aem : AEMeasurable (fun y => B y * C y) volume :=
      (hK_aem.pow_const _).mul ((hG_sub_aem x).pow_const _)
    have hHol1 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hrt hA_aem hBC_aem
    have hAr (y : Plane) : A y ^ r = ‖K y‖ₑ ^ p * ‖G (x - y)‖ₑ ^ q := by
      dsimp [A]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        div_mul_cancel₀ _ hr0.ne', div_mul_cancel₀ _ hr0.ne']
    have hBCt (y : Plane) : (B y * C y) ^ t =
        ‖K y‖ₑ ^ (p / α) * ‖G (x - y)‖ₑ ^ (q / β) := by
      dsimp [B, C, α, β]
      rw [ENNReal.mul_rpow_of_nonneg _ _ ht_pos.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      have hE1 : (1 - p / r) * t = p / (p / (t * (1 - p / r))) := by
        have hne : t * (1 - p / r) ≠ 0 := (mul_pos ht_pos (sub_pos.mpr hp_div_r)).ne'
        field_simp [hp0.ne', hne]
      have hE2 : (1 - q / r) * t = q / (q / (t * (1 - q / r))) := by
        have hne : t * (1 - q / r) ≠ 0 := (mul_pos ht_pos (sub_pos.mpr hq_div_r)).ne'
        field_simp [hq0.ne', hne]
      rw [hE1, hE2]
    have hHol2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hαβ
      (hK_aem.pow_const (p / α)) ((hG_sub_aem x).pow_const (q / β))
    have hKp (y : Plane) : (‖K y‖ₑ ^ (p / α)) ^ α = ‖K y‖ₑ ^ p := by
      rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hα_pos.ne']
    have hGq (y : Plane) : (‖G (x - y)‖ₑ ^ (q / β)) ^ β = ‖G (x - y)‖ₑ ^ q := by
      rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hβ_pos.ne']
    simp_rw [hABC]
    refine (ENNReal.rpow_le_rpow hHol1 hr0.le).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne',
      ENNReal.rpow_one]
    simp_rw [hAr, hBCt]
    have hHol2_pow : (∫⁻ y : Plane, ‖K y‖ₑ ^ (p / α) * ‖G (x - y)‖ₑ ^ (q / β)) ^ ((1 / t) * r) ≤
        (EK ^ (1 / α) * EG ^ (1 / β)) ^ ((1 / t) * r) := by
      refine ENNReal.rpow_le_rpow ?_ (mul_nonneg (one_div_nonneg.mpr ht_pos.le) hr0.le)
      refine hHol2.trans_eq ?_
      simp_rw [hKp, hGq, hG_sub_eq]
      rfl
    rw [← ENNReal.rpow_mul]
    calc
      (∫⁻ a : Plane, ‖K a‖ₑ ^ p * ‖G (x - a)‖ₑ ^ q) *
          (∫⁻ a : Plane, ‖K a‖ₑ ^ (p / α) * ‖G (x - a)‖ₑ ^ (q / β)) ^ ((1 / t) * r)
          ≤ (∫⁻ a : Plane, ‖K a‖ₑ ^ p * ‖G (x - a)‖ₑ ^ q) *
              (EK ^ (1 / α) * EG ^ (1 / β)) ^ ((1 / t) * r) := by gcongr
      _ = EK ^ (r * (p⁻¹ - r⁻¹)) * EG ^ (r * (q⁻¹ - r⁻¹)) *
            ∫⁻ a : Plane, ‖K a‖ₑ ^ p * ‖G (x - a)‖ₑ ^ q := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (mul_nonneg (one_div_nonneg.mpr ht_pos.le) hr0.le),
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          have hExp1 : (1 / α) * ((1 / t) * r) = r * (p⁻¹ - r⁻¹) := by
            dsimp [α]; field_simp [hp0.ne', hr0.ne', ht_pos.ne']
          have hExp2 : (1 / β) * ((1 / t) * r) = r * (q⁻¹ - r⁻¹) := by
            dsimp [β]; field_simp [hq0.ne', hr0.ne', ht_pos.ne']
          rw [hExp1, hExp2]
          ring
  have hProdAEM : AEMeasurable (fun z : Plane × Plane => ‖K z.2‖ₑ ^ p * ‖G (z.1 - z.2)‖ₑ ^ q)
      (volume.prod volume) := by
    have hG_norm_aem : AEStronglyMeasurable (fun z : Plane × Plane => ‖G (z.1 - z.2)‖)
        (volume.prod volume) := by
      have hConstAem : AEStronglyMeasurable (fun _ : Plane => (1 : ℝ)) volume :=
        continuous_const.aestronglyMeasurable
      have hC := hConstAem.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hG.aestronglyMeasurable.norm
      simpa only [ContinuousLinearMap.mul_apply', one_mul] using hC
    have hG_enorm : AEMeasurable (fun z : Plane × Plane => ‖G (z.1 - z.2)‖ₑ) (volume.prod volume) :=
      (hG_norm_aem.enorm).congr (Eventually.of_forall fun z => by simp)
    exact ((hK_aem.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).pow_const p).mul
      (hG_enorm.pow_const q)
  have hSwap : (∫⁻ x : Plane, ∫⁻ y : Plane, ‖K y‖ₑ ^ p * ‖G (x - y)‖ₑ ^ q) = EK * EG := by
    rw [lintegral_lintegral_swap hProdAEM]
    have hInner (y : Plane) : (∫⁻ x : Plane, ‖K y‖ₑ ^ p * ‖G (x - y)‖ₑ ^ q) = ‖K y‖ₑ ^ p * EG := by
      have hMP_y : MeasurePreserving (fun x : Plane => x + (-y)) volume volume :=
        measurePreserving_add_right volume (-y)
      have hG_sub_y : AEMeasurable (fun x : Plane => ‖G (x - y)‖ₑ ^ q) volume :=
        (hG_aem.comp_quasiMeasurePreserving hMP_y.quasiMeasurePreserving).pow_const q |>.congr
          (Eventually.of_forall fun x => by simp [sub_eq_add_neg])
      rw [lintegral_const_mul'' _ hG_sub_y]
      congr 1
      have hEq := hMP_y.lintegral_comp_emb (MeasurableEquiv.addRight (-y)).measurableEmbedding
        (fun x : Plane => ‖G x‖ₑ ^ q)
      simpa [EG, sub_eq_add_neg] using hEq
    simp_rw [hInner]
    rw [lintegral_mul_const'' _ (hK_aem.pow_const p)]
  have hL_bound : (∫⁻ x : Plane, ‖planarConvolution K G x‖ₑ ^ r) ≤
      EK ^ (r / p) * EG ^ (r / q) := by
    have hMono : (∫⁻ x : Plane, ‖planarConvolution K G x‖ₑ ^ r) ≤
        ∫⁻ x : Plane, (∫⁻ y : Plane, ‖K y‖ₑ * ‖G (x - y)‖ₑ) ^ r := by
      refine lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hr0.le
      unfold planarConvolution convolution
      refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
      refine lintegral_congr_ae (Eventually.of_forall fun y => ?_)
      simp [enorm_mul]
    refine hMono.trans ?_
    calc
      ∫⁻ x : Plane, (∫⁻ y : Plane, ‖K y‖ₑ * ‖G (x - y)‖ₑ) ^ r
          ≤ ∫⁻ x : Plane, EK ^ (r * (p⁻¹ - r⁻¹)) * EG ^ (r * (q⁻¹ - r⁻¹)) *
              ∫⁻ y : Plane, ‖K y‖ₑ ^ p * ‖G (x - y)‖ₑ ^ q :=
            lintegral_mono hPoint
      _ = EK ^ (r * (p⁻¹ - r⁻¹)) * EG ^ (r * (q⁻¹ - r⁻¹)) *
            ∫⁻ x : Plane, ∫⁻ y : Plane, ‖K y‖ₑ ^ p * ‖G (x - y)‖ₑ ^ q :=
            lintegral_const_mul'' _ hProdAEM.lintegral_prod_right'
      _ = EK ^ (r * (p⁻¹ - r⁻¹)) * EG ^ (r * (q⁻¹ - r⁻¹)) * (EK * EG) := by rw [hSwap]
      _ = (EK ^ (r * (p⁻¹ - r⁻¹)) * EK ^ (1 : ℝ)) * (EG ^ (r * (q⁻¹ - r⁻¹)) * EG ^ (1 : ℝ)) := by
            rw [ENNReal.rpow_one, ENNReal.rpow_one]; ring
      _ = EK ^ (r / p) * EG ^ (r / q) := by
            have hInvP : r⁻¹ ≤ p⁻¹ := by
              simpa only [one_div] using one_div_le_one_div_of_le hp0 hpr.le
            have hInvQ : r⁻¹ ≤ q⁻¹ := by
              simpa only [one_div] using one_div_le_one_div_of_le hq0 hqr.le
            congr 1
            · rw [← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hr0.le (sub_nonneg.mpr hInvP))
                zero_le_one]
              congr 1; field_simp [hp0.ne', hr0.ne']; ring
            · rw [← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hr0.le (sub_nonneg.mpr hInvQ))
                zero_le_one]
              congr 1; field_simp [hq0.ne', hr0.ne']; ring
  have hELp_eq : eLpNorm (planarConvolution K G) (ENNReal.ofReal r) volume =
      (∫⁻ x : Plane, ‖planarConvolution K G x‖ₑ ^ r) ^ (1 / r) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hr0]) (by simp)]
    simp [ENNReal.toReal_ofReal hr0.le]
  have hEK_eq : eLpNorm K (ENNReal.ofReal p) volume = EK ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hp0]) (by simp)]
    simp [EK, ENNReal.toReal_ofReal hp0.le]
  have hEG_eq : eLpNorm G (ENNReal.ofReal q) volume = EG ^ (1 / q) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hq0]) (by simp)]
    simp [EG, ENNReal.toReal_ofReal hq0.le]
  have hELp_bound : eLpNorm (planarConvolution K G) (ENNReal.ofReal r) volume ≤
      eLpNorm K (ENNReal.ofReal p) volume * eLpNorm G (ENNReal.ofReal q) volume := by
    rw [hELp_eq, hEK_eq, hEG_eq]
    refine (ENNReal.rpow_le_rpow hL_bound (one_div_nonneg.mpr hr0.le)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    congr 1 <;> [ (congr 1; field_simp [hp0.ne', hr0.ne']); (congr 1; field_simp [hq0.ne', hr0.ne']) ]
  refine ⟨⟨hMeas, ?_⟩, hELp_bound⟩
  exact hELp_bound.trans_lt (ENNReal.mul_lt_top hK.eLpNorm_lt_top hG.eLpNorm_lt_top)

private lemma kernel_eLpNorm_le {p : ℝ} (hp1 : 1 ≤ p) (order : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (output : TractionComponent) (input : Fin 3) (j : ℕ) (l : Fin 2 → ℕ),
        j + ∑ i, l i ≤ order → ∀ (n : ℤ) (y : ℝ), 0 ≤ y →
        eLpNorm (angularInverse (tractionMatrixEntry output input (lpAnnulus 2)
            ((2 : ℝ) ^ n) η j l y)) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (C * Real.exp (-(1 / 2 : ℝ) * ((2 : ℝ) ^ n * y)) *
            ((2 : ℝ) ^ n) ^ ((2 : ℝ) + (output.degree j l : ℝ) - 2 / p)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  obtain ⟨C_K, hCK_nn, hCK⟩ := tractionKernel_decay_uniform order hη 4 (by omega)
  let I4 : ℝ := ∫ w' : Plane, ((1 + ‖w'‖)⁻¹) ^ (4 : ℕ)
  have hI4_int : Integrable (fun w' : Plane => ((1 + ‖w'‖)⁻¹) ^ (4 : ℕ)) volume := by
    have hdim : (Module.finrank ℝ Plane : ℝ) < (4 : ℝ) := by norm_num [Plane]
    have h := integrable_one_add_norm (μ := (volume : Measure Plane)) hdim
    refine h.congr (Eventually.of_forall fun w' => ?_)
    change (1 + ‖w'‖) ^ (-(4 : ℝ)) = ((1 + ‖w'‖)⁻¹) ^ (4 : ℕ)
    rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, inv_pow]
  have hI4_nn : 0 ≤ I4 := integral_nonneg fun _ => by positivity
  let C : ℝ := C_K * I4 ^ (1 / p)
  refine ⟨C, mul_nonneg hCK_nn (Real.rpow_nonneg hI4_nn _),
    fun output input j l hjl n y hy => ?_⟩
  let a : ℝ := (2 : ℝ) ^ n
  have ha : 0 < a := zpow_pos (by norm_num) _
  let K : Plane → ℂ := angularInverse (tractionMatrixEntry output input (lpAnnulus 2) a η j l y)
  let pref : ℝ := C_K * Real.exp (-(1 / 2 : ℝ) * (a * y)) * a ^ ((2 : ℤ) + output.degree j l)
  have hPref_nn : 0 ≤ pref := by positivity
  have hPt (z' : Plane) : ‖K z'‖ ≤ pref * ((1 + a * ‖z'‖)⁻¹) ^ (4 : ℕ) := by
    have hD := hCK output input j l hjl ha y hy z'
    simpa [pref, div_eq_mul_inv] using hD
  have hG4_int : Integrable (fun w' : Plane => ((1 + ‖w'‖)⁻¹) ^ (4 * p)) volume := by
    have hBaseCont : Continuous (fun w' : Plane => (1 + ‖w'‖)⁻¹) :=
      (continuous_const.add continuous_norm).inv₀ fun w' =>
        (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg w')).ne'
    have hCont : Continuous (fun w' : Plane => ((1 + ‖w'‖)⁻¹) ^ (4 * p)) :=
      Continuous.rpow_const hBaseCont fun _ => Or.inr (by positivity)
    refine hI4_int.mono' hCont.aestronglyMeasurable (Eventually.of_forall fun w' => ?_)
    have hInv1 : (1 + ‖w'‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg w'))
    have h4p : (4 : ℝ) ≤ 4 * p := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hInv1 h4p
  have hGa_int : Integrable (fun z' : Plane => ((1 + a * ‖z'‖)⁻¹) ^ (4 * p)) volume := by
    have hScale : Integrable (fun z' : Plane => ((1 + ‖a • z'‖)⁻¹) ^ (4 * p)) volume :=
      hG4_int.comp_smul ha.ne'
    refine hScale.congr (Eventually.of_forall fun z' => ?_)
    simp only [norm_smul, Real.norm_of_nonneg ha.le]
  have hGa_val : ∫ z' : Plane, ((1 + a * ‖z'‖)⁻¹) ^ (4 * p) =
      a ^ (-2 : ℝ) * ∫ w' : Plane, ((1 + ‖w'‖)⁻¹) ^ (4 * p) := by
    have hEq : (fun z' : Plane => ((1 + a * ‖z'‖)⁻¹) ^ (4 * p)) =
        fun z' => ((1 + ‖a • z'‖)⁻¹) ^ (4 * p) := by
      ext z'; rw [norm_smul, Real.norm_of_nonneg ha.le]
    rw [hEq, Measure.integral_comp_smul_of_nonneg volume
      (fun w' : Plane => ((1 + ‖w'‖)⁻¹) ^ (4 * p)) a (hR := ha.le)]
    have hAbs : (a ^ (Module.finrank ℝ Plane : ℕ))⁻¹ = a ^ (-2 : ℝ) := by
      rw [finrank_euclideanSpace_fin, ← Real.rpow_natCast a 2, ← Real.rpow_neg ha.le]
      norm_num
    rw [smul_eq_mul, hAbs]
  have hPowLe : ∫ w' : Plane, ((1 + ‖w'‖)⁻¹) ^ (4 * p) ≤ I4 := by
    refine integral_mono hG4_int hI4_int fun w' => ?_
    have hInv1 : (1 + ‖w'‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg w'))
    have h4p : (4 : ℝ) ≤ 4 * p := by linarith
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hInv1 h4p
  have hLint : (∫⁻ z' : Plane, ‖K z'‖ₑ ^ p) ≤
      ENNReal.ofReal (pref ^ p * a ^ (-2 : ℝ) * I4) := by
    calc
      ∫⁻ z' : Plane, ‖K z'‖ₑ ^ p
          ≤ ∫⁻ z' : Plane, ENNReal.ofReal (pref ^ p * ((1 + a * ‖z'‖)⁻¹) ^ (4 * p)) := by
            refine lintegral_mono fun z' => ?_
            have h1 : ‖K z'‖ ^ p ≤ (pref * ((1 + a * ‖z'‖)⁻¹) ^ (4 : ℕ)) ^ p :=
              Real.rpow_le_rpow (norm_nonneg _) (hPt z') hp0.le
            have h2 : (pref * ((1 + a * ‖z'‖)⁻¹) ^ (4 : ℕ)) ^ p =
                pref ^ p * ((1 + a * ‖z'‖)⁻¹) ^ (4 * p) := by
              rw [Real.mul_rpow hPref_nn (by positivity), ← Real.rpow_natCast,
                ← Real.rpow_mul (by positivity)]
              ring_nf
            calc
              ‖K z'‖ₑ ^ p = (ENNReal.ofReal ‖K z'‖) ^ p := by rw [ofReal_norm]
              _ = ENNReal.ofReal (‖K z'‖ ^ p) := ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le
              _ ≤ ENNReal.ofReal (pref ^ p * ((1 + a * ‖z'‖)⁻¹) ^ (4 * p)) :=
                    ENNReal.ofReal_le_ofReal (h1.trans_eq h2)
      _ = ENNReal.ofReal (∫ z' : Plane, pref ^ p * ((1 + a * ‖z'‖)⁻¹) ^ (4 * p)) :=
            (ofReal_integral_eq_lintegral_ofReal (hGa_int.const_mul _)
              (Eventually.of_forall fun z' => by positivity)).symm
      _ = ENNReal.ofReal (pref ^ p * ∫ z' : Plane, ((1 + a * ‖z'‖)⁻¹) ^ (4 * p)) := by
            rw [integral_const_mul]
      _ ≤ ENNReal.ofReal (pref ^ p * (a ^ (-2 : ℝ) * I4)) := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
            rw [hGa_val]
            exact mul_le_mul_of_nonneg_left hPowLe (by positivity)
      _ = ENNReal.ofReal (pref ^ p * a ^ (-2 : ℝ) * I4) := by ring_nf
  have hELp_eq : eLpNorm K (ENNReal.ofReal p) volume = (∫⁻ z' : Plane, ‖K z'‖ₑ ^ p) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hp0]) (by simp)]
    simp [ENNReal.toReal_ofReal hp0.le]
  rw [hELp_eq]
  refine (ENNReal.rpow_le_rpow hLint (one_div_nonneg.mpr hp0.le)).trans ?_
  have hNonnegBase : 0 ≤ pref ^ p * a ^ (-2 : ℝ) * I4 :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hPref_nn p) (Real.rpow_nonneg ha.le (-2))) hI4_nn
  rw [ENNReal.ofReal_rpow_of_nonneg hNonnegBase (one_div_nonneg.mpr hp0.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hAlg : (pref ^ p * a ^ (-2 : ℝ) * I4) ^ (1 / p) =
      C * Real.exp (-(1 / 2 : ℝ) * (a * y)) * a ^ ((2 : ℝ) + (output.degree j l : ℝ) - 2 / p) := by
    rw [Real.mul_rpow (by positivity) hI4_nn, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hPref_nn, mul_one_div_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_mul ha.le]
    dsimp [pref, C]
    have hZ : a ^ ((2 : ℤ) + output.degree j l) = a ^ ((2 : ℝ) + (output.degree j l : ℝ)) := by
      rw [← Real.rpow_intCast a ((2 : ℤ) + output.degree j l)]
      push_cast; rfl
    rw [hZ]
    have hAexp : a ^ ((2 : ℝ) + (output.degree j l : ℝ)) * a ^ ((-2 : ℝ) * (1 / p)) =
        a ^ ((2 : ℝ) + (output.degree j l : ℝ) - 2 / p) := by
      rw [← Real.rpow_add ha]
      congr 1; ring
    calc
      C_K * Real.exp (-(1 / 2 : ℝ) * (a * y)) * a ^ ((2 : ℝ) + (output.degree j l : ℝ)) *
          a ^ ((-2 : ℝ) * (1 / p)) * I4 ^ (1 / p)
          = C_K * I4 ^ (1 / p) * Real.exp (-(1 / 2 : ℝ) * (a * y)) *
              (a ^ ((2 : ℝ) + (output.degree j l : ℝ)) * a ^ ((-2 : ℝ) * (1 / p))) := by ring
      _ = _ := by rw [hAexp]
  exact hAlg.le

private lemma exp_rpow_lintegral_Ioi {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    ∫⁻ y : ℝ in Set.Ioi 0, (ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * (a * y)))) ^ p =
      ENNReal.ofReal (2 / (p * a)) := by
  let c : ℝ := p * a / 2
  have hc : 0 < c := by positivity
  have hDeriv (y : ℝ) : HasDerivAt (fun t : ℝ => -(c⁻¹ * Real.exp (-(c * t)))) (Real.exp (-(c * y))) y := by
    have h1 : HasDerivAt (fun t : ℝ => -(c * t)) (-c) y := by
      have hMul : HasDerivAt (fun t : ℝ => c * t) c y := by
        simpa using (hasDerivAt_id y).const_mul c
      exact hMul.neg
    have h2 := (h1.exp.const_mul c⁻¹).neg
    exact h2.congr_deriv (by
      rw [mul_neg, mul_neg, neg_neg, mul_comm _ c, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul])
  have hTend : Tendsto (fun t => -(c⁻¹ * Real.exp (-(c * t)))) atTop (𝓝 0) := by
    have hNeg : Tendsto (fun t : ℝ => -(c * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)
    simpa using (Real.tendsto_exp_atBot.comp hNeg).const_mul (-c⁻¹)
  have hInt : IntegrableOn (fun y : ℝ => Real.exp (-(c * y))) (Set.Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg' (fun y _ => hDeriv y) (fun y _ => (Real.exp_pos _).le) hTend
  have hVal : ∫ y : ℝ in Set.Ioi 0, Real.exp (-(c * y)) = c⁻¹ := by
    have hEq := integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => hDeriv y) hInt hTend
    simpa using hEq
  have hFun (y : ℝ) : (ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * (a * y)))) ^ p =
      ENNReal.ofReal (Real.exp (-(c * y))) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp.le, ← Real.exp_mul]
    congr 2
    dsimp [c]; ring
  simp_rw [hFun]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => (Real.exp_pos _).le),
    hVal]
  congr 1
  dsimp [c]; field_simp [hp.ne', ha.ne']

private lemma tractionBlock_halfSpace_eLpNorm_le_of_triple
    {p_k p_g p_out : ℝ} (hpk : 1 ≤ p_k) (hpg : 1 < p_g) (hpout : 1 < p_out)
    (hCase : (p_k = 1 ∧ p_g = 2 ∧ p_out = 2) ∨
      (1 < p_k ∧ p_k < p_out ∧ p_g < p_out ∧ p_k⁻¹ + p_g⁻¹ = 1 + p_out⁻¹))
    (order : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (output : TractionComponent) (input : Fin 3) (j : ℕ) (l : Fin 2 → ℕ),
        j + ∑ i, l i ≤ order → ∀ (n : ℤ) {G_c : Plane → ℂ},
        MemLp G_c (ENNReal.ofReal p_g) volume →
        MemLp (tractionScalarBlock output input n η j l G_c) (ENNReal.ofReal p_out)
            (volume.restrict halfSpace) ∧
          eLpNorm (tractionScalarBlock output input n η j l G_c) (ENNReal.ofReal p_out)
              (volume.restrict halfSpace) ≤
            ENNReal.ofReal (C * ((2 : ℝ) ^ n) ^
              ((2 : ℝ) + (output.degree j l : ℝ) - 2 / p_k - 1 / p_out)) *
              eLpNorm G_c (ENNReal.ofReal p_g) volume := by
  obtain ⟨C_k, hCk_nn, hCk⟩ := kernel_eLpNorm_le hpk order hη
  have hpout0 : 0 < p_out := zero_lt_one.trans hpout
  let C : ℝ := C_k * (2 / p_out) ^ (1 / p_out)
  refine ⟨C, mul_nonneg hCk_nn (Real.rpow_nonneg (by positivity) _),
    fun output input j l hjl n {G_c} hG => ?_⟩
  let a : ℝ := (2 : ℝ) ^ n
  have ha : 0 < a := zpow_pos (by norm_num) _
  let degExp : ℝ := (2 : ℝ) + (output.degree j l : ℝ) - 2 / p_k
  let u : Cartesian → ℂ := tractionScalarBlock output input n η j l G_c
  have hu_meas_vol : AEStronglyMeasurable u volume := by
    have hEq : u = fun x => ∫ w' : Plane,
        tractionKernel output input a η j l (x 2, projPlane x - w') * G_c w' := by
      ext x
      dsimp only [u]
      rw [tractionScalarBlock_eq_integral_shift]
      rfl
    have hSubCont : Continuous (fun p : Cartesian × Plane => projPlane p.1 - p.2) := by
      simp_rw [← projPlaneCLM_apply]
      exact (projPlaneCLM.continuous.comp continuous_fst).sub continuous_snd
    have hMapCont : Continuous (fun p : Cartesian × Plane => (p.1 2, projPlane p.1 - p.2)) :=
      Continuous.prodMk ((coordProjCLM 2).continuous.comp continuous_fst) hSubCont
    have hK_cont : Continuous (fun p : Cartesian × Plane =>
        tractionKernel output input a η j l (p.1 2, projPlane p.1 - p.2)) :=
      (tractionKernel_continuous output input hη ha j l).comp hMapCont
    have hG_aem : AEStronglyMeasurable (fun p : Cartesian × Plane => G_c p.2)
        (volume.prod volume) :=
      hG.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    rw [hEq]
    exact (hK_cont.aestronglyMeasurable.mul hG_aem).integral_prod_right'
  have hu_meas : AEStronglyMeasurable u (volume.restrict halfSpace) :=
    hu_meas_vol.mono_measure Measure.restrict_le_self
  have hPre : toHalfSpaceME.symm ⁻¹' halfSpace = Set.univ ×ˢ Set.Ioi (0 : ℝ) := by
    ext p
    simp [halfSpace, toHalfSpace]
  have hLintHalf : (∫⁻ x : Cartesian in halfSpace, ‖u x‖ₑ ^ p_out) =
      ∫⁻ y : ℝ in Set.Ioi 0, ∫⁻ x' : Plane,
        ‖planarConvolution (angularInverse (tractionMatrixEntry output input (lpAnnulus 2)
          a η j l y)) G_c x'‖ₑ ^ p_out := by
    have hMP_symm : MeasurePreserving toHalfSpaceME.symm volume volume :=
      measurePreserving_toHalfSpaceME.symm
    have hEmb := toHalfSpaceME.symm.measurableEmbedding
    calc
      ∫⁻ x : Cartesian in halfSpace, ‖u x‖ₑ ^ p_out
          = ∫⁻ p : Plane × ℝ in toHalfSpaceME.symm ⁻¹' halfSpace,
              ‖u (toHalfSpaceME.symm p)‖ₑ ^ p_out :=
            (hMP_symm.setLIntegral_comp_preimage_emb hEmb (fun x => ‖u x‖ₑ ^ p_out) halfSpace).symm
      _ = ∫⁻ p : Plane × ℝ in Set.univ ×ˢ Set.Ioi (0 : ℝ), ‖u (toHalfSpace p.1 p.2)‖ₑ ^ p_out := by
            rw [hPre]
            refine setLIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioi) fun p _ => ?_
            rw [toHalfSpaceME_symm_apply]
      _ = ∫⁻ y : ℝ in Set.Ioi 0, ∫⁻ x' : Plane, ‖u (toHalfSpace x' y)‖ₑ ^ p_out := by
            rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
            rw [lintegral_prod_symm]
            · refine setLIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
              simp [Measure.restrict_univ]
            · have hComp : (fun p : Plane × ℝ => ‖u (toHalfSpace p.1 p.2)‖ₑ ^ p_out) =
                  fun p => ‖u (toHalfSpaceME.symm p)‖ₑ ^ p_out := by
                ext p; rw [toHalfSpaceME_symm_apply]
              rw [hComp, Measure.prod_restrict]
              exact (((hu_meas_vol.comp_quasiMeasurePreserving
                hMP_symm.quasiMeasurePreserving).mono_measure
                Measure.restrict_le_self).enorm.pow_const p_out)
      _ = _ := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
            refine lintegral_congr fun x' => ?_
            have hEqUx : u (toHalfSpace x' y) =
                planarConvolution (angularInverse (tractionMatrixEntry output input (lpAnnulus 2)
                  a η j l y)) G_c x' := by
              change tractionScalarBlock output input n η j l G_c (toHalfSpace x' y) = _
              unfold tractionScalarBlock
              have hP : projPlane (toHalfSpace x' y) = x' := by ext i; fin_cases i <;> rfl
              have h2 : (toHalfSpace x' y) 2 = y := rfl
              rw [hP, h2]
            rw [hEqUx]
  have hInnerBound (y : ℝ) (hy : y ∈ Set.Ioi (0 : ℝ)) :
      (∫⁻ x' : Plane, ‖planarConvolution (angularInverse (tractionMatrixEntry output input
          (lpAnnulus 2) a η j l y)) G_c x'‖ₑ ^ p_out) ≤
        (ENNReal.ofReal (C_k * a ^ degExp) * eLpNorm G_c (ENNReal.ofReal p_g) volume) ^ p_out *
          (ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * (a * y)))) ^ p_out := by
    let K_y : Plane → ℂ := angularInverse (tractionMatrixEntry output input (lpAnnulus 2) a η j l y)
    have hK_mem : MemLp K_y (ENNReal.ofReal p_k) volume := by
      let hSch := tractionSchwartz output input hη ha j l y
      change MemLp (angularInverse (hSch : Plane → ℂ)) (ENNReal.ofReal p_k) volume
      exact memLp_angularInverse hSch (ENNReal.ofReal p_k)
    have hK_norm : eLpNorm K_y (ENNReal.ofReal p_k) volume ≤
        ENNReal.ofReal (C_k * Real.exp (-(1 / 2 : ℝ) * (a * y)) * a ^ degExp) :=
      hCk output input j l hjl n y hy.le
    have hConv_norm : eLpNorm (planarConvolution K_y G_c) (ENNReal.ofReal p_out) volume ≤
        eLpNorm K_y (ENNReal.ofReal p_k) volume * eLpNorm G_c (ENNReal.ofReal p_g) volume := by
      rcases hCase with ⟨rfl, rfl, rfl⟩ | ⟨hpk1, hpko, hpgo, hY⟩
      · have hK_int : Integrable K_y volume :=
          integrable_angularInverse (tractionSchwartz output input hη ha j l y)
        obtain ⟨_, hConv⟩ := planarConvolution_l1_l2_le hK_int (by simpa using hG)
        have hK1_eq : ENNReal.ofReal (∫ z : Plane, ‖K_y z‖) = eLpNorm K_y (ENNReal.ofReal 1) volume := by
          rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_enorm,
            ofReal_integral_eq_lintegral_ofReal hK_int.norm (Eventually.of_forall fun _ => norm_nonneg _)]
          simp [ofReal_norm]
        simpa [hK1_eq] using hConv
      · exact (planarConvolution_young_le hpk1 hpg hpout hpko hpgo hY hK_mem hG).2
    have hLHS_eq : (∫⁻ x' : Plane, ‖planarConvolution K_y G_c x'‖ₑ ^ p_out) =
        (eLpNorm (planarConvolution K_y G_c) (ENNReal.ofReal p_out) volume) ^ p_out := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hpout0]) (by simp),
        ENNReal.toReal_ofReal hpout0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hpout0.ne',
        ENNReal.rpow_one]
    rw [hLHS_eq]
    have hK_norm' : eLpNorm K_y (ENNReal.ofReal p_k) volume ≤
        ENNReal.ofReal (C_k * a ^ degExp) * ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * (a * y))) :=
      hK_norm.trans_eq (by
        rw [show C_k * Real.exp (-(1 / 2 : ℝ) * (a * y)) * a ^ degExp =
            (C_k * a ^ degExp) * Real.exp (-(1 / 2 : ℝ) * (a * y)) by ring,
          ENNReal.ofReal_mul (mul_nonneg hCk_nn (Real.rpow_nonneg ha.le _))])
    have hConv_bound : eLpNorm (planarConvolution K_y G_c) (ENNReal.ofReal p_out) volume ≤
        (ENNReal.ofReal (C_k * a ^ degExp) * eLpNorm G_c (ENNReal.ofReal p_g) volume) *
          ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * (a * y))) := by
      calc
        eLpNorm (planarConvolution K_y G_c) (ENNReal.ofReal p_out) volume
            ≤ eLpNorm K_y (ENNReal.ofReal p_k) volume * eLpNorm G_c (ENNReal.ofReal p_g) volume :=
              hConv_norm
        _ ≤ (ENNReal.ofReal (C_k * a ^ degExp) * ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * (a * y)))) *
              eLpNorm G_c (ENNReal.ofReal p_g) volume := by gcongr
        _ = _ := by ring
    exact (ENNReal.rpow_le_rpow hConv_bound hpout0.le).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ hpout0.le)
  have hLintBound : (∫⁻ x : Cartesian in halfSpace, ‖u x‖ₑ ^ p_out) ≤
      (ENNReal.ofReal (C_k * a ^ degExp) * eLpNorm G_c (ENNReal.ofReal p_g) volume) ^ p_out *
        ENNReal.ofReal (2 / (p_out * a)) := by
    rw [hLintHalf]
    calc
      ∫⁻ y : ℝ in Set.Ioi 0, ∫⁻ x' : Plane, ‖planarConvolution _ G_c x'‖ₑ ^ p_out
          ≤ ∫⁻ y : ℝ in Set.Ioi 0,
              (ENNReal.ofReal (C_k * a ^ degExp) * eLpNorm G_c (ENNReal.ofReal p_g) volume) ^ p_out *
                (ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * (a * y)))) ^ p_out :=
            setLIntegral_mono' measurableSet_Ioi fun y hy => hInnerBound y hy
      _ = (ENNReal.ofReal (C_k * a ^ degExp) * eLpNorm G_c (ENNReal.ofReal p_g) volume) ^ p_out *
            ∫⁻ y : ℝ in Set.Ioi 0, (ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * (a * y)))) ^ p_out :=
            lintegral_const_mul _ ((ENNReal.measurable_ofReal.comp (by fun_prop)).pow_const _)
      _ = _ := by rw [exp_rpow_lintegral_Ioi hpout0 ha]
  have hELp_half : eLpNorm u (ENNReal.ofReal p_out) (volume.restrict halfSpace) =
      (∫⁻ x : Cartesian in halfSpace, ‖u x‖ₑ ^ p_out) ^ (1 / p_out) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hpout0]) (by simp),
      ENNReal.toReal_ofReal hpout0.le]
  have hFinal : eLpNorm u (ENNReal.ofReal p_out) (volume.restrict halfSpace) ≤
      ENNReal.ofReal (C * a ^ (degExp - 1 / p_out)) * eLpNorm G_c (ENNReal.ofReal p_g) volume := by
    rw [hELp_half]
    refine (ENNReal.rpow_le_rpow hLintBound (one_div_nonneg.mpr hpout0.le)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hpout0.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hpout0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hpout0.le)]
    have hPow2 : (2 / (p_out * a)) ^ (1 / p_out) =
        (2 / p_out) ^ (1 / p_out) * a ^ (-1 / p_out) := by
      rw [show 2 / (p_out * a) = (2 / p_out) * a⁻¹ by ring,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_neg_one a,
        ← Real.rpow_mul ha.le]
      congr 2; ring
    rw [hPow2, ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    have hCeq : ENNReal.ofReal (C_k * a ^ degExp) *
          (ENNReal.ofReal ((2 / p_out) ^ (1 / p_out)) * ENNReal.ofReal (a ^ (-1 / p_out))) =
        ENNReal.ofReal (C * a ^ (degExp - 1 / p_out)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg hCk_nn (by positivity))]
      congr 1
      have hAexp : a ^ degExp * a ^ (-1 / p_out) = a ^ (degExp - 1 / p_out) := by
        rw [← Real.rpow_add ha]; congr 1; ring
      calc
        C_k * a ^ degExp * ((2 / p_out) ^ (1 / p_out) * a ^ (-1 / p_out))
            = (C_k * (2 / p_out) ^ (1 / p_out)) * (a ^ degExp * a ^ (-1 / p_out)) := by ring
        _ = C * a ^ (degExp - 1 / p_out) := by rw [hAexp]
    calc
      ENNReal.ofReal (C_k * a ^ degExp) * eLpNorm G_c (ENNReal.ofReal p_g) volume *
          (ENNReal.ofReal ((2 / p_out) ^ (1 / p_out)) * ENNReal.ofReal (a ^ (-1 / p_out)))
          = ENNReal.ofReal (C_k * a ^ degExp) *
              (ENNReal.ofReal ((2 / p_out) ^ (1 / p_out)) * ENNReal.ofReal (a ^ (-1 / p_out))) *
              eLpNorm G_c (ENNReal.ofReal p_g) volume := by ring
      _ = ENNReal.ofReal (C * a ^ (degExp - 1 / p_out)) * eLpNorm G_c (ENNReal.ofReal p_g) volume := by
            rw [hCeq]
  refine ⟨⟨hu_meas, hFinal.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG.eLpNorm_lt_top)⟩,
    hFinal⟩

private lemma measurableSet_halfSpace : MeasurableSet halfSpace :=
  isOpen_halfSpace.measurableSet

private lemma halfSpace_subset_closedHalfSpace : halfSpace ⊆ closedHalfSpace :=
  fun x (hx : 0 < x 2) => le_of_lt hx

private lemma norm_iteratedFDeriv_zero_sub_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (a b : E) :
    ‖iteratedFDeriv ℝ 0 f a - iteratedFDeriv ℝ 0 f b‖ ≤ ‖f a - f b‖ :=
  ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun _ => by
    simp [iteratedFDeriv_zero_apply]

private lemma norm_sub_le_norm_iteratedFDeriv_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (a b : E) :
    ‖f a - f b‖ ≤ ‖iteratedFDeriv ℝ 0 f a - iteratedFDeriv ℝ 0 f b‖ := by
  have hEq : f a - f b = (iteratedFDeriv ℝ 0 f a - iteratedFDeriv ℝ 0 f b) Fin.elim0 := by
    simp [iteratedFDeriv_zero_apply]
  rw [hEq]
  simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] using
    (iteratedFDeriv ℝ 0 f a - iteratedFDeriv ℝ 0 f b).le_opNorm Fin.elim0

private lemma memLp_tsum_of_summable_eLpNorm {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (_hp_top : p ≠ ⊤)
    {μ : Measure α} {f : ℕ → α → F} (hf : ∀ n, MemLp (f n) p μ)
    (hSum : Summable (fun n => ‖(hf n).toLp (f n)‖))
    (hPt : ∀ᵐ x ∂μ, Summable (fun n => f n x)) :
    ∃ (hMem : MemLp (fun x => ∑' n, f n x) p μ),
      Tendsto (fun N => ∑ n ∈ Finset.range N, (hf n).toLp (f n)) atTop (𝓝 (hMem.toLp _)) := by
  let S_lp : ℕ → Lp F p μ := fun n => (hf n).toLp (f n)
  have hSummable_lp : Summable S_lp := hSum.of_norm
  let S : Lp F p μ := ∑' n, S_lp n
  have hTendsto_lp : Tendsto (fun N => ∑ n ∈ Finset.range N, S_lp n) atTop (𝓝 S) :=
    hSummable_lp.hasSum.tendsto_sum_nat
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae (tendstoInMeasure_of_tendsto_Lp hTendsto_lp)
  have hPart_ae : ∀ N : ℕ, (⇑(∑ n ∈ Finset.range N, S_lp n) : α → F) =ᵐ[μ]
      fun x => ∑ n ∈ Finset.range N, f n x := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact Lp.coeFn_zero F p μ
    | succ N ih =>
      simp_rw [Finset.sum_range_succ]
      filter_upwards [Lp.coeFn_add (∑ n ∈ Finset.range N, S_lp n) (S_lp N), ih, (hf N).coeFn_toLp]
        with x hAdd hx1 hx2
      simp only [Pi.add_apply] at hAdd ⊢
      rw [hAdd, hx1, hx2]
  have hEq_ae : (⇑S : α → F) =ᵐ[μ] fun x => ∑' n, f n x := by
    have hAll : ∀ᵐ x ∂μ, ∀ k, (∑ n ∈ Finset.range (φ k), S_lp n) x =
        ∑ n ∈ Finset.range (φ k), f n x :=
      ae_all_iff.mpr fun k => hPart_ae (φ k)
    filter_upwards [hφ_ae, hPt, hAll] with x hxLim hxSum hxPart
    have hL1 : Tendsto (fun k => ∑ n ∈ Finset.range (φ k), f n x) atTop (𝓝 (S x)) :=
      hxLim.congr fun k => hxPart k
    have hL2 : Tendsto (fun k => ∑ n ∈ Finset.range (φ k), f n x) atTop (𝓝 (∑' n, f n x)) :=
      hxSum.hasSum.tendsto_sum_nat.comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique hL1 hL2
  have hMem : MemLp (fun x => ∑' n, f n x) p μ := (Lp.memLp S).ae_eq hEq_ae
  refine ⟨hMem, ?_⟩
  have hSeq : hMem.toLp (fun x => ∑' n, f n x) = S := by
    apply Lp.ext
    exact hMem.coeFn_toLp.trans hEq_ae.symm
  rwa [hSeq]

private lemma memLp_two_of_memLp_conjugateDataExponent_of_bound {E : Type*} [NormedAddCommGroup E]
    {G : Plane → E} {B_G : ℝ} (hBG : 0 ≤ B_G) (hGb : ∀ z' : Plane, ‖G z'‖ ≤ B_G)
    (hG : MemLp G conjugateDataExponent volume) :
    MemLp G (ENNReal.ofReal 2) volume := by
  refine ⟨hG.aestronglyMeasurable, ?_⟩
  have hp2 : (ENNReal.ofReal 2) ≠ 0 := by norm_num
  have hpTop : (ENNReal.ofReal 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp2 hpTop, ENNReal.toReal_ofReal (by norm_num)]
  have hG65_top : ∫⁻ z' : Plane, ‖G z'‖ₑ ^ (6 / 5 : ℝ) < ⊤ := by
    have hLt := hG.eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num)] at hLt
    exact hLt
  have hMono : ∫⁻ z' : Plane, ‖G z'‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (B_G ^ (4 / 5 : ℝ)) * ∫⁻ z' : Plane, ‖G z'‖ₑ ^ (6 / 5 : ℝ) := by
    rw [← lintegral_const_mul'' _ (hG.aestronglyMeasurable.enorm.pow_const _)]
    refine lintegral_mono fun z' => ?_
    have hNonneg : 0 ≤ ‖G z'‖ := norm_nonneg _
    have hReal : ‖G z'‖ ^ (2 : ℝ) ≤ B_G ^ (4 / 5 : ℝ) * ‖G z'‖ ^ (6 / 5 : ℝ) := by
      have hPow : ‖G z'‖ ^ (4 / 5 : ℝ) ≤ B_G ^ (4 / 5 : ℝ) :=
        Real.rpow_le_rpow hNonneg (hGb z') (by norm_num)
      have hAdd : ‖G z'‖ ^ (2 : ℝ) = ‖G z'‖ ^ (4 / 5 : ℝ) * ‖G z'‖ ^ (6 / 5 : ℝ) := by
        rw [← Real.rpow_add' hNonneg (by norm_num)]
        norm_num
      rw [hAdd]
      exact mul_le_mul_of_nonneg_right hPow (Real.rpow_nonneg hNonneg _)
    calc
      ‖G z'‖ₑ ^ (2 : ℝ) = (ENNReal.ofReal ‖G z'‖) ^ (2 : ℝ) := by rw [ofReal_norm]
      _ = ENNReal.ofReal (‖G z'‖ ^ (2 : ℝ)) := ENNReal.ofReal_rpow_of_nonneg hNonneg (by norm_num)
      _ ≤ ENNReal.ofReal (B_G ^ (4 / 5 : ℝ) * ‖G z'‖ ^ (6 / 5 : ℝ)) :=
            ENNReal.ofReal_le_ofReal hReal
      _ = ENNReal.ofReal (B_G ^ (4 / 5 : ℝ)) * ENNReal.ofReal (‖G z'‖ ^ (6 / 5 : ℝ)) :=
            ENNReal.ofReal_mul (Real.rpow_nonneg hBG _)
      _ = ENNReal.ofReal (B_G ^ (4 / 5 : ℝ)) * ‖G z'‖ₑ ^ (6 / 5 : ℝ) := by
            rw [← ENNReal.ofReal_rpow_of_nonneg hNonneg (by norm_num), ofReal_norm]
  exact hMono.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG65_top)

private lemma memLp_comp_clm {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} {μ : Measure α} (Φ : E →L[ℝ] F) {f : α → E} (hf : MemLp f p μ) :
    MemLp (fun x => Φ (f x)) p μ ∧
      eLpNorm (fun x => Φ (f x)) p μ ≤ ENNReal.ofReal ‖Φ‖ * eLpNorm f p μ := by
  have hMeas : AEStronglyMeasurable (fun x => Φ (f x)) μ :=
    Φ.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hLe : eLpNorm (fun x => Φ (f x)) p μ ≤ ENNReal.ofReal ‖Φ‖ * eLpNorm f p μ := by
    calc
      eLpNorm (fun x => Φ (f x)) p μ
          ≤ eLpNorm (fun x => ‖Φ‖ • f x) p μ := by
            refine eLpNorm_mono_ae (Eventually.of_forall fun x => ?_)
            rw [norm_smul, Real.norm_of_nonneg (norm_nonneg Φ)]
            exact Φ.le_opNorm (f x)
      _ = ENNReal.ofReal ‖Φ‖ * eLpNorm f p μ := by
            change eLpNorm (‖Φ‖ • f) p μ = _
            rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg Φ)]
  exact ⟨⟨hMeas, hLe.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)⟩, hLe⟩

private lemma tendsto_lp_comp_clm {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure α} (Φ : E →L[ℝ] F) {fN : ℕ → α → E} {f : α → E}
    (hfN : ∀ N, MemLp (fN N) p μ) (hf : MemLp f p μ)
    (hTend : Tendsto (fun N => (hfN N).toLp (fN N)) atTop (𝓝 (hf.toLp f))) :
    Tendsto (fun N => ((memLp_comp_clm Φ (hfN N)).1).toLp (fun x => Φ (fN N x)))
      atTop (𝓝 (((memLp_comp_clm Φ hf).1).toLp (fun x => Φ (f x)))) := by
  rw [Metric.tendsto_atTop] at hTend ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hTend (ε / (‖Φ‖ + 1)) (div_pos hε (by positivity))
  refine ⟨N₀, fun N hN => ?_⟩
  have hDist : dist ((hfN N).toLp (fN N)) (hf.toLp f) < ε / (‖Φ‖ + 1) := hN₀ N hN
  rw [dist_eq_norm] at hDist ⊢
  have hSubDiff : ((memLp_comp_clm Φ (hfN N)).1).toLp (fun x => Φ (fN N x)) -
      ((memLp_comp_clm Φ hf).1).toLp (fun x => Φ (f x)) =
      ((memLp_comp_clm Φ ((hfN N).sub hf)).1).toLp (fun x => Φ (fN N x - f x)) := by
    apply Lp.ext
    filter_upwards [((memLp_comp_clm Φ (hfN N)).1).coeFn_toLp,
      ((memLp_comp_clm Φ hf).1).coeFn_toLp,
      ((memLp_comp_clm Φ ((hfN N).sub hf)).1).coeFn_toLp,
      Lp.coeFn_sub (((memLp_comp_clm Φ (hfN N)).1).toLp (fun x => Φ (fN N x)))
        (((memLp_comp_clm Φ hf).1).toLp (fun x => Φ (f x)))] with x h1 h2 h3 hSub
    simp only [Pi.sub_apply] at hSub h3 ⊢
    rw [hSub, h1, h2, h3, Φ.map_sub]
  have hSubBase : (hfN N).toLp (fN N) - hf.toLp f = ((hfN N).sub hf).toLp (fN N - f) := by
    apply Lp.ext
    filter_upwards [(hfN N).coeFn_toLp, hf.coeFn_toLp, ((hfN N).sub hf).coeFn_toLp,
      Lp.coeFn_sub ((hfN N).toLp (fN N)) (hf.toLp f)] with x h1 h2 h3 hSub
    simp only [Pi.sub_apply] at hSub h3 ⊢
    rw [hSub, h1, h2, h3]
  rw [hSubDiff, Lp.norm_toLp]
  rw [hSubBase, Lp.norm_toLp] at hDist
  have hELp := (memLp_comp_clm Φ ((hfN N).sub hf)).2
  have hToReal : (eLpNorm (fun x => Φ (fN N x - f x)) p μ).toReal ≤
      ‖Φ‖ * (eLpNorm (fN N - f) p μ).toReal := by
    have hNe : eLpNorm (fN N - f) p μ ≠ ⊤ := ((hfN N).sub hf).eLpNorm_lt_top.ne
    have hMul := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNe) hELp
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg Φ)] at hMul
  calc
    (eLpNorm (fun x => Φ (fN N x - f x)) p μ).toReal
        ≤ ‖Φ‖ * (eLpNorm (fN N - f) p μ).toReal := hToReal
    _ ≤ (‖Φ‖ + 1) * (eLpNorm (fN N - f) p μ).toReal :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ENNReal.toReal_nonneg
    _ < (‖Φ‖ + 1) * (ε / (‖Φ‖ + 1)) := mul_lt_mul_of_pos_left hDist (by positivity)
    _ = ε := by field_simp [show (‖Φ‖ + 1) ≠ 0 by positivity]

private def velComp : Fin 3 → TractionComponent
  | 0 => .tangential 0
  | 1 => .tangential 1
  | 2 => .normal

private lemma velComp_ne_pressure (i : Fin 3) : velComp i ≠ .pressure := by
  fin_cases i <;> simp [velComp]

private lemma finset_sum_toLp {ι α E : Type*} [DecidableEq ι] [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure α}
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i, MemLp (f i) p μ) :
    ∑ i ∈ s, (hf i).toLp (f i) =
      (memLp_finsetSum s fun i _ => hf i).toLp (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply Lp.ext
    filter_upwards [Lp.coeFn_zero E p μ,
      (memLp_finsetSum ∅ fun i _ => hf i).coeFn_toLp] with x h0 hTo
    simp only [Pi.zero_apply] at h0
    simp only [Finset.sum_empty] at hTo
    rw [h0, hTo]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [ih]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add ((hf a).toLp (f a))
        ((memLp_finsetSum s fun i _ => hf i).toLp (fun x => ∑ i ∈ s, f i x)),
      (hf a).coeFn_toLp,
      (memLp_finsetSum s fun i _ => hf i).coeFn_toLp,
      (memLp_finsetSum (insert a s) fun i _ => hf i).coeFn_toLp] with x hAdd h1 h2 h3
    simp only [Pi.add_apply, Finset.sum_insert ha] at hAdd h3 ⊢
    rw [hAdd, h1, h2, h3]

/-- Single-dyadic-block real half-space traction velocity synthesis. -/
noncomputable def halfSpaceTractionVelocityBlock (n : ℤ) (η : ℝ) (g : Plane → Cartesian)
    (x : Cartesian) : Cartesian :=
  WithLp.toLp 2 ![
    ∑ input : Fin 3, (tractionScalarBlock (.tangential 0) input n η 0 0
      (fun w' => ((g w' input : ℝ) : ℂ)) x).re,
    ∑ input : Fin 3, (tractionScalarBlock (.tangential 1) input n η 0 0
      (fun w' => ((g w' input : ℝ) : ℂ)) x).re,
    ∑ input : Fin 3, (tractionScalarBlock .normal input n η 0 0
      (fun w' => ((g w' input : ℝ) : ℂ)) x).re]

/-- Single-dyadic-block real half-space traction pressure synthesis. -/
noncomputable def halfSpaceTractionPressureBlock (n : ℤ) (η : ℝ) (g : Plane → Cartesian)
    (x : Cartesian) : ℝ :=
  ∑ input : Fin 3, (tractionScalarBlock .pressure input n η 0 0
    (fun w' => ((g w' input : ℝ) : ℂ)) x).re

private def coordLiftCLM (i : Fin 3) : ℂ →L[ℝ] Cartesian :=
  Complex.reCLM.smulRight (EuclideanSpace.single i (1 : ℝ))

private lemma halfSpaceTractionVelocity_eq_sum (η : ℝ) (g : Plane → Cartesian) (x : Cartesian) :
    halfSpaceTractionVelocity η g x = ∑ i : Fin 3, ∑ input : Fin 3,
      coordLiftCLM i (halfSpaceTractionScalar (velComp i) input η
        (fun w' => ((g w' input : ℝ) : ℂ)) x) := by
  ext j
  fin_cases j <;> simp [halfSpaceTractionVelocity, coordLiftCLM, velComp, Fin.sum_univ_three]

private lemma halfSpaceTractionVelocityBlock_eq_sum (n : ℤ) (η : ℝ) (g : Plane → Cartesian)
    (x : Cartesian) :
    halfSpaceTractionVelocityBlock n η g x = ∑ i : Fin 3, ∑ input : Fin 3,
      coordLiftCLM i (tractionScalarBlock (velComp i) input n η 0 0
        (fun w' => ((g w' input : ℝ) : ℂ)) x) := by
  ext j
  fin_cases j <;> simp [halfSpaceTractionVelocityBlock, coordLiftCLM, velComp, Fin.sum_univ_three]

private lemma halfSpaceTractionPressure_eq_sum (η : ℝ) (g : Plane → Cartesian) (x : Cartesian) :
    halfSpaceTractionPressure η g x = ∑ input : Fin 3,
      Complex.reCLM (halfSpaceTractionScalar .pressure input η
        (fun w' => ((g w' input : ℝ) : ℂ)) x) := by
  simp [halfSpaceTractionPressure]

private lemma halfSpaceTractionPressureBlock_eq_sum (n : ℤ) (η : ℝ) (g : Plane → Cartesian)
    (x : Cartesian) :
    halfSpaceTractionPressureBlock n η g x = ∑ input : Fin 3,
      Complex.reCLM (tractionScalarBlock .pressure input n η 0 0
        (fun w' => ((g w' input : ℝ) : ℂ)) x) := by
  simp [halfSpaceTractionPressureBlock]

private lemma tractionScalarBlock_fderiv_memLp_of_triple
    {p_k p_g : ℝ} (hpk : 1 ≤ p_k) (hpg : 1 < p_g)
    (hCase : (p_k = 1 ∧ p_g = 2 ∧ (2 : ℝ) = 2) ∨
      (1 < p_k ∧ p_k < 2 ∧ p_g < 2 ∧ p_k⁻¹ + p_g⁻¹ = 1 + (2 : ℝ)⁻¹))
    {η B_G : ℝ} (hη : 0 < η) (hBG : 0 ≤ B_G) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (output : TractionComponent), output ≠ .pressure →
        ∀ (input : Fin 3) (n : ℤ) {G_c : Plane → ℂ},
          AEStronglyMeasurable G_c volume → (∀ w' : Plane, ‖G_c w'‖ ≤ B_G) →
          MemLp G_c (ENNReal.ofReal p_g) volume →
          MemLp (fderiv ℝ (tractionScalarBlock output input n η 0 0 G_c))
              2 (volume.restrict halfSpace) ∧
            eLpNorm (fderiv ℝ (tractionScalarBlock output input n η 0 0 G_c))
                2 (volume.restrict halfSpace) ≤
              ENNReal.ofReal (C * ((2 : ℝ) ^ n) ^ ((2 : ℝ) - 2 / p_k - 1 / 2)) *
                eLpNorm G_c (ENNReal.ofReal p_g) volume := by
  obtain ⟨C₀, hC0_nn, hB0⟩ := tractionBlock_halfSpace_eLpNorm_le_of_triple
    hpk hpg (by norm_num : (1 : ℝ) < 2) hCase 1 hη
  let L2 : ℂ →L[ℝ] (Cartesian →L[ℝ] ℂ) :=
    ContinuousLinearMap.smulRightL ℝ Cartesian ℂ (coordProjCLM 2)
  let Li (i : Fin 2) : ℂ →L[ℝ] (Cartesian →L[ℝ] ℂ) :=
    ContinuousLinearMap.smulRightL ℝ Cartesian ℂ (coordProjCLM i.castSucc)
  let C : ℝ := (‖L2‖ + ∑ i : Fin 2, ‖Li i‖) * C₀
  refine ⟨C, by positivity, fun output hVel input n {G_c} hGm hGb hG => ?_⟩
  have hFdEq : fderiv ℝ (tractionScalarBlock output input n η 0 0 G_c) =
      fun x => L2 (tractionScalarBlock output input n η 1 0 G_c x) +
        ∑ i : Fin 2, Li i (tractionScalarBlock output input n η 0 (bumpCoord 0 i) G_c x) := by
    ext x v
    have hFd := (tractionScalarBlock_hasFDerivAt output input n hη hBG 0 0 hGm hGb x).fderiv
    rw [hFd]
    rfl
  obtain ⟨hM2, hB2⟩ := hB0 output input 1 0 (by simp) n hG
  have hMi := fun i : Fin 2 => hB0 output input 0 (bumpCoord 0 i)
    (by fin_cases i <;> simp [bumpCoord]) n hG
  have hM2' : MemLp (tractionScalarBlock output input n η 1 0 G_c) 2 (volume.restrict halfSpace) := by
    simpa only [ENNReal.ofReal_ofNat] using hM2
  have hMi' (i : Fin 2) : MemLp (tractionScalarBlock output input n η 0 (bumpCoord 0 i) G_c)
      2 (volume.restrict halfSpace) := by
    simpa only [ENNReal.ofReal_ofNat] using (hMi i).1
  have hDeg2 : output.degree 1 0 = 0 := by
    cases output with
    | tangential _ => simp [TractionComponent.degree]
    | normal => simp [TractionComponent.degree]
    | pressure => exact absurd rfl hVel
  have hDegI (i : Fin 2) : output.degree 0 (bumpCoord 0 i) = 0 := by
    cases output with
    | tangential _ => fin_cases i <;> simp [TractionComponent.degree, bumpCoord]
    | normal => fin_cases i <;> simp [TractionComponent.degree, bumpCoord]
    | pressure => exact absurd rfl hVel
  have hT2 := memLp_comp_clm L2 hM2'
  have hTi (i : Fin 2) := memLp_comp_clm (Li i) (hMi' i)
  have hMem : MemLp (fderiv ℝ (tractionScalarBlock output input n η 0 0 G_c))
      2 (volume.restrict halfSpace) := by
    rw [hFdEq]
    exact hT2.1.add (memLp_finsetSum Finset.univ fun i _ => (hTi i).1)
  have h2_le : eLpNorm (fun x => L2 (tractionScalarBlock output input n η 1 0 G_c x))
      2 (volume.restrict halfSpace) ≤
      ENNReal.ofReal (‖L2‖ * C₀ * ((2 : ℝ) ^ n) ^ ((2 : ℝ) - 2 / p_k - 1 / 2)) *
        eLpNorm G_c (ENNReal.ofReal p_g) volume := by
    rw [hDeg2] at hB2
    rw [ENNReal.ofReal_ofNat] at hB2
    calc
      eLpNorm (fun x => L2 (tractionScalarBlock output input n η 1 0 G_c x))
          2 (volume.restrict halfSpace)
          ≤ ENNReal.ofReal ‖L2‖ * eLpNorm (tractionScalarBlock output input n η 1 0 G_c)
              2 (volume.restrict halfSpace) := hT2.2
      _ ≤ ENNReal.ofReal ‖L2‖ * (ENNReal.ofReal (C₀ * ((2 : ℝ) ^ n) ^
              ((2 : ℝ) + ((0 : ℤ) : ℝ) - 2 / p_k - 1 / 2)) *
              eLpNorm G_c (ENNReal.ofReal p_g) volume) := by gcongr
      _ = _ := by
          simp only [Int.cast_zero, add_zero]
          rw [← mul_assoc (ENNReal.ofReal ‖L2‖), ← ENNReal.ofReal_mul (norm_nonneg L2), mul_assoc ‖L2‖ C₀]
  have hi_le (i : Fin 2) : eLpNorm (fun x => Li i (tractionScalarBlock output input n η 0 (bumpCoord 0 i) G_c x))
      2 (volume.restrict halfSpace) ≤
      ENNReal.ofReal (‖Li i‖ * C₀ * ((2 : ℝ) ^ n) ^ ((2 : ℝ) - 2 / p_k - 1 / 2)) *
        eLpNorm G_c (ENNReal.ofReal p_g) volume := by
    have hBi := (hMi i).2
    rw [hDegI i, ENNReal.ofReal_ofNat] at hBi
    calc
      eLpNorm (fun x => Li i (tractionScalarBlock output input n η 0 (bumpCoord 0 i) G_c x))
          2 (volume.restrict halfSpace)
          ≤ ENNReal.ofReal ‖Li i‖ * eLpNorm (tractionScalarBlock output input n η 0 (bumpCoord 0 i) G_c)
              2 (volume.restrict halfSpace) := (hTi i).2
      _ ≤ ENNReal.ofReal ‖Li i‖ * (ENNReal.ofReal (C₀ * ((2 : ℝ) ^ n) ^
              ((2 : ℝ) + ((0 : ℤ) : ℝ) - 2 / p_k - 1 / 2)) *
              eLpNorm G_c (ENNReal.ofReal p_g) volume) := by gcongr
      _ = _ := by
          simp only [Int.cast_zero, add_zero]
          rw [← mul_assoc (ENNReal.ofReal ‖Li i‖), ← ENNReal.ofReal_mul (norm_nonneg (Li i)), mul_assoc (‖Li i‖) C₀]
  have hSumLe : eLpNorm (fun x => ∑ i : Fin 2, Li i (tractionScalarBlock output input n η 0 (bumpCoord 0 i) G_c x))
      2 (volume.restrict halfSpace) ≤
      ENNReal.ofReal ((∑ i : Fin 2, ‖Li i‖) * C₀ * ((2 : ℝ) ^ n) ^ ((2 : ℝ) - 2 / p_k - 1 / 2)) *
        eLpNorm G_c (ENNReal.ofReal p_g) volume := by
    have hTri := eLpNorm_sum_le (s := (Finset.univ : Finset (Fin 2)))
      (fun i _ => (hTi i).1.aestronglyMeasurable) one_le_two
    refine hTri.trans ((Finset.sum_le_sum fun i _ => hi_le i).trans_eq ?_)
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    congr 1; congr 1
    simp_rw [← Finset.sum_mul]
  have hTotLe : eLpNorm (fderiv ℝ (tractionScalarBlock output input n η 0 0 G_c))
      2 (volume.restrict halfSpace) ≤
      ENNReal.ofReal (C * ((2 : ℝ) ^ n) ^ ((2 : ℝ) - 2 / p_k - 1 / 2)) *
        eLpNorm G_c (ENNReal.ofReal p_g) volume := by
    rw [hFdEq]
    refine (eLpNorm_add_le hT2.1.aestronglyMeasurable
      (memLp_finsetSum Finset.univ fun i _ => (hTi i).1).aestronglyMeasurable one_le_two).trans ?_
    refine (add_le_add h2_le hSumLe).trans_eq ?_
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2; dsimp [C]; ring
  exact ⟨hMem, hTotLe⟩

private lemma fderiv_tsum_halfSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (u : ℕ → Cartesian → E) (M : ℕ → ℕ → ℝ)
    (hU : ∀ n, ContDiffOn ℝ 1 (u n) closedHalfSpace)
    (hM : ∀ j ≤ 1, Summable (M j))
    (hm : ∀ j ≤ 1, ∀ n x, x ∈ closedHalfSpace → ‖iteratedFDerivWithin ℝ j (u n) closedHalfSpace x‖ ≤ M j n) :
    ∀ x ∈ halfSpace,
      fderiv ℝ (fun y => ∑' n, u n y) x = ∑' n, fderiv ℝ (u n) x := by
  obtain ⟨_, hJet⟩ := Lemma05WallSeries.contDiffOn_tsum_iteratedFDerivWithin convex_closedHalfSpace
    uniqueDiffOn_closedHalfSpace hU hM hm
  intro x hx
  have hxCl : x ∈ closedHalfSpace := halfSpace_subset_closedHalfSpace hx
  have hNhds : closedHalfSpace ∈ 𝓝 x :=
    Filter.mem_of_superset (isOpen_halfSpace.mem_nhds hx) halfSpace_subset_closedHalfSpace
  have hEq1 := hJet 1 le_rfl hxCl
  dsimp only at hEq1
  let curry1 := continuousMultilinearCurryFin1 ℝ Cartesian E
  have hEqFderiv : ∀ {f : Cartesian → E}, fderiv ℝ f x =
      curry1 (iteratedFDerivWithin ℝ 1 f closedHalfSpace x) := by
    intro f
    ext v
    have h1 : fderivWithin ℝ f closedHalfSpace x v = fderiv ℝ f x v := by
      rw [fderivWithin_of_mem_nhds hNhds]
    rw [← h1]
    dsimp only [curry1]
    rw [continuousMultilinearCurryFin1_apply, iteratedFDerivWithin_one_apply (uniqueDiffOn_closedHalfSpace x hxCl)]
    rfl
  have hSumIter : Summable (fun n => iteratedFDerivWithin ℝ 1 (u n) closedHalfSpace x) :=
    (hM 1 le_rfl).of_norm_bounded (fun n => hm 1 le_rfl n x hxCl)
  have hLinearMap : curry1 (∑' n, iteratedFDerivWithin ℝ 1 (u n) closedHalfSpace x) =
      (curry1.toContinuousLinearEquiv.toContinuousLinearMap)
        (∑' n, iteratedFDerivWithin ℝ 1 (u n) closedHalfSpace x) := rfl
  rw [hEqFderiv, hEq1, hLinearMap, ContinuousLinearMap.map_tsum _ hSumIter]
  refine tsum_congr fun n => ?_
  exact hEqFderiv.symm

private lemma lp_norm_tsum_bound {E : Type*} [NormedAddCommGroup E]
    {S : ℕ → E} {S_lim : E} (hT : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, S n) atTop (𝓝 S_lim))
    {A r : ℝ} (hA : 0 ≤ A) (hr0 : 0 ≤ r) (hr1 : r < 1) (hB : ∀ n : ℕ, ‖S n‖ ≤ A * r ^ n) :
    ‖S_lim‖ ≤ A * (1 - r)⁻¹ := by
  have hLimNorm : Tendsto (fun N : ℕ => ‖∑ n ∈ Finset.range N, S n‖) atTop (𝓝 ‖S_lim‖) := hT.norm
  refine le_of_tendsto hLimNorm (Eventually.of_forall fun N => ?_)
  calc
    ‖∑ n ∈ Finset.range N, S n‖ ≤ ∑ n ∈ Finset.range N, ‖S n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range N, A * r ^ n := Finset.sum_le_sum fun n _ => hB n
    _ ≤ ∑' n : ℕ, A * r ^ n :=
        Summable.sum_le_tsum _ (fun _ _ => mul_nonneg hA (pow_nonneg hr0 _))
          ((summable_geometric_of_lt_one hr0 hr1).mul_left A)
    _ = A * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]

private lemma eLpNorm_two_le_of_conjugate_of_bound {E : Type*} [NormedAddCommGroup E]
    {G : Plane → E} {B_G M_65 : ℝ} (hBG : 0 ≤ B_G) (hM65 : 0 ≤ M_65)
    (hGb : ∀ z' : Plane, ‖G z'‖ ≤ B_G)
    (hG_mem65 : MemLp G conjugateDataExponent volume)
    (hG_lp65 : lpNorm G conjugateDataExponent volume ≤ M_65) :
    (eLpNorm G (ENNReal.ofReal 2) volume).toReal ≤ B_G + M_65 := by
  let M : ℝ := B_G + M_65
  have hM_nn : 0 ≤ M := add_nonneg hBG hM65
  have hConj : conjugateDataExponent = ENNReal.ofReal (6 / 5 : ℝ) := by
    simp [conjugateDataExponent]
  have hp2 : (ENNReal.ofReal (2 : ℝ)) ≠ 0 := by norm_num
  have hp2Top : (ENNReal.ofReal (2 : ℝ)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp65 : conjugateDataExponent ≠ 0 := by rw [hConj]; norm_num
  have hp65Top : conjugateDataExponent ≠ ⊤ := by rw [hConj]; exact ENNReal.ofReal_ne_top
  have hE65_le : eLpNorm G conjugateDataExponent volume ≤ ENNReal.ofReal M := by
    have hNe : eLpNorm G conjugateDataExponent volume ≠ ⊤ := hG_mem65.eLpNorm_lt_top.ne
    have hLpEq : (eLpNorm G conjugateDataExponent volume).toReal = lpNorm G conjugateDataExponent volume := by
      simp [lpNorm, hG_mem65.aestronglyMeasurable]
    rw [← ENNReal.ofReal_toReal hNe, hLpEq]
    exact ENNReal.ofReal_le_ofReal (hG_lp65.trans (le_add_of_nonneg_left hBG))
  have hInt65 : ∫⁻ z' : Plane, ‖G z'‖ₑ ^ (6 / 5 : ℝ) ∂volume ≤ ENNReal.ofReal (M ^ (6 / 5 : ℝ)) := by
    have hEq := eLpNorm_eq_lintegral_rpow_enorm_toReal hp65 hp65Top (f := G) (μ := volume)
    have hToReal : conjugateDataExponent.toReal = 6 / 5 := by
      rw [hConj, ENNReal.toReal_ofReal (by norm_num)]
    rw [hToReal] at hEq
    have hPow := ENNReal.rpow_le_rpow hE65_le (by norm_num : (0 : ℝ) ≤ 6 / 5)
    rw [hEq, ← ENNReal.rpow_mul, show (1 / (6 / 5 : ℝ)) * (6 / 5 : ℝ) = 1 by norm_num,
      ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg hM_nn (by norm_num)] at hPow
    exact hPow
  have hInt2 : ∫⁻ z' : Plane, ‖G z'‖ₑ ^ (2 : ℝ) ∂volume ≤ ENNReal.ofReal (M ^ (2 : ℝ)) := by
    have hPt : ∀ z' : Plane, ‖G z'‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (M ^ (4 / 5 : ℝ)) * ‖G z'‖ₑ ^ (6 / 5 : ℝ) := by
      intro z'
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hM_nn _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ‖G z'‖ ^ (2 : ℝ) = ‖G z'‖ ^ (4 / 5 : ℝ) * ‖G z'‖ ^ (6 / 5 : ℝ) := by
        rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num)]
        norm_num
      rw [h1]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) ((hGb z').trans (le_add_of_nonneg_right hM65)) (by norm_num))
        (Real.rpow_nonneg (norm_nonneg _) _)
    calc
      ∫⁻ z' : Plane, ‖G z'‖ₑ ^ (2 : ℝ) ∂volume
        ≤ ∫⁻ z' : Plane, ENNReal.ofReal (M ^ (4 / 5 : ℝ)) * ‖G z'‖ₑ ^ (6 / 5 : ℝ) ∂volume :=
            lintegral_mono hPt
      _ = ENNReal.ofReal (M ^ (4 / 5 : ℝ)) * ∫⁻ z' : Plane, ‖G z'‖ₑ ^ (6 / 5 : ℝ) ∂volume :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (M ^ (4 / 5 : ℝ)) * ENNReal.ofReal (M ^ (6 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_left hInt65 (by positivity)
      _ = ENNReal.ofReal (M ^ (2 : ℝ)) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hM_nn _),
              ← Real.rpow_add_of_nonneg hM_nn (by norm_num) (by norm_num)]
            norm_num
  have hNorm2 : eLpNorm G (ENNReal.ofReal 2) volume ≤ ENNReal.ofReal M := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp2 hp2Top, ENNReal.toReal_ofReal (by norm_num)]
    calc
      (∫⁻ z' : Plane, ‖G z'‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal (M ^ (2 : ℝ))) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hInt2 (by norm_num)
      _ = ENNReal.ofReal ((M ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hM_nn _) (by norm_num)
      _ = ENNReal.ofReal M := by
            rw [← Real.rpow_mul hM_nn, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm2).trans_eq (ENNReal.toReal_ofReal hM_nn)

private lemma halfSpaceTractionScalar_vel_L6_aux
    (output : TractionComponent) (hVel : output ≠ .pressure)
    {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (input : Fin 3) {B_G H M_65 : ℝ},
      0 ≤ B_G → 0 ≤ H → 0 ≤ M_65 →
      ∀ {G_c : Plane → ℂ}, ContDiff ℝ 0 G_c → (∀ z' : Plane, ‖G_c z'‖ ≤ B_G) →
      (∀ a b : Plane, ‖G_c a - G_c b‖ ≤ H * dist a b ^ β) →
      MemLp G_c conjugateDataExponent volume →
      lpNorm G_c conjugateDataExponent volume ≤ M_65 →
      ∃ _hW6 : MemLp (halfSpaceTractionScalar output input η G_c) 6 (volume.restrict halfSpace),
        eLpNorm (halfSpaceTractionScalar output input η G_c) 6 (volume.restrict halfSpace) ≤
          ENNReal.ofReal (C * (B_G + M_65)) := by
  obtain ⟨C6_hi, hC6hi_nn, h6hi⟩ := tractionBlock_halfSpace_eLpNorm_le_of_triple
    (p_k := 3 / 2) (p_g := 2) (p_out := 6) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) 0 hη
  obtain ⟨C6_lo, hC6lo_nn, h6lo⟩ := tractionBlock_halfSpace_eLpNorm_le_of_triple
    (p_k := 3) (p_g := 6 / 5) (p_out := 6) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) 0 hη
  have hDeg0 : output.degree 0 0 = -1 := by
    cases output with
    | tangential _ => simp [TractionComponent.degree]
    | normal => simp [TractionComponent.degree]
    | pressure => exact absurd rfl hVel
  let rHi : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  let rLo : ℝ := (2 : ℝ) ^ (-(1 / 6 : ℝ))
  have hrHi_nn : 0 ≤ rHi := by positivity
  have hrHi_lt : rHi < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hrLo_nn : 0 ≤ rLo := by positivity
  have hrLo_lt : rLo < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let C_hi_sum : ℝ := C6_hi * (1 - rHi)⁻¹
  let C_lo_sum : ℝ := (C6_lo * (2 : ℝ) ^ (-(1 / 6 : ℝ))) * (1 - rLo)⁻¹
  refine ⟨C_hi_sum + C_lo_sum, by positivity, ?_⟩
  intro input B_G H M_65 hBG hH hM65 G_c hG_cd hG_bd hG_hold hG_mem65 hG_lp65
  let hi : ℕ → Cartesian → ℂ := fun n x => tractionScalarBlock output input (n : ℤ) η 0 0 G_c x
  let lo : ℕ → Cartesian → ℂ := fun n x => tractionScalarBlock output input (-((n : ℤ) + 1)) η 0 0 G_c x
  have hGm : AEStronglyMeasurable G_c volume := hG_cd.continuous.aestronglyMeasurable
  have hG_mem2 : MemLp G_c (ENNReal.ofReal 2) volume :=
    memLp_two_of_memLp_conjugateDataExponent_of_bound hBG hG_bd hG_mem65
  have hG_lp2_le : (eLpNorm G_c (ENNReal.ofReal 2) volume).toReal ≤ B_G + M_65 :=
    eLpNorm_two_le_of_conjugate_of_bound hBG hM65 hG_bd hG_mem65 hG_lp65
  have hG_lp65_le : (eLpNorm G_c conjugateDataExponent volume).toReal ≤ M_65 := by
    simpa [lpNorm, hG_mem65.aestronglyMeasurable] using hG_lp65
  obtain ⟨C_hi, _, hHi⟩ := tractionBlock_high_bound output 0 hη hβ₀ hβ₁
  obtain ⟨C_lo, _, hLo⟩ := tractionBlock_low_bound output 0 hη
  have hTgt : targetOrder output 0 = 1 := by
    cases output with
    | tangential _ => simp [targetOrder]
    | normal => simp [targetOrder]
    | pressure => exact absurd rfl hVel
  have hG_bd0 : ∀ s ≤ 0, ∀ z' : Plane, ‖iteratedFDeriv ℝ s G_c z'‖ ≤ B_G := by
    intro s hs z'; have hs0 : s = 0 := Nat.le_zero.mp hs; subst hs0
    simpa [norm_iteratedFDeriv_zero] using hG_bd z'
  have hG_hold0 : ∀ a b : Plane, ‖iteratedFDeriv ℝ 0 G_c a - iteratedFDeriv ℝ 0 G_c b‖ ≤ H * dist a b ^ β :=
    fun a b => (norm_iteratedFDeriv_zero_sub_le G_c a b).trans (hG_hold a b)
  let qHi : ℝ := (2 : ℝ) ^ (-β)
  let qLow : ℝ := (2 : ℝ) ^ (-(2 / 3 : ℝ))
  have hqHi_lt : qHi < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hβ₀)
  have hqLow_lt : qLow < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hSum_qHi : Summable (fun n : ℕ => (C_hi * H) * qHi ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hqHi_lt).mul_left _
  have hSum_qLow : Summable (fun n : ℕ => (C_lo * M_65) * qLow ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hqLow_lt).mul_left _
  have hHi6_mem (n : ℕ) : MemLp (hi n) 6 (volume.restrict halfSpace) := by
    simpa only [ENNReal.ofReal_ofNat] using (h6hi output input 0 0 (by simp) (n : ℤ) hG_mem2).1
  have hLo6_mem (n : ℕ) : MemLp (lo n) 6 (volume.restrict halfSpace) := by
    simpa only [ENNReal.ofReal_ofNat] using
      (h6lo output input 0 0 (by simp) (-((n : ℤ) + 1)) hG_mem65).1
  have : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
  have hHi6_bd (n : ℕ) : ‖(hHi6_mem n).toLp (hi n)‖ ≤
      (C6_hi * (eLpNorm G_c (ENNReal.ofReal 2) volume).toReal) * rHi ^ n := by
    have hLe := (h6hi output input 0 0 (by simp) (n : ℤ) hG_mem2).2
    rw [hDeg0, ENNReal.ofReal_ofNat] at hLe
    have hExp : (2 : ℝ) + ((-1 : ℤ) : ℝ) - 2 / (3 / 2 : ℝ) - 1 / 6 = -(1 / 2 : ℝ) := by norm_num
    have hPow : ((2 : ℝ) ^ (n : ℤ)) ^ ((2 : ℝ) + ((-1 : ℤ) : ℝ) - 2 / (3 / 2 : ℝ) - 1 / 6) =
        rHi ^ n := by
      dsimp only [rHi]
      rw [hExp, ← Real.rpow_intCast (2 : ℝ) n, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) n,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    rw [hPow] at hLe
    rw [Lp.norm_toLp]
    have hNe : eLpNorm G_c (ENNReal.ofReal 2) volume ≠ ⊤ := hG_mem2.eLpNorm_lt_top.ne
    have hTR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNe) hLe
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hTR
    refine hTR.trans_eq (by ring)
  have hLo6_bd (n : ℕ) : ‖(hLo6_mem n).toLp (lo n)‖ ≤
      (C6_lo * (2 : ℝ) ^ (-(1 / 6 : ℝ)) * (eLpNorm G_c conjugateDataExponent volume).toReal) * rLo ^ n := by
    have hLe := (h6lo output input 0 0 (by simp) (-((n : ℤ) + 1)) hG_mem65).2
    rw [hDeg0, ENNReal.ofReal_ofNat] at hLe
    have hExp : (2 : ℝ) + ((-1 : ℤ) : ℝ) - 2 / (3 : ℝ) - 1 / 6 = (1 / 6 : ℝ) := by norm_num
    have hPow : ((2 : ℝ) ^ (-((n : ℤ) + 1))) ^ ((2 : ℝ) + ((-1 : ℤ) : ℝ) - 2 / (3 : ℝ) - 1 / 6) =
        (2 : ℝ) ^ (-(1 / 6 : ℝ)) * rLo ^ n := by
      dsimp only [rLo]
      rw [hExp, ← Real.rpow_intCast (2 : ℝ) (-((n : ℤ) + 1)), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 6 : ℝ))) n, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    rw [hPow] at hLe
    rw [Lp.norm_toLp]
    have hNe : eLpNorm G_c conjugateDataExponent volume ≠ ⊤ := hG_mem65.eLpNorm_lt_top.ne
    have hTR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNe) hLe
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hTR
    refine hTR.trans_eq (by ring)
  have hHi6_sum : Summable (fun n : ℕ => ‖(hHi6_mem n).toLp (hi n)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hHi6_bd
      ((summable_geometric_of_lt_one hrHi_nn hrHi_lt).mul_left _)
  have hLo6_sum : Summable (fun n : ℕ => ‖(hLo6_mem n).toLp (lo n)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hLo6_bd
      ((summable_geometric_of_lt_one hrLo_nn hrLo_lt).mul_left _)
  have hHi_pt : ∀ᵐ x ∂(volume.restrict halfSpace), Summable (fun n => hi n x) := by
    filter_upwards [ae_restrict_mem measurableSet_halfSpace] with x hx
    refine hSum_qHi.of_norm_bounded fun n => ?_
    have hLe := hHi input hBG hH hG_cd hG_bd0 hG_hold0 0 (Nat.zero_le _) n (halfSpace_subset_closedHalfSpace hx)
    simpa [norm_iteratedFDerivWithin_zero, hTgt] using hLe
  have hLo_pt : ∀ᵐ x ∂(volume.restrict halfSpace), Summable (fun n => lo n x) := by
    filter_upwards [ae_restrict_mem measurableSet_halfSpace] with x hx
    refine hSum_qLow.of_norm_bounded fun n => ?_
    have hLe := hLo input hG_mem65 0 (Nat.zero_le _) n (halfSpace_subset_closedHalfSpace hx)
    have hLe' : ‖lo n x‖ ≤ C_lo * qLow ^ n * lpNorm G_c conjugateDataExponent volume := by
      dsimp only [lo, qLow]
      rw [show -((n : ℤ) + 1) = -1 + -(n : ℤ) by ring]
      simpa [norm_iteratedFDerivWithin_zero] using hLe
    refine hLe'.trans ?_
    calc
      C_lo * qLow ^ n * lpNorm G_c conjugateDataExponent volume ≤ C_lo * qLow ^ n * M_65 :=
        mul_le_mul_of_nonneg_left hG_lp65 (by positivity)
      _ = (C_lo * M_65) * qLow ^ n := by ring
  obtain ⟨hW6_hi, hT6_hi⟩ := memLp_tsum_of_summable_eLpNorm (by norm_num) hHi6_mem hHi6_sum hHi_pt
  obtain ⟨hW6_lo, hT6_lo⟩ := memLp_tsum_of_summable_eLpNorm (by norm_num) hLo6_mem hLo6_sum hLo_pt
  have hW6 : MemLp (halfSpaceTractionScalar output input η G_c) 6 (volume.restrict halfSpace) :=
    (hW6_hi.add hW6_lo).ae_eq (Eventually.of_forall fun _ => rfl)
  refine ⟨hW6, ?_⟩
  have hN_hi : ‖hW6_hi.toLp (fun x => ∑' n, hi n x)‖ ≤ C_hi_sum * (B_G + M_65) := by
    have h1 := lp_norm_tsum_bound hT6_hi (mul_nonneg hC6hi_nn ENNReal.toReal_nonneg) hrHi_nn hrHi_lt hHi6_bd
    refine h1.trans ?_
    calc
      C6_hi * (eLpNorm G_c (ENNReal.ofReal 2) volume).toReal * (1 - rHi)⁻¹
        = C_hi_sum * (eLpNorm G_c (ENNReal.ofReal 2) volume).toReal := by dsimp only [C_hi_sum]; ring
      _ ≤ C_hi_sum * (B_G + M_65) := mul_le_mul_of_nonneg_left hG_lp2_le (by positivity)
  have hN_lo : ‖hW6_lo.toLp (fun x => ∑' n, lo n x)‖ ≤ C_lo_sum * (B_G + M_65) := by
    have h1 := lp_norm_tsum_bound hT6_lo (by positivity) hrLo_nn hrLo_lt hLo6_bd
    refine h1.trans ?_
    calc
      C6_lo * (2 : ℝ) ^ (-(1 / 6 : ℝ)) * (eLpNorm G_c conjugateDataExponent volume).toReal * (1 - rLo)⁻¹
        = C_lo_sum * (eLpNorm G_c conjugateDataExponent volume).toReal := by dsimp only [C_lo_sum]; ring
      _ ≤ C_lo_sum * (B_G + M_65) := mul_le_mul_of_nonneg_left (hG_lp65_le.trans (le_add_of_nonneg_left hBG)) (by positivity)
  have hEq_lp : hW6.toLp (halfSpaceTractionScalar output input η G_c) =
      hW6_hi.toLp (fun x => ∑' n, hi n x) + hW6_lo.toLp (fun x => ∑' n, lo n x) := by
    apply Lp.ext
    filter_upwards [hW6.coeFn_toLp, Lp.coeFn_add (hW6_hi.toLp _) (hW6_lo.toLp _),
      hW6_hi.coeFn_toLp, hW6_lo.coeFn_toLp] with x h0 hAdd h1 h2
    simp only [Pi.add_apply] at hAdd ⊢
    rw [h0, hAdd, h1, h2]
    rfl
  have hN_tot : ‖hW6.toLp (halfSpaceTractionScalar output input η G_c)‖ ≤
      (C_hi_sum + C_lo_sum) * (B_G + M_65) := by
    rw [hEq_lp, add_mul]
    exact (norm_add_le _ _).trans (add_le_add hN_hi hN_lo)
  rw [Lp.norm_toLp] at hN_tot
  have hNe : eLpNorm (halfSpaceTractionScalar output input η G_c) 6 (volume.restrict halfSpace) ≠ ⊤ :=
    hW6.eLpNorm_lt_top.ne
  rw [← ENNReal.ofReal_toReal hNe]
  exact ENNReal.ofReal_le_ofReal hN_tot

private lemma halfSpaceTractionScalar_vel_energy_memLp
    (output : TractionComponent) (hVel : output ≠ .pressure) (input : Fin 3)
    {η β B_G H M_65 : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hBG : 0 ≤ B_G) (hH : 0 ≤ H) (hM65 : 0 ≤ M_65)
    {G_c : Plane → ℂ} (hG_cd : ContDiff ℝ 0 G_c)
    (hG_bd : ∀ z' : Plane, ‖G_c z'‖ ≤ B_G)
    (hG_hold : ∀ a b : Plane, ‖G_c a - G_c b‖ ≤ H * dist a b ^ β)
    (hG_mem65 : MemLp G_c conjugateDataExponent volume)
    (hG_lp65 : lpNorm G_c conjugateDataExponent volume ≤ M_65) :
    ∃ (_hW6 : MemLp (halfSpaceTractionScalar output input η G_c) 6 (volume.restrict halfSpace))
      (hGrad2 : MemLp (fderiv ℝ (halfSpaceTractionScalar output input η G_c)) 2
        (volume.restrict halfSpace))
      (hGradBlock : ∀ n : ℤ, MemLp (fderiv ℝ (tractionScalarBlock output input n η 0 0 G_c))
        2 (volume.restrict halfSpace)),
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          (hGradBlock n).toLp (fderiv ℝ (tractionScalarBlock output input n η 0 0 G_c)))
        atTop (𝓝 (hGrad2.toLp (fderiv ℝ (halfSpaceTractionScalar output input η G_c)))) := by
  let hi : ℕ → Cartesian → ℂ := fun n x => tractionScalarBlock output input (n : ℤ) η 0 0 G_c x
  let lo : ℕ → Cartesian → ℂ := fun n x => tractionScalarBlock output input (-((n : ℤ) + 1)) η 0 0 G_c x
  have hGm : AEStronglyMeasurable G_c volume := hG_cd.continuous.aestronglyMeasurable
  have hG_mem2 : MemLp G_c (ENNReal.ofReal 2) volume :=
    memLp_two_of_memLp_conjugateDataExponent_of_bound hBG hG_bd hG_mem65
  obtain ⟨C_hi, _, hHi⟩ := tractionBlock_high_bound output 0 hη hβ₀ hβ₁
  obtain ⟨C_lo, _, hLo⟩ := tractionBlock_low_bound output 0 hη
  have hTgt : targetOrder output 0 = 1 := by
    cases output with
    | tangential _ => simp [targetOrder]
    | normal => simp [targetOrder]
    | pressure => exact absurd rfl hVel
  have hG_bd0 : ∀ s ≤ 0, ∀ z' : Plane, ‖iteratedFDeriv ℝ s G_c z'‖ ≤ B_G := by
    intro s hs z'; have hs0 : s = 0 := Nat.le_zero.mp hs; subst hs0
    simpa [norm_iteratedFDeriv_zero] using hG_bd z'
  have hG_hold0 : ∀ a b : Plane, ‖iteratedFDeriv ℝ 0 G_c a - iteratedFDeriv ℝ 0 G_c b‖ ≤ H * dist a b ^ β :=
    fun a b => (norm_iteratedFDeriv_zero_sub_le G_c a b).trans (hG_hold a b)
  have hHi_cd : ∀ n : ℕ, ContDiffOn ℝ 1 (hi n) closedHalfSpace := fun n =>
    (contDiff_tractionScalarBlock_of_nat output input (n : ℤ) hη hBG hGm hG_bd 1 0 0).contDiffOn
  have hLo_cd : ∀ n : ℕ, ContDiffOn ℝ 1 (lo n) closedHalfSpace := by
    intro n
    let n_z : ℤ := -((n : ℤ) + 1)
    have ha : (0 : ℝ) < (2 : ℝ) ^ n_z := zpow_pos (by norm_num) _
    let m₂ : Symbol := dilatedEnlargedAnnulusSchwartz ha
    let H_n : Plane → ℂ := dataBlock enlargedAnnulusSchwartz n_z G_c
    have hm2_mem : MemLp (angularInverse (m₂ : Plane → ℂ)) convolutionKernelExponent volume :=
      memLp_angularInverse m₂ convolutionKernelExponent
    have hH_meas : AEStronglyMeasurable H_n volume :=
      (hm2_mem.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ)
        hG_mem65.aestronglyMeasurable).integral_prod_right'
    let B_H : ℝ := lpNorm (angularInverse (m₂ : Plane → ℂ)) convolutionKernelExponent volume *
        lpNorm G_c conjugateDataExponent volume
    have hBH_nn : 0 ≤ B_H := mul_nonneg lpNorm_nonneg lpNorm_nonneg
    have hH_bd : ∀ w' : Plane, ‖H_n w'‖ ≤ B_H := fun w' =>
      (convolution_exists_and_point_bound hm2_mem hG_mem65 w').2
    have hEq : lo n = tractionScalarBlock output input n_z η 0 0 H_n := by
      ext z; exact tractionScalarBlock_eq_dataBlock_env output input n_z hη 0 0 hG_mem65 z
    rw [hEq]
    exact (contDiff_tractionScalarBlock_of_nat output input n_z hη hBH_nn hH_meas hH_bd 1 0 0).contDiffOn
  let qHi : ℝ := (2 : ℝ) ^ (-β)
  let qLow : ℝ := (2 : ℝ) ^ (-(2 / 3 : ℝ))
  have hqHi_lt : qHi < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hβ₀)
  have hqLow_lt : qLow < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hHi_jet : ∀ j ≤ 1, ∀ n x, x ∈ closedHalfSpace →
      ‖iteratedFDerivWithin ℝ j (hi n) closedHalfSpace x‖ ≤ (C_hi * H) * qHi ^ n := by
    intro j hj n x hx
    have hj' : j ≤ targetOrder output 0 := hTgt ▸ hj
    have hj_succ : j ≤ targetOrder output 0 + 1 := hj'.trans (Nat.le_succ _)
    simpa [hj'] using hHi input hBG hH hG_cd hG_bd0 hG_hold0 j hj_succ n hx
  have hLo_jet : ∀ j ≤ 1, ∀ n x, x ∈ closedHalfSpace →
      ‖iteratedFDerivWithin ℝ j (lo n) closedHalfSpace x‖ ≤ (C_lo * M_65) * qLow ^ n := by
    intro j hj n x hx
    have hj' : j ≤ targetOrder output 0 + 1 := (hTgt ▸ hj).trans (Nat.le_succ _)
    refine (hLo input hG_mem65 j hj' n hx).trans ?_
    calc
      C_lo * qLow ^ n * lpNorm G_c conjugateDataExponent volume
          ≤ C_lo * qLow ^ n * M_65 := mul_le_mul_of_nonneg_left hG_lp65 (by positivity)
      _ = (C_lo * M_65) * qLow ^ n := by ring
  have hSum_qHi : Summable (fun n : ℕ => (C_hi * H) * qHi ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hqHi_lt).mul_left _
  have hSum_qLow : Summable (fun n : ℕ => (C_lo * M_65) * qLow ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hqLow_lt).mul_left _
  -- 1. L^6 for halfSpaceTractionScalar
  have hW6 : MemLp (halfSpaceTractionScalar output input η G_c) 6 (volume.restrict halfSpace) :=
    (halfSpaceTractionScalar_vel_L6_aux output hVel hη hβ₀ hβ₁).choose_spec.2
      input hBG hH hM65 hG_cd hG_bd hG_hold hG_mem65 hG_lp65 |>.choose
  -- 2. L^2 for fderiv ℝ (halfSpaceTractionScalar)
  obtain ⟨C2_hi, _, h2hi⟩ := tractionScalarBlock_fderiv_memLp_of_triple
    (p_k := 1) (p_g := 2) (by norm_num) (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩) hη hBG
  obtain ⟨C2_lo, _, h2lo⟩ := tractionScalarBlock_fderiv_memLp_of_triple
    (p_k := 3 / 2) (p_g := 6 / 5) (by norm_num) (by norm_num)
    (Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) hη hBG
  have hFd_mem (n : ℤ) : MemLp (fderiv ℝ (tractionScalarBlock output input n η 0 0 G_c))
      2 (volume.restrict halfSpace) := by
    rcases lt_or_ge n 0 with hn | hn
    · exact (h2lo output hVel input n hGm hG_bd hG_mem65).1
    · exact (h2hi output hVel input n hGm hG_bd hG_mem2).1
  have hHi_grad_mem (n : ℕ) : MemLp (fderiv ℝ (hi n)) 2 (volume.restrict halfSpace) :=
    hFd_mem (n : ℤ)
  have hLo_grad_mem (n : ℕ) : MemLp (fderiv ℝ (lo n)) 2 (volume.restrict halfSpace) :=
    hFd_mem (-((n : ℤ) + 1))
  have hHi_grad_sum : Summable (fun n : ℕ => ‖(hHi_grad_mem n).toLp (fderiv ℝ (hi n))‖) := by
    have hBound (n : ℕ) : ‖(hHi_grad_mem n).toLp (fderiv ℝ (hi n))‖ ≤
        (C2_hi * (eLpNorm G_c (ENNReal.ofReal 2) volume).toReal) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ n := by
      have hLe := (h2hi output hVel input (n : ℤ) hGm hG_bd hG_mem2).2
      have hPow : ((2 : ℝ) ^ (n : ℤ)) ^ ((2 : ℝ) - 2 / (1 : ℝ) - 1 / 2) =
          ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ n := by
        rw [show (2 : ℝ) - 2 / (1 : ℝ) - 1 / 2 = -(1 / 2 : ℝ) by norm_num,
          ← Real.rpow_intCast (2 : ℝ) n, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) n,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
      rw [hPow] at hLe
      rw [Lp.norm_toLp]
      have hNe : eLpNorm G_c (ENNReal.ofReal 2) volume ≠ ⊤ := hG_mem2.eLpNorm_lt_top.ne
      have hTR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNe) hLe
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hTR
      refine hTR.trans_eq (by ring)
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hBound
      ((summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))).mul_left _)
  have hLo_grad_sum : Summable (fun n : ℕ => ‖(hLo_grad_mem n).toLp (fderiv ℝ (lo n))‖) := by
    have hBound (n : ℕ) : ‖(hLo_grad_mem n).toLp (fderiv ℝ (lo n))‖ ≤
        (C2_lo * (2 : ℝ) ^ (-(1 / 6 : ℝ)) * (eLpNorm G_c conjugateDataExponent volume).toReal) *
          ((2 : ℝ) ^ (-(1 / 6 : ℝ))) ^ n := by
      have hLe := (h2lo output hVel input (-((n : ℤ) + 1)) hGm hG_bd hG_mem65).2
      have hPow : ((2 : ℝ) ^ (-((n : ℤ) + 1))) ^ ((2 : ℝ) - 2 / (3 / 2 : ℝ) - 1 / 2) =
          (2 : ℝ) ^ (-(1 / 6 : ℝ)) * ((2 : ℝ) ^ (-(1 / 6 : ℝ))) ^ n := by
        rw [show (2 : ℝ) - 2 / (3 / 2 : ℝ) - 1 / 2 = (1 / 6 : ℝ) by norm_num,
          ← Real.rpow_intCast (2 : ℝ) (-((n : ℤ) + 1)), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 6 : ℝ))) n, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
      rw [hPow] at hLe
      rw [Lp.norm_toLp]
      have hNe : eLpNorm G_c conjugateDataExponent volume ≠ ⊤ := hG_mem65.eLpNorm_lt_top.ne
      have hTR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNe) hLe
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hTR
      refine hTR.trans_eq (by ring)
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hBound
      ((summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))).mul_left _)
  have hFderivEq_ae : (fderiv ℝ (halfSpaceTractionScalar output input η G_c)) =ᵐ[volume.restrict halfSpace]
      fun x => (∑' n, fderiv ℝ (hi n) x) + ∑' n, fderiv ℝ (lo n) x := by
    have hEqHi := fderiv_tsum_halfSpace hi (fun j n => if j ≤ 1 then (C_hi * H) * qHi ^ n else 0)
      hHi_cd (fun j hj => by simpa [hj] using hSum_qHi)
      (fun j hj n x hx => by simpa [hj] using hHi_jet j hj n x hx)
    have hEqLo := fderiv_tsum_halfSpace lo (fun j n => if j ≤ 1 then (C_lo * M_65) * qLow ^ n else 0)
      hLo_cd (fun j hj => by simpa [hj] using hSum_qLow)
      (fun j hj n x hx => by simpa [hj] using hLo_jet j hj n x hx)
    have hCdHi := (Lemma05WallSeries.contDiffOn_tsum_iteratedFDerivWithin convex_closedHalfSpace
      uniqueDiffOn_closedHalfSpace hHi_cd (fun j hj => by simpa [hj] using hSum_qHi)
      (fun j hj n x hx => by simpa [hj] using hHi_jet j hj n x hx)).1
    have hCdLo := (Lemma05WallSeries.contDiffOn_tsum_iteratedFDerivWithin convex_closedHalfSpace
      uniqueDiffOn_closedHalfSpace hLo_cd (fun j hj => by simpa [hj] using hSum_qLow)
      (fun j hj n x hx => by simpa [hj] using hLo_jet j hj n x hx)).1
    filter_upwards [ae_restrict_mem measurableSet_halfSpace] with x hx
    have hNhds : closedHalfSpace ∈ 𝓝 x :=
      Filter.mem_of_superset (isOpen_halfSpace.mem_nhds hx) halfSpace_subset_closedHalfSpace
    have hD1 : DifferentiableAt ℝ (fun y => ∑' n, hi n y) x :=
      (hCdHi.differentiableOn (by norm_num) x (halfSpace_subset_closedHalfSpace hx)).differentiableAt hNhds
    have hD2 : DifferentiableAt ℝ (fun y => ∑' n, lo n y) x :=
      (hCdLo.differentiableOn (by norm_num) x (halfSpace_subset_closedHalfSpace hx)).differentiableAt hNhds
    have hSum : fderiv ℝ (halfSpaceTractionScalar output input η G_c) x =
        fderiv ℝ (fun y => ∑' n, hi n y) x + fderiv ℝ (fun y => ∑' n, lo n y) x := by
      change fderiv ℝ (fun y => (∑' n, hi n y) + ∑' n, lo n y) x = _
      exact fderiv_add hD1 hD2
    rw [hSum, hEqHi x hx, hEqLo x hx]
  have hHi_grad_pt : ∀ᵐ x ∂(volume.restrict halfSpace), Summable (fun n => fderiv ℝ (hi n) x) := by
    filter_upwards [ae_restrict_mem measurableSet_halfSpace] with x hx
    refine hSum_qHi.of_norm_bounded fun n => ?_
    have hNhds : closedHalfSpace ∈ 𝓝 x :=
      Filter.mem_of_superset (isOpen_halfSpace.mem_nhds hx) halfSpace_subset_closedHalfSpace
    have hLe := hHi_jet 1 le_rfl n x (halfSpace_subset_closedHalfSpace hx)
    rw [norm_iteratedFDerivWithin_one, fderivWithin_of_mem_nhds hNhds] at hLe
    · exact hLe
    · exact uniqueDiffOn_closedHalfSpace x (halfSpace_subset_closedHalfSpace hx)
  have hLo_grad_pt : ∀ᵐ x ∂(volume.restrict halfSpace), Summable (fun n => fderiv ℝ (lo n) x) := by
    filter_upwards [ae_restrict_mem measurableSet_halfSpace] with x hx
    refine hSum_qLow.of_norm_bounded fun n => ?_
    have hNhds : closedHalfSpace ∈ 𝓝 x :=
      Filter.mem_of_superset (isOpen_halfSpace.mem_nhds hx) halfSpace_subset_closedHalfSpace
    have hLe := hLo_jet 1 le_rfl n x (halfSpace_subset_closedHalfSpace hx)
    rw [norm_iteratedFDerivWithin_one, fderivWithin_of_mem_nhds hNhds] at hLe
    · exact hLe
    · exact uniqueDiffOn_closedHalfSpace x (halfSpace_subset_closedHalfSpace hx)
  obtain ⟨hG2_hi, hT_hi⟩ := memLp_tsum_of_summable_eLpNorm (by norm_num)
    hHi_grad_mem hHi_grad_sum hHi_grad_pt
  obtain ⟨hG2_lo, hT_lo⟩ := memLp_tsum_of_summable_eLpNorm (by norm_num)
    hLo_grad_mem hLo_grad_sum hLo_grad_pt
  have hGrad2 : MemLp (fderiv ℝ (halfSpaceTractionScalar output input η G_c))
      2 (volume.restrict halfSpace) :=
    (hG2_hi.add hG2_lo).ae_eq hFderivEq_ae.symm
  refine ⟨hW6, hGrad2, hFd_mem, ?_⟩
  have hLimEq : hG2_hi.toLp (fun x => ∑' n, fderiv ℝ (hi n) x) +
      hG2_lo.toLp (fun x => ∑' n, fderiv ℝ (lo n) x) =
      hGrad2.toLp (fderiv ℝ (halfSpaceTractionScalar output input η G_c)) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (hG2_hi.toLp _) (hG2_lo.toLp _), hG2_hi.coeFn_toLp,
      hG2_lo.coeFn_toLp, hGrad2.coeFn_toLp, hFderivEq_ae] with x hAdd h1 h2 h3 hEq
    simp only [Pi.add_apply] at hAdd ⊢
    rw [hAdd, h1, h2, h3, hEq]
  have hSumEq (N : ℕ) :
      ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          (hFd_mem n).toLp (fderiv ℝ (tractionScalarBlock output input n η 0 0 G_c)) =
        (∑ n ∈ Finset.range N, (hHi_grad_mem n).toLp (fderiv ℝ (hi n))) +
          ∑ n ∈ Finset.range N, (hLo_grad_mem n).toLp (fderiv ℝ (lo n)) := by
    have hSplit : Finset.Ico (-(N : ℤ)) (N : ℤ) =
        Finset.Ico (-(N : ℤ)) 0 ∪ Finset.Ico 0 (N : ℤ) :=
      (Finset.Ico_union_Ico_eq_Ico (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg N))
        (Int.natCast_nonneg N)).symm
    have hDisj : Disjoint (Finset.Ico (-(N : ℤ)) 0) (Finset.Ico 0 (N : ℤ)) :=
      Finset.Ico_disjoint_Ico_consecutive _ _ _
    rw [hSplit, Finset.sum_union hDisj, add_comm]
    congr 1
    · refine Finset.sum_nbij' (fun k : ℤ => k.toNat) (fun n : ℕ => (n : ℤ)) ?_ ?_ ?_ ?_ ?_ <;>
        intro a ha
      · simp only [Finset.mem_Ico, Finset.mem_range] at ha ⊢; omega
      · simp only [Finset.mem_Ico, Finset.mem_range] at ha ⊢; omega
      · simp only [Finset.mem_Ico] at ha; omega
      · simp
      · have hEq : (a.toNat : ℤ) = a := by simp only [Finset.mem_Ico] at ha; omega
        apply Lp.ext
        filter_upwards [(hFd_mem a).coeFn_toLp, (hHi_grad_mem a.toNat).coeFn_toLp] with x h1 h2
        rw [h1, h2]; dsimp only [hi]; rw [hEq]
    · refine Finset.sum_nbij' (fun k : ℤ => (-k - 1).toNat) (fun n : ℕ => -((n : ℤ) + 1))
        ?_ ?_ ?_ ?_ ?_ <;> intro a ha
      · simp only [Finset.mem_Ico, Finset.mem_range] at ha ⊢; omega
      · simp only [Finset.mem_Ico, Finset.mem_range] at ha ⊢; omega
      · simp only [Finset.mem_Ico] at ha; omega
      · simp only [Finset.mem_range] at ha ⊢; omega
      · have hEq : -(((-a - 1).toNat : ℤ) + 1) = a := by simp only [Finset.mem_Ico] at ha; omega
        apply Lp.ext
        filter_upwards [(hFd_mem a).coeFn_toLp, (hLo_grad_mem (-a - 1).toNat).coeFn_toLp] with x h1 h2
        rw [h1, h2]; dsimp only [lo]; rw [hEq]
  simp_rw [hSumEq]
  rw [← hLimEq]
  exact hT_hi.add hT_lo

private lemma halfSpaceTractionScalar_pressure_energy_memLp (input : Fin 3)
    {η β B_G H M_65 : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hBG : 0 ≤ B_G) (hH : 0 ≤ H) (_hM65 : 0 ≤ M_65)
    {G_c : Plane → ℂ} (hG_cd : ContDiff ℝ 0 G_c)
    (hG_bd : ∀ z' : Plane, ‖G_c z'‖ ≤ B_G)
    (hG_hold : ∀ a b : Plane, ‖G_c a - G_c b‖ ≤ H * dist a b ^ β)
    (hG_mem65 : MemLp G_c conjugateDataExponent volume)
    (hG_lp65 : lpNorm G_c conjugateDataExponent volume ≤ M_65) :
    ∃ (hP2 : MemLp (halfSpaceTractionScalar .pressure input η G_c) 2 (volume.restrict halfSpace))
      (hPBlock : ∀ n : ℤ, MemLp (tractionScalarBlock .pressure input n η 0 0 G_c)
        2 (volume.restrict halfSpace)),
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          (hPBlock n).toLp (tractionScalarBlock .pressure input n η 0 0 G_c))
        atTop (𝓝 (hP2.toLp (halfSpaceTractionScalar .pressure input η G_c))) := by
  let hi : ℕ → Cartesian → ℂ := fun n x => tractionScalarBlock .pressure input (n : ℤ) η 0 0 G_c x
  let lo : ℕ → Cartesian → ℂ := fun n x => tractionScalarBlock .pressure input (-((n : ℤ) + 1)) η 0 0 G_c x
  have hG_mem2 : MemLp G_c (ENNReal.ofReal 2) volume :=
    memLp_two_of_memLp_conjugateDataExponent_of_bound hBG hG_bd hG_mem65
  obtain ⟨C_hi, _, hHi⟩ := tractionBlock_high_bound .pressure 0 hη hβ₀ hβ₁
  obtain ⟨C_lo, _, hLo⟩ := tractionBlock_low_bound .pressure 0 hη
  have hG_bd0 : ∀ s ≤ 0, ∀ z' : Plane, ‖iteratedFDeriv ℝ s G_c z'‖ ≤ B_G := by
    intro s hs z'; have hs0 : s = 0 := Nat.le_zero.mp hs; subst hs0
    simpa [norm_iteratedFDeriv_zero] using hG_bd z'
  have hG_hold0 : ∀ a b : Plane, ‖iteratedFDeriv ℝ 0 G_c a - iteratedFDeriv ℝ 0 G_c b‖ ≤ H * dist a b ^ β :=
    fun a b => (norm_iteratedFDeriv_zero_sub_le G_c a b).trans (hG_hold a b)
  obtain ⟨C2_hi, _, h2hi⟩ := tractionBlock_halfSpace_eLpNorm_le_of_triple
    (p_k := 1) (p_g := 2) (p_out := 2) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨rfl, rfl, rfl⟩) 0 hη
  obtain ⟨C2_lo, _, h2lo⟩ := tractionBlock_halfSpace_eLpNorm_le_of_triple
    (p_k := 3 / 2) (p_g := 6 / 5) (p_out := 2) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) 0 hη
  have hBlock (n : ℤ) : MemLp (tractionScalarBlock .pressure input n η 0 0 G_c)
      2 (volume.restrict halfSpace) := by
    rcases lt_or_ge n 0 with hn | hn
    · simpa only [ENNReal.ofReal_ofNat] using (h2lo .pressure input 0 0 (by simp) n hG_mem65).1
    · simpa only [ENNReal.ofReal_ofNat] using (h2hi .pressure input 0 0 (by simp) n hG_mem2).1
  have hHi_mem (n : ℕ) := hBlock (n : ℤ)
  have hLo_mem (n : ℕ) := hBlock (-((n : ℤ) + 1))
  have hHi_sum : Summable (fun n : ℕ => ‖(hHi_mem n).toLp (hi n)‖) := by
    have hBound (n : ℕ) : ‖(hHi_mem n).toLp (hi n)‖ ≤
        (C2_hi * (eLpNorm G_c (ENNReal.ofReal 2) volume).toReal) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ n := by
      have hLe := (h2hi .pressure input 0 0 (by simp) (n : ℤ) hG_mem2).2
      have hDeg : TractionComponent.pressure.degree 0 0 = 0 := by simp [TractionComponent.degree]
      rw [hDeg, ENNReal.ofReal_ofNat] at hLe
      have hPow : ((2 : ℝ) ^ (n : ℤ)) ^ ((2 : ℝ) + ((0 : ℤ) : ℝ) - 2 / 1 - 1 / 2) =
          ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ n := by
        rw [show (2 : ℝ) + ((0 : ℤ) : ℝ) - 2 / 1 - 1 / 2 = -(1 / 2 : ℝ) by norm_num [Int.cast_zero],
          ← Real.rpow_intCast (2 : ℝ) n, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) n,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
      rw [hPow] at hLe
      rw [Lp.norm_toLp]
      have hNe : eLpNorm G_c 2 volume ≠ ⊤ := by
        simpa only [ENNReal.ofReal_ofNat] using hG_mem2.eLpNorm_lt_top.ne
      have hTR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNe) hLe
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hTR
      simpa only [ENNReal.ofReal_ofNat] using hTR.trans_eq (by ring)
    exact Summable.of_nonneg_of_le (fun n => norm_nonneg ((hHi_mem n).toLp (hi n))) hBound
      ((summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))).mul_left _)
  have hLo_sum : Summable (fun n : ℕ => ‖(hLo_mem n).toLp (lo n)‖) := by
    have hBound (n : ℕ) : ‖(hLo_mem n).toLp (lo n)‖ ≤
        (C2_lo * (2 : ℝ) ^ (-(1 / 6 : ℝ)) * (eLpNorm G_c conjugateDataExponent volume).toReal) *
          ((2 : ℝ) ^ (-(1 / 6 : ℝ))) ^ n := by
      have hLe := (h2lo .pressure input 0 0 (by simp) (-((n : ℤ) + 1)) hG_mem65).2
      have hDeg : TractionComponent.pressure.degree 0 0 = 0 := by simp [TractionComponent.degree]
      rw [hDeg, ENNReal.ofReal_ofNat] at hLe
      have hPow : ((2 : ℝ) ^ (-((n : ℤ) + 1))) ^ ((2 : ℝ) + ((0 : ℤ) : ℝ) - 2 / (3 / 2 : ℝ) - 1 / 2) =
          (2 : ℝ) ^ (-(1 / 6 : ℝ)) * ((2 : ℝ) ^ (-(1 / 6 : ℝ))) ^ n := by
        rw [show (2 : ℝ) + ((0 : ℤ) : ℝ) - 2 / (3 / 2 : ℝ) - 1 / 2 = (1 / 6 : ℝ) by norm_num [Int.cast_zero],
          ← Real.rpow_intCast (2 : ℝ) (-((n : ℤ) + 1)), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 6 : ℝ))) n, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
      rw [hPow] at hLe
      rw [Lp.norm_toLp]
      have hNe : eLpNorm G_c conjugateDataExponent volume ≠ ⊤ := hG_mem65.eLpNorm_lt_top.ne
      have hTR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNe) hLe
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hTR
      refine hTR.trans_eq (by ring)
    exact Summable.of_nonneg_of_le (fun n => norm_nonneg ((hLo_mem n).toLp (lo n))) hBound
      ((summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))).mul_left _)
  let qHi : ℝ := (2 : ℝ) ^ (-β)
  let qLow : ℝ := (2 : ℝ) ^ (-(2 / 3 : ℝ))
  have hHi_pt : ∀ᵐ x ∂(volume.restrict halfSpace), Summable (fun n => hi n x) := by
    have hSum_qHi : Summable (fun n : ℕ => (C_hi * H) * qHi ^ n) :=
      (summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hβ₀))).mul_left _
    filter_upwards [ae_restrict_mem measurableSet_halfSpace] with x hx
    refine hSum_qHi.of_norm_bounded fun n => ?_
    have hTgt : targetOrder .pressure 0 = 0 := by simp [targetOrder]
    have h0 : 0 ≤ targetOrder .pressure 0 := hTgt ▸ le_rfl
    simpa [norm_iteratedFDerivWithin_zero, h0] using
      hHi input hBG hH hG_cd hG_bd0 hG_hold0 0 (by omega) n (halfSpace_subset_closedHalfSpace hx)
  have hLo_pt : ∀ᵐ x ∂(volume.restrict halfSpace), Summable (fun n => lo n x) := by
    have hSum_qLow : Summable (fun n : ℕ => (C_lo * M_65) * qLow ^ n) :=
      (summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))).mul_left _
    filter_upwards [ae_restrict_mem measurableSet_halfSpace] with x hx
    refine hSum_qLow.of_norm_bounded fun n => ?_
    rw [← norm_iteratedFDerivWithin_zero (𝕜 := ℝ) (s := closedHalfSpace)]
    calc
      ‖iteratedFDerivWithin ℝ 0 (lo n) closedHalfSpace x‖
          ≤ C_lo * qLow ^ n * lpNorm G_c conjugateDataExponent volume :=
        hLo input hG_mem65 0 (Nat.zero_le _) n (halfSpace_subset_closedHalfSpace hx)
      _ ≤ C_lo * qLow ^ n * M_65 := mul_le_mul_of_nonneg_left hG_lp65 (by positivity)
      _ = (C_lo * M_65) * qLow ^ n := by ring
  obtain ⟨hP2_hi, hT_hi⟩ := memLp_tsum_of_summable_eLpNorm (by norm_num) hHi_mem hHi_sum hHi_pt
  obtain ⟨hP2_lo, hT_lo⟩ := memLp_tsum_of_summable_eLpNorm (by norm_num) hLo_mem hLo_sum hLo_pt
  have hP2 : MemLp (halfSpaceTractionScalar .pressure input η G_c) 2 (volume.restrict halfSpace) :=
    (hP2_hi.add hP2_lo).ae_eq (Eventually.of_forall fun _ => rfl)
  refine ⟨hP2, hBlock, ?_⟩
  have hLimEq : hP2_hi.toLp (fun x => ∑' n, hi n x) + hP2_lo.toLp (fun x => ∑' n, lo n x) =
      hP2.toLp (halfSpaceTractionScalar .pressure input η G_c) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (hP2_hi.toLp _) (hP2_lo.toLp _), hP2_hi.coeFn_toLp,
      hP2_lo.coeFn_toLp, hP2.coeFn_toLp] with x hAdd h1 h2 h3
    simp only [Pi.add_apply] at hAdd ⊢
    rw [hAdd, h1, h2, h3]; rfl
  have hSumEq (N : ℕ) :
      ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          (hBlock n).toLp (tractionScalarBlock .pressure input n η 0 0 G_c) =
        (∑ n ∈ Finset.range N, (hHi_mem n).toLp (hi n)) +
          ∑ n ∈ Finset.range N, (hLo_mem n).toLp (lo n) := by
    have hSplit : Finset.Ico (-(N : ℤ)) (N : ℤ) =
        Finset.Ico (-(N : ℤ)) 0 ∪ Finset.Ico 0 (N : ℤ) :=
      (Finset.Ico_union_Ico_eq_Ico (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg N))
        (Int.natCast_nonneg N)).symm
    have hDisj : Disjoint (Finset.Ico (-(N : ℤ)) 0) (Finset.Ico 0 (N : ℤ)) :=
      Finset.Ico_disjoint_Ico_consecutive _ _ _
    rw [hSplit, Finset.sum_union hDisj, add_comm]
    congr 1
    · refine Finset.sum_nbij' (fun k : ℤ => k.toNat) (fun n : ℕ => (n : ℤ)) ?_ ?_ ?_ ?_ ?_ <;>
        intro a ha
      · simp only [Finset.mem_Ico, Finset.mem_range] at ha ⊢; omega
      · simp only [Finset.mem_Ico, Finset.mem_range] at ha ⊢; omega
      · simp only [Finset.mem_Ico] at ha; omega
      · simp
      · have hEq : (a.toNat : ℤ) = a := by simp only [Finset.mem_Ico] at ha; omega
        apply Lp.ext
        filter_upwards [(hBlock a).coeFn_toLp, (hHi_mem a.toNat).coeFn_toLp] with x h1 h2
        rw [h1, h2]; exact congrArg (fun k => tractionScalarBlock .pressure input k η 0 0 G_c x) hEq.symm
    · refine Finset.sum_nbij' (fun k : ℤ => (-k - 1).toNat) (fun n : ℕ => -((n : ℤ) + 1))
        ?_ ?_ ?_ ?_ ?_ <;> intro a ha
      · simp only [Finset.mem_Ico, Finset.mem_range] at ha ⊢; omega
      · simp only [Finset.mem_Ico, Finset.mem_range] at ha ⊢; omega
      · simp only [Finset.mem_Ico] at ha; omega
      · simp only [Finset.mem_range] at ha ⊢; omega
      · have hEq : -(((-a - 1).toNat : ℤ) + 1) = a := by simp only [Finset.mem_Ico] at ha; omega
        apply Lp.ext
        filter_upwards [(hBlock a).coeFn_toLp, (hLo_mem (-a - 1).toNat).coeFn_toLp] with x h1 h2
        rw [h1, h2]; exact congrArg (fun k => tractionScalarBlock .pressure input k η 0 0 G_c x) hEq.symm
  simp_rw [hSumEq]
  rw [← hLimEq]
  exact hT_hi.add hT_lo

private lemma fderiv_coordLift_double_sum
    (f : Fin 3 → Fin 3 → Cartesian → ℂ) (x : Cartesian)
    (hf : ∀ i input : Fin 3, DifferentiableAt ℝ (f i input) x) :
    fderiv ℝ (fun y => ∑ i : Fin 3, ∑ input : Fin 3, coordLiftCLM i (f i input y)) x =
      ∑ i : Fin 3, ∑ input : Fin 3,
        ((ContinuousLinearMap.compL ℝ Cartesian ℂ Cartesian) (coordLiftCLM i))
          (fderiv ℝ (f i input) x) := by
  have hD (i input : Fin 3) : DifferentiableAt ℝ (fun y => coordLiftCLM i (f i input y)) x :=
    (coordLiftCLM i).differentiableAt.comp x (hf i input)
  change fderiv ℝ (fun y => ∑ i ∈ Finset.univ, (fun z => ∑ input ∈ Finset.univ,
    coordLiftCLM i (f i input z)) y) x = _
  rw [fderiv_fun_sum (fun i _ => DifferentiableAt.fun_sum fun input _ => hD i input)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change fderiv ℝ (fun z => ∑ input ∈ Finset.univ, (fun w => coordLiftCLM i (f i input w)) z) x = _
  rw [fderiv_fun_sum (fun input _ => hD i input)]
  refine Finset.sum_congr rfl fun input _ => ?_
  exact ((coordLiftCLM i).hasFDerivAt.comp x (hf i input).hasFDerivAt).fderiv

private lemma clm_tsum_ico_tendsto {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : ℤ → Cartesian → E} {fLim : Cartesian → E}
    (hf : ∀ n, MemLp (f n) 2 (volume.restrict halfSpace))
    (hfLim : MemLp fLim 2 (volume.restrict halfSpace))
    (hTend : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), (hf n).toLp (f n))
      atTop (𝓝 (hfLim.toLp fLim))) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
        ((memLp_comp_clm L (hf n)).1).toLp (fun x => L (f n x)))
      atTop (𝓝 (((memLp_comp_clm L hfLim).1).toLp (fun x => L (fLim x)))) := by
  have hfN (N : ℕ) : MemLp (fun x => ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), f n x)
      2 (volume.restrict halfSpace) :=
    memLp_finsetSum (Finset.Ico (-(N : ℤ)) (N : ℤ)) fun n _ => hf n
  have hBase : Tendsto (fun N : ℕ => (hfN N).toLp (fun x => ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), f n x))
      atTop (𝓝 (hfLim.toLp fLim)) := by
    have hEqSum (N : ℕ) :
        ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), (hf n).toLp (f n) =
          (hfN N).toLp (fun x => ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), f n x) :=
      finset_sum_toLp (Finset.Ico (-(N : ℤ)) (N : ℤ)) hf
    simpa only [hEqSum] using hTend
  have hCompTend := tendsto_lp_comp_clm L hfN hfLim hBase
  have hSumLP (N : ℕ) :
      ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          ((memLp_comp_clm L (hf n)).1).toLp (fun x => L (f n x)) =
        ((memLp_comp_clm L (hfN N)).1).toLp
          (fun x => L (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), f n x)) := by
    rw [finset_sum_toLp (Finset.Ico (-(N : ℤ)) (N : ℤ)) (fun n => (memLp_comp_clm L (hf n)).1)]
    apply Lp.ext
    filter_upwards [(memLp_finsetSum (Finset.Ico (-(N : ℤ)) (N : ℤ))
        fun n _ => (memLp_comp_clm L (hf n)).1).coeFn_toLp,
      ((memLp_comp_clm L (hfN N)).1).coeFn_toLp] with x h1 h2
    rw [h1, h2, map_sum L]
  simpa only [hSumLP] using hCompTend

private lemma double_sum_ico_tendsto {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {fBlock : Fin 3 → Fin 3 → ℤ → Cartesian → F} {fLim : Fin 3 → Fin 3 → Cartesian → F}
    {totBlock : ℤ → Cartesian → F} {totLim : Cartesian → F}
    (hfBlock : ∀ i j n, MemLp (fBlock i j n) 2 (volume.restrict halfSpace))
    (hfLim : ∀ i j, MemLp (fLim i j) 2 (volume.restrict halfSpace))
    (hTerm : ∀ i j, Tendsto (fun N : ℕ => ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
        (hfBlock i j n).toLp (fBlock i j n)) atTop (𝓝 ((hfLim i j).toLp (fLim i j))))
    (hTotBlockMem : ∀ n, MemLp (totBlock n) 2 (volume.restrict halfSpace))
    (hTotLimMem : MemLp totLim 2 (volume.restrict halfSpace))
    (hTotBlockEq : ∀ n x, totBlock n x = ∑ i : Fin 3, ∑ j : Fin 3, fBlock i j n x)
    (hTotLimAe : totLim =ᵐ[volume.restrict halfSpace]
      fun x => ∑ i : Fin 3, ∑ j : Fin 3, fLim i j x) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
        (hTotBlockMem n).toLp (totBlock n)) atTop (𝓝 (hTotLimMem.toLp totLim)) := by
  have hBig := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ =>
    tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun j _ => hTerm i j
  have hLHS (N : ℕ) :
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          (hfBlock i j n).toLp (fBlock i j n) =
        ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), (hTotBlockMem n).toLp (totBlock n) := by
    have hSwap : ∑ i : Fin 3, ∑ j : Fin 3, ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          (hfBlock i j n).toLp (fBlock i j n) =
        ∑ i : Fin 3, ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ∑ j : Fin 3,
          (hfBlock i j n).toLp (fBlock i j n) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hSwap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hIn (i : Fin 3) := finset_sum_toLp (Finset.univ : Finset (Fin 3)) fun j => hfBlock i j n
    simp_rw [hIn]
    have hRow (i : Fin 3) : MemLp (fun x => ∑ j : Fin 3, fBlock i j n x) 2 (volume.restrict halfSpace) :=
      memLp_finsetSum Finset.univ fun j _ => hfBlock i j n
    rw [finset_sum_toLp (Finset.univ : Finset (Fin 3)) hRow]
    apply Lp.ext
    filter_upwards [(memLp_finsetSum Finset.univ fun i _ => hRow i).coeFn_toLp,
      (hTotBlockMem n).coeFn_toLp] with x h1 h2
    rw [h1, h2, hTotBlockEq n x]
  have hRHS :
      ∑ i : Fin 3, ∑ j : Fin 3, (hfLim i j).toLp (fLim i j) = hTotLimMem.toLp totLim := by
    have hIn (i : Fin 3) := finset_sum_toLp (Finset.univ : Finset (Fin 3)) fun j => hfLim i j
    simp_rw [hIn]
    have hRow (i : Fin 3) : MemLp (fun x => ∑ j : Fin 3, fLim i j x) 2 (volume.restrict halfSpace) :=
      memLp_finsetSum Finset.univ fun j _ => hfLim i j
    rw [finset_sum_toLp (Finset.univ : Finset (Fin 3)) hRow]
    apply Lp.ext
    filter_upwards [(memLp_finsetSum Finset.univ fun i _ => hRow i).coeFn_toLp,
      hTotLimMem.coeFn_toLp, hTotLimAe] with x h1 h2 hAe
    rw [h1, h2, hAe]
  simpa only [hLHS, hRHS] using hBig

private lemma halfSpaceTraction_grad_tendsto
    {η : ℝ} {g : Plane → Cartesian}
    (hW_grad : ∀ i input : Fin 3,
      MemLp (fderiv ℝ (halfSpaceTractionScalar (velComp i) input η
        (fun w' => ((g w' input : ℝ) : ℂ)))) 2 (volume.restrict halfSpace))
    (hBlock : ∀ i input : Fin 3, ∀ n : ℤ,
      MemLp (fderiv ℝ (tractionScalarBlock (velComp i) input n η 0 0
        (fun w' => ((g w' input : ℝ) : ℂ)))) 2 (volume.restrict halfSpace))
    (hTend : ∀ i input : Fin 3,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          (hBlock i input n).toLp (fderiv ℝ (tractionScalarBlock (velComp i) input n η 0 0
            (fun w' => ((g w' input : ℝ) : ℂ)))))
        atTop (𝓝 ((hW_grad i input).toLp (fderiv ℝ (halfSpaceTractionScalar (velComp i) input η
          (fun w' => ((g w' input : ℝ) : ℂ)))))))
    (hGrad2 : MemLp (fderiv ℝ (halfSpaceTractionVelocity η g)) 2 (volume.restrict halfSpace))
    (hGradBlock : ∀ n : ℤ, MemLp (fderiv ℝ (halfSpaceTractionVelocityBlock n η g))
      2 (volume.restrict halfSpace))
    (hFderivW_ae : fderiv ℝ (halfSpaceTractionVelocity η g) =ᵐ[volume.restrict halfSpace]
      fun x => ∑ i : Fin 3, ∑ input : Fin 3,
        ((ContinuousLinearMap.compL ℝ Cartesian ℂ Cartesian) (coordLiftCLM i))
          (fderiv ℝ (halfSpaceTractionScalar (velComp i) input η
            (fun w' => ((g w' input : ℝ) : ℂ))) x))
    (hFderivBlock : ∀ n : ℤ, fderiv ℝ (halfSpaceTractionVelocityBlock n η g) =
      fun x => ∑ i : Fin 3, ∑ input : Fin 3,
        ((ContinuousLinearMap.compL ℝ Cartesian ℂ Cartesian) (coordLiftCLM i))
          (fderiv ℝ (tractionScalarBlock (velComp i) input n η 0 0
            (fun w' => ((g w' input : ℝ) : ℂ))) x)) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
        (hGradBlock n).toLp (fderiv ℝ (halfSpaceTractionVelocityBlock n η g)))
      atTop (𝓝 (hGrad2.toLp (fderiv ℝ (halfSpaceTractionVelocity η g)))) :=
  double_sum_ico_tendsto
    (fun i input n => (memLp_comp_clm ((ContinuousLinearMap.compL ℝ Cartesian ℂ Cartesian) (coordLiftCLM i))
      (hBlock i input n)).1)
    (fun i input => (memLp_comp_clm ((ContinuousLinearMap.compL ℝ Cartesian ℂ Cartesian) (coordLiftCLM i))
      (hW_grad i input)).1)
    (fun i input => clm_tsum_ico_tendsto
      ((ContinuousLinearMap.compL ℝ Cartesian ℂ Cartesian) (coordLiftCLM i))
      (hBlock i input) (hW_grad i input) (hTend i input))
    hGradBlock hGrad2 (fun n x => congrFun (hFderivBlock n) x) hFderivW_ae

private lemma halfSpaceTraction_pressure_tendsto
    {η : ℝ} {g : Plane → Cartesian}
    (hPres : ∀ input : Fin 3,
      MemLp (halfSpaceTractionScalar .pressure input η
        (fun w' => ((g w' input : ℝ) : ℂ))) 2 (volume.restrict halfSpace))
    (hBlock : ∀ input : Fin 3, ∀ n : ℤ,
      MemLp (tractionScalarBlock .pressure input n η 0 0
        (fun w' => ((g w' input : ℝ) : ℂ))) 2 (volume.restrict halfSpace))
    (hTend : ∀ input : Fin 3,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          (hBlock input n).toLp (tractionScalarBlock .pressure input n η 0 0
            (fun w' => ((g w' input : ℝ) : ℂ))))
        atTop (𝓝 ((hPres input).toLp (halfSpaceTractionScalar .pressure input η
          (fun w' => ((g w' input : ℝ) : ℂ))))))
    (hQ2 : MemLp (halfSpaceTractionPressure η g) 2 (volume.restrict halfSpace))
    (hQBlock : ∀ n : ℤ, MemLp (halfSpaceTractionPressureBlock n η g)
      2 (volume.restrict halfSpace)) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
        (hQBlock n).toLp (halfSpaceTractionPressureBlock n η g))
      atTop (𝓝 (hQ2.toLp (halfSpaceTractionPressure η g))) := by
  let qTermBlock (input : Fin 3) (n : ℤ) :=
    (memLp_comp_clm Complex.reCLM (hBlock input n)).1
  let qTermLim (input : Fin 3) :=
    (memLp_comp_clm Complex.reCLM (hPres input)).1
  have hTermTend (input : Fin 3) :=
    clm_tsum_ico_tendsto Complex.reCLM (hBlock input) (hPres input) (hTend input)
  have hBigTend := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun input _ =>
    hTermTend input
  have hLHS_eq (N : ℕ) :
      ∑ input : Fin 3, ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          (qTermBlock input n).toLp (fun x => Complex.reCLM (tractionScalarBlock .pressure
            input n η 0 0 (fun w' => ((g w' input : ℝ) : ℂ)) x)) =
        ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          (hQBlock n).toLp (halfSpaceTractionPressureBlock n η g) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [finset_sum_toLp (Finset.univ : Finset (Fin 3)) fun input => qTermBlock input n]
    apply Lp.ext
    filter_upwards [(memLp_finsetSum (Finset.univ : Finset (Fin 3)) fun input _ =>
        qTermBlock input n).coeFn_toLp,
      (hQBlock n).coeFn_toLp] with x h1 h2
    rw [h1, h2, halfSpaceTractionPressureBlock_eq_sum]
  have hRHS_eq :
      ∑ input : Fin 3, (qTermLim input).toLp (fun x => Complex.reCLM
          (halfSpaceTractionScalar .pressure input η
            (fun w' => ((g w' input : ℝ) : ℂ)) x)) =
        hQ2.toLp (halfSpaceTractionPressure η g) := by
    rw [finset_sum_toLp (Finset.univ : Finset (Fin 3)) qTermLim]
    apply Lp.ext
    filter_upwards [(memLp_finsetSum (Finset.univ : Finset (Fin 3)) fun input _ =>
        qTermLim input).coeFn_toLp,
      hQ2.coeFn_toLp] with x h1 h2
    rw [h1, h2, halfSpaceTractionPressure_eq_sum]
  simpa only [hLHS_eq, hRHS_eq] using hBigTend

private lemma halfSpaceTractionScalar_diffAt_vel
    (i input : Fin 3) {η β B_G H M_65 : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hBG : 0 ≤ B_G) (hH : 0 ≤ H) (hM65 : 0 ≤ M_65)
    {G_c : Plane → ℂ} (hCd : ContDiff ℝ 0 G_c)
    (hBd : ∀ s ≤ 0, ∀ z' : Plane, ‖iteratedFDeriv ℝ s G_c z'‖ ≤ B_G)
    (hHold : ∀ a b : Plane, ‖iteratedFDeriv ℝ 0 G_c a - iteratedFDeriv ℝ 0 G_c b‖ ≤ H * dist a b ^ β)
    (hMem65 : MemLp G_c conjugateDataExponent volume)
    (hLp65 : lpNorm G_c conjugateDataExponent volume ≤ M_65)
    {x : Cartesian} (hx : x ∈ halfSpace) :
    DifferentiableAt ℝ (halfSpaceTractionScalar (velComp i) input η G_c) x := by
  have hS := halfSpaceTractionScalar_schauder (velComp i) 0 hη hβ₀ hβ₁
  have hRes := (hS.choose_spec.2 input hBG hH hM65 hCd hBd hHold hMem65 hLp65).1
  have hNhds : closedHalfSpace ∈ 𝓝 x :=
    Filter.mem_of_superset (isOpen_halfSpace.mem_nhds hx) halfSpace_subset_closedHalfSpace
  have hTgt : targetOrder (velComp i) 0 = 1 := by fin_cases i <;> simp [velComp, targetOrder]
  rw [hTgt] at hRes
  exact (hRes.differentiableOn (by norm_num) x (halfSpace_subset_closedHalfSpace hx)).differentiableAt hNhds

/-- Energy `MemLp` (`w ∈ L^6(H_+)`, `∇w ∈ L^2(H_+)`, `q ∈ L^2(H_+)`) and `L^2` dyadic-sum convergence
for the half-space traction solution `(w, q)`. -/
theorem halfSpaceTraction_energy_memLp {η β B_G H M_65 : ℝ}
    (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) (hBG : 0 ≤ B_G) (hH : 0 ≤ H) (hM65 : 0 ≤ M_65)
    {g : Plane → Cartesian} (hg_cd : ContDiff ℝ 0 g)
    (hg_bd : ∀ z' : Plane, ‖g z'‖ ≤ B_G)
    (hg_hold : ∀ a b : Plane, ‖g a - g b‖ ≤ H * dist a b ^ β)
    (hg_mem65 : MemLp g conjugateDataExponent volume)
    (hg_lp65 : lpNorm g conjugateDataExponent volume ≤ M_65) :
    ∃ (_hW6 : MemLp (halfSpaceTractionVelocity η g) 6 (volume.restrict halfSpace))
      (hGrad2 : MemLp (fderiv ℝ (halfSpaceTractionVelocity η g)) 2 (volume.restrict halfSpace))
      (hQ2 : MemLp (halfSpaceTractionPressure η g) 2 (volume.restrict halfSpace))
      (hGradBlock : ∀ n : ℤ, MemLp (fderiv ℝ (halfSpaceTractionVelocityBlock n η g))
        2 (volume.restrict halfSpace))
      (hQBlock : ∀ n : ℤ, MemLp (halfSpaceTractionPressureBlock n η g)
        2 (volume.restrict halfSpace)),
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          (hGradBlock n).toLp (fderiv ℝ (halfSpaceTractionVelocityBlock n η g)))
        atTop (𝓝 (hGrad2.toLp (fderiv ℝ (halfSpaceTractionVelocity η g)))) ∧
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          (hQBlock n).toLp (halfSpaceTractionPressureBlock n η g))
        atTop (𝓝 (hQ2.toLp (halfSpaceTractionPressure η g))) := by
  have hComp (input : Fin 3) := real_coord_schauder_prop hBG hg_cd
    (fun s hs z' => by have : s = 0 := Nat.le_zero.mp hs; subst this; simpa [norm_iteratedFDeriv_zero] using hg_bd z')
    (fun a b => (norm_iteratedFDeriv_zero_sub_le g a b).trans (hg_hold a b))
    hg_mem65 hg_lp65 input
  have hVelComp (i input : Fin 3) :=
    halfSpaceTractionScalar_vel_energy_memLp (velComp i) (velComp_ne_pressure i) input hη hβ₀ hβ₁
      hBG hH hM65 (hComp input).1 (fun z' => by simpa [norm_iteratedFDeriv_zero] using (hComp input).2.1 0 le_rfl z')
      (fun a b => (norm_sub_le_norm_iteratedFDeriv_zero _ a b).trans ((hComp input).2.2.1 a b))
      (hComp input).2.2.2.1 (hComp input).2.2.2.2
  have hPresComp (input : Fin 3) :=
    halfSpaceTractionScalar_pressure_energy_memLp input hη hβ₀ hβ₁ hBG hH hM65
      (hComp input).1 (fun z' => by simpa [norm_iteratedFDeriv_zero] using (hComp input).2.1 0 le_rfl z')
      (fun a b => (norm_sub_le_norm_iteratedFDeriv_zero _ a b).trans ((hComp input).2.2.1 a b))
      (hComp input).2.2.2.1 (hComp input).2.2.2.2
  have hW6 : MemLp (halfSpaceTractionVelocity η g) 6 (volume.restrict halfSpace) := by
    have hEq : halfSpaceTractionVelocity η g = fun x => ∑ i : Fin 3, ∑ input : Fin 3,
        coordLiftCLM i (halfSpaceTractionScalar (velComp i) input η
          (fun w' => ((g w' input : ℝ) : ℂ)) x) :=
      funext (halfSpaceTractionVelocity_eq_sum η g)
    rw [hEq]
    exact memLp_finsetSum Finset.univ fun i _ =>
      memLp_finsetSum Finset.univ fun input _ =>
        (memLp_comp_clm (coordLiftCLM i) (hVelComp i input).choose).1
  let compL (i : Fin 3) : (Cartesian →L[ℝ] ℂ) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
    (ContinuousLinearMap.compL ℝ Cartesian ℂ Cartesian) (coordLiftCLM i)
  have hDiffAll (i input : Fin 3) : ∀ x ∈ halfSpace, DifferentiableAt ℝ
      (halfSpaceTractionScalar (velComp i) input η (fun w' => ((g w' input : ℝ) : ℂ))) x :=
    fun x hx => halfSpaceTractionScalar_diffAt_vel i input hη hβ₀ hβ₁ hBG hH hM65 (hComp input).1
      (hComp input).2.1 (hComp input).2.2.1 (hComp input).2.2.2.1 (hComp input).2.2.2.2 hx
  have hDiffBlock (i input : Fin 3) (n : ℤ) (x : Cartesian) : DifferentiableAt ℝ
      (tractionScalarBlock (velComp i) input n η 0 0 (fun w' => ((g w' input : ℝ) : ℂ))) x := by
    have hGm : AEStronglyMeasurable (fun w' => ((g w' input : ℝ) : ℂ)) volume :=
      (hComp input).1.continuous.aestronglyMeasurable
    have hGb : ∀ w' : Plane, ‖((g w' input : ℝ) : ℂ)‖ ≤ B_G := fun w' => by
      simpa [norm_iteratedFDeriv_zero] using (hComp input).2.1 0 le_rfl w'
    exact (tractionScalarBlock_hasFDerivAt (velComp i) input n hη hBG 0 0 hGm hGb x).differentiableAt
  have hFderivW_ae : fderiv ℝ (halfSpaceTractionVelocity η g) =ᵐ[volume.restrict halfSpace]
      fun x => ∑ i : Fin 3, ∑ input : Fin 3,
        compL i (fderiv ℝ (halfSpaceTractionScalar (velComp i) input η
          (fun w' => ((g w' input : ℝ) : ℂ))) x) := by
    filter_upwards [ae_restrict_mem measurableSet_halfSpace] with x hx
    have hEq : halfSpaceTractionVelocity η g = fun y => ∑ i : Fin 3, ∑ input : Fin 3,
        coordLiftCLM i (halfSpaceTractionScalar (velComp i) input η
          (fun w' => ((g w' input : ℝ) : ℂ)) y) :=
      funext (halfSpaceTractionVelocity_eq_sum η g)
    rw [hEq]
    exact fderiv_coordLift_double_sum
      (fun i input y => halfSpaceTractionScalar (velComp i) input η
        (fun w' => ((g w' input : ℝ) : ℂ)) y)
      x (fun i input => hDiffAll i input x hx)
  have hFderivBlock (n : ℤ) : fderiv ℝ (halfSpaceTractionVelocityBlock n η g) =
      fun x => ∑ i : Fin 3, ∑ input : Fin 3,
        compL i (fderiv ℝ (tractionScalarBlock (velComp i) input n η 0 0
          (fun w' => ((g w' input : ℝ) : ℂ))) x) := by
    funext x
    have hEq : halfSpaceTractionVelocityBlock n η g = fun y => ∑ i : Fin 3, ∑ input : Fin 3,
        coordLiftCLM i (tractionScalarBlock (velComp i) input n η 0 0
          (fun w' => ((g w' input : ℝ) : ℂ)) y) :=
      funext (halfSpaceTractionVelocityBlock_eq_sum n η g)
    rw [hEq]
    exact fderiv_coordLift_double_sum
      (fun i input y => tractionScalarBlock (velComp i) input n η 0 0
        (fun w' => ((g w' input : ℝ) : ℂ)) y)
      x (fun i input => hDiffBlock i input n x)
  have hGrad2 : MemLp (fderiv ℝ (halfSpaceTractionVelocity η g)) 2
      (volume.restrict halfSpace) :=
    (memLp_finsetSum Finset.univ fun i _ =>
      memLp_finsetSum Finset.univ fun input _ =>
        (memLp_comp_clm (compL i) (hVelComp i input).choose_spec.choose).1).ae_eq hFderivW_ae.symm
  have hGradBlock (n : ℤ) : MemLp (fderiv ℝ (halfSpaceTractionVelocityBlock n η g))
      2 (volume.restrict halfSpace) :=
    (memLp_finsetSum Finset.univ fun i _ =>
      memLp_finsetSum Finset.univ fun input _ =>
        (memLp_comp_clm (compL i) ((hVelComp i input).choose_spec.choose_spec.choose n)).1).ae_eq
      (Eventually.of_forall fun x => (congrFun (hFderivBlock n) x).symm)
  have hQ2 : MemLp (halfSpaceTractionPressure η g) 2 (volume.restrict halfSpace) := by
    have hEq : halfSpaceTractionPressure η g = fun x => ∑ input : Fin 3,
        Complex.reCLM (halfSpaceTractionScalar .pressure input η
          (fun w' => ((g w' input : ℝ) : ℂ)) x) :=
      funext (halfSpaceTractionPressure_eq_sum η g)
    rw [hEq]
    exact memLp_finsetSum Finset.univ fun input _ =>
      (memLp_comp_clm Complex.reCLM (hPresComp input).choose).1
  have hQBlock (n : ℤ) : MemLp (halfSpaceTractionPressureBlock n η g)
      2 (volume.restrict halfSpace) := by
    have hEq : halfSpaceTractionPressureBlock n η g = fun x => ∑ input : Fin 3,
        Complex.reCLM (tractionScalarBlock .pressure input n η 0 0
          (fun w' => ((g w' input : ℝ) : ℂ)) x) :=
      funext (halfSpaceTractionPressureBlock_eq_sum n η g)
    rw [hEq]
    exact memLp_finsetSum Finset.univ fun input _ =>
      (memLp_comp_clm Complex.reCLM ((hPresComp input).choose_spec.choose n)).1
  refine ⟨hW6, hGrad2, hQ2, hGradBlock, hQBlock, ?_, ?_⟩
  · exact halfSpaceTraction_grad_tendsto
      (fun i input => (hVelComp i input).choose_spec.choose)
      (fun i input n => (hVelComp i input).choose_spec.choose_spec.choose n)
      (fun i input => (hVelComp i input).choose_spec.choose_spec.choose_spec)
      hGrad2 hGradBlock hFderivW_ae hFderivBlock
  · exact halfSpaceTraction_pressure_tendsto
      (fun input => (hPresComp input).choose)
      (fun input n => (hPresComp input).choose_spec.choose n)
      (fun input => (hPresComp input).choose_spec.choose_spec)
      hQ2 hQBlock

private lemma eLpNorm_comp_clm_le {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (f : α → E) (p : ℝ≥0∞) :
    eLpNorm (fun x => L (f x)) p μ ≤ ENNReal.ofReal ‖L‖ * eLpNorm f p μ := by
  have hLe := eLpNorm_mono_enorm (p := p) (μ := μ)
    (f := fun x => L (f x)) (g := ‖L‖ • f) fun x => by
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      change ‖L (f x)‖ ≤ ‖‖L‖ • f x‖
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
      exact L.le_opNorm _
  have hSmul : eLpNorm (‖L‖ • f) p μ = ENNReal.ofReal ‖L‖ * eLpNorm f p μ := by
    rw [eLpNorm_const_smul]
    simp [Real.enorm_of_nonneg (norm_nonneg _)]
  exact hLe.trans_eq hSmul

private lemma eLpNorm_add3_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f0 f1 f2 : α → E} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h0 : AEStronglyMeasurable f0 μ) (h1 : AEStronglyMeasurable f1 μ) (h2 : AEStronglyMeasurable f2 μ) :
    eLpNorm (fun x => f0 x + f1 x + f2 x) p μ ≤
      eLpNorm f0 p μ + eLpNorm f1 p μ + eLpNorm f2 p μ := by
  have h12 : eLpNorm (fun x => f0 x + f1 x) p μ ≤ eLpNorm f0 p μ + eLpNorm f1 p μ :=
    eLpNorm_add_le h0 h1 hp
  have h123 : eLpNorm (fun x => (f0 x + f1 x) + f2 x) p μ ≤
      eLpNorm (fun x => f0 x + f1 x) p μ + eLpNorm f2 p μ :=
    eLpNorm_add_le (h0.add h1) h2 hp
  exact h123.trans (add_le_add h12 le_rfl)

private lemma halfSpaceTraction_vel_coord_eLpNorm6_le (i : Fin 3)
    {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {B_G H M_65 : ℝ}, 0 ≤ B_G → 0 ≤ H → 0 ≤ M_65 →
      ∀ {g : Plane → Cartesian}, ContDiff ℝ 0 g →
      (∀ z' : Plane, ‖g z'‖ ≤ B_G) →
      (∀ a b : Plane, ‖g a - g b‖ ≤ H * dist a b ^ β) →
      MemLp g conjugateDataExponent volume →
      lpNorm g conjugateDataExponent volume ≤ M_65 →
      MemLp (fun y => ∑ input : Fin 3, coordLiftCLM i (halfSpaceTractionScalar (velComp i) input η
          (fun w' => ((g w' input : ℝ) : ℂ)) y)) 6 (volume.restrict halfSpace) ∧
        eLpNorm (fun y => ∑ input : Fin 3, coordLiftCLM i (halfSpaceTractionScalar (velComp i) input η
          (fun w' => ((g w' input : ℝ) : ℂ)) y)) 6 (volume.restrict halfSpace) ≤
          ENNReal.ofReal (C * (B_G + M_65)) := by
  obtain ⟨Ccomp, hCcomp_nn, hAux⟩ :=
    halfSpaceTractionScalar_vel_L6_aux (velComp i) (velComp_ne_pressure i) hη hβ₀ hβ₁
  refine ⟨3 * ‖coordLiftCLM i‖ * Ccomp, by positivity, ?_⟩
  intro B_G H M_65 hBG hH hM65 g hg_cd hg_bd hg_hold hg_mem65 hg_lp65
  have hComp (input : Fin 3) := real_coord_schauder_prop hBG hg_cd
    (fun s hs z' => by have : s = 0 := Nat.le_zero.mp hs; subst this; simpa [norm_iteratedFDeriv_zero] using hg_bd z')
    (fun a b => (norm_iteratedFDeriv_zero_sub_le g a b).trans (hg_hold a b))
    hg_mem65 hg_lp65 input
  have hSc (input : Fin 3) := hAux input hBG hH hM65 (hComp input).1
    (fun z' => by simpa [norm_iteratedFDeriv_zero] using (hComp input).2.1 0 le_rfl z')
    (fun a b => (norm_sub_le_norm_iteratedFDeriv_zero _ a b).trans ((hComp input).2.2.1 a b))
    (hComp input).2.2.2.1 (hComp input).2.2.2.2
  let fScalar (input : Fin 3) : Cartesian → ℂ :=
    halfSpaceTractionScalar (velComp i) input η (fun w' => ((g w' input : ℝ) : ℂ))
  let Fterm (input : Fin 3) : Cartesian → Cartesian := fun x => coordLiftCLM i (fScalar input x)
  have hMem (input : Fin 3) : MemLp (Fterm input) 6 (volume.restrict halfSpace) :=
    (memLp_comp_clm (coordLiftCLM i) (hSc input).choose).1
  have hBound (input : Fin 3) : eLpNorm (Fterm input) 6 (volume.restrict halfSpace) ≤
      ENNReal.ofReal (‖coordLiftCLM i‖ * Ccomp * (B_G + M_65)) := by
    refine (eLpNorm_comp_clm_le (coordLiftCLM i) (fScalar input) 6).trans ?_
    refine (mul_le_mul_of_nonneg_left (hSc input).choose_spec (by positivity)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (norm_nonneg _), mul_assoc]
  have hEqFun : (fun y => ∑ input : Fin 3, Fterm input y) = fun y => Fterm 0 y + Fterm 1 y + Fterm 2 y := by
    funext y; exact Fin.sum_univ_three _
  refine ⟨?_, ?_⟩
  · change MemLp (fun y => ∑ input : Fin 3, Fterm input y) 6 (volume.restrict halfSpace)
    rw [hEqFun]
    exact ((hMem 0).add (hMem 1)).add (hMem 2)
  · change eLpNorm (fun y => ∑ input : Fin 3, Fterm input y) 6 (volume.restrict halfSpace) ≤ _
    rw [hEqFun]
    refine (eLpNorm_add3_le (by norm_num) (hMem 0).aestronglyMeasurable
      (hMem 1).aestronglyMeasurable (hMem 2).aestronglyMeasurable).trans ?_
    have h3 : ENNReal.ofReal (‖coordLiftCLM i‖ * Ccomp * (B_G + M_65)) +
        ENNReal.ofReal (‖coordLiftCLM i‖ * Ccomp * (B_G + M_65)) +
        ENNReal.ofReal (‖coordLiftCLM i‖ * Ccomp * (B_G + M_65)) =
        ENNReal.ofReal ((3 * ‖coordLiftCLM i‖ * Ccomp) * (B_G + M_65)) := by
      have hnn : 0 ≤ ‖coordLiftCLM i‖ * Ccomp * (B_G + M_65) := by positivity
      rw [← ENNReal.ofReal_add hnn hnn, ← ENNReal.ofReal_add (add_nonneg hnn hnn) hnn]
      congr 1; ring
    exact (add_le_add (add_le_add (hBound 0) (hBound 1)) (hBound 2)).trans_eq h3

theorem halfSpaceTraction_vel_eLpNorm6_le {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {B_G H M_65 : ℝ}, 0 ≤ B_G → 0 ≤ H → 0 ≤ M_65 →
      ∀ {g : Plane → Cartesian}, ContDiff ℝ 0 g →
      (∀ z' : Plane, ‖g z'‖ ≤ B_G) →
      (∀ a b : Plane, ‖g a - g b‖ ≤ H * dist a b ^ β) →
      MemLp g conjugateDataExponent volume →
      lpNorm g conjugateDataExponent volume ≤ M_65 →
      eLpNorm (halfSpaceTractionVelocity η g) 6 (volume.restrict halfSpace) ≤
        ENNReal.ofReal (C * (B_G + M_65)) := by
  obtain ⟨C0, hC0_nn, hS0⟩ := halfSpaceTraction_vel_coord_eLpNorm6_le 0 hη hβ₀ hβ₁
  obtain ⟨C1, hC1_nn, hS1⟩ := halfSpaceTraction_vel_coord_eLpNorm6_le 1 hη hβ₀ hβ₁
  obtain ⟨C2, hC2_nn, hS2⟩ := halfSpaceTraction_vel_coord_eLpNorm6_le 2 hη hβ₀ hβ₁
  refine ⟨C0 + C1 + C2, by positivity, ?_⟩
  intro B_G H M_65 hBG hH hM65 g hg_cd hg_bd hg_hold hg_mem65 hg_lp65
  have hR0 := hS0 hBG hH hM65 hg_cd hg_bd hg_hold hg_mem65 hg_lp65
  have hR1 := hS1 hBG hH hM65 hg_cd hg_bd hg_hold hg_mem65 hg_lp65
  have hR2 := hS2 hBG hH hM65 hg_cd hg_bd hg_hold hg_mem65 hg_lp65
  have hEq : halfSpaceTractionVelocity η g = fun y =>
      (∑ input : Fin 3, coordLiftCLM 0 (halfSpaceTractionScalar (velComp 0) input η
        (fun w' => ((g w' input : ℝ) : ℂ)) y)) +
      (∑ input : Fin 3, coordLiftCLM 1 (halfSpaceTractionScalar (velComp 1) input η
        (fun w' => ((g w' input : ℝ) : ℂ)) y)) +
      (∑ input : Fin 3, coordLiftCLM 2 (halfSpaceTractionScalar (velComp 2) input η
        (fun w' => ((g w' input : ℝ) : ℂ)) y)) := by
    funext y
    rw [halfSpaceTractionVelocity_eq_sum η g y, Fin.sum_univ_three]
  rw [hEq]
  refine (eLpNorm_add3_le (by norm_num) hR0.1.aestronglyMeasurable
    hR1.1.aestronglyMeasurable hR2.1.aestronglyMeasurable).trans ?_
  calc
    _ ≤ ENNReal.ofReal (C0 * (B_G + M_65)) + ENNReal.ofReal (C1 * (B_G + M_65)) +
          ENNReal.ofReal (C2 * (B_G + M_65)) := add_le_add (add_le_add hR0.2 hR1.2) hR2.2
    _ = ENNReal.ofReal ((C0 + C1 + C2) * (B_G + M_65)) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hC0_nn (add_nonneg hBG hM65))
              (mul_nonneg hC1_nn (add_nonneg hBG hM65)),
            ← ENNReal.ofReal_add (by positivity) (mul_nonneg hC2_nn (add_nonneg hBG hM65))]
          congr 1; ring

private lemma memLp_two_tsum_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (u : ℕ → Cartesian → F) (hMem : ∀ n, MemLp (u n) 2 (volume.restrict halfSpace))
    {C_sum q : ℝ} (hC : 0 ≤ C_sum) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hBound : ∀ n : ℕ, eLpNorm (u n) 2 (volume.restrict halfSpace) ≤ ENNReal.ofReal (C_sum * q ^ n))
    (hPt : ∀ᵐ x ∂(volume.restrict halfSpace), Summable (fun n => u n x)) :
    MemLp (fun x => ∑' n, u n x) 2 (volume.restrict halfSpace) ∧
      eLpNorm (fun x => ∑' n, u n x) 2 (volume.restrict halfSpace) ≤
        ENNReal.ofReal (C_sum * (1 - q)⁻¹) := by
  have hNorm (n : ℕ) : ‖(hMem n).toLp (u n)‖ ≤ C_sum * q ^ n := by
    rw [Lp.norm_toLp]
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hC (pow_nonneg hq0 n))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hBound n)
  have hSumNorm : Summable (fun n : ℕ => ‖(hMem n).toLp (u n)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hNorm
      ((summable_geometric_of_lt_one hq0 hq1).mul_left C_sum)
  obtain ⟨hTsumMem, hTend⟩ := memLp_tsum_of_summable_eLpNorm (by norm_num) hMem hSumNorm hPt
  have hLeReal : ‖hTsumMem.toLp (fun x => ∑' n, u n x)‖ ≤ C_sum * (1 - q)⁻¹ := by
    refine le_of_tendsto hTend.norm (Eventually.of_forall fun N => ?_)
    calc
      ‖∑ n ∈ Finset.range N, (hMem n).toLp (u n)‖
          ≤ ∑ n ∈ Finset.range N, ‖(hMem n).toLp (u n)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, C_sum * q ^ n := Finset.sum_le_sum fun n _ => hNorm n
      _ ≤ ∑' n : ℕ, C_sum * q ^ n :=
          ((summable_geometric_of_lt_one hq0 hq1).mul_left C_sum).sum_le_tsum _
            (fun n _ => mul_nonneg hC (pow_nonneg hq0 n))
      _ = C_sum * (1 - q)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  have hNeTop : eLpNorm (fun x => ∑' n, u n x) 2 (volume.restrict halfSpace) ≠ ⊤ :=
    hTsumMem.eLpNorm_lt_top.ne
  refine ⟨hTsumMem, ?_⟩
  rw [← ENNReal.ofReal_toReal hNeTop]
  exact ENNReal.ofReal_le_ofReal (by simpa [Lp.norm_toLp] using hLeReal)

private lemma eLpNorm_two_le_bg_add_m65 {B_G M_65 : ℝ} (hBG : 0 ≤ B_G) (hM65 : 0 ≤ M_65)
    {G_c : Plane → ℂ} (hG_bd : ∀ z' : Plane, ‖G_c z'‖ ≤ B_G)
    (hG_mem65 : MemLp G_c conjugateDataExponent volume)
    (hG_lp65 : lpNorm G_c conjugateDataExponent volume ≤ M_65) :
    eLpNorm G_c (ENNReal.ofReal 2) volume ≤ ENNReal.ofReal (B_G + M_65) := by
  have hG_mem2 : MemLp G_c (ENNReal.ofReal 2) volume :=
    memLp_two_of_memLp_conjugateDataExponent_of_bound hBG hG_bd hG_mem65
  rw [← ENNReal.ofReal_toReal hG_mem2.eLpNorm_lt_top.ne]
  exact ENNReal.ofReal_le_ofReal (eLpNorm_two_le_of_conjugate_of_bound hBG hM65 hG_bd hG_mem65 hG_lp65)

private lemma tractionScalarBlock_fderiv_eLpNorm2_le_of_triple
    {p_k p_g : ℝ} (hpk : 1 ≤ p_k) (hpg : 1 < p_g)
    (hCase : (p_k = 1 ∧ p_g = 2 ∧ (2 : ℝ) = 2) ∨
      (1 < p_k ∧ p_k < 2 ∧ p_g < 2 ∧ p_k⁻¹ + p_g⁻¹ = 1 + 2⁻¹))
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (output : TractionComponent), output ≠ .pressure →
        ∀ (input : Fin 3) (n : ℤ) {B_G : ℝ}, 0 ≤ B_G → ∀ {G_c : Plane → ℂ},
          AEStronglyMeasurable G_c volume →
          (∀ z' : Plane, ‖G_c z'‖ ≤ B_G) →
          MemLp G_c (ENNReal.ofReal p_g) volume →
          MemLp (fderiv ℝ (tractionScalarBlock output input n η 0 0 G_c))
              2 (volume.restrict halfSpace) ∧
            eLpNorm (fderiv ℝ (tractionScalarBlock output input n η 0 0 G_c))
                2 (volume.restrict halfSpace) ≤
              ENNReal.ofReal (C * ((2 : ℝ) ^ n) ^ ((2 : ℝ) - 2 / p_k - 1 / 2)) *
                eLpNorm G_c (ENNReal.ofReal p_g) volume := by
  obtain ⟨C₀, hC0_nn, hB0⟩ := tractionBlock_halfSpace_eLpNorm_le_of_triple
    hpk hpg (by norm_num : (1 : ℝ) < 2) hCase 1 hη
  let L2 : ℂ →L[ℝ] (Cartesian →L[ℝ] ℂ) :=
    ContinuousLinearMap.smulRightL ℝ Cartesian ℂ (coordProjCLM 2)
  let Li (i : Fin 2) : ℂ →L[ℝ] (Cartesian →L[ℝ] ℂ) :=
    ContinuousLinearMap.smulRightL ℝ Cartesian ℂ (coordProjCLM i.castSucc)
  let C : ℝ := (‖L2‖ + ∑ i : Fin 2, ‖Li i‖) * C₀
  refine ⟨C, by positivity, fun output hVel input n {B_G} hBG {G_c} hGm hGb hG => ?_⟩
  have hFdEq : fderiv ℝ (tractionScalarBlock output input n η 0 0 G_c) =
      fun x => L2 (tractionScalarBlock output input n η 1 0 G_c x) +
        ∑ i : Fin 2, Li i (tractionScalarBlock output input n η 0 (bumpCoord 0 i) G_c x) := by
    ext x v
    rw [(tractionScalarBlock_hasFDerivAt output input n hη hBG 0 0 hGm hGb x).fderiv]
    rfl
  obtain ⟨hM2, hB2⟩ := hB0 output input 1 0 (by simp) n hG
  have hMi := fun i : Fin 2 => hB0 output input 0 (bumpCoord 0 i)
    (by fin_cases i <;> simp [bumpCoord]) n hG
  have hM2' : MemLp (tractionScalarBlock output input n η 1 0 G_c) 2 (volume.restrict halfSpace) := by
    simpa only [ENNReal.ofReal_ofNat] using hM2
  have hMi' (i : Fin 2) : MemLp (tractionScalarBlock output input n η 0 (bumpCoord 0 i) G_c)
      2 (volume.restrict halfSpace) := by
    simpa only [ENNReal.ofReal_ofNat] using (hMi i).1
  have hDeg2 : output.degree 1 0 = 0 := by
    cases output with
    | tangential _ => simp [TractionComponent.degree]
    | normal => simp [TractionComponent.degree]
    | pressure => exact absurd rfl hVel
  have hDegI (i : Fin 2) : output.degree 0 (bumpCoord 0 i) = 0 := by
    cases output with
    | tangential _ => fin_cases i <;> simp [TractionComponent.degree, bumpCoord]
    | normal => fin_cases i <;> simp [TractionComponent.degree, bumpCoord]
    | pressure => exact absurd rfl hVel
  have hT2 := memLp_comp_clm L2 hM2'
  have hTi (i : Fin 2) := memLp_comp_clm (Li i) (hMi' i)
  have hMem : MemLp (fderiv ℝ (tractionScalarBlock output input n η 0 0 G_c))
      2 (volume.restrict halfSpace) := by
    rw [hFdEq]
    exact hT2.1.add (memLp_finsetSum Finset.univ fun i _ => (hTi i).1)
  have h2_le : eLpNorm (fun x => L2 (tractionScalarBlock output input n η 1 0 G_c x))
      2 (volume.restrict halfSpace) ≤
      ENNReal.ofReal (‖L2‖ * C₀ * ((2 : ℝ) ^ n) ^ ((2 : ℝ) - 2 / p_k - 1 / 2)) *
        eLpNorm G_c (ENNReal.ofReal p_g) volume := by
    rw [hDeg2, ENNReal.ofReal_ofNat] at hB2
    calc
      eLpNorm (fun x => L2 (tractionScalarBlock output input n η 1 0 G_c x))
          2 (volume.restrict halfSpace)
          ≤ ENNReal.ofReal ‖L2‖ * eLpNorm (tractionScalarBlock output input n η 1 0 G_c)
              2 (volume.restrict halfSpace) := hT2.2
      _ ≤ ENNReal.ofReal ‖L2‖ * (ENNReal.ofReal (C₀ * ((2 : ℝ) ^ n) ^
              ((2 : ℝ) + ((0 : ℤ) : ℝ) - 2 / p_k - 1 / 2)) *
              eLpNorm G_c (ENNReal.ofReal p_g) volume) := by gcongr
      _ = _ := by
          simp only [Int.cast_zero, add_zero]
          rw [← mul_assoc (ENNReal.ofReal ‖L2‖), ← ENNReal.ofReal_mul (norm_nonneg L2), mul_assoc ‖L2‖ C₀]
  have hi_le (i : Fin 2) : eLpNorm (fun x => Li i (tractionScalarBlock output input n η 0 (bumpCoord 0 i) G_c x))
      2 (volume.restrict halfSpace) ≤
      ENNReal.ofReal (‖Li i‖ * C₀ * ((2 : ℝ) ^ n) ^ ((2 : ℝ) - 2 / p_k - 1 / 2)) *
        eLpNorm G_c (ENNReal.ofReal p_g) volume := by
    have hBi := (hMi i).2
    rw [hDegI i, ENNReal.ofReal_ofNat] at hBi
    calc
      eLpNorm (fun x => Li i (tractionScalarBlock output input n η 0 (bumpCoord 0 i) G_c x))
          2 (volume.restrict halfSpace)
          ≤ ENNReal.ofReal ‖Li i‖ * eLpNorm (tractionScalarBlock output input n η 0 (bumpCoord 0 i) G_c)
              2 (volume.restrict halfSpace) := (hTi i).2
      _ ≤ ENNReal.ofReal ‖Li i‖ * (ENNReal.ofReal (C₀ * ((2 : ℝ) ^ n) ^
              ((2 : ℝ) + ((0 : ℤ) : ℝ) - 2 / p_k - 1 / 2)) *
              eLpNorm G_c (ENNReal.ofReal p_g) volume) := by gcongr
      _ = _ := by
          simp only [Int.cast_zero, add_zero]
          rw [← mul_assoc (ENNReal.ofReal ‖Li i‖), ← ENNReal.ofReal_mul (norm_nonneg (Li i)), mul_assoc (‖Li i‖) C₀]
  have hSumLe : eLpNorm (fun x => ∑ i : Fin 2, Li i (tractionScalarBlock output input n η 0 (bumpCoord 0 i) G_c x))
      2 (volume.restrict halfSpace) ≤
      ENNReal.ofReal ((∑ i : Fin 2, ‖Li i‖) * C₀ * ((2 : ℝ) ^ n) ^ ((2 : ℝ) - 2 / p_k - 1 / 2)) *
        eLpNorm G_c (ENNReal.ofReal p_g) volume := by
    have hTri := eLpNorm_sum_le (s := (Finset.univ : Finset (Fin 2)))
      (fun i _ => (hTi i).1.aestronglyMeasurable) one_le_two
    refine hTri.trans ((Finset.sum_le_sum fun i _ => hi_le i).trans_eq ?_)
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    congr 1; congr 1
    simp_rw [← Finset.sum_mul]
  have hTotLe : eLpNorm (fderiv ℝ (tractionScalarBlock output input n η 0 0 G_c))
      2 (volume.restrict halfSpace) ≤
      ENNReal.ofReal (C * ((2 : ℝ) ^ n) ^ ((2 : ℝ) - 2 / p_k - 1 / 2)) *
        eLpNorm G_c (ENNReal.ofReal p_g) volume := by
    rw [hFdEq]
    refine (eLpNorm_add_le hT2.1.aestronglyMeasurable
      (memLp_finsetSum Finset.univ fun i _ => (hTi i).1).aestronglyMeasurable one_le_two).trans ?_
    refine (add_le_add h2_le hSumLe).trans_eq ?_
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2; dsimp [C]; ring
  exact ⟨hMem, hTotLe⟩

private lemma halfSpaceTractionScalar_vel_grad_eLpNorm2_le (output : TractionComponent)
    (hVel : output ≠ .pressure) (input : Fin 3) {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {B_G H M_65 : ℝ}, 0 ≤ B_G → 0 ≤ H → 0 ≤ M_65 →
        ∀ {G_c : Plane → ℂ},
          ContDiff ℝ 0 G_c →
          (∀ z' : Plane, ‖G_c z'‖ ≤ B_G) →
          (∀ a b : Plane, ‖G_c a - G_c b‖ ≤ H * dist a b ^ β) →
          MemLp G_c conjugateDataExponent volume →
          lpNorm G_c conjugateDataExponent volume ≤ M_65 →
          MemLp (fderiv ℝ (halfSpaceTractionScalar output input η G_c)) 2 (volume.restrict halfSpace) ∧
            eLpNorm (fderiv ℝ (halfSpaceTractionScalar output input η G_c)) 2
              (volume.restrict halfSpace) ≤ ENNReal.ofReal (C * (B_G + M_65)) := by
  obtain ⟨C_hi, _, hHi⟩ := tractionBlock_high_bound output 0 hη hβ₀ hβ₁
  obtain ⟨C_lo, _, hLo⟩ := tractionBlock_low_bound output 0 hη
  obtain ⟨C2_hi, hC2hi_nn, h2hi⟩ := tractionScalarBlock_fderiv_eLpNorm2_le_of_triple
    (p_k := 1) (p_g := 2) (by norm_num) (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩) hη
  obtain ⟨C2_lo, _, h2lo⟩ := tractionScalarBlock_fderiv_eLpNorm2_le_of_triple
    (p_k := 3 / 2) (p_g := 6 / 5) (by norm_num) (by norm_num)
    (Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) hη
  let q2hi : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  let q2lo : ℝ := (2 : ℝ) ^ (-(1 / 6 : ℝ))
  have hq2hi_lt : q2hi < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hq2lo_lt : q2lo < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let C : ℝ := C2_hi * (1 - q2hi)⁻¹ + C2_lo * (2 : ℝ) ^ (-(1 / 6 : ℝ)) * (1 - q2lo)⁻¹
  have hC_nn : 0 ≤ C := add_nonneg (mul_nonneg hC2hi_nn (inv_nonneg.mpr (sub_nonneg.mpr hq2hi_lt.le)))
    (mul_nonneg (by positivity) (inv_nonneg.mpr (sub_nonneg.mpr hq2lo_lt.le)))
  refine ⟨C, hC_nn, fun {B_G H M_65} hBG hH hM65 {G_c} hG_cd hG_bd hG_hold hG_mem65 hG_lp65 => ?_⟩
  let hi : ℕ → Cartesian → ℂ := fun n x => tractionScalarBlock output input (n : ℤ) η 0 0 G_c x
  let lo : ℕ → Cartesian → ℂ := fun n x => tractionScalarBlock output input (-((n : ℤ) + 1)) η 0 0 G_c x
  have hG_mem2 : MemLp G_c (ENNReal.ofReal 2) volume :=
    memLp_two_of_memLp_conjugateDataExponent_of_bound hBG hG_bd hG_mem65
  have hG_eLp2 : eLpNorm G_c (ENNReal.ofReal 2) volume ≤ ENNReal.ofReal (B_G + M_65) :=
    eLpNorm_two_le_bg_add_m65 hBG hM65 hG_bd hG_mem65 hG_lp65
  have hG_eLp65 : eLpNorm G_c conjugateDataExponent volume ≤ ENNReal.ofReal M_65 := by
    have hEq : lpNorm G_c conjugateDataExponent volume = (eLpNorm G_c conjugateDataExponent volume).toReal := by
      simp [lpNorm, hG_mem65.aestronglyMeasurable]
    rw [← ENNReal.ofReal_toReal hG_mem65.eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal (hEq ▸ hG_lp65)
  have hGm : AEStronglyMeasurable G_c volume := hG_cd.continuous.aestronglyMeasurable
  have hTgt : targetOrder output 0 = 1 := by
    cases output with
    | tangential _ => simp [targetOrder]
    | normal => simp [targetOrder]
    | pressure => exact absurd rfl hVel
  have hG_bd0 : ∀ s ≤ 0, ∀ z' : Plane, ‖iteratedFDeriv ℝ s G_c z'‖ ≤ B_G := by
    intro s hs z'; have hs0 : s = 0 := Nat.le_zero.mp hs; subst hs0
    simpa [norm_iteratedFDeriv_zero] using hG_bd z'
  have hG_hold0 : ∀ a b : Plane, ‖iteratedFDeriv ℝ 0 G_c a - iteratedFDeriv ℝ 0 G_c b‖ ≤ H * dist a b ^ β :=
    fun a b => (norm_iteratedFDeriv_zero_sub_le G_c a b).trans (hG_hold a b)
  have hHi_cd : ∀ n : ℕ, ContDiffOn ℝ 1 (hi n) closedHalfSpace := fun n =>
    (contDiff_tractionScalarBlock_of_nat output input (n : ℤ) hη hBG hGm hG_bd 1 0 0).contDiffOn
  have hLo_cd : ∀ n : ℕ, ContDiffOn ℝ 1 (lo n) closedHalfSpace := fun n =>
    (contDiff_tractionScalarBlock_of_nat output input (-((n : ℤ) + 1)) hη hBG hGm hG_bd 1 0 0).contDiffOn
  let qHi : ℝ := (2 : ℝ) ^ (-β)
  let qLow : ℝ := (2 : ℝ) ^ (-(2 / 3 : ℝ))
  have hHi_jet : ∀ j ≤ 1, ∀ n x, x ∈ closedHalfSpace →
      ‖iteratedFDerivWithin ℝ j (hi n) closedHalfSpace x‖ ≤ (C_hi * H) * qHi ^ n := by
    intro j hj n x hx
    have hj_succ : j ≤ targetOrder output 0 + 1 := (hTgt ▸ hj).trans (Nat.le_succ _)
    have hHj := hHi input hBG hH hG_cd hG_bd0 hG_hold0 j hj_succ n hx
    simpa [hTgt, hj] using hHj
  have hLo_jet : ∀ j ≤ 1, ∀ n x, x ∈ closedHalfSpace →
      ‖iteratedFDerivWithin ℝ j (lo n) closedHalfSpace x‖ ≤ (C_lo * M_65) * qLow ^ n := by
    intro j hj n x hx
    have hj' : j ≤ targetOrder output 0 + 1 := (hTgt ▸ hj).trans (Nat.le_succ _)
    refine (hLo input hG_mem65 j hj' n hx).trans ?_
    calc
      C_lo * qLow ^ n * lpNorm G_c conjugateDataExponent volume
          ≤ C_lo * qLow ^ n * M_65 := mul_le_mul_of_nonneg_left hG_lp65 (by positivity)
      _ = (C_lo * M_65) * qLow ^ n := by ring
  have hSum_qHi : Summable (fun n : ℕ => (C_hi * H) * qHi ^ n) :=
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hβ₀))).mul_left _
  have hSum_qLow : Summable (fun n : ℕ => (C_lo * M_65) * qLow ^ n) :=
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))).mul_left _
  have hFderivEq_ae : (fderiv ℝ (halfSpaceTractionScalar output input η G_c)) =ᵐ[volume.restrict halfSpace]
      fun x => (∑' n, fderiv ℝ (hi n) x) + ∑' n, fderiv ℝ (lo n) x := by
    have hEqHi := fderiv_tsum_halfSpace hi (fun j n => if j ≤ 1 then (C_hi * H) * qHi ^ n else 0)
      hHi_cd (fun j hj => by simpa [hj] using hSum_qHi)
      (fun j hj n x hx => by simpa [hj] using hHi_jet j hj n x hx)
    have hEqLo := fderiv_tsum_halfSpace lo (fun j n => if j ≤ 1 then (C_lo * M_65) * qLow ^ n else 0)
      hLo_cd (fun j hj => by simpa [hj] using hSum_qLow)
      (fun j hj n x hx => by simpa [hj] using hLo_jet j hj n x hx)
    have hCdHi := (Lemma05WallSeries.contDiffOn_tsum_iteratedFDerivWithin convex_closedHalfSpace
      uniqueDiffOn_closedHalfSpace hHi_cd (fun j hj => by simpa [hj] using hSum_qHi)
      (fun j hj n x hx => by simpa [hj] using hHi_jet j hj n x hx)).1
    have hCdLo := (Lemma05WallSeries.contDiffOn_tsum_iteratedFDerivWithin convex_closedHalfSpace
      uniqueDiffOn_closedHalfSpace hLo_cd (fun j hj => by simpa [hj] using hSum_qLow)
      (fun j hj n x hx => by simpa [hj] using hLo_jet j hj n x hx)).1
    filter_upwards [ae_restrict_mem measurableSet_halfSpace] with x hx
    have hNhds : closedHalfSpace ∈ 𝓝 x :=
      Filter.mem_of_superset (isOpen_halfSpace.mem_nhds hx) halfSpace_subset_closedHalfSpace
    have hD1 : DifferentiableAt ℝ (fun y => ∑' n, hi n y) x :=
      (hCdHi.differentiableOn (by norm_num) x (halfSpace_subset_closedHalfSpace hx)).differentiableAt hNhds
    have hD2 : DifferentiableAt ℝ (fun y => ∑' n, lo n y) x :=
      (hCdLo.differentiableOn (by norm_num) x (halfSpace_subset_closedHalfSpace hx)).differentiableAt hNhds
    have hSum : fderiv ℝ (halfSpaceTractionScalar output input η G_c) x =
        fderiv ℝ (fun y => ∑' n, hi n y) x + fderiv ℝ (fun y => ∑' n, lo n y) x := by
      change fderiv ℝ (fun y => (∑' n, hi n y) + ∑' n, lo n y) x = _
      exact fderiv_add hD1 hD2
    rw [hSum, hEqHi x hx, hEqLo x hx]
  have hHi_pt : ∀ᵐ x ∂(volume.restrict halfSpace), Summable (fun n => fderiv ℝ (hi n) x) := by
    filter_upwards [ae_restrict_mem measurableSet_halfSpace] with x hx
    refine hSum_qHi.of_norm_bounded fun n => ?_
    have hNhds : closedHalfSpace ∈ 𝓝 x :=
      Filter.mem_of_superset (isOpen_halfSpace.mem_nhds hx) halfSpace_subset_closedHalfSpace
    have hLe := hHi_jet 1 le_rfl n x (halfSpace_subset_closedHalfSpace hx)
    rw [norm_iteratedFDerivWithin_one, fderivWithin_of_mem_nhds hNhds] at hLe
    · exact hLe
    · exact uniqueDiffOn_closedHalfSpace x (halfSpace_subset_closedHalfSpace hx)
  have hLo_pt : ∀ᵐ x ∂(volume.restrict halfSpace), Summable (fun n => fderiv ℝ (lo n) x) := by
    filter_upwards [ae_restrict_mem measurableSet_halfSpace] with x hx
    refine hSum_qLow.of_norm_bounded fun n => ?_
    have hNhds : closedHalfSpace ∈ 𝓝 x :=
      Filter.mem_of_superset (isOpen_halfSpace.mem_nhds hx) halfSpace_subset_closedHalfSpace
    have hLe := hLo_jet 1 le_rfl n x (halfSpace_subset_closedHalfSpace hx)
    rw [norm_iteratedFDerivWithin_one, fderivWithin_of_mem_nhds hNhds] at hLe
    · exact hLe
    · exact uniqueDiffOn_closedHalfSpace x (halfSpace_subset_closedHalfSpace hx)
  obtain ⟨hM_hi, hE_hi⟩ := memLp_two_tsum_le (fun n => fderiv ℝ (hi n))
    (fun n => (h2hi output hVel input (n : ℤ) hBG hGm hG_bd hG_mem2).1)
    (C_sum := C2_hi * (B_G + M_65))
    (mul_nonneg hC2hi_nn (add_nonneg hBG hM65)) (by positivity) hq2hi_lt (fun n => by
      have hLe := (h2hi output hVel input (n : ℤ) hBG hGm hG_bd hG_mem2).2
      have hPow : ((2 : ℝ) ^ (n : ℤ)) ^ ((2 : ℝ) - 2 / (1 : ℝ) - 1 / 2) = q2hi ^ n := by
        rw [show (2 : ℝ) - 2 / (1 : ℝ) - 1 / 2 = -(1 / 2 : ℝ) by norm_num,
          ← Real.rpow_intCast (2 : ℝ) n, ← Real.rpow_natCast q2hi n,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
      rw [hPow] at hLe
      refine hLe.trans ?_
      calc
        ENNReal.ofReal (C2_hi * q2hi ^ n) * eLpNorm G_c (ENNReal.ofReal 2) volume
            ≤ ENNReal.ofReal (C2_hi * q2hi ^ n) * ENNReal.ofReal (B_G + M_65) := by gcongr
        _ = ENNReal.ofReal (C2_hi * (B_G + M_65) * q2hi ^ n) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring) hHi_pt
  obtain ⟨hM_lo, hE_lo⟩ := memLp_two_tsum_le (fun n => fderiv ℝ (lo n))
    (fun n => (h2lo output hVel input (-((n : ℤ) + 1)) hBG hGm hG_bd hG_mem65).1)
    (C_sum := C2_lo * (2 : ℝ) ^ (-(1 / 6 : ℝ)) * (B_G + M_65))
    (by positivity) (by positivity) hq2lo_lt (fun n => by
      have hLe := (h2lo output hVel input (-((n : ℤ) + 1)) hBG hGm hG_bd hG_mem65).2
      have hPow : ((2 : ℝ) ^ (-((n : ℤ) + 1))) ^ ((2 : ℝ) - 2 / (3 / 2 : ℝ) - 1 / 2) =
          (2 : ℝ) ^ (-(1 / 6 : ℝ)) * q2lo ^ n := by
        rw [show (2 : ℝ) - 2 / (3 / 2 : ℝ) - 1 / 2 = (1 / 6 : ℝ) by norm_num,
          ← Real.rpow_intCast (2 : ℝ) (-((n : ℤ) + 1)), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast q2lo n, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
      rw [hPow] at hLe
      refine hLe.trans ?_
      calc
        ENNReal.ofReal (C2_lo * ((2 : ℝ) ^ (-(1 / 6 : ℝ)) * q2lo ^ n)) *
            eLpNorm G_c (ENNReal.ofReal (6 / 5)) volume
            ≤ ENNReal.ofReal (C2_lo * ((2 : ℝ) ^ (-(1 / 6 : ℝ)) * q2lo ^ n)) *
                ENNReal.ofReal (B_G + M_65) := by
                gcongr
                exact hG_eLp65.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hBG))
        _ = ENNReal.ofReal (C2_lo * (2 : ℝ) ^ (-(1 / 6 : ℝ)) * (B_G + M_65) * q2lo ^ n) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring) hLo_pt
  refine ⟨(hM_hi.add hM_lo).ae_eq hFderivEq_ae.symm, ?_⟩
  rw [eLpNorm_congr_ae hFderivEq_ae]
  refine (eLpNorm_add_le hM_hi.aestronglyMeasurable hM_lo.aestronglyMeasurable one_le_two).trans ?_
  refine (add_le_add hE_hi hE_lo).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hC2hi_nn (add_nonneg hBG hM65))
      (inv_nonneg.mpr (sub_nonneg.mpr hq2hi_lt.le))) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by dsimp only [C]; ring))

private lemma halfSpaceTractionScalar_pressure_eLpNorm2_le (input : Fin 3)
    {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {B_G H M_65 : ℝ}, 0 ≤ B_G → 0 ≤ H → 0 ≤ M_65 →
        ∀ {G_c : Plane → ℂ},
          ContDiff ℝ 0 G_c →
          (∀ z' : Plane, ‖G_c z'‖ ≤ B_G) →
          (∀ a b : Plane, ‖G_c a - G_c b‖ ≤ H * dist a b ^ β) →
          MemLp G_c conjugateDataExponent volume →
          lpNorm G_c conjugateDataExponent volume ≤ M_65 →
          MemLp (halfSpaceTractionScalar .pressure input η G_c) 2 (volume.restrict halfSpace) ∧
            eLpNorm (halfSpaceTractionScalar .pressure input η G_c) 2
              (volume.restrict halfSpace) ≤ ENNReal.ofReal (C * (B_G + M_65)) := by
  obtain ⟨C_hi, _, hHi⟩ := tractionBlock_high_bound .pressure 0 hη hβ₀ hβ₁
  obtain ⟨C_lo, _, hLo⟩ := tractionBlock_low_bound .pressure 0 hη
  obtain ⟨C2_hi, hC2hi_nn, h2hi⟩ := tractionBlock_halfSpace_eLpNorm_le_of_triple
    (p_k := 1) (p_g := 2) (p_out := 2) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨rfl, rfl, rfl⟩) 0 hη
  obtain ⟨C2_lo, _, h2lo⟩ := tractionBlock_halfSpace_eLpNorm_le_of_triple
    (p_k := 3 / 2) (p_g := 6 / 5) (p_out := 2) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) 0 hη
  let q2hi : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  let q2lo : ℝ := (2 : ℝ) ^ (-(1 / 6 : ℝ))
  have hq2hi_lt : q2hi < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hq2lo_lt : q2lo < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let C : ℝ := C2_hi * (1 - q2hi)⁻¹ + C2_lo * (2 : ℝ) ^ (-(1 / 6 : ℝ)) * (1 - q2lo)⁻¹
  have hC_nn : 0 ≤ C := add_nonneg (mul_nonneg hC2hi_nn (inv_nonneg.mpr (sub_nonneg.mpr hq2hi_lt.le)))
    (mul_nonneg (by positivity) (inv_nonneg.mpr (sub_nonneg.mpr hq2lo_lt.le)))
  refine ⟨C, hC_nn, fun {B_G H M_65} hBG hH hM65 {G_c} hG_cd hG_bd hG_hold hG_mem65 hG_lp65 => ?_⟩
  let hi : ℕ → Cartesian → ℂ := fun n x => tractionScalarBlock .pressure input (n : ℤ) η 0 0 G_c x
  let lo : ℕ → Cartesian → ℂ := fun n x => tractionScalarBlock .pressure input (-((n : ℤ) + 1)) η 0 0 G_c x
  have hG_mem2 : MemLp G_c (ENNReal.ofReal 2) volume :=
    memLp_two_of_memLp_conjugateDataExponent_of_bound hBG hG_bd hG_mem65
  have hG_eLp2 : eLpNorm G_c (ENNReal.ofReal 2) volume ≤ ENNReal.ofReal (B_G + M_65) :=
    eLpNorm_two_le_bg_add_m65 hBG hM65 hG_bd hG_mem65 hG_lp65
  have hG_eLp65 : eLpNorm G_c conjugateDataExponent volume ≤ ENNReal.ofReal M_65 := by
    have hEq : lpNorm G_c conjugateDataExponent volume = (eLpNorm G_c conjugateDataExponent volume).toReal := by
      simp [lpNorm, hG_mem65.aestronglyMeasurable]
    rw [← ENNReal.ofReal_toReal hG_mem65.eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal (hEq ▸ hG_lp65)
  have hTgt : targetOrder .pressure 0 = 0 := by simp [targetOrder]
  have hG_bd0 : ∀ s ≤ 0, ∀ z' : Plane, ‖iteratedFDeriv ℝ s G_c z'‖ ≤ B_G := by
    intro s hs z'; have hs0 : s = 0 := Nat.le_zero.mp hs; subst hs0
    simpa [norm_iteratedFDeriv_zero] using hG_bd z'
  have hG_hold0 : ∀ a b : Plane, ‖iteratedFDeriv ℝ 0 G_c a - iteratedFDeriv ℝ 0 G_c b‖ ≤ H * dist a b ^ β :=
    fun a b => (norm_iteratedFDeriv_zero_sub_le G_c a b).trans (hG_hold a b)
  let qHi : ℝ := (2 : ℝ) ^ (-β)
  let qLow : ℝ := (2 : ℝ) ^ (-(2 / 3 : ℝ))
  have hHi_pt : ∀ᵐ x ∂(volume.restrict halfSpace), Summable (fun n => hi n x) := by
    have hSum : Summable (fun n : ℕ => (C_hi * H) * qHi ^ n) :=
      (summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hβ₀))).mul_left _
    filter_upwards [ae_restrict_mem measurableSet_halfSpace] with x hx
    refine hSum.of_norm_bounded fun n => ?_
    simpa [hTgt, norm_iteratedFDerivWithin_zero] using hHi input hBG hH hG_cd hG_bd0 hG_hold0 0 (by simp) n
      (halfSpace_subset_closedHalfSpace hx)
  have hLo_pt : ∀ᵐ x ∂(volume.restrict halfSpace), Summable (fun n => lo n x) := by
    have hSum : Summable (fun n : ℕ => (C_lo * M_65) * qLow ^ n) :=
      (summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))).mul_left _
    filter_upwards [ae_restrict_mem measurableSet_halfSpace] with x hx
    refine hSum.of_norm_bounded fun n => ?_
    have hLe := hLo input hG_mem65 0 (by simp [hTgt]) n (halfSpace_subset_closedHalfSpace hx)
    rw [norm_iteratedFDerivWithin_zero] at hLe
    exact hLe.trans (by
      calc C_lo * qLow ^ n * lpNorm G_c conjugateDataExponent volume ≤ C_lo * qLow ^ n * M_65 :=
            mul_le_mul_of_nonneg_left hG_lp65 (by positivity)
        _ = (C_lo * M_65) * qLow ^ n := by ring)
  have hDeg : TractionComponent.pressure.degree 0 0 = 0 := by simp [TractionComponent.degree]
  obtain ⟨hM_hi, hE_hi⟩ := memLp_two_tsum_le hi
    (fun n => by simpa only [ENNReal.ofReal_ofNat] using (h2hi .pressure input 0 0 (by simp) (n : ℤ) hG_mem2).1)
    (C_sum := C2_hi * (B_G + M_65))
    (mul_nonneg hC2hi_nn (add_nonneg hBG hM65)) (by positivity) hq2hi_lt (fun n => by
      have hLe := (h2hi .pressure input 0 0 (by simp) (n : ℤ) hG_mem2).2
      rw [hDeg, ENNReal.ofReal_ofNat] at hLe
      have hPow : ((2 : ℝ) ^ (n : ℤ)) ^ ((2 : ℝ) + ((0 : ℤ) : ℝ) - 2 / 1 - 1 / 2) = q2hi ^ n := by
        rw [show (2 : ℝ) + ((0 : ℤ) : ℝ) - 2 / 1 - 1 / 2 = -(1 / 2 : ℝ) by norm_num [Int.cast_zero],
          ← Real.rpow_intCast (2 : ℝ) n, ← Real.rpow_natCast q2hi n,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
      rw [hPow] at hLe
      refine hLe.trans ?_
      have hG_eLp2' : eLpNorm G_c 2 volume ≤ ENNReal.ofReal (B_G + M_65) := by
        simpa only [ENNReal.ofReal_ofNat] using hG_eLp2
      calc
        ENNReal.ofReal (C2_hi * q2hi ^ n) * eLpNorm G_c 2 volume
            ≤ ENNReal.ofReal (C2_hi * q2hi ^ n) * ENNReal.ofReal (B_G + M_65) := by gcongr
        _ = ENNReal.ofReal (C2_hi * (B_G + M_65) * q2hi ^ n) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring) hHi_pt
  obtain ⟨hM_lo, hE_lo⟩ := memLp_two_tsum_le lo
    (fun n => by simpa only [ENNReal.ofReal_ofNat] using (h2lo .pressure input 0 0 (by simp) (-((n : ℤ) + 1)) hG_mem65).1)
    (C_sum := C2_lo * (2 : ℝ) ^ (-(1 / 6 : ℝ)) * (B_G + M_65))
    (by positivity) (by positivity) hq2lo_lt (fun n => by
      have hLe := (h2lo .pressure input 0 0 (by simp) (-((n : ℤ) + 1)) hG_mem65).2
      rw [hDeg, ENNReal.ofReal_ofNat] at hLe
      have hPow : ((2 : ℝ) ^ (-((n : ℤ) + 1))) ^ ((2 : ℝ) + ((0 : ℤ) : ℝ) - 2 / (3 / 2 : ℝ) - 1 / 2) =
          (2 : ℝ) ^ (-(1 / 6 : ℝ)) * q2lo ^ n := by
        rw [show (2 : ℝ) + ((0 : ℤ) : ℝ) - 2 / (3 / 2 : ℝ) - 1 / 2 = (1 / 6 : ℝ) by norm_num [Int.cast_zero],
          ← Real.rpow_intCast (2 : ℝ) (-((n : ℤ) + 1)), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast q2lo n, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
      rw [hPow] at hLe
      refine hLe.trans ?_
      calc
        ENNReal.ofReal (C2_lo * ((2 : ℝ) ^ (-(1 / 6 : ℝ)) * q2lo ^ n)) *
            eLpNorm G_c (ENNReal.ofReal (6 / 5)) volume
            ≤ ENNReal.ofReal (C2_lo * ((2 : ℝ) ^ (-(1 / 6 : ℝ)) * q2lo ^ n)) *
                ENNReal.ofReal (B_G + M_65) := by
                gcongr
                exact hG_eLp65.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hBG))
        _ = ENNReal.ofReal (C2_lo * (2 : ℝ) ^ (-(1 / 6 : ℝ)) * (B_G + M_65) * q2lo ^ n) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring) hLo_pt
  refine ⟨hM_hi.add hM_lo, ?_⟩
  refine (eLpNorm_add_le hM_hi.aestronglyMeasurable hM_lo.aestronglyMeasurable one_le_two).trans ?_
  refine (add_le_add hE_hi hE_lo).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hC2hi_nn (add_nonneg hBG hM65))
      (inv_nonneg.mpr (sub_nonneg.mpr hq2hi_lt.le))) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by dsimp only [C]; ring))

private lemma eLpNorm_sum3_le_real {F : Type*} [NormedAddCommGroup F] {μ : Measure Cartesian}
    {f0 f1 f2 : Cartesian → F} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf0 : MemLp f0 p μ) (hf1 : MemLp f1 p μ) (hf2 : MemLp f2 p μ)
    {c0 c1 c2 : ℝ} (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (h0 : eLpNorm f0 p μ ≤ ENNReal.ofReal c0)
    (h1 : eLpNorm f1 p μ ≤ ENNReal.ofReal c1)
    (h2 : eLpNorm f2 p μ ≤ ENNReal.ofReal c2) :
    MemLp (fun x => f0 x + f1 x + f2 x) p μ ∧
      eLpNorm (fun x => f0 x + f1 x + f2 x) p μ ≤ ENNReal.ofReal (c0 + c1 + c2) := by
  refine ⟨(hf0.add hf1).add hf2, ?_⟩
  refine (eLpNorm_add3_le hp hf0.aestronglyMeasurable hf1.aestronglyMeasurable
    hf2.aestronglyMeasurable).trans ?_
  refine (add_le_add (add_le_add h0 h1) h2).trans ?_
  rw [← ENNReal.ofReal_add hc0 hc1, ← ENNReal.ofReal_add (add_nonneg hc0 hc1) hc2]

private noncomputable def gradCompL (i : Fin 3) :
    (Cartesian →L[ℝ] ℂ) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
  (ContinuousLinearMap.compL ℝ Cartesian ℂ Cartesian) (coordLiftCLM i)

private noncomputable def gradCoordSum (i : Fin 3) (η : ℝ) (g : Plane → Cartesian)
    (x : Cartesian) : Cartesian →L[ℝ] Cartesian :=
  ∑ input : Fin 3, gradCompL i (fderiv ℝ (halfSpaceTractionScalar (velComp i) input η
    (fun w' => ((g w' input : ℝ) : ℂ))) x)

private lemma halfSpaceTraction_grad_coord_eLpNorm2_le (i : Fin 3)
    {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ C_i : ℝ, 0 ≤ C_i ∧
      ∀ {B_G H M_65 : ℝ}, 0 ≤ B_G → 0 ≤ H → 0 ≤ M_65 →
        ∀ {g : Plane → Cartesian},
          ContDiff ℝ 0 g →
          (∀ z' : Plane, ‖g z'‖ ≤ B_G) →
          (∀ a b : Plane, ‖g a - g b‖ ≤ H * dist a b ^ β) →
          MemLp g conjugateDataExponent volume →
          lpNorm g conjugateDataExponent volume ≤ M_65 →
          MemLp (gradCoordSum i η g) 2 (volume.restrict halfSpace) ∧
            eLpNorm (gradCoordSum i η g) 2 (volume.restrict halfSpace) ≤
              ENNReal.ofReal (C_i * (B_G + M_65)) := by
  obtain ⟨c0, hc0, hS0⟩ := halfSpaceTractionScalar_vel_grad_eLpNorm2_le (velComp i) (velComp_ne_pressure i) 0 hη hβ₀ hβ₁
  obtain ⟨c1, hc1, hS1⟩ := halfSpaceTractionScalar_vel_grad_eLpNorm2_le (velComp i) (velComp_ne_pressure i) 1 hη hβ₀ hβ₁
  obtain ⟨c2, hc2, hS2⟩ := halfSpaceTractionScalar_vel_grad_eLpNorm2_le (velComp i) (velComp_ne_pressure i) 2 hη hβ₀ hβ₁
  let L := gradCompL i
  let C_i : ℝ := ‖L‖ * c0 + ‖L‖ * c1 + ‖L‖ * c2
  refine ⟨C_i, by positivity,
    fun {B_G H M_65} hBG hH hM65 {g} hg_cd hg_bd hg_hold hg_mem65 hg_lp65 => ?_⟩
  have hComp (input : Fin 3) := real_coord_schauder_prop hBG hg_cd
    (fun s hs z' => by have hs0 : s = 0 := Nat.le_zero.mp hs; subst hs0; simpa [norm_iteratedFDeriv_zero] using hg_bd z')
    (fun a b => (norm_iteratedFDeriv_zero_sub_le g a b).trans (hg_hold a b)) hg_mem65 hg_lp65 input
  have hT0 := hS0 hBG hH hM65 (hComp 0).1
    (fun z' => by simpa [norm_iteratedFDeriv_zero] using (hComp 0).2.1 0 le_rfl z')
    (fun a b => (norm_sub_le_norm_iteratedFDeriv_zero _ a b).trans ((hComp 0).2.2.1 a b))
    (hComp 0).2.2.2.1 (hComp 0).2.2.2.2
  have hT1 := hS1 hBG hH hM65 (hComp 1).1
    (fun z' => by simpa [norm_iteratedFDeriv_zero] using (hComp 1).2.1 0 le_rfl z')
    (fun a b => (norm_sub_le_norm_iteratedFDeriv_zero _ a b).trans ((hComp 1).2.2.1 a b))
    (hComp 1).2.2.2.1 (hComp 1).2.2.2.2
  have hT2 := hS2 hBG hH hM65 (hComp 2).1
    (fun z' => by simpa [norm_iteratedFDeriv_zero] using (hComp 2).2.1 0 le_rfl z')
    (fun a b => (norm_sub_le_norm_iteratedFDeriv_zero _ a b).trans ((hComp 2).2.2.1 a b))
    (hComp 2).2.2.2.1 (hComp 2).2.2.2.2
  have hM0 := memLp_comp_clm L hT0.1
  have hM1 := memLp_comp_clm L hT1.1
  have hM2 := memLp_comp_clm L hT2.1
  have hLe0 : eLpNorm (fun x => L (fderiv ℝ (halfSpaceTractionScalar (velComp i) 0 η (fun w' => ((g w' 0 : ℝ) : ℂ))) x))
      2 (volume.restrict halfSpace) ≤ ENNReal.ofReal (‖L‖ * c0 * (B_G + M_65)) :=
    hM0.2.trans ((mul_le_mul_of_nonneg_left hT0.2 (by positivity)).trans_eq
      (by rw [← ENNReal.ofReal_mul (norm_nonneg L)]; ring_nf))
  have hLe1 : eLpNorm (fun x => L (fderiv ℝ (halfSpaceTractionScalar (velComp i) 1 η (fun w' => ((g w' 1 : ℝ) : ℂ))) x))
      2 (volume.restrict halfSpace) ≤ ENNReal.ofReal (‖L‖ * c1 * (B_G + M_65)) :=
    hM1.2.trans ((mul_le_mul_of_nonneg_left hT1.2 (by positivity)).trans_eq
      (by rw [← ENNReal.ofReal_mul (norm_nonneg L)]; ring_nf))
  have hLe2 : eLpNorm (fun x => L (fderiv ℝ (halfSpaceTractionScalar (velComp i) 2 η (fun w' => ((g w' 2 : ℝ) : ℂ))) x))
      2 (volume.restrict halfSpace) ≤ ENNReal.ofReal (‖L‖ * c2 * (B_G + M_65)) :=
    hM2.2.trans ((mul_le_mul_of_nonneg_left hT2.2 (by positivity)).trans_eq
      (by rw [← ENNReal.ofReal_mul (norm_nonneg L)]; ring_nf))
  have hEq : gradCoordSum i η g = fun x =>
      L (fderiv ℝ (halfSpaceTractionScalar (velComp i) 0 η (fun w' => ((g w' 0 : ℝ) : ℂ))) x) +
      L (fderiv ℝ (halfSpaceTractionScalar (velComp i) 1 η (fun w' => ((g w' 1 : ℝ) : ℂ))) x) +
      L (fderiv ℝ (halfSpaceTractionScalar (velComp i) 2 η (fun w' => ((g w' 2 : ℝ) : ℂ))) x) := by
    ext x v
    simp only [gradCoordSum, L, Fin.sum_univ_three]
  rw [hEq]
  have hRes := eLpNorm_sum3_le_real one_le_two hM0.1 hM1.1 hM2.1
    (by positivity) (by positivity) (by positivity) hLe0 hLe1 hLe2
  refine ⟨hRes.1, hRes.2.trans_eq ?_⟩
  congr 1; dsimp [C_i]; ring

theorem halfSpaceTraction_grad_eLpNorm2_le {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {B_G H M_65 : ℝ}, 0 ≤ B_G → 0 ≤ H → 0 ≤ M_65 →
        ∀ {g : Plane → Cartesian},
          ContDiff ℝ 0 g →
          (∀ z' : Plane, ‖g z'‖ ≤ B_G) →
          (∀ a b : Plane, ‖g a - g b‖ ≤ H * dist a b ^ β) →
          MemLp g conjugateDataExponent volume →
          lpNorm g conjugateDataExponent volume ≤ M_65 →
          eLpNorm (fderiv ℝ (halfSpaceTractionVelocity η g)) 2 (volume.restrict halfSpace) ≤
            ENNReal.ofReal (C * (B_G + M_65)) := by
  have hS (i : Fin 3) := halfSpaceTraction_grad_coord_eLpNorm2_le i hη hβ₀ hβ₁
  let C_i (i : Fin 3) : ℝ := (hS i).choose
  let C : ℝ := ∑ i : Fin 3, C_i i
  have hCi_nn (i : Fin 3) : 0 ≤ C_i i := (hS i).choose_spec.1
  refine ⟨C, Finset.sum_nonneg fun i _ => hCi_nn i,
    fun {B_G H M_65} hBG hH hM65 {g} hg_cd hg_bd hg_hold hg_mem65 hg_lp65 => ?_⟩
  have hF (i : Fin 3) := (hS i).choose_spec.2 hBG hH hM65 hg_cd hg_bd hg_hold hg_mem65 hg_lp65
  have hComp (input : Fin 3) := real_coord_schauder_prop hBG hg_cd
    (fun s hs z' => by have hs0 : s = 0 := Nat.le_zero.mp hs; subst hs0; simpa [norm_iteratedFDeriv_zero] using hg_bd z')
    (fun a b => (norm_iteratedFDeriv_zero_sub_le g a b).trans (hg_hold a b)) hg_mem65 hg_lp65 input
  have hFderivW_ae : fderiv ℝ (halfSpaceTractionVelocity η g) =ᵐ[volume.restrict halfSpace]
      fun x => gradCoordSum 0 η g x + gradCoordSum 1 η g x + gradCoordSum 2 η g x := by
    filter_upwards [ae_restrict_mem measurableSet_halfSpace] with x hx
    have hEq : halfSpaceTractionVelocity η g = fun y => ∑ i : Fin 3, ∑ input : Fin 3,
        coordLiftCLM i (halfSpaceTractionScalar (velComp i) input η
          (fun w' => ((g w' input : ℝ) : ℂ)) y) :=
      funext (halfSpaceTractionVelocity_eq_sum η g)
    have hD (i input : Fin 3) : DifferentiableAt ℝ
        (halfSpaceTractionScalar (velComp i) input η (fun w' => ((g w' input : ℝ) : ℂ))) x :=
      halfSpaceTractionScalar_diffAt_vel i input hη hβ₀ hβ₁ hBG hH hM65 (hComp input).1
        (hComp input).2.1 (hComp input).2.2.1 (hComp input).2.2.2.1 (hComp input).2.2.2.2 hx
    rw [hEq, fderiv_coordLift_double_sum
      (fun i input y => halfSpaceTractionScalar (velComp i) input η (fun w' => ((g w' input : ℝ) : ℂ)) y)
      x (fun i input => hD i input), Fin.sum_univ_three]
    rfl
  rw [eLpNorm_congr_ae hFderivW_ae]
  refine (eLpNorm_add3_le one_le_two (hF 0).1.aestronglyMeasurable
    (hF 1).1.aestronglyMeasurable (hF 2).1.aestronglyMeasurable).trans ?_
  refine (add_le_add (add_le_add (hF 0).2 (hF 1).2) (hF 2).2).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (hCi_nn 0) (add_nonneg hBG hM65))
      (mul_nonneg (hCi_nn 1) (add_nonneg hBG hM65)),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (hCi_nn 0) (add_nonneg hBG hM65))
      (mul_nonneg (hCi_nn 1) (add_nonneg hBG hM65)))
      (mul_nonneg (hCi_nn 2) (add_nonneg hBG hM65))]
  exact ENNReal.ofReal_le_ofReal (by dsimp [C]; rw [Fin.sum_univ_three]; ring_nf; exact le_rfl)

theorem halfSpaceTraction_pressure_eLpNorm2_le {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {B_G H M_65 : ℝ}, 0 ≤ B_G → 0 ≤ H → 0 ≤ M_65 →
        ∀ {g : Plane → Cartesian},
          ContDiff ℝ 0 g →
          (∀ z' : Plane, ‖g z'‖ ≤ B_G) →
          (∀ a b : Plane, ‖g a - g b‖ ≤ H * dist a b ^ β) →
          MemLp g conjugateDataExponent volume →
          lpNorm g conjugateDataExponent volume ≤ M_65 →
          eLpNorm (halfSpaceTractionPressure η g) 2 (volume.restrict halfSpace) ≤
            ENNReal.ofReal (C * (B_G + M_65)) := by
  have hS (input : Fin 3) := halfSpaceTractionScalar_pressure_eLpNorm2_le input hη hβ₀ hβ₁
  let C_coord (input : Fin 3) : ℝ := ‖Complex.reCLM‖ * (hS input).choose
  let C : ℝ := ∑ input : Fin 3, C_coord input
  have hC_coord_nn (input : Fin 3) : 0 ≤ C_coord input :=
    mul_nonneg (norm_nonneg Complex.reCLM) (hS input).choose_spec.1
  refine ⟨C, Finset.sum_nonneg fun input _ => hC_coord_nn input,
    fun {B_G H M_65} hBG hH hM65 {g} hg_cd hg_bd hg_hold hg_mem65 hg_lp65 => ?_⟩
  have hComp (input : Fin 3) := real_coord_schauder_prop hBG hg_cd
    (fun s hs z' => by have hs0 : s = 0 := Nat.le_zero.mp hs; subst hs0; simpa [norm_iteratedFDeriv_zero] using hg_bd z')
    (fun a b => (norm_iteratedFDeriv_zero_sub_le g a b).trans (hg_hold a b)) hg_mem65 hg_lp65 input
  have hTerm (input : Fin 3) := (hS input).choose_spec.2 hBG hH hM65 (hComp input).1
    (fun z' => by simpa [norm_iteratedFDeriv_zero] using (hComp input).2.1 0 le_rfl z')
    (fun a b => (norm_sub_le_norm_iteratedFDeriv_zero _ a b).trans ((hComp input).2.2.1 a b))
    (hComp input).2.2.2.1 (hComp input).2.2.2.2
  let term : Fin 3 → Cartesian → ℝ := fun input x =>
    Complex.reCLM (halfSpaceTractionScalar .pressure input η
      (fun w' => ((g w' input : ℝ) : ℂ)) x)
  have hTermRe (input : Fin 3) :
      MemLp (term input) 2 (volume.restrict halfSpace) ∧
        eLpNorm (term input) 2 (volume.restrict halfSpace) ≤
          ENNReal.ofReal (C_coord input * (B_G + M_65)) := by
    refine ⟨(memLp_comp_clm Complex.reCLM (hTerm input).1).1, ?_⟩
    refine (memLp_comp_clm Complex.reCLM (hTerm input).1).2.trans ?_
    have hLe : ENNReal.ofReal ‖Complex.reCLM‖ *
          eLpNorm (halfSpaceTractionScalar .pressure input η
            (fun w' => ((g w' input : ℝ) : ℂ))) 2 (volume.restrict halfSpace) ≤
        ENNReal.ofReal ‖Complex.reCLM‖ * ENNReal.ofReal ((hS input).choose * (B_G + M_65)) :=
      mul_le_mul_of_nonneg_left (hTerm input).2 (by positivity)
    refine hLe.trans_eq ?_
    rw [← ENNReal.ofReal_mul (norm_nonneg Complex.reCLM)]
    congr 1; dsimp [C_coord]; ring
  have hEq : halfSpaceTractionPressure η g = fun x => term 0 x + term 1 x + term 2 x := by
    ext x
    rw [halfSpaceTractionPressure_eq_sum η g x, Fin.sum_univ_three]
  rw [hEq]
  refine (eLpNorm_add3_le one_le_two (hTermRe 0).1.aestronglyMeasurable
    (hTermRe 1).1.aestronglyMeasurable (hTermRe 2).1.aestronglyMeasurable).trans ?_
  refine (add_le_add (add_le_add (hTermRe 0).2 (hTermRe 1).2) (hTermRe 2).2).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (hC_coord_nn 0) (add_nonneg hBG hM65))
      (mul_nonneg (hC_coord_nn 1) (add_nonneg hBG hM65)),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (hC_coord_nn 0) (add_nonneg hBG hM65))
      (mul_nonneg (hC_coord_nn 1) (add_nonneg hBG hM65)))
      (mul_nonneg (hC_coord_nn 2) (add_nonneg hBG hM65))]
  exact ENNReal.ofReal_le_ofReal (by dsimp [C]; rw [Fin.sum_univ_three]; ring_nf; exact le_rfl)

/-! ## Section 4b: Divergence-free condition and weak traction identity -/

private def inputG (input : Fin 3) : Fin 2 → ℂ := fun i => if i.val = input.val then 1 else 0

private def inputg (input : Fin 3) : ℂ := if input.val = 2 then 1 else 0

private lemma tractionMatrixEntry_unfold (output : TractionComponent) (input : Fin 3)
    (θ : Plane → ℂ) (a η : ℝ) (j : ℕ) (l : Fin 2 → ℕ) (y : ℝ) (ξ : Plane) :
    tractionMatrixEntry output input θ a η j l y ξ =
      if hξ : ξ ≠ 0 then
        θ (a⁻¹ • ξ) * (tangentialDerivativeFactor (ofCartesian ξ hξ) l *
          iteratedDeriv j (output.mode η (ofCartesian ξ hξ) (inputG input) (inputg input)) y)
      else 0 := rfl

private lemma ofCartesian_rate_sq {ξ : Plane} (hξ : ξ ≠ 0) :
    ((ofCartesian ξ hξ).component 0 : ℂ) ^ 2 + ((ofCartesian ξ hξ).component 1 : ℂ) ^ 2 =
      ((ofCartesian ξ hξ).rate : ℂ) ^ 2 := by
  have h0 := ofCartesian_component ξ hξ 0
  have h1 := ofCartesian_component ξ hξ 1
  have hNorm : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
    simpa [Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq ξ
  have hReal : (ofCartesian ξ hξ).component 0 ^ 2 + (ofCartesian ξ hξ).component 1 ^ 2 =
      (ofCartesian ξ hξ).rate ^ 2 := by
    rw [h0, h1]
    exact hNorm.symm
  exact_mod_cast hReal

private lemma tangentialDerivativeFactor_zero (k : Frequency) :
    tangentialDerivativeFactor k 0 = 1 := by
  simp [tangentialDerivativeFactor]

private lemma tangentialDerivativeFactor_bump_zero (k : Frequency) (i : Fin 2) :
    tangentialDerivativeFactor k (bumpCoord 0 i) = Complex.I * (k.component i : ℂ) := by
  fin_cases i <;> simp [tangentialDerivativeFactor, bumpCoord, Fin.prod_univ_two]

private lemma tangentialDerivativeFactor_bump_bump (k : Frequency) (i : Fin 2) :
    tangentialDerivativeFactor k (bumpCoord (bumpCoord 0 i) i) = -((k.component i : ℂ) ^ 2) := by
  fin_cases i <;>
    simp [tangentialDerivativeFactor, bumpCoord, Fin.prod_univ_two, mul_pow, Complex.I_sq]

private lemma symbol_div_zero (input : Fin 3) (θ : Plane → ℂ) (a η y : ℝ) (hη : 0 < η) (ξ : Plane) :
    tractionMatrixEntry (.tangential 0) input θ a η 0 (bumpCoord 0 0) y ξ +
      tractionMatrixEntry (.tangential 1) input θ a η 0 (bumpCoord 0 1) y ξ +
      tractionMatrixEntry .normal input θ a η 1 0 y ξ = 0 := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [tractionMatrixEntry_unfold]
  · have hξ' : ξ ≠ 0 := hξ
    simp only [tractionMatrixEntry_unfold, dite_eq_left_of_eq_true (eq_true hξ'),
      tangentialDerivativeFactor_bump_zero, tangentialDerivativeFactor_zero, one_mul,
      iteratedDeriv_zero, iteratedDeriv_one, TractionComponent.mode]
    have hDiv := Lemma05FlatModes.divergence hη (ofCartesian ξ hξ') (inputG input) (inputg input) y
    rw [Fin.sum_univ_two] at hDiv
    calc
      θ (a⁻¹ • ξ) * (Complex.I * ↑((ofCartesian ξ hξ').component 0) *
          tangentialVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input) 0 y) +
        θ (a⁻¹ • ξ) * (Complex.I * ↑((ofCartesian ξ hξ').component 1) *
          tangentialVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input) 1 y) +
        θ (a⁻¹ • ξ) * deriv (normalVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input)) y
          = θ (a⁻¹ • ξ) * ((Complex.I * ↑((ofCartesian ξ hξ').component 0) *
              tangentialVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input) 0 y +
            Complex.I * ↑((ofCartesian ξ hξ').component 1) *
              tangentialVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input) 1 y) +
            deriv (normalVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input)) y) := by ring
      _ = θ (a⁻¹ • ξ) * 0 := by rw [hDiv]
      _ = 0 := mul_zero _

private lemma symbol_momentum_tangential (input : Fin 3) (i : Fin 2) (θ : Plane → ℂ)
    (a η y : ℝ) (hη : 0 < η) (ξ : Plane) :
    -(η : ℂ) * (tractionMatrixEntry (.tangential i) input θ a η 2 0 y ξ +
        tractionMatrixEntry (.tangential i) input θ a η 0 (bumpCoord (bumpCoord 0 0) 0) y ξ +
        tractionMatrixEntry (.tangential i) input θ a η 0 (bumpCoord (bumpCoord 0 1) 1) y ξ) +
      tractionMatrixEntry .pressure input θ a η 0 (bumpCoord 0 i) y ξ = 0 := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [tractionMatrixEntry_unfold]
  · have hξ' : ξ ≠ 0 := hξ
    simp only [tractionMatrixEntry_unfold, dite_eq_left_of_eq_true (eq_true hξ'),
      tangentialDerivativeFactor_zero, tangentialDerivativeFactor_bump_bump,
      tangentialDerivativeFactor_bump_zero, one_mul, iteratedDeriv_zero, iteratedDeriv_succ,
      TractionComponent.mode]
    have hMom := Lemma05FlatModes.tangential_momentum hη (ofCartesian ξ hξ')
      (inputG input) (inputg input) i y
    have hSq := ofCartesian_rate_sq hξ'
    have hEq : -(η : ℂ) * (θ (a⁻¹ • ξ) * deriv (deriv (tangentialVelocity η (ofCartesian ξ hξ')
            (inputG input) (inputg input) i)) y +
          θ (a⁻¹ • ξ) * (-((ofCartesian ξ hξ').component 0 : ℂ) ^ 2 *
            tangentialVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input) i y) +
          θ (a⁻¹ • ξ) * (-((ofCartesian ξ hξ').component 1 : ℂ) ^ 2 *
            tangentialVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input) i y)) +
        θ (a⁻¹ • ξ) * (Complex.I * ↑((ofCartesian ξ hξ').component i) *
          pressure (ofCartesian ξ hξ') (inputG input) (inputg input) y) =
      θ (a⁻¹ • ξ) * (-(η : ℂ) * (deriv (deriv (tangentialVelocity η (ofCartesian ξ hξ')
            (inputG input) (inputg input) i)) y -
          (((ofCartesian ξ hξ').component 0 : ℂ) ^ 2 + ((ofCartesian ξ hξ').component 1 : ℂ) ^ 2) *
            tangentialVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input) i y) +
        Complex.I * ↑((ofCartesian ξ hξ').component i) *
          pressure (ofCartesian ξ hξ') (inputG input) (inputg input) y) := by ring
    rw [hEq, hSq, hMom, mul_zero]

private lemma symbol_momentum_normal (input : Fin 3) (θ : Plane → ℂ)
    (a η y : ℝ) (hη : 0 < η) (ξ : Plane) :
    -(η : ℂ) * (tractionMatrixEntry .normal input θ a η 2 0 y ξ +
        tractionMatrixEntry .normal input θ a η 0 (bumpCoord (bumpCoord 0 0) 0) y ξ +
        tractionMatrixEntry .normal input θ a η 0 (bumpCoord (bumpCoord 0 1) 1) y ξ) +
      tractionMatrixEntry .pressure input θ a η 1 0 y ξ = 0 := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [tractionMatrixEntry_unfold]
  · have hξ' : ξ ≠ 0 := hξ
    simp only [tractionMatrixEntry_unfold, dite_eq_left_of_eq_true (eq_true hξ'),
      tangentialDerivativeFactor_zero, tangentialDerivativeFactor_bump_bump,
      one_mul, iteratedDeriv_zero, iteratedDeriv_succ, TractionComponent.mode]
    have hMom := Lemma05FlatModes.normal_momentum hη (ofCartesian ξ hξ')
      (inputG input) (inputg input) y
    have hSq := ofCartesian_rate_sq hξ'
    have hEq : -(η : ℂ) * (θ (a⁻¹ • ξ) * deriv (deriv (normalVelocity η (ofCartesian ξ hξ')
            (inputG input) (inputg input))) y +
          θ (a⁻¹ • ξ) * (-((ofCartesian ξ hξ').component 0 : ℂ) ^ 2 *
            normalVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input) y) +
          θ (a⁻¹ • ξ) * (-((ofCartesian ξ hξ').component 1 : ℂ) ^ 2 *
            normalVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input) y)) +
        θ (a⁻¹ • ξ) * deriv (pressure (ofCartesian ξ hξ') (inputG input) (inputg input)) y =
      θ (a⁻¹ • ξ) * (-(η : ℂ) * (deriv (deriv (normalVelocity η (ofCartesian ξ hξ')
            (inputG input) (inputg input))) y -
          (((ofCartesian ξ hξ').component 0 : ℂ) ^ 2 + ((ofCartesian ξ hξ').component 1 : ℂ) ^ 2) *
            normalVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input) y) +
        deriv (pressure (ofCartesian ξ hξ') (inputG input) (inputg input)) y) := by ring
    rw [hEq, hSq, hMom, mul_zero]

private lemma symbol_traction_tangential (input : Fin 3) (i : Fin 2)
    (a η : ℝ) (hη : 0 < η) (ξ : Plane) :
    -(η : ℂ) * (tractionMatrixEntry (.tangential i) input (lpAnnulus 2) a η 1 0 0 ξ +
        tractionMatrixEntry .normal input (lpAnnulus 2) a η 0 (bumpCoord 0 i) 0 ξ) =
      inputG input i * lpAnnulus 2 (a⁻¹ • ξ) := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [tractionMatrixEntry_unfold, ne_eq, not_true_eq_false, dite_false, add_zero, mul_zero,
      smul_zero]
    rw [lpAnnulus_eq_zero_of_norm_le (by simp), mul_zero]
  · have hξ' : ξ ≠ 0 := hξ
    simp only [tractionMatrixEntry_unfold, dite_eq_left_of_eq_true (eq_true hξ'),
      tangentialDerivativeFactor_zero, tangentialDerivativeFactor_bump_zero, one_mul,
      iteratedDeriv_zero, iteratedDeriv_one, TractionComponent.mode]
    have hTr := Lemma05FlatModes.tangential_traction hη (ofCartesian ξ hξ')
      (inputG input) (inputg input) i
    have hEq : -(η : ℂ) * (lpAnnulus 2 (a⁻¹ • ξ) * deriv (tangentialVelocity η (ofCartesian ξ hξ')
            (inputG input) (inputg input) i) 0 +
          lpAnnulus 2 (a⁻¹ • ξ) * (Complex.I * ↑((ofCartesian ξ hξ').component i) *
            normalVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input) 0)) =
        lpAnnulus 2 (a⁻¹ • ξ) * (-(η : ℂ) * (deriv (tangentialVelocity η (ofCartesian ξ hξ')
            (inputG input) (inputg input) i) 0 +
          Complex.I * ↑((ofCartesian ξ hξ').component i) *
            normalVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input) 0)) := by ring
    rw [hEq, hTr, mul_comm]

private lemma symbol_traction_normal (input : Fin 3)
    (a η : ℝ) (hη : 0 < η) (ξ : Plane) :
    tractionMatrixEntry .pressure input (lpAnnulus 2) a η 0 0 0 ξ -
      2 * (η : ℂ) * tractionMatrixEntry .normal input (lpAnnulus 2) a η 1 0 0 ξ =
      inputg input * lpAnnulus 2 (a⁻¹ • ξ) := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [tractionMatrixEntry_unfold, ne_eq, not_true_eq_false, dite_false, mul_zero,
      sub_self, smul_zero]
    rw [lpAnnulus_eq_zero_of_norm_le (by simp), mul_zero]
  · have hξ' : ξ ≠ 0 := hξ
    simp only [tractionMatrixEntry_unfold, dite_eq_left_of_eq_true (eq_true hξ'),
      tangentialDerivativeFactor_zero, one_mul, iteratedDeriv_zero, iteratedDeriv_one,
      TractionComponent.mode]
    have hTr := Lemma05FlatModes.normal_traction hη (ofCartesian ξ hξ')
      (inputG input) (inputg input)
    have hEq : lpAnnulus 2 (a⁻¹ • ξ) * pressure (ofCartesian ξ hξ') (inputG input) (inputg input) 0 -
          2 * (η : ℂ) * (lpAnnulus 2 (a⁻¹ • ξ) *
            deriv (normalVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input)) 0) =
        lpAnnulus 2 (a⁻¹ • ξ) * (pressure (ofCartesian ξ hξ') (inputG input) (inputg input) 0 -
          2 * (η : ℂ) * deriv (normalVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input)) 0) := by ring
    rw [hEq, hTr, mul_comm]

private def dilatedAnnulusSchwartz {n : ℤ} : Symbol :=
  have ha : 0 < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
  let s : Plane → Plane := fun ξ => ((2 : ℝ) ^ n)⁻¹ • ξ
  have hSupp : HasCompactSupport (fun ξ : Plane => lpAnnulus 2 (s ξ)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Plane) (4 * (2 : ℝ) ^ n)) ?_
    intro ξ hξ
    have hIn : s ξ ∈ tsupport (lpAnnulus 2) := subset_tsupport _ (by simpa [s] using hξ)
    have hBall : ‖s ξ‖ ≤ 4 := mem_closedBall_zero_iff.mp (tsupport_lpAnnulus_subset 2 hIn)
    rw [mem_closedBall_zero_iff]
    have hNorm : ‖ξ‖ = (2 : ℝ) ^ n * ‖s ξ‖ := by
      simp [s, norm_smul, ha.ne']
    rw [hNorm]
    nlinarith [ha]
  have hCd : ContDiff ℝ ∞ (fun ξ : Plane => lpAnnulus 2 (s ξ)) :=
    (contDiff_lpAnnulus 2).comp ((((2 : ℝ) ^ n)⁻¹ • ContinuousLinearMap.id ℝ Plane).contDiff)
  hSupp.toSchwartzMap hCd

@[simp] private lemma dilatedAnnulusSchwartz_apply (n : ℤ) (ξ : Plane) :
    dilatedAnnulusSchwartz (n := n) ξ = lpAnnulus 2 (((2 : ℝ) ^ n)⁻¹ • ξ) := rfl

private lemma angularInverse_linearComb {ι : Type*} [Fintype ι] (c : ι → ℂ) (m : ι → Symbol)
    (cT : ℂ) (mT : Symbol)
    (hEq : ∀ ξ : Plane, (∑ r : ι, c r * m r ξ) = cT * mT ξ) (z : Plane) :
    (∑ r : ι, c r * angularInverse (m r : Plane → ℂ) z) = cT * angularInverse (mT : Plane → ℂ) z := by
  let w : Plane := (2 * Real.pi)⁻¹ • z
  have hS : ∀ v : Plane, (∑ r : ι, c r * (m r : Plane → ℂ) v) = cT * (mT : Plane → ℂ) v := hEq
  have hInt (r : ι) : Integrable (fun v : Plane =>
      Complex.exp (↑(2 * Real.pi * ⟪v, w⟫_ℝ) * Complex.I) • (c r * (m r : Plane → ℂ) v)) volume := by
    refine ((m r).integrable.const_mul (c r)).norm.mono' ?_ (Eventually.of_forall fun v => ?_)
    · exact (Continuous.smul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const))
        (continuous_const.mul (m r).continuous)).aestronglyMeasurable
    · rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hLHS_each (r : ι) :
      c r * angularInverse (m r : Plane → ℂ) z =
        ((2 * Real.pi) ^ (2 : ℕ))⁻¹ •
          ∫ v : Plane, Complex.exp (↑(2 * Real.pi * ⟪v, w⟫_ℝ) * Complex.I) • (c r * (m r : Plane → ℂ) v) := by
    rw [angularInverse_eq_scaled_inverse]
    change c r * (((2 * Real.pi) ^ (2 : ℕ))⁻¹ : ℝ) • ((𝓕⁻ (m r : Plane → ℂ)) w) = _
    rw [Real.fourierInv_eq', Complex.real_smul, Complex.real_smul]
    calc
      c r * (↑(((2 * Real.pi) ^ (2 : ℕ))⁻¹) * ∫ v : Plane,
          Complex.exp (↑(2 * Real.pi * ⟪v, w⟫_ℝ) * Complex.I) • (m r : Plane → ℂ) v)
          = ↑(((2 * Real.pi) ^ (2 : ℕ))⁻¹) * (c r * ∫ v : Plane,
              Complex.exp (↑(2 * Real.pi * ⟪v, w⟫_ℝ) * Complex.I) • (m r : Plane → ℂ) v) := by ring
      _ = ↑(((2 * Real.pi) ^ (2 : ℕ))⁻¹) * ∫ v : Plane,
            c r * (Complex.exp (↑(2 * Real.pi * ⟪v, w⟫_ℝ) * Complex.I) • (m r : Plane → ℂ) v) := by
            rw [← integral_const_mul]
      _ = ↑(((2 * Real.pi) ^ (2 : ℕ))⁻¹) * ∫ v : Plane,
            Complex.exp (↑(2 * Real.pi * ⟪v, w⟫_ℝ) * Complex.I) • (c r * (m r : Plane → ℂ) v) := by
            congr 1; refine integral_congr_ae (Eventually.of_forall fun v => ?_)
            simp only [smul_eq_mul]; ring
  have hRHS :
      cT * angularInverse (mT : Plane → ℂ) z =
        ((2 * Real.pi) ^ (2 : ℕ))⁻¹ •
          ∫ v : Plane, Complex.exp (↑(2 * Real.pi * ⟪v, w⟫_ℝ) * Complex.I) • (cT * (mT : Plane → ℂ) v) := by
    rw [angularInverse_eq_scaled_inverse]
    change cT * (((2 * Real.pi) ^ (2 : ℕ))⁻¹ : ℝ) • ((𝓕⁻ (mT : Plane → ℂ)) w) = _
    rw [Real.fourierInv_eq', Complex.real_smul, Complex.real_smul]
    calc
      cT * (↑(((2 * Real.pi) ^ (2 : ℕ))⁻¹) * ∫ v : Plane,
          Complex.exp (↑(2 * Real.pi * ⟪v, w⟫_ℝ) * Complex.I) • (mT : Plane → ℂ) v)
          = ↑(((2 * Real.pi) ^ (2 : ℕ))⁻¹) * (cT * ∫ v : Plane,
              Complex.exp (↑(2 * Real.pi * ⟪v, w⟫_ℝ) * Complex.I) • (mT : Plane → ℂ) v) := by ring
      _ = ↑(((2 * Real.pi) ^ (2 : ℕ))⁻¹) * ∫ v : Plane,
            cT * (Complex.exp (↑(2 * Real.pi * ⟪v, w⟫_ℝ) * Complex.I) • (mT : Plane → ℂ) v) := by
            rw [← integral_const_mul]
      _ = ↑(((2 * Real.pi) ^ (2 : ℕ))⁻¹) * ∫ v : Plane,
            Complex.exp (↑(2 * Real.pi * ⟪v, w⟫_ℝ) * Complex.I) • (cT * (mT : Plane → ℂ) v) := by
            congr 1; refine integral_congr_ae (Eventually.of_forall fun v => ?_)
            simp only [smul_eq_mul]; ring
  simp_rw [hLHS_each, hRHS, ← Finset.smul_sum, ← integral_finsetSum _ fun r _ => hInt r]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp_rw [← Finset.smul_sum, hS v]

private lemma tractionScalarBlock_symbol_eq_conv {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (out : ι → TractionComponent) (j : ι → ℕ) (l : ι → Fin 2 → ℕ)
    (input : Fin 3) (n : ℤ) {η : ℝ} (hη : 0 < η) (y : ℝ) (cT : ℂ)
    {G_c : Plane → ℂ} (hGm : AEStronglyMeasurable G_c volume) {B_G : ℝ} (hGb : ∀ w', ‖G_c w'‖ ≤ B_G)
    (hSym : ∀ ξ : Plane, (∑ r : ι, c r * tractionMatrixEntry (out r) input (lpAnnulus 2)
      ((2 : ℝ) ^ n) η (j r) (l r) y ξ) = cT * lpAnnulus 2 (((2 : ℝ) ^ n)⁻¹ • ξ))
    (z' : Plane) :
    (∑ r : ι, c r * tractionScalarBlock (out r) input n η (j r) (l r) G_c (toHalfSpace z' y)) =
      cT * planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ)) G_c z' := by
  have ha : 0 < (2 : ℝ) ^ n := zpow_pos (by norm_num) n
  let m : ι → Symbol := fun r => tractionSchwartz (out r) input hη ha (j r) (l r) y
  let mT : Symbol := dilatedAnnulusSchwartz (n := n)
  have hKern (w' : Plane) : (∑ r : ι, c r * angularInverse (m r : Plane → ℂ) w') =
      cT * angularInverse (mT : Plane → ℂ) w' :=
    angularInverse_linearComb c m cT mT hSym w'
  have hInt (r : ι) : Integrable (fun w' : Plane =>
      angularInverse (m r : Plane → ℂ) (z' - w') * G_c w') volume := by
    have hK : Integrable (fun w' : Plane => angularInverse (m r : Plane → ℂ) (z' - w')) volume :=
      (integrable_angularInverse (m r)).comp_sub_left z'
    refine (hK.norm.mul_const B_G).mono'
      ((hK.aestronglyMeasurable).mul hGm) (Eventually.of_forall fun w' => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hGb w') (norm_nonneg _)
  have hIntT : Integrable (fun w' : Plane =>
      angularInverse (mT : Plane → ℂ) (z' - w') * G_c w') volume := by
    have hK : Integrable (fun w' : Plane => angularInverse (mT : Plane → ℂ) (z' - w')) volume :=
      (integrable_angularInverse mT).comp_sub_left z'
    refine (hK.norm.mul_const B_G).mono'
      ((hK.aestronglyMeasurable).mul hGm) (Eventually.of_forall fun w' => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hGb w') (norm_nonneg _)
  have hBlock (r : ι) : tractionScalarBlock (out r) input n η (j r) (l r) G_c (toHalfSpace z' y) =
      ∫ w' : Plane, angularInverse (m r : Plane → ℂ) (z' - w') * G_c w' := by
    rw [tractionScalarBlock_eq_integral_shift]
    rfl
  have hConvT : planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ)) G_c z' =
      ∫ w' : Plane, angularInverse (mT : Plane → ℂ) (z' - w') * G_c w' := by
    unfold planarConvolution
    rw [← integral_sub_left_eq_self _ volume z']
    refine integral_congr_ae (Eventually.of_forall fun w' => ?_)
    simp [ContinuousLinearMap.mul_apply', sub_sub_cancel, mT]
  dsimp only [mT] at hKern hConvT
  simp_rw [hBlock, hConvT]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun r _ => (hInt r).const_mul (c r)]
  refine integral_congr_ae (Eventually.of_forall fun w' => ?_)
  have hK := hKern (z' - w')
  calc
    ∑ r : ι, c r * (angularInverse (m r : Plane → ℂ) (z' - w') * G_c w')
        = (∑ r : ι, c r * angularInverse (m r : Plane → ℂ) (z' - w')) * G_c w' := by
          simp_rw [← mul_assoc, ← Finset.sum_mul]
    _ = (cT * angularInverse (mT : Plane → ℂ) (z' - w')) * G_c w' := by rw [hK]
    _ = cT * (angularInverse (mT : Plane → ℂ) (z' - w') * G_c w') := by ring

private lemma tractionScalarBlock_partial_normal (output : TractionComponent) (input : Fin 3)
    (n : ℤ) {η B_G : ℝ} (hη : 0 < η) (hBG : 0 ≤ B_G) (j : ℕ) (l : Fin 2 → ℕ)
    {G_c : Plane → ℂ} (hGm : AEStronglyMeasurable G_c volume) (hGb : ∀ w' : Plane, ‖G_c w'‖ ≤ B_G)
    (x : Cartesian) :
    fderiv ℝ (tractionScalarBlock output input n η j l G_c) x (basisVec3 2) =
      tractionScalarBlock output input n η (j + 1) l G_c x := by
  have hFd := (tractionScalarBlock_hasFDerivAt output input n hη hBG j l hGm hGb x).fderiv
  rw [hFd]
  simp [basisVec3]

private lemma tractionScalarBlock_partial_tangential (output : TractionComponent) (input : Fin 3)
    (n : ℤ) {η B_G : ℝ} (hη : 0 < η) (hBG : 0 ≤ B_G) (j : ℕ) (l : Fin 2 → ℕ)
    {G_c : Plane → ℂ} (hGm : AEStronglyMeasurable G_c volume) (hGb : ∀ w' : Plane, ‖G_c w'‖ ≤ B_G)
    (i : Fin 2) (x : Cartesian) :
    fderiv ℝ (tractionScalarBlock output input n η j l G_c) x (basisVec3 i.castSucc) =
      tractionScalarBlock output input n η j (bumpCoord l i) G_c x := by
  have hFd := (tractionScalarBlock_hasFDerivAt output input n hη hBG j l hGm hGb x).fderiv
  rw [hFd]
  fin_cases i <;>
    simp [basisVec3]

private lemma halfSpaceTractionVelocityBlock_partial_eq (n : ℤ) {η B_G : ℝ}
    (hη : 0 < η) (hBG : 0 ≤ B_G) {g : Plane → Cartesian}
    (hg_m : ∀ input : Fin 3, AEStronglyMeasurable (fun w' => ((g w' input : ℝ) : ℂ)) volume)
    (hg_b : ∀ input : Fin 3, ∀ w' : Plane, ‖((g w' input : ℝ) : ℂ)‖ ≤ B_G)
    (x : Cartesian) (m k : Fin 3) :
    fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x (basisVec3 k) m =
      ∑ input : Fin 3,
        (fderiv ℝ (tractionScalarBlock (velComp m) input n η 0 0
          (fun w' => ((g w' input : ℝ) : ℂ))) x (basisVec3 k)).re := by
  have hDiffBlock (i input : Fin 3) : DifferentiableAt ℝ
      (tractionScalarBlock (velComp i) input n η 0 0 (fun w' => ((g w' input : ℝ) : ℂ))) x :=
    (tractionScalarBlock_hasFDerivAt (velComp i) input n hη hBG 0 0 (hg_m input) (hg_b input) x).differentiableAt
  have hEq : halfSpaceTractionVelocityBlock n η g = fun y => ∑ i : Fin 3, ∑ input : Fin 3,
      coordLiftCLM i (tractionScalarBlock (velComp i) input n η 0 0
        (fun w' => ((g w' input : ℝ) : ℂ)) y) :=
    funext (halfSpaceTractionVelocityBlock_eq_sum n η g)
  rw [hEq, fderiv_coordLift_double_sum
    (fun i input y => tractionScalarBlock (velComp i) input n η 0 0
      (fun w' => ((g w' input : ℝ) : ℂ)) y)
    x hDiffBlock]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, coordLiftCLM,
    ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
  simp [Fin.sum_univ_three]

private lemma halfSpaceTractionVelocityBlock_div_zero (n : ℤ) {η B_G : ℝ}
    (hη : 0 < η) (hBG : 0 ≤ B_G) {g : Plane → Cartesian}
    (hg_m : ∀ input : Fin 3, AEStronglyMeasurable (fun w' => ((g w' input : ℝ) : ℂ)) volume)
    (hg_b : ∀ input : Fin 3, ∀ w' : Plane, ‖((g w' input : ℝ) : ℂ)‖ ≤ B_G)
    (x : Cartesian) :
    divergenceOf (fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x) = 0 := by
  unfold divergenceOf
  simp only [Fin.sum_univ_three]
  have hp0 := halfSpaceTractionVelocityBlock_partial_eq n hη hBG hg_m hg_b x 0 0
  have hp1 := halfSpaceTractionVelocityBlock_partial_eq n hη hBG hg_m hg_b x 1 1
  have hp2 := halfSpaceTractionVelocityBlock_partial_eq n hη hBG hg_m hg_b x 2 2
  change fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x (basisVec3 0) 0 +
      fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x (basisVec3 1) 1 +
      fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x (basisVec3 2) 2 = 0
  rw [hp0, hp1, hp2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun input _ => ?_
  have hd0 := tractionScalarBlock_partial_tangential (.tangential 0) input n hη hBG 0 0
    (hg_m input) (hg_b input) 0 x
  have hd1 := tractionScalarBlock_partial_tangential (.tangential 1) input n hη hBG 0 0
    (hg_m input) (hg_b input) 1 x
  have hd2 := tractionScalarBlock_partial_normal .normal input n hη hBG 0 0
    (hg_m input) (hg_b input) x
  change (fderiv ℝ (tractionScalarBlock (.tangential 0) input n η 0 0 _) x (basisVec3 (0 : Fin 2).castSucc)).re +
      (fderiv ℝ (tractionScalarBlock (.tangential 1) input n η 0 0 _) x (basisVec3 (1 : Fin 2).castSucc)).re +
      (fderiv ℝ (tractionScalarBlock .normal input n η 0 0 _) x (basisVec3 2)).re = 0
  rw [hd0, hd1, hd2, ← Complex.add_re, ← Complex.add_re]
  let out : Fin 3 → TractionComponent := ![.tangential 0, .tangential 1, .normal]
  let jj : Fin 3 → ℕ := ![0, 0, 1]
  let ll : Fin 3 → Fin 2 → ℕ := ![bumpCoord 0 0, bumpCoord 0 1, 0]
  have hSym := tractionScalarBlock_symbol_eq_conv (fun _ : Fin 3 => (1 : ℂ)) out jj ll input n hη
    (x 2) 0 (hg_m input) (hg_b input) (fun ξ => by
      simpa [out, jj, ll, Fin.sum_univ_three, one_mul] using
        symbol_div_zero input (lpAnnulus 2) ((2 : ℝ) ^ n) η (x 2) hη ξ) (projPlane x)
  have hX : toHalfSpace (projPlane x) (x 2) = x := by
    ext k; fin_cases k <;> rfl
  rw [hX, zero_mul] at hSym
  simp only [out, jj, ll, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul] at hSym
  have hSymRe := congrArg Complex.re hSym
  simp only [Complex.add_re, Complex.zero_re] at hSymRe
  exact hSymRe

private noncomputable def halfSpaceStressBlockEntry (n : ℤ) (η : ℝ) (g : Plane → Cartesian)
    (i j : Fin 3) (x : Cartesian) : ℝ :=
  stress η (halfSpaceTractionPressureBlock n η g x)
    (fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x) (basisVec3 j) i

private lemma tractionScalarBlock_re_hasFDerivAt (output : TractionComponent) (input : Fin 3)
    (n : ℤ) {η B_G : ℝ} (hη : 0 < η) (hBG : 0 ≤ B_G) (j : ℕ) (l : Fin 2 → ℕ)
    {G_c : Plane → ℂ} (hGm : AEStronglyMeasurable G_c volume) (hGb : ∀ w' : Plane, ‖G_c w'‖ ≤ B_G)
    (x : Cartesian) :
    DifferentiableAt ℝ
      (fun y => (tractionScalarBlock output input n η j l G_c y).re) x ∧
    (∀ k : Fin 2, fderiv ℝ (fun y => (tractionScalarBlock output input n η j l G_c y).re) x
        (basisVec3 k.castSucc) =
      (tractionScalarBlock output input n η j (bumpCoord l k) G_c x).re) ∧
    fderiv ℝ (fun y => (tractionScalarBlock output input n η j l G_c y).re) x (basisVec3 2) =
      (tractionScalarBlock output input n η (j + 1) l G_c x).re := by
  have hD := Complex.reCLM.hasFDerivAt.comp x
    ((tractionScalarBlock_hasFDerivAt output input n hη hBG j l hGm hGb x).differentiableAt.hasFDerivAt)
  refine ⟨hD.differentiableAt, ?_, ?_⟩
  · intro k
    have hp := tractionScalarBlock_partial_tangential output input n hη hBG j l hGm hGb k x
    change (fderiv ℝ (⇑Complex.reCLM ∘ tractionScalarBlock output input n η j l G_c) x)
      (basisVec3 k.castSucc) = _
    rw [hD.fderiv]
    exact congrArg Complex.re hp
  · have hp := tractionScalarBlock_partial_normal output input n hη hBG j l hGm hGb x
    change (fderiv ℝ (⇑Complex.reCLM ∘ tractionScalarBlock output input n η j l G_c) x)
      (basisVec3 2) = _
    rw [hD.fderiv]
    exact congrArg Complex.re hp

private lemma halfSpaceStressBlockEntry_eq_blocks (n : ℤ) {η B_G : ℝ}
    (hη : 0 < η) (hBG : 0 ≤ B_G) {g : Plane → Cartesian}
    (hg_m : ∀ input : Fin 3, AEStronglyMeasurable (fun w' => ((g w' input : ℝ) : ℂ)) volume)
    (hg_b : ∀ input : Fin 3, ∀ w' : Plane, ‖((g w' input : ℝ) : ℂ)‖ ≤ B_G)
    (i j : Fin 3) (x : Cartesian) :
    halfSpaceStressBlockEntry n η g i j x =
      -(if i = j then halfSpaceTractionPressureBlock n η g x else 0) +
        η * ((∑ input : Fin 3,
            (fderiv ℝ (tractionScalarBlock (velComp i) input n η 0 0
              (fun w' => ((g w' input : ℝ) : ℂ))) x (basisVec3 j)).re) +
          (∑ input : Fin 3,
            (fderiv ℝ (tractionScalarBlock (velComp j) input n η 0 0
              (fun w' => ((g w' input : ℝ) : ℂ))) x (basisVec3 i)).re)) := by
  unfold halfSpaceStressBlockEntry stress strain
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply]
  have hAdj : (ContinuousLinearMap.adjoint (fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x))
      (basisVec3 j) i =
      fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x (basisVec3 i) j := by
    have hb (v : Cartesian) (m : Fin 3) : ⟪v, basisVec3 m⟫_ℝ = v m := by
      simp [basisVec3, EuclideanSpace.inner_single_right]
    calc
      (ContinuousLinearMap.adjoint (fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x)) (basisVec3 j) i
          = ⟪(ContinuousLinearMap.adjoint (fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x)) (basisVec3 j),
              basisVec3 i⟫_ℝ := (hb _ i).symm
      _ = ⟪basisVec3 j, (fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x) (basisVec3 i)⟫_ℝ :=
            ContinuousLinearMap.adjoint_inner_left _ _ _
      _ = ⟪(fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x) (basisVec3 i), basisVec3 j⟫_ℝ :=
            real_inner_comm _ _
      _ = (fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x) (basisVec3 i) j := hb _ j
  have hb (a b : Fin 3) : basisVec3 b a = if a = b then 1 else 0 := by
    fin_cases a <;> fin_cases b <;> simp [basisVec3, EuclideanSpace.single]
  rw [hAdj, halfSpaceTractionVelocityBlock_partial_eq n hη hBG hg_m hg_b x i j,
    halfSpaceTractionVelocityBlock_partial_eq n hη hBG hg_m hg_b x j i, hb i j]
  split_ifs with hij
  · ring
  · ring

private def fin3Bump (k : Fin 3) : ℕ × (Fin 2 → ℕ) :=
  match k with
  | 0 => (0, bumpCoord 0 0)
  | 1 => (0, bumpCoord 0 1)
  | 2 => (1, 0)

private lemma tractionScalarBlock_div_mixed (n : ℤ) {η B_G : ℝ}
    (hη : 0 < η) (hBG : 0 ≤ B_G) {g : Plane → Cartesian}
    (hg_m : ∀ input : Fin 3, AEStronglyMeasurable (fun w' => ((g w' input : ℝ) : ℂ)) volume)
    (hg_b : ∀ input : Fin 3, ∀ w' : Plane, ‖((g w' input : ℝ) : ℂ)‖ ≤ B_G)
    (i input : Fin 3) (x : Cartesian) :
    (∑ j : Fin 3, fderiv ℝ (fun y => (tractionScalarBlock (velComp j) input n η
      (fin3Bump i).1 (fin3Bump i).2 (fun w' => ((g w' input : ℝ) : ℂ)) y).re) x (basisVec3 j)) = 0 := by
  have hStep (out : TractionComponent) (a : ℕ) (b : Fin 2 → ℕ) (k : Fin 3) :
      fderiv ℝ (fun y => (tractionScalarBlock out input n η a b (fun w' => ((g w' input : ℝ) : ℂ)) y).re) x (basisVec3 k) =
        match k with
        | 0 => (tractionScalarBlock out input n η a (bumpCoord b 0) (fun w' => ((g w' input : ℝ) : ℂ)) x).re
        | 1 => (tractionScalarBlock out input n η a (bumpCoord b 1) (fun w' => ((g w' input : ℝ) : ℂ)) x).re
        | 2 => (tractionScalarBlock out input n η (a + 1) b (fun w' => ((g w' input : ℝ) : ℂ)) x).re := by
    fin_cases k
    · exact (tractionScalarBlock_re_hasFDerivAt out input n hη hBG a b (hg_m input) (hg_b input) x).2.1 0
    · exact (tractionScalarBlock_re_hasFDerivAt out input n hη hBG a b (hg_m input) (hg_b input) x).2.1 1
    · exact (tractionScalarBlock_re_hasFDerivAt out input n hη hBG a b (hg_m input) (hg_b input) x).2.2
  have hX : toHalfSpace (projPlane x) (x 2) = x := by ext k; fin_cases k <;> rfl
  simp only [Fin.sum_univ_three, hStep]
  rw [← Complex.add_re, ← Complex.add_re]
  fin_cases i
  · have hSym := tractionScalarBlock_symbol_eq_conv
      (fun _ : Fin 3 => (1 : ℂ))
      (fun r : Fin 3 => match r with | 0 => .tangential 0 | 1 => .tangential 1 | 2 => .normal)
      (fun r : Fin 3 => match r with | 0 => 0 | 1 => 0 | 2 => 1)
      (fun r : Fin 3 => match r with
        | 0 => bumpCoord (bumpCoord 0 0) 0 | 1 => bumpCoord (bumpCoord 0 0) 1 | 2 => bumpCoord 0 0)
      input n hη (x 2) 0 (hg_m input) (hg_b input) (fun ξ => by
        by_cases hξ : ξ = 0
        · subst hξ; simp [tractionMatrixEntry_unfold]
        · have hξ' : ξ ≠ 0 := hξ
          simp only [Fin.sum_univ_three, one_mul, tractionMatrixEntry_unfold,
            dite_eq_left_of_eq_true (eq_true hξ')]
          have h0 := symbol_div_zero input (lpAnnulus 2) ((2 : ℝ) ^ n) η (x 2) hη ξ
          simp only [tractionMatrixEntry_unfold, dite_eq_left_of_eq_true (eq_true hξ'),
            tangentialDerivativeFactor_bump_zero, tangentialDerivativeFactor_zero, one_mul,
            iteratedDeriv_zero, iteratedDeriv_one, TractionComponent.mode] at h0
          have ht0 : tangentialDerivativeFactor (ofCartesian ξ hξ') (bumpCoord (bumpCoord 0 0) 0) =
              (Complex.I * ↑((ofCartesian ξ hξ').component 0)) *
                (Complex.I * ↑((ofCartesian ξ hξ').component 0)) := by
            simp [tangentialDerivativeFactor, bumpCoord, Fin.prod_univ_two, pow_two]
          have ht1 : tangentialDerivativeFactor (ofCartesian ξ hξ') (bumpCoord (bumpCoord 0 0) 1) =
              (Complex.I * ↑((ofCartesian ξ hξ').component 0)) *
                (Complex.I * ↑((ofCartesian ξ hξ').component 1)) := by
            simp [tangentialDerivativeFactor, bumpCoord, Fin.prod_univ_two]
          have ht2 : tangentialDerivativeFactor (ofCartesian ξ hξ') (bumpCoord 0 0) =
              Complex.I * ↑((ofCartesian ξ hξ').component 0) := by
            simp [tangentialDerivativeFactor, bumpCoord, Fin.prod_univ_two]
          simp only [ht0, ht1, ht2, iteratedDeriv_zero, iteratedDeriv_one, TractionComponent.mode]
          linear_combination (Complex.I * ↑((ofCartesian ξ hξ').component 0)) * h0)
      (projPlane x)
    rw [hX, zero_mul] at hSym
    simp only [Fin.sum_univ_three, one_mul] at hSym
    have hRe := congrArg Complex.re hSym
    simpa [fin3Bump, velComp, bumpCoord] using hRe
  · have hSym := tractionScalarBlock_symbol_eq_conv
      (fun _ : Fin 3 => (1 : ℂ))
      (fun r : Fin 3 => match r with | 0 => .tangential 0 | 1 => .tangential 1 | 2 => .normal)
      (fun r : Fin 3 => match r with | 0 => 0 | 1 => 0 | 2 => 1)
      (fun r : Fin 3 => match r with
        | 0 => bumpCoord (bumpCoord 0 1) 0 | 1 => bumpCoord (bumpCoord 0 1) 1 | 2 => bumpCoord 0 1)
      input n hη (x 2) 0 (hg_m input) (hg_b input) (fun ξ => by
        by_cases hξ : ξ = 0
        · subst hξ; simp [tractionMatrixEntry_unfold]
        · have hξ' : ξ ≠ 0 := hξ
          simp only [Fin.sum_univ_three, one_mul, tractionMatrixEntry_unfold,
            dite_eq_left_of_eq_true (eq_true hξ')]
          have h0 := symbol_div_zero input (lpAnnulus 2) ((2 : ℝ) ^ n) η (x 2) hη ξ
          simp only [tractionMatrixEntry_unfold, dite_eq_left_of_eq_true (eq_true hξ'),
            tangentialDerivativeFactor_bump_zero, tangentialDerivativeFactor_zero, one_mul,
            iteratedDeriv_zero, iteratedDeriv_one, TractionComponent.mode] at h0
          have ht0 : tangentialDerivativeFactor (ofCartesian ξ hξ') (bumpCoord (bumpCoord 0 1) 0) =
              (Complex.I * ↑((ofCartesian ξ hξ').component 1)) *
                (Complex.I * ↑((ofCartesian ξ hξ').component 0)) := by
            simp [tangentialDerivativeFactor, bumpCoord, Fin.prod_univ_two, mul_comm]
          have ht1 : tangentialDerivativeFactor (ofCartesian ξ hξ') (bumpCoord (bumpCoord 0 1) 1) =
              (Complex.I * ↑((ofCartesian ξ hξ').component 1)) *
                (Complex.I * ↑((ofCartesian ξ hξ').component 1)) := by
            simp [tangentialDerivativeFactor, bumpCoord, Fin.prod_univ_two, pow_two]
          have ht2 : tangentialDerivativeFactor (ofCartesian ξ hξ') (bumpCoord 0 1) =
              Complex.I * ↑((ofCartesian ξ hξ').component 1) := by
            simp [tangentialDerivativeFactor, bumpCoord, Fin.prod_univ_two]
          simp only [ht0, ht1, ht2, iteratedDeriv_zero, iteratedDeriv_one, TractionComponent.mode]
          linear_combination (Complex.I * ↑((ofCartesian ξ hξ').component 1)) * h0)
      (projPlane x)
    rw [hX, zero_mul] at hSym
    simp only [Fin.sum_univ_three, one_mul] at hSym
    have hRe := congrArg Complex.re hSym
    simpa [fin3Bump, velComp, bumpCoord] using hRe
  · have hSym := tractionScalarBlock_symbol_eq_conv
      (fun _ : Fin 3 => (1 : ℂ))
      (fun r : Fin 3 => match r with | 0 => .tangential 0 | 1 => .tangential 1 | 2 => .normal)
      (fun r : Fin 3 => match r with | 0 => 1 | 1 => 1 | 2 => 2)
      (fun r : Fin 3 => match r with | 0 => bumpCoord 0 0 | 1 => bumpCoord 0 1 | 2 => 0)
      input n hη (x 2) 0 (hg_m input) (hg_b input) (fun ξ => by
        by_cases hξ : ξ = 0
        · subst hξ; simp [tractionMatrixEntry_unfold]
        · have hξ' : ξ ≠ 0 := hξ
          simp only [Fin.sum_univ_three, one_mul, tractionMatrixEntry_unfold,
            dite_eq_left_of_eq_true (eq_true hξ'),
            tangentialDerivativeFactor_bump_zero, tangentialDerivativeFactor_zero, one_mul,
            iteratedDeriv_succ, iteratedDeriv_zero,
            TractionComponent.mode]
          have hDivFun : (fun y =>
              (Complex.I * ↑((ofCartesian ξ hξ').component 0) *
                tangentialVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input) 0 y +
              Complex.I * ↑((ofCartesian ξ hξ').component 1) *
                tangentialVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input) 1 y) +
              deriv (normalVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input)) y) = 0 := by
            funext y
            have hd := Lemma05FlatModes.divergence hη (ofCartesian ξ hξ') (inputG input) (inputg input) y
            rw [Fin.sum_univ_two] at hd
            exact hd
          have hDeriv0 : deriv (fun y =>
              (Complex.I * ↑((ofCartesian ξ hξ').component 0) *
                tangentialVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input) 0 y +
              Complex.I * ↑((ofCartesian ξ hξ').component 1) *
                tangentialVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input) 1 y) +
              deriv (normalVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input)) y) (x 2) = 0 := by
            rw [hDivFun]; simp
          have hDiffT (m : Fin 2) : DifferentiableAt ℝ
              (tangentialVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input) m) (x 2) := by
            unfold tangentialVelocity decayingMode; fun_prop
          have hDiffN : DifferentiableAt ℝ
              (deriv (normalVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input))) (x 2) := by
            have hEq : deriv (normalVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input)) =
                fun y : ℝ => (-(ofCartesian ξ hξ').rate • (normalA η (ofCartesian ξ hξ') (inputg input) +
                    normalB η (pressureAmplitude (ofCartesian ξ hξ') (inputG input) (inputg input)) * (y : ℂ)) +
                    normalB η (pressureAmplitude (ofCartesian ξ hξ') (inputG input) (inputg input))) *
                  Complex.exp (-((ofCartesian ξ hξ').rate : ℂ) * (y : ℂ)) := by
              funext y
              rw [normalVelocity, decayingMode_deriv]
              simp [decayingMode]
              ring
            rw [hEq]
            have hLin : DifferentiableAt ℝ (fun y : ℝ =>
                -(ofCartesian ξ hξ').rate • (normalA η (ofCartesian ξ hξ') (inputg input) +
                  normalB η (pressureAmplitude (ofCartesian ξ hξ') (inputG input) (inputg input)) * (y : ℂ)) +
                  normalB η (pressureAmplitude (ofCartesian ξ hξ') (inputG input) (inputg input))) (x 2) :=
              (((differentiableAt_const _).add
                ((differentiableAt_const _).mul Complex.ofRealCLM.differentiableAt)).const_smul
                (-(ofCartesian ξ hξ').rate)).add (differentiableAt_const _)
            have hExp : DifferentiableAt ℝ (fun y : ℝ =>
                Complex.exp (-((ofCartesian ξ hξ').rate : ℂ) * (y : ℂ))) (x 2) :=
              Complex.differentiableAt_exp.comp _
                ((differentiableAt_const _).mul Complex.ofRealCLM.differentiableAt)
            exact hLin.mul hExp
          have hT0 : DifferentiableAt ℝ (fun y => Complex.I * ↑((ofCartesian ξ hξ').component 0) *
              tangentialVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input) 0 y) (x 2) :=
            (hDiffT 0).const_mul _
          have hT1 : DifferentiableAt ℝ (fun y => Complex.I * ↑((ofCartesian ξ hξ').component 1) *
              tangentialVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input) 1 y) (x 2) :=
            (hDiffT 1).const_mul _
          rw [deriv_fun_add (hT0.fun_add hT1) hDiffN, deriv_fun_add hT0 hT1,
            deriv_const_mul _ (hDiffT 0), deriv_const_mul _ (hDiffT 1)] at hDeriv0
          calc
            lpAnnulus 2 (((2 : ℝ) ^ n)⁻¹ • ξ) *
                (Complex.I * ↑((ofCartesian ξ hξ').component 0) *
                  deriv (tangentialVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input) 0) (x 2)) +
              lpAnnulus 2 (((2 : ℝ) ^ n)⁻¹ • ξ) *
                (Complex.I * ↑((ofCartesian ξ hξ').component 1) *
                  deriv (tangentialVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input) 1) (x 2)) +
              lpAnnulus 2 (((2 : ℝ) ^ n)⁻¹ • ξ) *
                deriv (deriv (normalVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input))) (x 2)
                = lpAnnulus 2 (((2 : ℝ) ^ n)⁻¹ • ξ) *
                    (Complex.I * ↑((ofCartesian ξ hξ').component 0) *
                        deriv (tangentialVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input) 0) (x 2) +
                      Complex.I * ↑((ofCartesian ξ hξ').component 1) *
                        deriv (tangentialVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input) 1) (x 2) +
                      deriv (deriv (normalVelocity η (ofCartesian ξ hξ') (inputG input) (inputg input))) (x 2)) := by
                  ring
            _ = lpAnnulus 2 (((2 : ℝ) ^ n)⁻¹ • ξ) * 0 := by rw [hDeriv0]
            _ = 0 := mul_zero _
            _ = 0 * lpAnnulus 2 (((2 : ℝ) ^ n)⁻¹ • ξ) := (zero_mul _).symm)
      (projPlane x)
    rw [hX, zero_mul] at hSym
    simp only [Fin.sum_univ_three, one_mul] at hSym
    have hRe := congrArg Complex.re hSym
    simpa [fin3Bump, velComp] using hRe

private lemma re_neg_ofReal_mul (r : ℝ) (z : ℂ) : ((-(r : ℂ)) * z).re = -r * z.re := by
  simp

private lemma re_neg_two_ofReal_mul (r : ℝ) (z : ℂ) :
    ((-(2 * (r : ℂ))) * z).re = -(2 * r) * z.re := by
  simp

private lemma tractionScalarBlock_momentum_zero (n : ℤ) {η B_G : ℝ}
    (hη : 0 < η) (hBG : 0 ≤ B_G) {g : Plane → Cartesian}
    (hg_m : ∀ input : Fin 3, AEStronglyMeasurable (fun w' => ((g w' input : ℝ) : ℂ)) volume)
    (hg_b : ∀ input : Fin 3, ∀ w' : Plane, ‖((g w' input : ℝ) : ℂ)‖ ≤ B_G)
    (i input : Fin 3) (x : Cartesian) :
    -(tractionScalarBlock .pressure input n η (fin3Bump i).1 (fin3Bump i).2
        (fun w' => ((g w' input : ℝ) : ℂ)) x).re +
      η * (∑ j : Fin 3, fderiv ℝ (fun y => (tractionScalarBlock (velComp i) input n η
        (fin3Bump j).1 (fin3Bump j).2 (fun w' => ((g w' input : ℝ) : ℂ)) y).re) x (basisVec3 j)) = 0 := by
  have hStep (out : TractionComponent) (a : ℕ) (b : Fin 2 → ℕ) (k : Fin 3) :
      fderiv ℝ (fun y => (tractionScalarBlock out input n η a b (fun w' => ((g w' input : ℝ) : ℂ)) y).re) x (basisVec3 k) =
        match k with
        | 0 => (tractionScalarBlock out input n η a (bumpCoord b 0) (fun w' => ((g w' input : ℝ) : ℂ)) x).re
        | 1 => (tractionScalarBlock out input n η a (bumpCoord b 1) (fun w' => ((g w' input : ℝ) : ℂ)) x).re
        | 2 => (tractionScalarBlock out input n η (a + 1) b (fun w' => ((g w' input : ℝ) : ℂ)) x).re := by
    fin_cases k
    · exact (tractionScalarBlock_re_hasFDerivAt out input n hη hBG a b (hg_m input) (hg_b input) x).2.1 0
    · exact (tractionScalarBlock_re_hasFDerivAt out input n hη hBG a b (hg_m input) (hg_b input) x).2.1 1
    · exact (tractionScalarBlock_re_hasFDerivAt out input n hη hBG a b (hg_m input) (hg_b input) x).2.2
  have hX : toHalfSpace (projPlane x) (x 2) = x := by ext k; fin_cases k <;> rfl
  simp only [Fin.sum_univ_three, hStep]
  let coeffs : Fin 4 → ℂ := fun r => match r with | 0 => -(η : ℂ) | 1 => -(η : ℂ) | 2 => -(η : ℂ) | 3 => 1
  let outs : Fin 4 → TractionComponent := fun r => match r with
    | 0 => velComp i | 1 => velComp i | 2 => velComp i | 3 => .pressure
  let jjs : Fin 4 → ℕ := fun r => match r with | 0 => 2 | 1 => 0 | 2 => 0 | 3 => (fin3Bump i).1
  let lls : Fin 4 → Fin 2 → ℕ := fun r => match r with
    | 0 => 0 | 1 => bumpCoord (bumpCoord 0 0) 0 | 2 => bumpCoord (bumpCoord 0 1) 1 | 3 => (fin3Bump i).2
  have hSym := tractionScalarBlock_symbol_eq_conv coeffs outs jjs lls input n hη (x 2) 0
    (hg_m input) (hg_b input) (fun ξ => by
      fin_cases i
      · simpa [coeffs, outs, jjs, lls, Fin.sum_univ_four, fin3Bump, velComp, mul_add] using
          symbol_momentum_tangential input 0 (lpAnnulus 2) ((2 : ℝ) ^ n) η (x 2) hη ξ
      · simpa [coeffs, outs, jjs, lls, Fin.sum_univ_four, fin3Bump, velComp, mul_add] using
          symbol_momentum_tangential input 1 (lpAnnulus 2) ((2 : ℝ) ^ n) η (x 2) hη ξ
      · simpa [coeffs, outs, jjs, lls, Fin.sum_univ_four, fin3Bump, velComp, mul_add] using
          symbol_momentum_normal input (lpAnnulus 2) ((2 : ℝ) ^ n) η (x 2) hη ξ)
    (projPlane x)
  rw [hX, zero_mul] at hSym
  have hRe := congrArg (fun z : ℂ => -z.re) hSym
  simp only [coeffs, outs, jjs, lls, Fin.sum_univ_four, one_mul,
    Complex.add_re, re_neg_ofReal_mul, Complex.zero_re, neg_zero] at hRe
  fin_cases i <;>
    (simp only [fin3Bump, velComp, bumpCoord, Nat.reduceAdd] at hRe ⊢; linear_combination hRe)

private lemma halfSpaceStressBlockEntry_hasDeriv_div_zero (n : ℤ) {η B_G : ℝ}
    (hη : 0 < η) (hBG : 0 ≤ B_G) {g : Plane → Cartesian}
    (hg_m : ∀ input : Fin 3, AEStronglyMeasurable (fun w' => ((g w' input : ℝ) : ℂ)) volume)
    (hg_b : ∀ input : Fin 3, ∀ w' : Plane, ‖((g w' input : ℝ) : ℂ)‖ ≤ B_G)
    (i : Fin 3) (x : Cartesian) :
    (∀ j : Fin 3, DifferentiableAt ℝ (halfSpaceStressBlockEntry n η g i j) x) ∧
    (∑ j : Fin 3, fderiv ℝ (halfSpaceStressBlockEntry n η g i j) x (basisVec3 j)) = 0 := by
  let g_c (input : Fin 3) : Plane → ℂ := fun w' => ((g w' input : ℝ) : ℂ)
  have hScal (out : TractionComponent) (input : Fin 3) (a : ℕ) (b : Fin 2 → ℕ) :
      DifferentiableAt ℝ (fun y => (tractionScalarBlock out input n η a b (g_c input) y).re) x :=
    (tractionScalarBlock_re_hasFDerivAt out input n hη hBG a b (hg_m input) (hg_b input) x).1
  have hQ_diff : DifferentiableAt ℝ (halfSpaceTractionPressureBlock n η g) x := by
    have hEq : halfSpaceTractionPressureBlock n η g = fun y => ∑ input : Fin 3,
        (tractionScalarBlock .pressure input n η 0 0 (g_c input) y).re :=
      funext (halfSpaceTractionPressureBlock_eq_sum n η g)
    rw [hEq]
    exact DifferentiableAt.fun_sum fun input _ => hScal .pressure input 0 0
  have hVelPart_eq (m k : Fin 3) (y : Cartesian) :
      (∑ input : Fin 3, (fderiv ℝ (tractionScalarBlock (velComp m) input n η 0 0 (g_c input))
          y (basisVec3 k)).re) =
        ∑ input : Fin 3, (tractionScalarBlock (velComp m) input n η (fin3Bump k).1
          (fin3Bump k).2 (g_c input) y).re := by
    refine Finset.sum_congr rfl fun input _ => ?_
    fin_cases k
    · exact congrArg Complex.re (tractionScalarBlock_partial_tangential (velComp m) input n hη hBG 0 0
        (hg_m input) (hg_b input) 0 y)
    · exact congrArg Complex.re (tractionScalarBlock_partial_tangential (velComp m) input n hη hBG 0 0
        (hg_m input) (hg_b input) 1 y)
    · exact congrArg Complex.re (tractionScalarBlock_partial_normal (velComp m) input n hη hBG 0 0
        (hg_m input) (hg_b input) y)
  have hStress_eq (j : Fin 3) : halfSpaceStressBlockEntry n η g i j = fun y =>
      -(if i = j then halfSpaceTractionPressureBlock n η g y else 0) +
        η * ((∑ input : Fin 3, (tractionScalarBlock (velComp i) input n η (fin3Bump j).1
              (fin3Bump j).2 (g_c input) y).re) +
            (∑ input : Fin 3, (tractionScalarBlock (velComp j) input n η (fin3Bump i).1
              (fin3Bump i).2 (g_c input) y).re)) := by
    funext y
    rw [halfSpaceStressBlockEntry_eq_blocks n hη hBG hg_m hg_b i j y,
      hVelPart_eq i j y, hVelPart_eq j i y]
  have hDiff (j : Fin 3) : DifferentiableAt ℝ (halfSpaceStressBlockEntry n η g i j) x := by
    rw [hStress_eq j]
    have hP : DifferentiableAt ℝ (fun y => -(if i = j then halfSpaceTractionPressureBlock n η g y else 0)) x := by
      by_cases hij : i = j
      · simpa [hij] using hQ_diff.neg
      · simp [hij]
    have hV1 : DifferentiableAt ℝ (fun y => ∑ input : Fin 3,
        (tractionScalarBlock (velComp i) input n η (fin3Bump j).1 (fin3Bump j).2 (g_c input) y).re) x :=
      DifferentiableAt.fun_sum fun input _ => hScal (velComp i) input _ _
    have hV2 : DifferentiableAt ℝ (fun y => ∑ input : Fin 3,
        (tractionScalarBlock (velComp j) input n η (fin3Bump i).1 (fin3Bump i).2 (g_c input) y).re) x :=
      DifferentiableAt.fun_sum fun input _ => hScal (velComp j) input _ _
    exact hP.add ((hV1.add hV2).const_mul η)
  refine ⟨hDiff, ?_⟩
  have hFd (j : Fin 3) : fderiv ℝ (halfSpaceStressBlockEntry n η g i j) x (basisVec3 j) =
      -(if i = j then fderiv ℝ (halfSpaceTractionPressureBlock n η g) x (basisVec3 j) else 0) +
        η * ((∑ input : Fin 3, fderiv ℝ (fun y => (tractionScalarBlock (velComp i) input n η
              (fin3Bump j).1 (fin3Bump j).2 (g_c input) y).re) x (basisVec3 j)) +
            (∑ input : Fin 3, fderiv ℝ (fun y => (tractionScalarBlock (velComp j) input n η
              (fin3Bump i).1 (fin3Bump i).2 (g_c input) y).re) x (basisVec3 j))) := by
    rw [hStress_eq j]
    let Pfn := fun y => -(if i = j then halfSpaceTractionPressureBlock n η g y else 0)
    let V1fn := fun y => ∑ input : Fin 3,
      (tractionScalarBlock (velComp i) input n η (fin3Bump j).1 (fin3Bump j).2 (g_c input) y).re
    let V2fn := fun y => ∑ input : Fin 3,
      (tractionScalarBlock (velComp j) input n η (fin3Bump i).1 (fin3Bump i).2 (g_c input) y).re
    have hP : DifferentiableAt ℝ Pfn x := by
      by_cases hij : i = j
      · simpa [Pfn, hij] using hQ_diff.neg
      · simp [Pfn, hij]
    have hV1 : DifferentiableAt ℝ V1fn x :=
      DifferentiableAt.fun_sum fun input _ => hScal (velComp i) input _ _
    have hV2 : DifferentiableAt ℝ V2fn x :=
      DifferentiableAt.fun_sum fun input _ => hScal (velComp j) input _ _
    change fderiv ℝ (fun y => Pfn y + η * (V1fn y + V2fn y)) x (basisVec3 j) = _
    rw [fderiv_fun_add hP ((hV1.fun_add hV2).const_mul η), fderiv_const_mul (hV1.fun_add hV2),
      fderiv_fun_add hV1 hV2]
    have hP_f : fderiv ℝ Pfn x (basisVec3 j) =
        -(if i = j then fderiv ℝ (halfSpaceTractionPressureBlock n η g) x (basisVec3 j) else 0) := by
      by_cases hij : i = j
      · simp [Pfn, hij, fderiv_fun_neg]
      · simp [Pfn, hij]
    have hf1 : fderiv ℝ V1fn x = ∑ input : Fin 3, fderiv ℝ (fun y =>
        (tractionScalarBlock (velComp i) input n η (fin3Bump j).1 (fin3Bump j).2 (g_c input) y).re) x :=
      fderiv_fun_sum fun input _ => hScal (velComp i) input _ _
    have hf2 : fderiv ℝ V2fn x = ∑ input : Fin 3, fderiv ℝ (fun y =>
        (tractionScalarBlock (velComp j) input n η (fin3Bump i).1 (fin3Bump i).2 (g_c input) y).re) x :=
      fderiv_fun_sum fun input _ => hScal (velComp j) input _ _
    simp only [add_apply, smul_apply, smul_eq_mul,
      hP_f, hf1, hf2, FunLike.coe_sum, Finset.sum_apply]
  simp_rw [hFd]
  have hQ_eq : fderiv ℝ (halfSpaceTractionPressureBlock n η g) x (basisVec3 i) =
      ∑ input : Fin 3, (tractionScalarBlock .pressure input n η (fin3Bump i).1 (fin3Bump i).2
        (g_c input) x).re := by
    have hEq : halfSpaceTractionPressureBlock n η g = fun z => ∑ input : Fin 3,
        (tractionScalarBlock .pressure input n η 0 0 (g_c input) z).re :=
      funext (halfSpaceTractionPressureBlock_eq_sum n η g)
    have hf : fderiv ℝ (halfSpaceTractionPressureBlock n η g) x =
        ∑ input : Fin 3, fderiv ℝ (fun z => (tractionScalarBlock .pressure input n η 0 0 (g_c input) z).re) x := by
      rw [hEq]
      exact fderiv_fun_sum fun input _ =>
        (tractionScalarBlock_re_hasFDerivAt .pressure input n hη hBG 0 0 (hg_m input) (hg_b input) x).1
    rw [hf]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun input _ => ?_
    fin_cases i
    · exact (tractionScalarBlock_re_hasFDerivAt .pressure input n hη hBG 0 0 (hg_m input) (hg_b input) x).2.1 0
    · exact (tractionScalarBlock_re_hasFDerivAt .pressure input n hη hBG 0 0 (hg_m input) (hg_b input) x).2.1 1
    · exact (tractionScalarBlock_re_hasFDerivAt .pressure input n hη hBG 0 0 (hg_m input) (hg_b input) x).2.2
  have hP_sum : (∑ j : Fin 3, -(if i = j then fderiv ℝ (halfSpaceTractionPressureBlock n η g) x (basisVec3 j) else 0)) =
      -(∑ input : Fin 3, (tractionScalarBlock .pressure input n η (fin3Bump i).1 (fin3Bump i).2 (g_c input) x).re) := by
    rw [Finset.sum_neg_distrib, Finset.sum_ite_eq]
    simp [Finset.mem_univ, hQ_eq]
  rw [Finset.sum_add_distrib, hP_sum, ← Finset.mul_sum]
  simp_rw [Finset.sum_add_distrib]
  have hSw1 : (∑ j : Fin 3, ∑ input : Fin 3, fderiv ℝ (fun y => (tractionScalarBlock (velComp i) input n η
      (fin3Bump j).1 (fin3Bump j).2 (g_c input) y).re) x (basisVec3 j)) =
      ∑ input : Fin 3, ∑ j : Fin 3, fderiv ℝ (fun y => (tractionScalarBlock (velComp i) input n η
        (fin3Bump j).1 (fin3Bump j).2 (g_c input) y).re) x (basisVec3 j) := Finset.sum_comm
  have hSw2 : (∑ j : Fin 3, ∑ input : Fin 3, fderiv ℝ (fun y => (tractionScalarBlock (velComp j) input n η
      (fin3Bump i).1 (fin3Bump i).2 (g_c input) y).re) x (basisVec3 j)) =
      ∑ input : Fin 3, ∑ j : Fin 3, fderiv ℝ (fun y => (tractionScalarBlock (velComp j) input n η
        (fin3Bump i).1 (fin3Bump i).2 (g_c input) y).re) x (basisVec3 j) := Finset.sum_comm
  rw [hSw1, hSw2, mul_add, ← add_assoc, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  have hZ1 : (∑ input : Fin 3, (-(tractionScalarBlock .pressure input n η (fin3Bump i).1 (fin3Bump i).2
      (g_c input) x).re + η * ∑ j : Fin 3, fderiv ℝ (fun y => (tractionScalarBlock (velComp i) input n η
        (fin3Bump j).1 (fin3Bump j).2 (g_c input) y).re) x (basisVec3 j))) = 0 :=
    Finset.sum_eq_zero fun input _ => tractionScalarBlock_momentum_zero n hη hBG hg_m hg_b i input x
  have hZ2 : (∑ input : Fin 3, ∑ j : Fin 3, fderiv ℝ (fun y => (tractionScalarBlock (velComp j) input n η
      (fin3Bump i).1 (fin3Bump i).2 (g_c input) y).re) x (basisVec3 j)) = 0 :=
    Finset.sum_eq_zero fun input _ => tractionScalarBlock_div_mixed n hη hBG hg_m hg_b i input x
  dsimp only [g_c] at hZ1 hZ2 ⊢
  rw [hZ1, hZ2, mul_zero, zero_add]

private lemma halfSpaceStressBlockEntry_boundary_traction (n : ℤ) {η B_G : ℝ}
    (hη : 0 < η) (hBG : 0 ≤ B_G) {g : Plane → Cartesian}
    (hg_m : ∀ input : Fin 3, AEStronglyMeasurable (fun w' => ((g w' input : ℝ) : ℂ)) volume)
    (hg_b : ∀ input : Fin 3, ∀ w' : Plane, ‖((g w' input : ℝ) : ℂ)‖ ≤ B_G)
    (i : Fin 3) (z' : Plane) :
    -(halfSpaceStressBlockEntry n η g i 2 (toHalfSpace z' 0)) =
      (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
        (fun w' => ((g w' i : ℝ) : ℂ)) z').re := by
  let g_c (input : Fin 3) : Plane → ℂ := fun w' => ((g w' input : ℝ) : ℂ)
  rw [halfSpaceStressBlockEntry_eq_blocks n hη hBG hg_m hg_b i 2 (toHalfSpace z' 0)]
  fin_cases i
  · -- i = 0
    have hTerm (input : Fin 3) :
        -η * ((tractionScalarBlock (.tangential 0) input n η 1 0 (g_c input) (toHalfSpace z' 0)).re +
          (tractionScalarBlock .normal input n η 0 (bumpCoord 0 0) (g_c input) (toHalfSpace z' 0)).re) =
        (inputG input 0 * planarConvolution
          (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ)) (g_c input) z').re := by
      have hSym := tractionScalarBlock_symbol_eq_conv
        (fun _ : Fin 2 => -(η : ℂ))
        (fun r : Fin 2 => match r with | 0 => .tangential 0 | 1 => .normal)
        (fun r : Fin 2 => match r with | 0 => 1 | 1 => 0)
        (fun r : Fin 2 => match r with | 0 => 0 | 1 => bumpCoord 0 0)
        input n hη 0 (inputG input 0) (hg_m input) (hg_b input) (fun ξ => by
          simpa [Fin.sum_univ_two, ← mul_add] using
            symbol_traction_tangential input 0 ((2 : ℝ) ^ n) η hη ξ) z'
      have hRe := congrArg Complex.re hSym
      simp only [Fin.sum_univ_two, Complex.add_re, re_neg_ofReal_mul] at hRe
      fin_cases input
      · rw [show inputG ⟨0, by decide⟩ 0 = 1 from rfl, one_mul] at hRe ⊢; linear_combination hRe
      · rw [show inputG ⟨1, by decide⟩ 0 = 0 from rfl, zero_mul, Complex.zero_re] at hRe ⊢; linear_combination hRe
      · rw [show inputG ⟨2, by decide⟩ 0 = 0 from rfl, zero_mul, Complex.zero_re] at hRe ⊢; linear_combination hRe
    have hSum01 : -( -(if (0 : Fin 3) = 2 then halfSpaceTractionPressureBlock n η g (toHalfSpace z' 0) else 0) +
        η * ((∑ input : Fin 3, (fderiv ℝ (tractionScalarBlock (velComp 0) input n η 0 0
            (fun w' => ((g w' input : ℝ) : ℂ))) (toHalfSpace z' 0) (basisVec3 2)).re) +
          (∑ input : Fin 3, (fderiv ℝ (tractionScalarBlock (velComp 2) input n η 0 0
            (fun w' => ((g w' input : ℝ) : ℂ))) (toHalfSpace z' 0) (basisVec3 0)).re))) =
        ∑ input : Fin 3, (-η * ((tractionScalarBlock (.tangential 0) input n η 1 0 (g_c input) (toHalfSpace z' 0)).re +
          (tractionScalarBlock .normal input n η 0 (bumpCoord 0 0) (g_c input) (toHalfSpace z' 0)).re)) := by
      simp only [Fin.reduceEq, ↓reduceIte, neg_zero, zero_add, ← Finset.sum_add_distrib,
        Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun input _ => ?_
      dsimp only [g_c]; simp only [velComp]
      have hP0 := tractionScalarBlock_partial_normal (.tangential 0) input n hη hBG 0 0 (hg_m input) (hg_b input) (toHalfSpace z' 0)
      have hP2 := tractionScalarBlock_partial_tangential .normal input n hη hBG 0 0 (hg_m input) (hg_b input) 0 (toHalfSpace z' 0)
      change _ = tractionScalarBlock (.tangential 0) input n η 1 0 (fun w' => ((g w' input : ℝ) : ℂ)) (toHalfSpace z' 0) at hP0
      change fderiv ℝ (tractionScalarBlock .normal input n η 0 0 (fun w' => ((g w' input : ℝ) : ℂ))) (toHalfSpace z' 0) (basisVec3 0) =
        tractionScalarBlock .normal input n η 0 (bumpCoord 0 0) (fun w' => ((g w' input : ℝ) : ℂ)) (toHalfSpace z' 0) at hP2
      rw [hP0, hP2]; ring
    refine Eq.trans hSum01 ?_
    simp_rw [hTerm, Fin.sum_univ_three, inputG]
    simp [g_c]
  · -- i = 1
    have hTerm (input : Fin 3) :
        -η * ((tractionScalarBlock (.tangential 1) input n η 1 0 (g_c input) (toHalfSpace z' 0)).re +
          (tractionScalarBlock .normal input n η 0 (bumpCoord 0 1) (g_c input) (toHalfSpace z' 0)).re) =
        (inputG input 1 * planarConvolution
          (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ)) (g_c input) z').re := by
      have hSym := tractionScalarBlock_symbol_eq_conv
        (fun _ : Fin 2 => -(η : ℂ))
        (fun r : Fin 2 => match r with | 0 => .tangential 1 | 1 => .normal)
        (fun r : Fin 2 => match r with | 0 => 1 | 1 => 0)
        (fun r : Fin 2 => match r with | 0 => 0 | 1 => bumpCoord 0 1)
        input n hη 0 (inputG input 1) (hg_m input) (hg_b input) (fun ξ => by
          simpa [Fin.sum_univ_two, ← mul_add] using
            symbol_traction_tangential input 1 ((2 : ℝ) ^ n) η hη ξ) z'
      have hRe := congrArg Complex.re hSym
      simp only [Fin.sum_univ_two, Complex.add_re, re_neg_ofReal_mul] at hRe
      fin_cases input
      · rw [show inputG ⟨0, by decide⟩ 1 = 0 from rfl, zero_mul, Complex.zero_re] at hRe ⊢; linear_combination hRe
      · rw [show inputG ⟨1, by decide⟩ 1 = 1 from rfl, one_mul] at hRe ⊢; linear_combination hRe
      · rw [show inputG ⟨2, by decide⟩ 1 = 0 from rfl, zero_mul, Complex.zero_re] at hRe ⊢; linear_combination hRe
    have hSum01 : -( -(if (1 : Fin 3) = 2 then halfSpaceTractionPressureBlock n η g (toHalfSpace z' 0) else 0) +
        η * ((∑ input : Fin 3, (fderiv ℝ (tractionScalarBlock (velComp 1) input n η 0 0
            (fun w' => ((g w' input : ℝ) : ℂ))) (toHalfSpace z' 0) (basisVec3 2)).re) +
          (∑ input : Fin 3, (fderiv ℝ (tractionScalarBlock (velComp 2) input n η 0 0
            (fun w' => ((g w' input : ℝ) : ℂ))) (toHalfSpace z' 0) (basisVec3 1)).re))) =
        ∑ input : Fin 3, (-η * ((tractionScalarBlock (.tangential 1) input n η 1 0 (g_c input) (toHalfSpace z' 0)).re +
          (tractionScalarBlock .normal input n η 0 (bumpCoord 0 1) (g_c input) (toHalfSpace z' 0)).re)) := by
      simp only [Fin.reduceEq, ↓reduceIte, neg_zero, zero_add, ← Finset.sum_add_distrib,
        Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun input _ => ?_
      dsimp only [g_c]; simp only [velComp]
      have hP1 := tractionScalarBlock_partial_normal (.tangential 1) input n hη hBG 0 0 (hg_m input) (hg_b input) (toHalfSpace z' 0)
      have hP2 := tractionScalarBlock_partial_tangential .normal input n hη hBG 0 0 (hg_m input) (hg_b input) 1 (toHalfSpace z' 0)
      change _ = tractionScalarBlock (.tangential 1) input n η 1 0 (fun w' => ((g w' input : ℝ) : ℂ)) (toHalfSpace z' 0) at hP1
      change fderiv ℝ (tractionScalarBlock .normal input n η 0 0 (fun w' => ((g w' input : ℝ) : ℂ))) (toHalfSpace z' 0) (basisVec3 1) =
        tractionScalarBlock .normal input n η 0 (bumpCoord 0 1) (fun w' => ((g w' input : ℝ) : ℂ)) (toHalfSpace z' 0) at hP2
      rw [hP1, hP2]; ring
    refine Eq.trans hSum01 ?_
    simp_rw [hTerm, Fin.sum_univ_three, inputG]
    simp [g_c]
  · -- i = 2
    have hTerm (input : Fin 3) :
        (tractionScalarBlock .pressure input n η 0 0 (g_c input) (toHalfSpace z' 0)).re -
          2 * η * (tractionScalarBlock .normal input n η 1 0 (g_c input) (toHalfSpace z' 0)).re =
        (inputg input * planarConvolution
          (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ)) (g_c input) z').re := by
      have hSym := tractionScalarBlock_symbol_eq_conv
        (fun r : Fin 2 => match r with | 0 => (1 : ℂ) | 1 => -(2 * (η : ℂ)))
        (fun r : Fin 2 => match r with | 0 => .pressure | 1 => .normal)
        (fun r : Fin 2 => match r with | 0 => 0 | 1 => 1)
        (fun _ : Fin 2 => 0)
        input n hη 0 (inputg input) (hg_m input) (hg_b input) (fun ξ => by
          simpa [Fin.sum_univ_two, one_mul, neg_mul, sub_eq_add_neg] using
            symbol_traction_normal input ((2 : ℝ) ^ n) η hη ξ) z'
      have hRe := congrArg Complex.re hSym
      simp only [Fin.sum_univ_two, one_mul, Complex.add_re, re_neg_two_ofReal_mul] at hRe
      fin_cases input
      · rw [show inputg ⟨0, by decide⟩ = 0 from rfl, zero_mul, Complex.zero_re] at hRe ⊢; linear_combination hRe
      · rw [show inputg ⟨1, by decide⟩ = 0 from rfl, zero_mul, Complex.zero_re] at hRe ⊢; linear_combination hRe
      · rw [show inputg ⟨2, by decide⟩ = 1 from rfl, one_mul] at hRe ⊢; linear_combination hRe
    have hSum2 : -( -(if (2 : Fin 3) = 2 then halfSpaceTractionPressureBlock n η g (toHalfSpace z' 0) else 0) +
        η * ((∑ input : Fin 3, (fderiv ℝ (tractionScalarBlock (velComp 2) input n η 0 0
            (fun w' => ((g w' input : ℝ) : ℂ))) (toHalfSpace z' 0) (basisVec3 2)).re) +
          (∑ input : Fin 3, (fderiv ℝ (tractionScalarBlock (velComp 2) input n η 0 0
            (fun w' => ((g w' input : ℝ) : ℂ))) (toHalfSpace z' 0) (basisVec3 2)).re))) =
        ∑ input : Fin 3, ((tractionScalarBlock .pressure input n η 0 0 (g_c input) (toHalfSpace z' 0)).re -
          2 * η * (tractionScalarBlock .normal input n η 1 0 (g_c input) (toHalfSpace z' 0)).re) := by
      simp only [↓reduceIte, halfSpaceTractionPressureBlock_eq_sum, velComp]
      have hP2 (input : Fin 3) := tractionScalarBlock_partial_normal .normal input n hη hBG 0 0
        (hg_m input) (hg_b input) (toHalfSpace z' 0)
      simp_rw [hP2]
      dsimp only [g_c]
      simp only [Nat.zero_add, Complex.reCLM_apply]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      have hMul : (∑ input : Fin 3, η * ((tractionScalarBlock .normal input n η 1 0
            (fun w' => ((g w' input : ℝ) : ℂ)) (toHalfSpace z' 0)).re +
          (tractionScalarBlock .normal input n η 1 0
            (fun w' => ((g w' input : ℝ) : ℂ)) (toHalfSpace z' 0)).re)) =
          ∑ input : Fin 3, 2 * η * (tractionScalarBlock .normal input n η 1 0
            (fun w' => ((g w' input : ℝ) : ℂ)) (toHalfSpace z' 0)).re := by
        refine Finset.sum_congr rfl fun input _ => by ring
      rw [hMul, neg_add_rev, neg_neg, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Eq.trans hSum2 ?_
    simp_rw [hTerm, Fin.sum_univ_three, inputg]
    simp [g_c]

-- Boundary convolution convergence for C^∞_c data on Plane
private lemma lpAnnulus_Ico_sum (N : ℕ) (ξ : Plane) :
    (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), lpAnnulus 2 (((2 : ℝ) ^ n)⁻¹ • ξ)) =
      ((lpCutoff 2 (((2 : ℝ) ^ (N : ℤ))⁻¹ • ξ) : ℝ) : ℂ) -
        ((lpCutoff 2 (((2 : ℝ) ^ (-(N : ℤ)))⁻¹ • ξ) : ℝ) : ℂ) := by
  let f (k : ℤ) : ℂ := ((lpCutoff 2 (((2 : ℝ) ^ k)⁻¹ • ξ) : ℝ) : ℂ)
  have hStep (n : ℤ) : lpAnnulus 2 (((2 : ℝ) ^ n)⁻¹ • ξ) = f (n + 1) - f n := by
    have hEq : ((2 : ℝ)⁻¹ • (((2 : ℝ) ^ n)⁻¹ • ξ)) = (((2 : ℝ) ^ (n + 1))⁻¹ • ξ) := by
      rw [smul_smul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_inv,
        mul_comm ((2 : ℝ) ^ n)⁻¹]
    simp [lpAnnulus, f, hEq]
  simp_rw [hStep]
  induction N with
  | zero => simp
  | succ N ih =>
    have hSplit : Finset.Ico (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N + 1 : ℕ) : ℤ)) (insert (N : ℤ) (Finset.Ico (-(N : ℤ)) (N : ℤ))) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      push_cast
      omega
    have h1 : (-((N + 1 : ℕ) : ℤ)) ∉ insert (N : ℤ) (Finset.Ico (-(N : ℤ)) (N : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Ico]; push_cast; omega
    have h2 : (N : ℤ) ∉ Finset.Ico (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Ico]; omega
    rw [hSplit, Finset.sum_insert h1, Finset.sum_insert h2, ih]
    have hNeg : -((N + 1 : ℕ) : ℤ) + 1 = -(N : ℤ) := by push_cast; ring
    have hPos : (N : ℤ) + 1 = ((N + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hNeg, hPos]
    ring

private lemma lpAnnulus_Ico_norm_le (N : ℕ) (ξ : Plane) :
    ‖∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), lpAnnulus 2 (((2 : ℝ) ^ n)⁻¹ • ξ)‖ ≤ 2 := by
  rw [lpAnnulus_Ico_sum]
  have h1 : ‖((lpCutoff 2 (((2 : ℝ) ^ (N : ℤ))⁻¹ • ξ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (lpCutoff_nonneg 2 _)]
    exact lpCutoff_le_one 2 _
  have h2 : ‖((lpCutoff 2 (((2 : ℝ) ^ (-(N : ℤ)))⁻¹ • ξ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (lpCutoff_nonneg 2 _)]
    exact lpCutoff_le_one 2 _
  exact (norm_sub_le _ _).trans (by linarith)

private lemma lpAnnulus_Ico_tendsto {ξ : Plane} (hξ : ξ ≠ 0) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), lpAnnulus 2 (((2 : ℝ) ^ n)⁻¹ • ξ))
      atTop (𝓝 1) := by
  simp_rw [lpAnnulus_Ico_sum]
  have hNorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  obtain ⟨N₁, hN₁⟩ := pow_unbounded_of_one_lt ‖ξ‖ (by norm_num : (1 : ℝ) < 2)
  obtain ⟨N₂, hN₂⟩ := pow_unbounded_of_one_lt (2 / ‖ξ‖) (by norm_num : (1 : ℝ) < 2)
  refine tendsto_atTop_of_eventually_const (i₀ := max N₁ N₂) fun N hN => ?_
  have hA : ‖ξ‖ ≤ (2 : ℝ) ^ N := by
    have := hN₁.le.trans (pow_le_pow_right₀ (by norm_num) (le_trans (le_max_left _ _) hN))
    exact this
  have hB : 2 / ‖ξ‖ ≤ (2 : ℝ) ^ N := by
    have := hN₂.le.trans (pow_le_pow_right₀ (by norm_num) (le_trans (le_max_right _ _) hN))
    exact this
  have hLo : ‖((2 : ℝ) ^ (N : ℤ))⁻¹ • ξ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (zpow_nonneg (by norm_num) _)),
      zpow_natCast, inv_mul_le_iff₀ (pow_pos (by norm_num) N), mul_one]
    exact hA
  have hHi : 2 ≤ ‖((2 : ℝ) ^ (-(N : ℤ)))⁻¹ • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (zpow_nonneg (by norm_num) _)),
      zpow_neg, inv_inv, zpow_natCast]
    calc (2 : ℝ) = (2 / ‖ξ‖) * ‖ξ‖ := by field_simp [hNorm.ne']
      _ ≤ (2 : ℝ) ^ N * ‖ξ‖ := mul_le_mul_of_nonneg_right hB hNorm.le
  rw [lpCutoff_eq_one hLo, lpCutoff_eq_zero hHi]
  norm_num

private lemma continuous_lpAnnulus_dilate (n : ℤ) :
    Continuous (fun v : Plane => lpAnnulus 2 (((2 : ℝ) ^ n)⁻¹ • ((2 * Real.pi) • v))) := by
  have hLin : Continuous (fun v : Plane => ((2 : ℝ) ^ n)⁻¹ • ((2 * Real.pi) • v)) :=
    ((((2 : ℝ) ^ n)⁻¹ * (2 * Real.pi)) • ContinuousLinearMap.id ℝ Plane).continuous.congr
      (fun v => by simp [smul_smul])
  exact (contDiff_lpAnnulus 2).continuous.comp hLin

private lemma lpAnnulus_sum_fourierInv (N : ℕ) (z' : Plane) (F : Symbol) :
    (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
      (𝓕⁻ (fun ξ => lpAnnulus 2 (((2 : ℝ) ^ n)⁻¹ • ((2 * Real.pi) • ξ)) * F ξ)) z') =
      (𝓕⁻ (fun ξ : Plane =>
        (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          lpAnnulus 2 (((2 : ℝ) ^ n)⁻¹ • ((2 * Real.pi) • ξ))) * F ξ)) z' := by
  have hLpNorm2 (ξ : Plane) : ‖lpAnnulus 2 ξ‖ ≤ 2 := by
    change ‖((lpCutoff 2 ((2 : ℝ)⁻¹ • ξ) - lpCutoff 2 ξ : ℝ) : ℂ)‖ ≤ 2
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 := lpCutoff_nonneg 2 ((2 : ℝ)⁻¹ • ξ)
    have h2 := lpCutoff_le_one 2 ((2 : ℝ)⁻¹ • ξ)
    have h3 := lpCutoff_nonneg 2 ξ
    have h4 := lpCutoff_le_one 2 ξ
    rw [abs_le]; constructor <;> linarith
  have hExpCont : Continuous (fun v : Plane => Complex.exp (↑(2 * Real.pi * ⟪v, z'⟫_ℝ) * Complex.I)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
  have hIntEach (n : ℤ) : Integrable (fun v : Plane =>
      Complex.exp (↑(2 * Real.pi * ⟪v, z'⟫_ℝ) * Complex.I) •
        (lpAnnulus 2 (((2 : ℝ) ^ n)⁻¹ • ((2 * Real.pi) • v)) * F v)) volume := by
    refine (F.integrable.norm.const_mul 2).mono' ?_ (Eventually.of_forall fun v => ?_)
    · exact (hExpCont.smul ((continuous_lpAnnulus_dilate n).mul F.continuous)).aestronglyMeasurable
    · rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hLpNorm2 _) (norm_nonneg _)
  simp_rw [Real.fourierInv_eq']
  rw [← integral_finsetSum _ fun n _ => hIntEach n]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  rw [← Finset.smul_sum, ← Finset.sum_mul]

private lemma lpAnnulus_partial_sum_conv_tendsto (G_s : Symbol) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ N : ℕ, ∀ z' : Plane,
        ‖∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
            planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
              (G_s : Plane → ℂ) z'‖ ≤ M) ∧
      Tendsto (fun N : ℕ =>
          ∫ ξ : Plane, ‖(∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
            lpAnnulus 2 (((2 : ℝ) ^ n)⁻¹ • ((2 * Real.pi) • ξ)) - 1) * (𝓕 G_s) ξ‖)
        atTop (𝓝 0) ∧
      ∀ N : ℕ, ∀ z' : Plane,
        ‖(∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
            planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
              (G_s : Plane → ℂ) z') - G_s z'‖ ≤
          ∫ ξ : Plane, ‖(∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
            lpAnnulus 2 (((2 : ℝ) ^ n)⁻¹ • ((2 * Real.pi) • ξ)) - 1) * (𝓕 G_s) ξ‖ := by
  let invScale : Plane → Plane := fun ξ => (2 * Real.pi)⁻¹ • ξ
  have hInvScale : invScale.HasTemperateGrowth := by
    have : invScale = (2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ Plane := rfl
    rw [this]; fun_prop
  have hInvUpper : ∃ (k : ℕ) (C : ℝ), ∀ ξ : Plane, ‖ξ‖ ≤ C * (1 + ‖invScale ξ‖) ^ k :=
    ⟨1, 2 * Real.pi, fun ξ => by
      rw [pow_one]
      have hπ : 0 < 2 * Real.pi := by positivity
      calc ‖ξ‖ = (2 * Real.pi) * ((2 * Real.pi)⁻¹ * ‖ξ‖) := by field_simp [hπ.ne']
        _ = (2 * Real.pi) * ‖invScale ξ‖ := by
          dsimp only [invScale]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hπ.le)]
        _ ≤ (2 * Real.pi) * (1 + ‖invScale ξ‖) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hπ.le⟩
  let mG : Symbol := SchwartzMap.compCLM ℂ hInvScale hInvUpper (𝓕 G_s)
  have hmG_eval (ξ : Plane) : mG ((2 * Real.pi) • ξ) = (𝓕 G_s) ξ := by
    have hπ : (2 * Real.pi) ≠ 0 := (mul_pos (by norm_num) Real.pi_pos).ne'
    change (𝓕 G_s) ((2 * Real.pi)⁻¹ • ((2 * Real.pi) • ξ)) = (𝓕 G_s) ξ
    rw [smul_smul, inv_mul_cancel₀ hπ, one_smul]
  have hGs_eq (w' : Plane) : angularInverse (mG : Plane → ℂ) w' = G_s w' := by
    rw [angularInverse_eq_inverse_frequency_dilate (mG : Plane → ℂ) w']
    have hFun : (fun ξ : Plane => mG ((2 * Real.pi) • ξ)) = fun ξ => (𝓕 G_s) ξ :=
      funext hmG_eval
    rw [hFun, ← SchwartzMap.fourierInv_coe]
    exact congrArg (fun f : Symbol => f w') (FourierTransform.fourierInv_fourier_eq G_s)
  have hConv_eq (n : ℤ) (z' : Plane) :
      planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
          (G_s : Plane → ℂ) z' =
        angularInverse (fun ξ => dilatedAnnulusSchwartz (n := n) ξ * mG ξ) z' := by
    have hEq : planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
          (G_s : Plane → ℂ) z' =
        planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
          (angularInverse (mG : Plane → ℂ)) z' := by
      unfold planarConvolution
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      rw [← hGs_eq]
    rw [hEq]
    exact angularInverse_convolution (dilatedAnnulusSchwartz (n := n)) mG z'
  have hSum_eq (N : ℕ) (z' : Plane) :
      (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
            (G_s : Plane → ℂ) z') =
        (𝓕⁻ (fun ξ : Plane =>
          (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), lpAnnulus 2 (((2 : ℝ) ^ n)⁻¹ • ((2 * Real.pi) • ξ))) *
            (𝓕 G_s) ξ)) z' := by
    simp_rw [hConv_eq]
    have hEach (n : ℤ) : angularInverse (fun ξ => dilatedAnnulusSchwartz (n := n) ξ * mG ξ) z' =
        (𝓕⁻ (fun ξ => lpAnnulus 2 (((2 : ℝ) ^ n)⁻¹ • ((2 * Real.pi) • ξ)) * (𝓕 G_s) ξ)) z' := by
      rw [angularInverse_eq_inverse_frequency_dilate]
      simp_rw [dilatedAnnulusSchwartz_apply, hmG_eval]
    simp_rw [hEach]
    exact lpAnnulus_sum_fourierInv N z' (𝓕 G_s)
  let err (N : ℕ) (ξ : Plane) : ℂ :=
    (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), lpAnnulus 2 (((2 : ℝ) ^ n)⁻¹ • ((2 * Real.pi) • ξ)) - 1) *
      (𝓕 G_s) ξ
  have hDiff_eq (N : ℕ) (z' : Plane) :
      (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
            (G_s : Plane → ℂ) z') - G_s z' =
        (𝓕⁻ (err N)) z' := by
    rw [hSum_eq N z']
    have hGs_fourier : G_s z' = (𝓕⁻ (fun ξ => (𝓕 G_s) ξ)) z' := by
      rw [← SchwartzMap.fourierInv_coe]
      exact (congrArg (fun f : Symbol => f z') (FourierTransform.fourierInv_fourier_eq G_s)).symm
    rw [hGs_fourier, Real.fourierInv_eq', Real.fourierInv_eq', Real.fourierInv_eq']
    have hExpCont : Continuous (fun v : Plane => Complex.exp (↑(2 * Real.pi * ⟪v, z'⟫_ℝ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
    have hInt1 : Integrable (fun v : Plane => Complex.exp (↑(2 * Real.pi * ⟪v, z'⟫_ℝ) * Complex.I) •
        ((∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          lpAnnulus 2 (((2 : ℝ) ^ n)⁻¹ • ((2 * Real.pi) • v))) * (𝓕 G_s) v)) volume := by
      refine ((𝓕 G_s).integrable.norm.const_mul 2).mono' ?_ (Eventually.of_forall fun v => ?_)
      · exact (hExpCont.smul
          (Continuous.mul (continuous_finsetSum _ fun n _ => continuous_lpAnnulus_dilate n)
            (𝓕 G_s).continuous)).aestronglyMeasurable
      · rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right (lpAnnulus_Ico_norm_le N _) (norm_nonneg _)
    have hInt2 : Integrable (fun v : Plane =>
        Complex.exp (↑(2 * Real.pi * ⟪v, z'⟫_ℝ) * Complex.I) • (𝓕 G_s) v) volume := by
      refine (𝓕 G_s).integrable.norm.mono' ?_ (Eventually.of_forall fun v => ?_)
      · exact (hExpCont.smul (𝓕 G_s).continuous).aestronglyMeasurable
      · rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [← integral_sub hInt1 hInt2]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [← smul_sub]
    congr 1
    simp only [err]
    ring
  have hDiff_le (N : ℕ) (z' : Plane) :
      ‖(∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
            (G_s : Plane → ℂ) z') - G_s z'‖ ≤
        ∫ ξ : Plane, ‖err N ξ‖ := by
    rw [hDiff_eq N z', Real.fourierInv_eq']
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  let I₀ : ℝ := ∫ ξ : Plane, ‖(𝓕 G_s) ξ‖
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun _ => norm_nonneg _
  have hTend : Tendsto (fun N : ℕ => ∫ ξ : Plane, ‖err N ξ‖) atTop (𝓝 0) := by
    have hBound (N : ℕ) : ∀ᵐ ξ ∂(volume : Measure Plane), ‖‖err N ξ‖‖ ≤ 3 * ‖(𝓕 G_s) ξ‖ := by
      refine Eventually.of_forall fun ξ => ?_
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      dsimp only [err]
      rw [norm_mul]
      have hSub : ‖∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          lpAnnulus 2 (((2 : ℝ) ^ n)⁻¹ • ((2 * Real.pi) • ξ)) - 1‖ ≤ 3 :=
        (norm_sub_le _ _).trans (by linarith [lpAnnulus_Ico_norm_le N ((2 * Real.pi) • ξ),
          show ‖(1 : ℂ)‖ = 1 from norm_one])
      exact mul_le_mul_of_nonneg_right hSub (norm_nonneg _)
    have hLim : ∀ᵐ ξ ∂(volume : Measure Plane), Tendsto (fun N : ℕ => ‖err N ξ‖) atTop (𝓝 0) := by
      have hAE : ∀ᵐ ξ ∂(volume : Measure Plane), ξ ≠ 0 := by
        rw [ae_iff, show {ξ : Plane | ¬ξ ≠ 0} = {(0 : Plane)} by ext ξ; simp]
        exact measure_singleton (0 : Plane)
      filter_upwards [hAE] with ξ hξ
      have hScale_ne : (2 * Real.pi) • ξ ≠ 0 :=
        smul_ne_zero (mul_pos (by norm_num) Real.pi_pos).ne' hξ
      have hT := lpAnnulus_Ico_tendsto hScale_ne
      have hSub : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          lpAnnulus 2 (((2 : ℝ) ^ n)⁻¹ • ((2 * Real.pi) • ξ)) - 1) atTop (𝓝 (1 - 1)) :=
        hT.sub_const 1
      rw [sub_self] at hSub
      have hT2 := (hSub.mul_const ((𝓕 G_s) ξ)).norm
      rw [zero_mul, norm_zero] at hT2
      exact hT2
    have hMeas (N : ℕ) : AEStronglyMeasurable (fun ξ : Plane => ‖err N ξ‖) volume :=
      (Continuous.norm (Continuous.mul (Continuous.sub (continuous_finsetSum _ fun n _ =>
        continuous_lpAnnulus_dilate n) continuous_const)
        (𝓕 G_s).continuous)).aestronglyMeasurable
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun ξ => 3 * ‖(𝓕 G_s) ξ‖) hMeas
        ((𝓕 G_s).integrable.norm.const_mul 3) hBound hLim
  refine ⟨2 * I₀ + 1, by positivity, ?_, hTend, hDiff_le⟩
  · intro N z'
    rw [hSum_eq N z', Real.fourierInv_eq']
    have hBoundInt : ∫ v : Plane, ‖Complex.exp (↑(2 * Real.pi * ⟪v, z'⟫_ℝ) * Complex.I) •
        ((∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          lpAnnulus 2 (((2 : ℝ) ^ n)⁻¹ • ((2 * Real.pi) • v))) * (𝓕 G_s) v)‖ ≤ 2 * I₀ := by
      have hMono : ∫ v : Plane, ‖Complex.exp (↑(2 * Real.pi * ⟪v, z'⟫_ℝ) * Complex.I) •
          ((∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
            lpAnnulus 2 (((2 : ℝ) ^ n)⁻¹ • ((2 * Real.pi) • v))) * (𝓕 G_s) v)‖ ≤
          ∫ v : Plane, 2 * ‖(𝓕 G_s) v‖ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((𝓕 G_s).integrable.norm.const_mul 2) (Eventually.of_forall fun v => ?_)
        dsimp only
        rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right (lpAnnulus_Ico_norm_le N _) (norm_nonneg _)
      have hConst : ∫ v : Plane, 2 * ‖(𝓕 G_s) v‖ = 2 * I₀ := integral_const_mul 2 _
      linarith
    exact (norm_integral_le_integral_norm _).trans (hBoundInt.trans (by linarith))

-- Coordinate-split IBP on halfSpace via `splitCoordME`
private noncomputable def splitCoordME (k : Fin 3) : Cartesian ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) k)

private lemma measurePreserving_splitCoordME (k : Fin 3) :
    MeasurePreserving (splitCoordME k) volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) k).comp
    (PiLp.volume_preserving_ofLp (Fin 3))

private lemma splitCoordME_symm_eq (k : Fin 3) (t : ℝ) (y' : Fin 2 → ℝ) :
    (splitCoordME k).symm (t, y') = (splitCoordME k).symm (0, y') + t • basisVec3 k := by
  ext m
  fin_cases k <;> fin_cases m <;>
    simp [splitCoordME, basisVec3, EuclideanSpace.single,
      MeasurableEquiv.piFinSuccAbove, Fin.insertNth] <;>
    first | rfl

private lemma hasDerivAt_splitCoordME (k : Fin 3) {f : Cartesian → ℝ}
    (hf : ∀ x, DifferentiableAt ℝ f x) (y' : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f ((splitCoordME k).symm (s, y')))
      (fderiv ℝ f ((splitCoordME k).symm (t, y')) (basisVec3 k)) t := by
  have hLine : HasDerivAt (fun s : ℝ => (splitCoordME k).symm (s, y')) (basisVec3 k) t := by
    have hL : HasDerivAt (fun s : ℝ => (splitCoordME k).symm (0, y') + s • basisVec3 k) (basisVec3 k) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (basisVec3 k)).const_add _
    exact hL.congr_of_eventuallyEq (Eventually.of_forall fun s => splitCoordME_symm_eq k s y')
  exact (hf ((splitCoordME k).symm (t, y'))).hasFDerivAt.comp_hasDerivAt t hLine

private lemma splitCoordME_norm_ge (k : Fin 3) (t : ℝ) (y' : Fin 2 → ℝ) :
    |t| ≤ ‖(splitCoordME k).symm (t, y')‖ := by
  have hCoord : ((splitCoordME k).symm (t, y')) k = t := by
    fin_cases k <;> simp [splitCoordME, MeasurableEquiv.piFinSuccAbove]
  calc
    |t| = ‖((splitCoordME k).symm (t, y')) k‖ := by rw [hCoord, Real.norm_eq_abs]
    _ ≤ ‖(splitCoordME k).symm (t, y')‖ := PiLp.norm_apply_le ((splitCoordME k).symm (t, y')) k

private lemma splitCoordME_tangential_symm_two (k : Fin 2) (p : ℝ × (Fin 2 → ℝ)) :
    ((splitCoordME k.castSucc).symm p) 2 = p.2 1 := by
  fin_cases k <;> rfl

private lemma splitCoordME_two_symm_two (p : ℝ × (Fin 2 → ℝ)) :
    ((splitCoordME 2).symm p) 2 = p.1 := rfl

private lemma splitCoordME_two_symm_castSucc (y' : Fin 2 → ℝ) (j : Fin 2) :
    ((splitCoordME 2).symm (0, y')) j.castSucc = y' j := by
  fin_cases j <;> rfl

private lemma halfSpace_ibp_tangential (k : Fin 2) {S φ : Cartesian → ℝ}
    (hSc : Continuous S) (hSd : ∀ x, DifferentiableAt ℝ S x)
    (hSdc : Continuous (fun x => fderiv ℝ S x (basisVec3 k.castSucc)))
    (hφc : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    (∫ x in halfSpace, S x * fderiv ℝ φ x (basisVec3 k.castSucc)) =
      -(∫ x in halfSpace, fderiv ℝ S x (basisVec3 k.castSucc) * φ x) := by
  have hBdd : Bornology.IsBounded (tsupport φ) := hφ_supp.isCompact.isBounded
  obtain ⟨R₀, hR₀⟩ := hBdd.subset_ball (0 : Cartesian)
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hBall : tsupport φ ⊆ Metric.ball (0 : Cartesian) R :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))
  have hZero_of (x : Cartesian) (hx : R ≤ ‖x‖) : φ x = 0 := by
    by_contra h
    have hMem := hBall (subset_tsupport φ h)
    rw [mem_ball_zero_iff] at hMem
    linarith
  have hDeriv_zero_of (x : Cartesian) (hx : R ≤ ‖x‖) :
      fderiv ℝ φ x (basisVec3 k.castSucc) = 0 := by
    have hSub : tsupport (fderiv ℝ φ) ⊆ tsupport φ := tsupport_fderiv_subset ℝ
    by_contra h
    have hMem_f : x ∈ Function.support (fderiv ℝ φ) := fun hx0 => by
      apply h; rw [hx0]; simp
    have hMem := hBall (hSub (subset_tsupport _ hMem_f))
    rw [mem_ball_zero_iff] at hMem
    linarith
  have hφd : ∀ x, DifferentiableAt ℝ φ x := fun x => (hφc.differentiable one_ne_zero) x
  have hφ_dc : Continuous (fun x => fderiv ℝ φ x (basisVec3 k.castSucc)) :=
    ((hφc.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  let f₁ (x : Cartesian) : ℝ := S x * fderiv ℝ φ x (basisVec3 k.castSucc)
  let f₂ (x : Cartesian) : ℝ := fderiv ℝ S x (basisVec3 k.castSucc) * φ x
  have hSupp₁ : HasCompactSupport f₁ :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact fun x hx => by
      have hx0 : fderiv ℝ φ x (basisVec3 k.castSucc) ≠ 0 := fun hz => hx (by simp [f₁, hz])
      exact tsupport_fderiv_subset ℝ (subset_tsupport _ fun hz => hx0 (by simp [hz]))
  have hSupp₂ : HasCompactSupport f₂ :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact fun x hx =>
      subset_tsupport φ fun hz => hx (by simp [f₂, hz])
  have hInt₁ : IntegrableOn f₁ halfSpace volume :=
    ((hSc.mul hφ_dc).integrable_of_hasCompactSupport hSupp₁).integrableOn
  have hInt₂ : IntegrableOn f₂ halfSpace volume :=
    ((hSdc.mul hφc.continuous).integrable_of_hasCompactSupport hSupp₂).integrableOn
  let E := splitCoordME k.castSucc
  have hMP : MeasurePreserving E.symm volume volume := (measurePreserving_splitCoordME k.castSucc).symm
  have hPre : E.symm ⁻¹' halfSpace = Set.univ ×ˢ {y' : Fin 2 → ℝ | 0 < y' 1} := by
    ext p
    rw [Set.mem_preimage, halfSpace, Set.mem_ofPred_eq, splitCoordME_tangential_symm_two]
    simp
  have hMeasY : MeasurableSet {y' : Fin 2 → ℝ | 0 < y' 1} :=
    measurableSet_lt measurable_const (continuous_apply 1).measurable
  have hConv (g : Cartesian → ℝ) (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
      (∫ x in halfSpace, g x) =
        ∫ y' : Fin 2 → ℝ in {y' | 0 < y' 1}, ∫ t : ℝ, g (E.symm (t, y')) := by
    have hG_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
    have hComp_eq : (∫ x in halfSpace, g x) =
        ∫ p in Set.univ ×ˢ {y' : Fin 2 → ℝ | 0 < y' 1}, g (E.symm p) := by
      rw [← hPre]
      exact (hMP.setIntegral_preimage_emb E.symm.measurableEmbedding g halfSpace).symm
    rw [hComp_eq, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hInt_p : Integrable (fun p : ℝ × (Fin 2 → ℝ) => g (E.symm p))
        (volume.prod (volume.restrict {y' : Fin 2 → ℝ | 0 < y' 1})) := by
      have hVol : Integrable (fun p : ℝ × (Fin 2 → ℝ) => g (E.symm p)) volume :=
        (hMP.integrable_comp_emb E.symm.measurableEmbedding).mpr hG_int
      exact hVol.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    exact integral_prod_symm _ hInt_p
  rw [hConv f₁ (hSc.mul hφ_dc) hSupp₁, hConv f₂ (hSdc.mul hφc.continuous) hSupp₂, ← integral_neg]
  refine setIntegral_congr_fun hMeasY fun y' _ => ?_
  let u (t : ℝ) := S (E.symm (t, y'))
  let u' (t : ℝ) := fderiv ℝ S (E.symm (t, y')) (basisVec3 k.castSucc)
  let v (t : ℝ) := φ (E.symm (t, y'))
  let v' (t : ℝ) := fderiv ℝ φ (E.symm (t, y')) (basisVec3 k.castSucc)
  have hu : ∀ t ∈ Set.uIcc (-R) R, HasDerivAt u (u' t) t :=
    fun t _ => hasDerivAt_splitCoordME k.castSucc hSd y' t
  have hv : ∀ t ∈ Set.uIcc (-R) R, HasDerivAt v (v' t) t :=
    fun t _ => hasDerivAt_splitCoordME k.castSucc hφd y' t
  have hContE : Continuous (fun t : ℝ => E.symm (t, y')) := by
    have hEq : (fun t : ℝ => E.symm (t, y')) = fun t => E.symm (0, y') + t • basisVec3 k.castSucc :=
      funext fun t => splitCoordME_symm_eq k.castSucc t y'
    rw [hEq]; fun_prop
  have hu' : IntervalIntegrable u' volume (-R) R := (hSdc.comp hContE).intervalIntegrable _ _
  have hv' : IntervalIntegrable v' volume (-R) R := (hφ_dc.comp hContE).intervalIntegrable _ _
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hVR : v R = 0 := hZero_of _ (by simpa [abs_of_pos hR] using splitCoordME_norm_ge k.castSucc R y')
  have hVmR : v (-R) = 0 :=
    hZero_of _ (by simpa [abs_neg, abs_of_pos hR] using splitCoordME_norm_ge k.castSucc (-R) y')
  rw [hVR, hVmR, mul_zero, mul_zero, sub_zero] at hIBP
  have hEq1 : (∫ t : ℝ, f₁ (E.symm (t, y'))) = ∫ t in (-R)..R, u t * v' t := by
    dsimp only [u, v', f₁]
    rw [intervalIntegral.integral_of_le (by linarith)]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have hGe : R ≤ |t| := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; exact h2.le
    have hDz := hDeriv_zero_of _ (hGe.trans (splitCoordME_norm_ge k.castSucc t y'))
    rw [hDz, mul_zero]
  have hEq2 : (∫ t : ℝ, f₂ (E.symm (t, y'))) = ∫ t in (-R)..R, u' t * v t := by
    dsimp only [u', v, f₂]
    rw [intervalIntegral.integral_of_le (by linarith)]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have hGe : R ≤ |t| := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; exact h2.le
    have hZz := hZero_of _ (hGe.trans (splitCoordME_norm_ge k.castSucc t y'))
    rw [hZz, mul_zero]
  rw [hEq1, hEq2]
  linarith

private lemma halfSpace_ibp_normal {S φ : Cartesian → ℝ}
    (hSc : Continuous S) (hSd : ∀ x, DifferentiableAt ℝ S x)
    (hSdc : Continuous (fun x => fderiv ℝ S x (basisVec3 2)))
    (hφc : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    (∫ x in halfSpace, S x * fderiv ℝ φ x (basisVec3 2)) =
      -(∫ z' : Plane, S (toHalfSpace z' 0) * φ (toHalfSpace z' 0)) -
        ∫ x in halfSpace, fderiv ℝ S x (basisVec3 2) * φ x := by
  have hBdd : Bornology.IsBounded (tsupport φ) := hφ_supp.isCompact.isBounded
  obtain ⟨R₀, hR₀⟩ := hBdd.subset_ball (0 : Cartesian)
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hBall : tsupport φ ⊆ Metric.ball (0 : Cartesian) R :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))
  have hZero_of (x : Cartesian) (hx : R ≤ ‖x‖) : φ x = 0 := by
    by_contra h
    have hMem := hBall (subset_tsupport φ h)
    rw [mem_ball_zero_iff] at hMem
    linarith
  have hDeriv_zero_of (x : Cartesian) (hx : R ≤ ‖x‖) :
      fderiv ℝ φ x (basisVec3 2) = 0 := by
    have hSub : tsupport (fderiv ℝ φ) ⊆ tsupport φ := tsupport_fderiv_subset ℝ
    by_contra h
    have hMem_f : x ∈ Function.support (fderiv ℝ φ) := fun hx0 => by
      apply h; rw [hx0]; simp
    have hMem := hBall (hSub (subset_tsupport _ hMem_f))
    rw [mem_ball_zero_iff] at hMem
    linarith
  have hφd : ∀ x, DifferentiableAt ℝ φ x := fun x => (hφc.differentiable one_ne_zero) x
  have hφ_dc : Continuous (fun x => fderiv ℝ φ x (basisVec3 2)) :=
    ((hφc.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  let f₁ (x : Cartesian) : ℝ := S x * fderiv ℝ φ x (basisVec3 2)
  let f₂ (x : Cartesian) : ℝ := fderiv ℝ S x (basisVec3 2) * φ x
  have hSupp₁ : HasCompactSupport f₁ :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact fun x hx => by
      have hx0 : fderiv ℝ φ x (basisVec3 2) ≠ 0 := fun hz => hx (by simp [f₁, hz])
      exact tsupport_fderiv_subset ℝ (subset_tsupport _ fun hz => hx0 (by simp [hz]))
  have hSupp₂ : HasCompactSupport f₂ :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact fun x hx =>
      subset_tsupport φ fun hz => hx (by simp [f₂, hz])
  let E := splitCoordME 2
  have hMP : MeasurePreserving E.symm volume volume := (measurePreserving_splitCoordME 2).symm
  have hPre : E.symm ⁻¹' halfSpace = Set.Ioi (0 : ℝ) ×ˢ Set.univ := by
    ext p
    rw [Set.mem_preimage, halfSpace, Set.mem_ofPred_eq, splitCoordME_two_symm_two]
    simp
  have hConv (g : Cartesian → ℝ) (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
      (∫ x in halfSpace, g x) =
        ∫ y' : Fin 2 → ℝ, ∫ t : ℝ in Set.Ioi 0, g (E.symm (t, y')) := by
    have hG_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
    have hComp_eq : (∫ x in halfSpace, g x) =
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, g (E.symm p) := by
      rw [← hPre]
      exact (hMP.setIntegral_preimage_emb E.symm.measurableEmbedding g halfSpace).symm
    rw [hComp_eq, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hInt_p : Integrable (fun p : ℝ × (Fin 2 → ℝ) => g (E.symm p))
        ((volume.restrict (Set.Ioi 0)).prod volume) := by
      have hVol : Integrable (fun p : ℝ × (Fin 2 → ℝ) => g (E.symm p)) volume :=
        (hMP.integrable_comp_emb E.symm.measurableEmbedding).mpr hG_int
      exact hVol.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
    exact integral_prod_symm _ hInt_p
  have hBoundary_int : Integrable (fun y' : Fin 2 → ℝ => S (E.symm (0, y')) * φ (E.symm (0, y'))) volume := by
    have hContE0 : Continuous (fun y' : Fin 2 → ℝ => E.symm (0, y')) := by
      have hEq : (fun y' : Fin 2 → ℝ => E.symm (0, y')) = fun y' => toHalfSpaceCLM (WithLp.toLp 2 y', (0 : ℝ)) := by
        ext y' m
        fin_cases m
        · exact splitCoordME_two_symm_castSucc y' 0
        · exact splitCoordME_two_symm_castSucc y' 1
        · exact splitCoordME_two_symm_two (0, y')
      rw [hEq]
      exact toHalfSpaceCLM.continuous.comp
        (((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.continuous).prodMk continuous_const)
    have hSuppE0 : HasCompactSupport (fun y' : Fin 2 → ℝ => S (E.symm (0, y')) * φ (E.symm (0, y'))) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin 2 → ℝ) R) fun y' hy' => ?_
      rw [mem_closedBall_zero_iff]
      by_contra hLt
      push Not at hLt
      have hNorm : R ≤ ‖E.symm (0, y')‖ := by
        by_contra hLt'
        push Not at hLt'
        have hY_le : ‖y'‖ ≤ R := (pi_norm_le_iff_of_nonneg hR.le).mpr fun j => by
          have hj : |y' j| = |(E.symm (0, y')) j.castSucc| := by
            rw [splitCoordME_two_symm_castSucc]
          rw [Real.norm_eq_abs, hj]
          exact (PiLp.norm_apply_le _ j.castSucc).trans hLt'.le
        linarith
      exact hy' (by simp [hZero_of _ hNorm])
    exact ((hSc.comp hContE0).mul (hφc.continuous.comp hContE0)).integrable_of_hasCompactSupport hSuppE0
  have hFiber (y' : Fin 2 → ℝ) :
      (∫ t : ℝ in Set.Ioi 0, f₁ (E.symm (t, y'))) =
        -(S (E.symm (0, y')) * φ (E.symm (0, y'))) -
          ∫ t : ℝ in Set.Ioi 0, f₂ (E.symm (t, y')) := by
    let u (t : ℝ) := S (E.symm (t, y'))
    let u' (t : ℝ) := fderiv ℝ S (E.symm (t, y')) (basisVec3 2)
    let v (t : ℝ) := φ (E.symm (t, y'))
    let v' (t : ℝ) := fderiv ℝ φ (E.symm (t, y')) (basisVec3 2)
    have hu : ∀ t ∈ Set.uIcc 0 R, HasDerivAt u (u' t) t :=
      fun t _ => hasDerivAt_splitCoordME 2 hSd y' t
    have hv : ∀ t ∈ Set.uIcc 0 R, HasDerivAt v (v' t) t :=
      fun t _ => hasDerivAt_splitCoordME 2 hφd y' t
    have hContE : Continuous (fun t : ℝ => E.symm (t, y')) := by
      have hEq : (fun t : ℝ => E.symm (t, y')) = fun t => E.symm (0, y') + t • basisVec3 2 :=
        funext fun t => splitCoordME_symm_eq 2 t y'
      rw [hEq]; fun_prop
    have hu' : IntervalIntegrable u' volume 0 R := (hSdc.comp hContE).intervalIntegrable _ _
    have hv' : IntervalIntegrable v' volume 0 R := (hφ_dc.comp hContE).intervalIntegrable _ _
    have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hVR : v R = 0 := hZero_of _ (by simpa [abs_of_pos hR] using splitCoordME_norm_ge 2 R y')
    rw [hVR, mul_zero, zero_sub] at hIBP
    have hEq1 : (∫ t : ℝ in Set.Ioi 0, f₁ (E.symm (t, y'))) = ∫ t in (0 : ℝ)..R, u t * v' t := by
      dsimp only [u, v', f₁]
      rw [intervalIntegral.integral_of_le hR.le, ← integral_indicator measurableSet_Ioi,
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht0 : 0 < t
      · by_cases htR : t ≤ R
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht0),
            Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht0, htR⟩)]
        · push Not at htR
          have hGe : R ≤ |t| := (le_abs_self t).trans' htR.le
          have hDz := hDeriv_zero_of _ (hGe.trans (splitCoordME_norm_ge 2 t y'))
          rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht0), Set.indicator_of_notMem (fun h => htR.not_ge h.2), hDz, mul_zero]
      · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr ht0), Set.indicator_of_notMem (fun h => ht0 h.1)]
    have hEq2 : (∫ t : ℝ in Set.Ioi 0, f₂ (E.symm (t, y'))) = ∫ t in (0 : ℝ)..R, u' t * v t := by
      dsimp only [u', v, f₂]
      rw [intervalIntegral.integral_of_le hR.le, ← integral_indicator measurableSet_Ioi,
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht0 : 0 < t
      · by_cases htR : t ≤ R
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht0),
            Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht0, htR⟩)]
        · push Not at htR
          have hGe : R ≤ |t| := (le_abs_self t).trans' htR.le
          have hZz := hZero_of _ (hGe.trans (splitCoordME_norm_ge 2 t y'))
          rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht0), Set.indicator_of_notMem (fun h => htR.not_ge h.2), hZz, mul_zero]
      · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr ht0), Set.indicator_of_notMem (fun h => ht0 h.1)]
    rw [hEq1, hEq2]
    linarith
  have hInt_F1 : Integrable (fun y' : Fin 2 → ℝ => ∫ t : ℝ in Set.Ioi 0, f₁ (E.symm (t, y'))) volume := by
    have hG_int : Integrable f₁ volume := (hSc.mul hφ_dc).integrable_of_hasCompactSupport hSupp₁
    have hInt_p : Integrable (fun p : ℝ × (Fin 2 → ℝ) => f₁ (E.symm p))
        ((volume.restrict (Set.Ioi 0)).prod volume) :=
      ((hMP.integrable_comp_emb E.symm.measurableEmbedding).mpr hG_int).mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)
    exact hInt_p.integral_prod_right
  have hInt_F2 : Integrable (fun y' : Fin 2 → ℝ => ∫ t : ℝ in Set.Ioi 0, f₂ (E.symm (t, y'))) volume := by
    have hG_int : Integrable f₂ volume := (hSdc.mul hφc.continuous).integrable_of_hasCompactSupport hSupp₂
    have hInt_p : Integrable (fun p : ℝ × (Fin 2 → ℝ) => f₂ (E.symm p))
        ((volume.restrict (Set.Ioi 0)).prod volume) :=
      ((hMP.integrable_comp_emb E.symm.measurableEmbedding).mpr hG_int).mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)
    exact hInt_p.integral_prod_right
  have hBoundary_eq : (∫ y' : Fin 2 → ℝ, S (E.symm (0, y')) * φ (E.symm (0, y'))) =
      ∫ z' : Plane, S (toHalfSpace z' 0) * φ (toHalfSpace z' 0) := by
    have hMP_p : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume :=
      PiLp.volume_preserving_toLp (Fin 2)
    have hEqE : (fun y' : Fin 2 → ℝ => S (E.symm (0, y')) * φ (E.symm (0, y'))) =
        fun y' => S (toHalfSpace (WithLp.toLp 2 y') 0) * φ (toHalfSpace (WithLp.toLp 2 y') 0) := by
      ext y'
      have h0 : E.symm (0, y') = toHalfSpace (WithLp.toLp 2 y') 0 := by
        ext m
        fin_cases m
        · exact splitCoordME_two_symm_castSucc y' 0
        · exact splitCoordME_two_symm_castSucc y' 1
        · exact splitCoordME_two_symm_two (0, y')
      rw [h0]
    rw [hEqE]
    exact hMP_p.integral_comp' (fun z' : Plane => S (toHalfSpace z' 0) * φ (toHalfSpace z' 0))
  rw [hConv f₁ (hSc.mul hφ_dc) hSupp₁, hConv f₂ (hSdc.mul hφc.continuous) hSupp₂]
  simp_rw [hFiber]
  have hNeg : Integrable (fun y' : Fin 2 → ℝ => -(S (E.symm (0, y')) * φ (E.symm (0, y')))) volume :=
    hBoundary_int.neg
  rw [integral_sub hNeg hInt_F2, integral_neg, hBoundary_eq]

private lemma halfSpace_schauder_memLp_helpers {g : Plane → Cartesian}
    (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    ∃ (B_G H M_65 : ℝ), 0 ≤ B_G ∧ 0 ≤ H ∧ 0 ≤ M_65 ∧
      (∀ z' : Plane, ‖g z'‖ ≤ B_G) ∧
      (∀ a b : Plane, ‖g a - g b‖ ≤ H * dist a b ^ (1 / 2 : ℝ)) ∧
      MemLp g conjugateDataExponent volume ∧
      lpNorm g conjugateDataExponent volume ≤ M_65 := by
  have hg_cont : Continuous g := hg_cd.continuous
  obtain ⟨B_G₀, hBd₀⟩ := hg_supp.exists_bound_of_continuous hg_cont
  let B_G := max B_G₀ 0
  have hBG_nn : 0 ≤ B_G := le_max_right _ _
  have hBd : ∀ z' : Plane, ‖g z'‖ ≤ B_G := fun z' => (hBd₀ z').trans (le_max_left _ _)
  have hDiff1 : ContDiff ℝ 1 g := hg_cd.of_le (by simp)
  obtain ⟨M_grad₀, hGradBd₀⟩ :=
    (hg_supp.fderiv ℝ).exists_bound_of_continuous (hDiff1.continuous_fderiv one_ne_zero)
  let M_grad := max M_grad₀ 0
  have hMgrad_nn : 0 ≤ M_grad := le_max_right _ _
  have hGradBd : ∀ z' : Plane, ‖fderiv ℝ g z'‖ ≤ M_grad := fun z' => (hGradBd₀ z').trans (le_max_left _ _)
  let H : ℝ := max (2 * B_G) (M_grad + 1)
  have hH_nn : 0 ≤ H := by positivity
  have hHold : ∀ a b : Plane, ‖g a - g b‖ ≤ H * dist a b ^ (1 / 2 : ℝ) := by
    intro a b
    by_cases hDist : 1 ≤ dist a b
    · have hPow : (1 : ℝ) ≤ dist a b ^ (1 / 2 : ℝ) := Real.one_le_rpow hDist (by norm_num)
      calc
        ‖g a - g b‖ ≤ ‖g a‖ + ‖g b‖ := norm_sub_le _ _
        _ ≤ B_G + B_G := add_le_add (hBd a) (hBd b)
        _ = 2 * B_G := by ring
        _ ≤ H := le_max_left _ _
        _ = H * 1 := (mul_one H).symm
        _ ≤ H * dist a b ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hPow hH_nn
    · push Not at hDist
      have hMV : ‖g a - g b‖ ≤ M_grad * ‖a - b‖ :=
        Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => (hDiff1.differentiable one_ne_zero x))
          (fun x _ => hGradBd x) convex_univ trivial trivial
      rw [← dist_eq_norm] at hMV
      have hPow : dist a b ≤ dist a b ^ (1 / 2 : ℝ) := by
        by_cases h0 : dist a b = 0
        · simp [h0]
        · have hPos : 0 < dist a b := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
          calc
            dist a b = dist a b ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ dist a b ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hPos hDist.le (by norm_num)
      calc
        ‖g a - g b‖ ≤ M_grad * dist a b := hMV
        _ ≤ M_grad * dist a b ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hPow hMgrad_nn
        _ ≤ H * dist a b ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
            (Real.rpow_nonneg dist_nonneg _)
  have hMem65 : MemLp g conjugateDataExponent volume :=
    hg_cont.memLp_of_hasCompactSupport hg_supp
  exact ⟨B_G, H, (lpNorm g conjugateDataExponent volume) + 1, hBG_nn, hH_nn,
    add_nonneg lpNorm_nonneg zero_le_one, hBd, hHold, hMem65, le_add_of_nonneg_right zero_le_one⟩

private lemma memLp_finsetSum_fun {ι α E : Type*} [DecidableEq ι] [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} {μ : Measure α}
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i, MemLp (f i) p μ) :
    MemLp (fun x => ∑ i ∈ s, f i x) p μ := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun x => ∑ i ∈ (∅ : Finset ι), f i x) = (0 : α → E) by ext x; simp]
    exact MemLp.zero
  | @insert a s has ih =>
    have hEq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert has
    rw [hEq]
    exact (hf a).add ih

private lemma div_ae_zero_of_lp_tendsto
    (divL : (Cartesian →L[ℝ] Cartesian) →L[ℝ] ℝ)
    (G : Cartesian → (Cartesian →L[ℝ] Cartesian))
    (gB : ℤ → Cartesian → (Cartesian →L[ℝ] Cartesian))
    (hGrad2 : MemLp G 2 (volume.restrict halfSpace))
    (hGradBlock : ∀ n : ℤ, MemLp (gB n) 2 (volume.restrict halfSpace))
    (hTend : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
        (hGradBlock n).toLp (gB n))
      atTop (𝓝 (hGrad2.toLp G)))
    (hBlockDiv : ∀ (n : ℤ) (x : Cartesian), divL (gB n x) = 0) :
    ∀ᵐ x ∂(volume.restrict halfSpace), divL (G x) = 0 := by
  let fN (N : ℕ) (x : Cartesian) := ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), gB n x
  have hfN (N : ℕ) : MemLp (fN N) 2 (volume.restrict halfSpace) :=
    memLp_finsetSum_fun (Finset.Ico (-(N : ℤ)) (N : ℤ)) hGradBlock
  have hBase : Tendsto (fun N : ℕ => (hfN N).toLp (fN N)) atTop (𝓝 (hGrad2.toLp G)) := by
    have hEq : (fun N : ℕ => ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), (hGradBlock n).toLp (gB n)) =
        fun N => (hfN N).toLp (fN N) :=
      funext fun N => finset_sum_toLp (Finset.Ico (-(N : ℤ)) (N : ℤ)) hGradBlock
    rw [← hEq]
    exact hTend
  have hDivTend := tendsto_lp_comp_clm divL hfN hGrad2 hBase
  have hZeroN (N : ℕ) : ((memLp_comp_clm divL (hfN N)).1).toLp (fun x => divL (fN N x)) = 0 := by
    apply Lp.ext
    filter_upwards [((memLp_comp_clm divL (hfN N)).1).coeFn_toLp,
      Lp.coeFn_zero ℝ 2 (volume.restrict halfSpace)] with x h1 h2
    rw [h1, h2]
    dsimp only [fN]
    rw [map_sum divL]
    exact Finset.sum_eq_zero fun n _ => hBlockDiv n x
  have hLimZero : ((memLp_comp_clm divL hGrad2).1).toLp (fun x => divL (G x)) = 0 := by
    have hZ : (fun N : ℕ => ((memLp_comp_clm divL (hfN N)).1).toLp (fun x => divL (fN N x))) =
        fun _ => 0 :=
      funext hZeroN
    refine tendsto_nhds_unique hDivTend ?_
    rw [hZ]
    exact tendsto_const_nhds
  filter_upwards [((memLp_comp_clm divL hGrad2).1).coeFn_toLp,
    (Lp.ext_iff.mp hLimZero),
    Lp.coeFn_zero ℝ 2 (volume.restrict halfSpace)] with x h1 hEq h0
  rw [← h1, hEq, h0, Pi.zero_apply]

private lemma halfSpaceTraction_div_ae_zero {η : ℝ} (hη : 0 < η) {B_G H M_65 : ℝ}
    (hBG : 0 ≤ B_G) (hH : 0 ≤ H) (hM65 : 0 ≤ M_65)
    {g : Plane → Cartesian} (hg_cd : ContDiff ℝ ∞ g)
    (hg_bd : ∀ z', ‖g z'‖ ≤ B_G) (hg_hold : ∀ a b, ‖g a - g b‖ ≤ H * dist a b ^ (1 / 2 : ℝ))
    (hg_mem65 : MemLp g conjugateDataExponent volume)
    (hg_lp65 : lpNorm g conjugateDataExponent volume ≤ M_65) :
    ∀ᵐ x ∂(volume.restrict halfSpace),
      divergenceOf (fderiv ℝ (halfSpaceTractionVelocity η g) x) = 0 := by
  obtain ⟨_, hGrad2, _, hGradBlock, _, hTend, _⟩ :=
    halfSpaceTraction_energy_memLp hη (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hBG hH hM65
      (hg_cd.of_le (by simp)) hg_bd hg_hold hg_mem65 hg_lp65
  let divL : (Cartesian →L[ℝ] Cartesian) →L[ℝ] ℝ :=
    ∑ i : Fin 3, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
      ((EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap.comp
        ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single i (1 : ℝ)))))
  have hDivL (A : Cartesian →L[ℝ] Cartesian) : divL A = divergenceOf A := by
    simp [divL, divergenceOf, Fin.sum_univ_three]
  have hg_m : ∀ input : Fin 3, AEStronglyMeasurable (fun w' => ((g w' input : ℝ) : ℂ)) volume := fun input =>
    (Complex.ofRealCLM.continuous.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) input).comp
        ((EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap)).continuous).comp_aestronglyMeasurable
      hg_cd.continuous.aestronglyMeasurable
  have hg_b : ∀ input : Fin 3, ∀ w' : Plane, ‖((g w' input : ℝ) : ℂ)‖ ≤ B_G := fun input w' => by
    simpa [Complex.norm_real] using (PiLp.norm_apply_le (g w') input).trans (hg_bd w')
  have hAE := div_ae_zero_of_lp_tendsto divL
    (fderiv ℝ (halfSpaceTractionVelocity η g))
    (fun n => fderiv ℝ (halfSpaceTractionVelocityBlock n η g))
    hGrad2 hGradBlock hTend fun n x => by
      rw [hDivL]
      exact halfSpaceTractionVelocityBlock_div_zero n hη hBG hg_m hg_b x
  filter_upwards [hAE] with x hx
  rw [← hDivL, hx]

/-- The half-space traction velocity synthesis satisfies `div (∇ w) = 0` everywhere on `halfSpace`. -/
theorem halfSpaceTraction_div_zero {η : ℝ} (hη : 0 < η)
    {g : Plane → Cartesian} (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    ∀ x ∈ halfSpace, divergenceOf (fderiv ℝ (halfSpaceTractionVelocity η g) x) = 0 := by
  obtain ⟨B_G, H, M_65, hBG, hH, hM65, hBd, hHold, hMem65, hLp65⟩ :=
    halfSpace_schauder_memLp_helpers hg_cd hg_supp
  have hAE := halfSpaceTraction_div_ae_zero hη hBG hH hM65 (hg_cd.of_le (by simp)) hBd hHold hMem65 hLp65
  let divL : (Cartesian →L[ℝ] Cartesian) →L[ℝ] ℝ :=
    ∑ i : Fin 3, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
      ((EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap.comp
        ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single i (1 : ℝ)))))
  have hDivL (A : Cartesian →L[ℝ] Cartesian) : divL A = divergenceOf A := by
    simp [divL, divergenceOf, Fin.sum_univ_three]
  have hCd1 : ContDiffOn ℝ 1 (halfSpaceTractionVelocity η g) closedHalfSpace := by
    obtain ⟨C, _, hEst⟩ := halfSpaceTraction_schauder 0 hη (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    exact (hEst hBG hH hM65 (hg_cd.of_le (by simp))
      (fun s hs z' => by have hs0 : s = 0 := Nat.le_zero.mp hs; subst hs0; simpa [norm_iteratedFDeriv_zero] using hBd z')
      (fun a b => (norm_iteratedFDeriv_zero_sub_le g a b).trans (hHold a b))
      hMem65 hLp65).1
  have hContDiv : ContinuousOn (fun x => divergenceOf (fderiv ℝ (halfSpaceTractionVelocity η g) x)) halfSpace := by
    have hContFd : ContinuousOn (fderiv ℝ (halfSpaceTractionVelocity η g)) halfSpace := by
      have hOn : ContinuousOn (fderivWithin ℝ (halfSpaceTractionVelocity η g) closedHalfSpace) halfSpace :=
        (hCd1.continuousOn_fderivWithin uniqueDiffOn_closedHalfSpace le_rfl).mono halfSpace_subset_closedHalfSpace
      refine hOn.congr fun x hx => ?_
      exact (fderivWithin_of_mem_nhds
        (Filter.mem_of_superset (isOpen_halfSpace.mem_nhds hx) halfSpace_subset_closedHalfSpace)).symm
    exact (divL.continuous.comp_continuousOn hContFd).congr fun x _ => (hDivL _).symm
  rw [MeasureTheory.ae_restrict_iff' measurableSet_halfSpace] at hAE
  let U := {y : Cartesian | y ∈ halfSpace ∧
    divergenceOf (fderiv ℝ (halfSpaceTractionVelocity η g) y) ≠ 0}
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    intro y hy
    have hPos : 0 < |divergenceOf (fderiv ℝ (halfSpaceTractionVelocity η g) y)| := abs_pos.mpr hy.2
    obtain ⟨δ₁, hδ₁, hB₁⟩ := (Metric.continuousOn_iff.mp hContDiv) y hy.1 _ hPos
    obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.isOpen_iff.mp isOpen_halfSpace y hy.1
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz => ?_⟩
    have hz1 : z ∈ Metric.ball y δ₁ := (Metric.mem_ball.mp hz).trans_le (min_le_left _ _)
    have hz2 : z ∈ halfSpace := hB₂ ((Metric.mem_ball.mp hz).trans_le (min_le_right _ _))
    refine ⟨hz2, fun h0 => ?_⟩
    have hD := hB₁ z hz2 hz1
    rw [h0, Real.dist_eq, zero_sub, abs_neg] at hD
    exact lt_irrefl _ hD
  have hU_zero : volume U = 0 := by
    rw [ae_iff] at hAE
    exact measure_mono_null (fun y hy => fun hImp => hy.2 (hImp hy.1)) hAE
  have hU_empty : U = ∅ := hU_open.eq_empty_of_measure_zero hU_zero
  intro x hx
  by_contra hNe
  have : x ∈ U := ⟨hx, hNe⟩
  rw [hU_empty] at this
  exact this

private noncomputable def adjointCLM :
    (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
  LinearMap.mkContinuous
    { toFun := ContinuousLinearMap.adjoint
      map_add' := map_add ContinuousLinearMap.adjoint
      map_smul' := map_smul ContinuousLinearMap.adjoint }
    1 (fun A => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v => ?_
      change ‖A.adjoint v‖ ≤ ‖A‖ * ‖v‖
      by_cases hv : A.adjoint v = 0
      · rw [hv, norm_zero]; positivity
      have hSq : ‖A.adjoint v‖ ^ 2 ≤ (‖A‖ * ‖v‖) * ‖A.adjoint v‖ := calc
        ‖A.adjoint v‖ ^ 2 = ⟪A.adjoint v, A.adjoint v⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪A (A.adjoint v), v⟫_ℝ := A.adjoint_inner_right _ _
        _ = ⟪v, A (A.adjoint v)⟫_ℝ := real_inner_comm _ _
        _ ≤ ‖v‖ * ‖A (A.adjoint v)‖ := real_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖A‖ * ‖A.adjoint v‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
        _ = (‖A‖ * ‖v‖) * ‖A.adjoint v‖ := by ring
      exact le_of_mul_le_mul_right (by simpa [sq] using hSq) (norm_pos_iff.mpr hv))

@[simp] private lemma adjointCLM_apply (A : Cartesian →L[ℝ] Cartesian) :
    adjointCLM A = A.adjoint := rfl

private lemma continuous_toHalfSpaceZero : Continuous (fun z' : Plane => toHalfSpace z' 0) := by
  have hEq : (fun z' : Plane => toHalfSpace z' 0) = fun z' => toHalfSpaceCLM (z', (0 : ℝ)) := by
    ext z' m
    fin_cases m <;> rfl
  rw [hEq]
  exact toHalfSpaceCLM.continuous.comp (continuous_id.prodMk continuous_const)

private lemma memLp_integrable_inner_local {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u v : α → F} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => ⟪u x, v x⟫_ℝ) μ := by
  refine (MeasureTheory.L2.integrable_inner (hu.toLp u) (hv.toLp v)).congr ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hxu hxv
  rw [hxu, hxv]

private lemma halfSpaceTraction_block_weak_eq (n : ℤ) {η B_G : ℝ}
    (hη : 0 < η) (hBG : 0 ≤ B_G) {g : Plane → Cartesian}
    (hg_m : ∀ input : Fin 3, AEStronglyMeasurable (fun w' => ((g w' input : ℝ) : ℂ)) volume)
    (hg_b : ∀ input : Fin 3, ∀ w' : Plane, ‖((g w' input : ℝ) : ℂ)‖ ≤ B_G)
    {ψ : Cartesian → Cartesian} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ) :
    (∫ x in halfSpace, frobeniusPairing
        (stress η (halfSpaceTractionPressureBlock n η g x)
          (fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x))
        (fderiv ℝ ψ x)) =
      ∫ z' : Plane, ∑ i : Fin 3,
        (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
          (fun w' => ((g w' i : ℝ) : ℂ)) z').re * ψ (toHalfSpace z' 0) i := by
  let g_c (input : Fin 3) : Plane → ℂ := fun w' => ((g w' input : ℝ) : ℂ)
  exact (by
    have hFrob (x : Cartesian) :
        frobeniusPairing
            (stress η (halfSpaceTractionPressureBlock n η g x)
              (fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x))
            (fderiv ℝ ψ x) =
          ∑ i : Fin 3, ∑ j : Fin 3,
            halfSpaceStressBlockEntry n η g i j x * fderiv ℝ (fun y => ψ y i) x (basisVec3 j) := by
      change ∑ j : Fin 3,
          ⟪stress η (halfSpaceTractionPressureBlock n η g x)
              (fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x) (basisVec3 j),
            fderiv ℝ ψ x (basisVec3 j)⟫_ℝ = _
      simp_rw [PiLp.inner_apply, Real.inner_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hProj : fderiv ℝ (fun y => ψ y i) x (basisVec3 j) = fderiv ℝ ψ x (basisVec3 j) i := by
        let pi_i := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
          (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap
        have hD := (pi_i.hasFDerivAt.comp x (hψ_cd.differentiable (by simp) x).hasFDerivAt).fderiv
        exact congrArg (fun L : Cartesian →L[ℝ] ℝ => L (basisVec3 j)) hD
      rw [hProj]
      change _ = halfSpaceStressBlockEntry n η g i j x * fderiv ℝ ψ x (basisVec3 j) i
      unfold halfSpaceStressBlockEntry
      ring
    have hψ_comp_cd (i : Fin 3) : ContDiff ℝ 1 (fun y => ψ y i) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
        (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).contDiff.comp (hψ_cd.of_le (by simp))
    have hψ_comp_supp (i : Fin 3) : HasCompactSupport (fun y => ψ y i) :=
      HasCompactSupport.of_support_subset_isCompact hψ_supp.isCompact fun y hy =>
        subset_tsupport ψ fun h0 => hy (by simp [h0])
    have hScal_cont (out : TractionComponent) (input : Fin 3) (a : ℕ) (b : Fin 2 → ℕ) :
        Continuous (fun y => (tractionScalarBlock out input n η a b (g_c input) y).re) :=
      continuous_iff_continuousAt.mpr fun x =>
        (tractionScalarBlock_re_hasFDerivAt out input n hη hBG a b (hg_m input) (hg_b input) x).1.continuousAt
    have hS_cont (i j : Fin 3) : Continuous (halfSpaceStressBlockEntry n η g i j) :=
      continuous_iff_continuousAt.mpr fun x =>
        ((halfSpaceStressBlockEntry_hasDeriv_div_zero n hη hBG hg_m hg_b i x).1 j).continuousAt
    have hS_dc (i j : Fin 3) : Continuous (fun x => fderiv ℝ (halfSpaceStressBlockEntry n η g i j) x (basisVec3 j)) := by
      have hEqFd (x : Cartesian) :
          fderiv ℝ (halfSpaceStressBlockEntry n η g i j) x (basisVec3 j) =
            -(if i = j then ∑ input : Fin 3,
                (tractionScalarBlock .pressure input n η (fin3Bump j).1 (fin3Bump j).2 (g_c input) x).re else 0) +
              η * ((∑ input : Fin 3, fderiv ℝ (fun y => (tractionScalarBlock (velComp i) input n η
                  (fin3Bump j).1 (fin3Bump j).2 (g_c input) y).re) x (basisVec3 j)) +
                (∑ input : Fin 3, fderiv ℝ (fun y => (tractionScalarBlock (velComp j) input n η
                  (fin3Bump i).1 (fin3Bump i).2 (g_c input) y).re) x (basisVec3 j))) := by
        have hVelPart_eq (m k : Fin 3) (y : Cartesian) :
            (∑ input : Fin 3, (fderiv ℝ (tractionScalarBlock (velComp m) input n η 0 0 (g_c input))
                y (basisVec3 k)).re) =
              ∑ input : Fin 3, (tractionScalarBlock (velComp m) input n η (fin3Bump k).1
                (fin3Bump k).2 (g_c input) y).re := by
          refine Finset.sum_congr rfl fun input _ => ?_
          fin_cases k
          · exact congrArg Complex.re (tractionScalarBlock_partial_tangential (velComp m) input n hη hBG 0 0
              (hg_m input) (hg_b input) 0 y)
          · exact congrArg Complex.re (tractionScalarBlock_partial_tangential (velComp m) input n hη hBG 0 0
              (hg_m input) (hg_b input) 1 y)
          · exact congrArg Complex.re (tractionScalarBlock_partial_normal (velComp m) input n hη hBG 0 0
              (hg_m input) (hg_b input) y)
        have hStress_eq : halfSpaceStressBlockEntry n η g i j = fun y =>
            -(if i = j then halfSpaceTractionPressureBlock n η g y else 0) +
              η * ((∑ input : Fin 3, (tractionScalarBlock (velComp i) input n η (fin3Bump j).1
                    (fin3Bump j).2 (g_c input) y).re) +
                  (∑ input : Fin 3, (tractionScalarBlock (velComp j) input n η (fin3Bump i).1
                    (fin3Bump i).2 (g_c input) y).re)) := by
          funext y
          rw [halfSpaceStressBlockEntry_eq_blocks n hη hBG hg_m hg_b i j y,
            hVelPart_eq i j y, hVelPart_eq j i y]
        have hQ_eq : fderiv ℝ (halfSpaceTractionPressureBlock n η g) x (basisVec3 j) =
            ∑ input : Fin 3, (tractionScalarBlock .pressure input n η (fin3Bump j).1 (fin3Bump j).2
              (g_c input) x).re := by
          have hEqP : halfSpaceTractionPressureBlock n η g = fun z => ∑ input : Fin 3,
              (tractionScalarBlock .pressure input n η 0 0 (g_c input) z).re :=
            funext (halfSpaceTractionPressureBlock_eq_sum n η g)
          have hf : fderiv ℝ (halfSpaceTractionPressureBlock n η g) x =
              ∑ input : Fin 3, fderiv ℝ (fun z => (tractionScalarBlock .pressure input n η 0 0 (g_c input) z).re) x := by
            rw [hEqP]
            exact fderiv_fun_sum fun input _ =>
              (tractionScalarBlock_re_hasFDerivAt .pressure input n hη hBG 0 0 (hg_m input) (hg_b input) x).1
          rw [hf]
          simp only [FunLike.coe_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun input _ => ?_
          fin_cases j
          · exact (tractionScalarBlock_re_hasFDerivAt .pressure input n hη hBG 0 0 (hg_m input) (hg_b input) x).2.1 0
          · exact (tractionScalarBlock_re_hasFDerivAt .pressure input n hη hBG 0 0 (hg_m input) (hg_b input) x).2.1 1
          · exact (tractionScalarBlock_re_hasFDerivAt .pressure input n hη hBG 0 0 (hg_m input) (hg_b input) x).2.2
        have hScal (out : TractionComponent) (input : Fin 3) (a : ℕ) (b : Fin 2 → ℕ) :
            DifferentiableAt ℝ (fun y => (tractionScalarBlock out input n η a b (g_c input) y).re) x :=
          (tractionScalarBlock_re_hasFDerivAt out input n hη hBG a b (hg_m input) (hg_b input) x).1
        have hQ_diff : DifferentiableAt ℝ (halfSpaceTractionPressureBlock n η g) x := by
          have hEqP : halfSpaceTractionPressureBlock n η g = fun y => ∑ input : Fin 3,
              (tractionScalarBlock .pressure input n η 0 0 (g_c input) y).re :=
            funext (halfSpaceTractionPressureBlock_eq_sum n η g)
          rw [hEqP]; exact DifferentiableAt.fun_sum fun input _ => hScal .pressure input 0 0
        rw [hStress_eq]
        have hP : DifferentiableAt ℝ (fun y => -(if i = j then halfSpaceTractionPressureBlock n η g y else 0)) x := by
          by_cases hij : i = j <;> simp [hij]; exact hQ_diff
        have hV1 : DifferentiableAt ℝ (fun y => ∑ input : Fin 3,
            (tractionScalarBlock (velComp i) input n η (fin3Bump j).1 (fin3Bump j).2 (g_c input) y).re) x :=
          DifferentiableAt.fun_sum fun input _ => hScal (velComp i) input _ _
        have hV2 : DifferentiableAt ℝ (fun y => ∑ input : Fin 3,
            (tractionScalarBlock (velComp j) input n η (fin3Bump i).1 (fin3Bump i).2 (g_c input) y).re) x :=
          DifferentiableAt.fun_sum fun input _ => hScal (velComp j) input _ _
        rw [fderiv_fun_add hP ((hV1.fun_add hV2).const_mul η), fderiv_const_mul (hV1.fun_add hV2), fderiv_fun_add hV1 hV2]
        have hP_f : fderiv ℝ (fun y => -(if i = j then halfSpaceTractionPressureBlock n η g y else 0)) x
            (basisVec3 j) = -(if i = j then ∑ input : Fin 3,
              (tractionScalarBlock .pressure input n η (fin3Bump j).1 (fin3Bump j).2 (g_c input) x).re else 0) := by
          by_cases hij : i = j <;> simp [hij, hQ_eq]
        have hf1 : fderiv ℝ (fun y => ∑ input : Fin 3,
            (tractionScalarBlock (velComp i) input n η (fin3Bump j).1 (fin3Bump j).2 (g_c input) y).re)
            x = ∑ input : Fin 3, fderiv ℝ (fun y =>
              (tractionScalarBlock (velComp i) input n η (fin3Bump j).1 (fin3Bump j).2 (g_c input) y).re) x :=
          fderiv_fun_sum fun input _ => hScal (velComp i) input _ _
        have hf2 : fderiv ℝ (fun y => ∑ input : Fin 3,
            (tractionScalarBlock (velComp j) input n η (fin3Bump i).1 (fin3Bump i).2 (g_c input) y).re)
            x = ∑ input : Fin 3, fderiv ℝ (fun y =>
              (tractionScalarBlock (velComp j) input n η (fin3Bump i).1 (fin3Bump i).2 (g_c input) y).re) x :=
          fderiv_fun_sum fun input _ => hScal (velComp j) input _ _
        simp only [add_apply, smul_apply, smul_eq_mul,
          hP_f, hf1, hf2, FunLike.coe_sum, Finset.sum_apply]
      have hFun_cont (out : TractionComponent) (input : Fin 3) (a : ℕ) (b : Fin 2 → ℕ) :
          Continuous (fun x => fderiv ℝ (fun y => (tractionScalarBlock out input n η a b (g_c input) y).re) x
            (basisVec3 j)) := by
        have hEqC : (fun x => fderiv ℝ (fun y => (tractionScalarBlock out input n η a b (g_c input) y).re) x
            (basisVec3 j)) = fun x =>
              (tractionScalarBlock out input n η (if j = 2 then a + 1 else a)
                (match j with | 0 => bumpCoord b 0 | 1 => bumpCoord b 1 | 2 => b) (g_c input) x).re := by
          funext x
          fin_cases j
          · exact (tractionScalarBlock_re_hasFDerivAt out input n hη hBG a b (hg_m input) (hg_b input) x).2.1 0
          · exact (tractionScalarBlock_re_hasFDerivAt out input n hη hBG a b (hg_m input) (hg_b input) x).2.1 1
          · exact (tractionScalarBlock_re_hasFDerivAt out input n hη hBG a b (hg_m input) (hg_b input) x).2.2
        rw [hEqC]
        exact hScal_cont _ _ _ _
      rw [funext hEqFd]
      refine Continuous.add ?_ (Continuous.const_mul (Continuous.add
        (continuous_finsetSum _ fun input _ => hFun_cont (velComp i) input _ _)
        (continuous_finsetSum _ fun input _ => hFun_cont (velComp j) input _ _)) η)
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        exact (continuous_finsetSum _ fun input _ => hScal_cont .pressure input _ _).neg
      · simp only [hij, ↓reduceIte, neg_zero]
        exact continuous_const
    have hInt_term (i j : Fin 3) : IntegrableOn
        (fun x => halfSpaceStressBlockEntry n η g i j x * fderiv ℝ (fun y => ψ y i) x (basisVec3 j))
        halfSpace volume := by
      have hDc : Continuous (fun y => fderiv ℝ (fun z => ψ z i) y (basisVec3 j)) :=
        ((hψ_comp_cd i).continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hSupp : HasCompactSupport (fun x =>
          halfSpaceStressBlockEntry n η g i j x * fderiv ℝ (fun y => ψ y i) x (basisVec3 j)) :=
        HasCompactSupport.of_support_subset_isCompact hψ_supp.isCompact fun x hx => by
          by_contra hNot
          have hZero : (fun z => ψ z i) =ᶠ[𝓝 x] 0 :=
            (notMem_tsupport_iff_eventuallyEq.mp hNot).mono fun y hy => by simp [hy]
          exact hx (by simp [hZero.fderiv_eq])
      exact (((hS_cont i j).mul hDc).integrable_of_hasCompactSupport hSupp).integrableOn
    have hInt_sum (i : Fin 3) : IntegrableOn
        (fun x => ∑ j : Fin 3,
          halfSpaceStressBlockEntry n η g i j x * fderiv ℝ (fun y => ψ y i) x (basisVec3 j))
        halfSpace volume :=
      integrable_finsetSum _ fun j _ => hInt_term i j
    have hInt_deriv (i j : Fin 3) : IntegrableOn
        (fun x => fderiv ℝ (halfSpaceStressBlockEntry n η g i j) x (basisVec3 j) * ψ x i)
        halfSpace volume := by
      have hSupp : HasCompactSupport (fun x =>
          fderiv ℝ (halfSpaceStressBlockEntry n η g i j) x (basisVec3 j) * ψ x i) :=
        HasCompactSupport.of_support_subset_isCompact hψ_supp.isCompact fun x hx =>
          subset_tsupport ψ fun h0 => hx (by simp [h0])
      exact (((hS_dc i j).mul (hψ_comp_cd i).continuous).integrable_of_hasCompactSupport hSupp).integrableOn
    have hRow (i : Fin 3) :
        (∫ x in halfSpace, ∑ j : Fin 3,
            halfSpaceStressBlockEntry n η g i j x * fderiv ℝ (fun y => ψ y i) x (basisVec3 j)) =
          ∫ z' : Plane,
            (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
              (g_c i) z').re * ψ (toHalfSpace z' 0) i := by
      rw [integral_finsetSum _ fun j _ => hInt_term i j]
      have h0 : (∫ x in halfSpace, halfSpaceStressBlockEntry n η g i 0 x * fderiv ℝ (fun y => ψ y i) x (basisVec3 0)) =
          -(∫ x in halfSpace, fderiv ℝ (halfSpaceStressBlockEntry n η g i 0) x (basisVec3 0) * ψ x i) := by
        simpa only [Fin.castSucc_zero] using halfSpace_ibp_tangential 0 (hS_cont i 0)
          (fun x => (halfSpaceStressBlockEntry_hasDeriv_div_zero n hη hBG hg_m hg_b i x).1 0)
          (hS_dc i 0) (hψ_comp_cd i) (hψ_comp_supp i)
      have h1 : (∫ x in halfSpace, halfSpaceStressBlockEntry n η g i 1 x * fderiv ℝ (fun y => ψ y i) x (basisVec3 1)) =
          -(∫ x in halfSpace, fderiv ℝ (halfSpaceStressBlockEntry n η g i 1) x (basisVec3 1) * ψ x i) := by
        simpa only [Fin.castSucc_one] using halfSpace_ibp_tangential 1 (hS_cont i 1)
          (fun x => (halfSpaceStressBlockEntry_hasDeriv_div_zero n hη hBG hg_m hg_b i x).1 1)
          (hS_dc i 1) (hψ_comp_cd i) (hψ_comp_supp i)
      have h2 := halfSpace_ibp_normal (hS_cont i 2)
        (fun x => (halfSpaceStressBlockEntry_hasDeriv_div_zero n hη hBG hg_m hg_b i x).1 2)
        (hS_dc i 2) (hψ_comp_cd i) (hψ_comp_supp i)
      rw [Fin.sum_univ_three]
      change (∫ x in halfSpace, halfSpaceStressBlockEntry n η g i 0 x * fderiv ℝ (fun y => ψ y i) x (basisVec3 0)) +
          (∫ x in halfSpace, halfSpaceStressBlockEntry n η g i 1 x * fderiv ℝ (fun y => ψ y i) x (basisVec3 1)) +
          (∫ x in halfSpace, halfSpaceStressBlockEntry n η g i 2 x * fderiv ℝ (fun y => ψ y i) x (basisVec3 2)) = _
      rw [h0, h1, h2]
      have hDivZero :
          (∫ x in halfSpace, fderiv ℝ (halfSpaceStressBlockEntry n η g i 0) x (basisVec3 0) * ψ x i) +
            (∫ x in halfSpace, fderiv ℝ (halfSpaceStressBlockEntry n η g i 1) x (basisVec3 1) * ψ x i) +
            (∫ x in halfSpace, fderiv ℝ (halfSpaceStressBlockEntry n η g i 2) x (basisVec3 2) * ψ x i) = 0 := by
        have hAdd1 : (∫ x in halfSpace, fderiv ℝ (halfSpaceStressBlockEntry n η g i 0) x (basisVec3 0) * ψ x i) +
            (∫ x in halfSpace, fderiv ℝ (halfSpaceStressBlockEntry n η g i 1) x (basisVec3 1) * ψ x i) =
            ∫ x in halfSpace, (fderiv ℝ (halfSpaceStressBlockEntry n η g i 0) x (basisVec3 0) * ψ x i +
              fderiv ℝ (halfSpaceStressBlockEntry n η g i 1) x (basisVec3 1) * ψ x i) :=
          (integral_add (hInt_deriv i 0) (hInt_deriv i 1)).symm
        have hAdd2 : (∫ x in halfSpace, (fderiv ℝ (halfSpaceStressBlockEntry n η g i 0) x (basisVec3 0) * ψ x i +
              fderiv ℝ (halfSpaceStressBlockEntry n η g i 1) x (basisVec3 1) * ψ x i)) +
            (∫ x in halfSpace, fderiv ℝ (halfSpaceStressBlockEntry n η g i 2) x (basisVec3 2) * ψ x i) =
            ∫ x in halfSpace, (fderiv ℝ (halfSpaceStressBlockEntry n η g i 0) x (basisVec3 0) * ψ x i +
              fderiv ℝ (halfSpaceStressBlockEntry n η g i 1) x (basisVec3 1) * ψ x i +
              fderiv ℝ (halfSpaceStressBlockEntry n η g i 2) x (basisVec3 2) * ψ x i) :=
          (integral_add ((hInt_deriv i 0).add (hInt_deriv i 1)) (hInt_deriv i 2)).symm
        rw [hAdd1, hAdd2]
        have hPt (x : Cartesian) :
            fderiv ℝ (halfSpaceStressBlockEntry n η g i 0) x (basisVec3 0) * ψ x i +
              fderiv ℝ (halfSpaceStressBlockEntry n η g i 1) x (basisVec3 1) * ψ x i +
              fderiv ℝ (halfSpaceStressBlockEntry n η g i 2) x (basisVec3 2) * ψ x i = 0 := by
          have hd := (halfSpaceStressBlockEntry_hasDeriv_div_zero n hη hBG hg_m hg_b i x).2
          rw [Fin.sum_univ_three] at hd
          calc _ = (fderiv ℝ (halfSpaceStressBlockEntry n η g i 0) x (basisVec3 0) +
              fderiv ℝ (halfSpaceStressBlockEntry n η g i 1) x (basisVec3 1) +
              fderiv ℝ (halfSpaceStressBlockEntry n η g i 2) x (basisVec3 2)) * ψ x i := by ring
            _ = 0 * ψ x i := by rw [hd]
            _ = 0 := zero_mul _
        simp_rw [hPt, integral_zero]
      have hBdy : (fun z' : Plane =>
          halfSpaceStressBlockEntry n η g i 2 (toHalfSpace z' 0) * ψ (toHalfSpace z' 0) i) =
          fun z' => -((planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
            (g_c i) z').re * ψ (toHalfSpace z' 0) i) := by
        funext z'
        have hb := congrArg Neg.neg (halfSpaceStressBlockEntry_boundary_traction n hη hBG hg_m hg_b i z')
        rw [neg_neg] at hb
        rw [hb, neg_mul]
      have hSumEq : -(∫ x in halfSpace, fderiv ℝ (halfSpaceStressBlockEntry n η g i 0) x (basisVec3 0) * ψ x i) +
          -(∫ x in halfSpace, fderiv ℝ (halfSpaceStressBlockEntry n η g i 1) x (basisVec3 1) * ψ x i) +
          (-(∫ z' : Plane, halfSpaceStressBlockEntry n η g i 2 (toHalfSpace z' 0) * ψ (toHalfSpace z' 0) i) -
            ∫ x in halfSpace, fderiv ℝ (halfSpaceStressBlockEntry n η g i 2) x (basisVec3 2) * ψ x i) =
          -(∫ z' : Plane, halfSpaceStressBlockEntry n η g i 2 (toHalfSpace z' 0) * ψ (toHalfSpace z' 0) i) -
            ((∫ x in halfSpace, fderiv ℝ (halfSpaceStressBlockEntry n η g i 0) x (basisVec3 0) * ψ x i) +
              (∫ x in halfSpace, fderiv ℝ (halfSpaceStressBlockEntry n η g i 1) x (basisVec3 1) * ψ x i) +
              (∫ x in halfSpace, fderiv ℝ (halfSpaceStressBlockEntry n η g i 2) x (basisVec3 2) * ψ x i)) := by ring
      rw [hSumEq, hDivZero, sub_zero, hBdy, integral_neg, neg_neg]
    have hBdy_int (i : Fin 3) : Integrable (fun z' : Plane =>
        (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
          (g_c i) z').re * ψ (toHalfSpace z' 0) i) volume := by
      have hContConv : Continuous (fun z' : Plane =>
          (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
            (g_c i) z').re) := by
        have hEq : (fun z' : Plane =>
            (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
              (g_c i) z').re) =
            fun z' => -(halfSpaceStressBlockEntry n η g i 2 (toHalfSpace z' 0)) := by
          funext z'
          exact (halfSpaceStressBlockEntry_boundary_traction n hη hBG hg_m hg_b i z').symm
        rw [hEq]
        exact ((hS_cont i 2).comp continuous_toHalfSpaceZero).neg
      have hPsi_cont : Continuous (fun z' : Plane => ψ (toHalfSpace z' 0) i) :=
        (hψ_comp_cd i).continuous.comp continuous_toHalfSpaceZero
      have hPsi_supp : HasCompactSupport (fun z' : Plane =>
          (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
            (g_c i) z').re * ψ (toHalfSpace z' 0) i) := by
        obtain ⟨R₀, hR₀⟩ := hψ_supp.isCompact.isBounded.subset_ball (0 : Cartesian)
        let R := max R₀ 1
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) R) fun z' hz' => ?_
        rw [mem_closedBall_zero_iff]
        by_contra hGt
        push Not at hGt
        have hNorm : R ≤ ‖toHalfSpace z' 0‖ := by
          have hSq : ‖z'‖ ^ 2 ≤ ‖toHalfSpace z' 0‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq z',
              EuclideanSpace.real_norm_sq_eq (toHalfSpace z' 0),
              Fin.sum_univ_two, Fin.sum_univ_three]
            change (z' 0) ^ 2 + (z' 1) ^ 2 ≤ (z' 0) ^ 2 + (z' 1) ^ 2 + 0 ^ 2
            linarith [sq_nonneg (0 : ℝ)]
          have hR_le : R ^ 2 ≤ ‖z'‖ ^ 2 := by nlinarith [le_max_right R₀ 1]
          nlinarith [norm_nonneg (toHalfSpace z' 0), le_max_right R₀ 1]
        have hZero : ψ (toHalfSpace z' 0) = 0 := by
          by_contra hne
          have hMem := (hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))) (subset_tsupport ψ hne)
          rw [mem_ball_zero_iff] at hMem
          linarith
        exact hz' (by simp [hZero])
      exact (hContConv.mul hPsi_cont).integrable_of_hasCompactSupport hPsi_supp
    simp_rw [hFrob]
    rw [integral_finsetSum _ fun i _ => hInt_sum i]
    simp_rw [hRow]
    rw [integral_finsetSum _ fun i _ => hBdy_int i])

private lemma halfSpaceTraction_lhs_tendsto {η : ℝ} {ψ : Cartesian → Cartesian}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    (q : Cartesian → ℝ) (G : Cartesian → (Cartesian →L[ℝ] Cartesian))
    (qB : ℤ → Cartesian → ℝ) (gB : ℤ → Cartesian → (Cartesian →L[ℝ] Cartesian))
    (hGrad2 : MemLp G 2 (volume.restrict halfSpace))
    (hQ2 : MemLp q 2 (volume.restrict halfSpace))
    (hGradBlock : ∀ n : ℤ, MemLp (gB n) 2 (volume.restrict halfSpace))
    (hQBlock : ∀ n : ℤ, MemLp (qB n) 2 (volume.restrict halfSpace))
    (hGradTend : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
        (hGradBlock n).toLp (gB n))
      atTop (𝓝 (hGrad2.toLp G)))
    (hQTend : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
        (hQBlock n).toLp (qB n))
      atTop (𝓝 (hQ2.toLp q))) :
    Tendsto (fun N : ℕ =>
        ∫ x in halfSpace, frobeniusPairing
          (stress η (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), qB n x)
            (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), gB n x))
          (fderiv ℝ ψ x))
      atTop
      (𝓝 (∫ x in halfSpace, frobeniusPairing
        (stress η (q x) (G x)) (fderiv ℝ ψ x))) := by
  let stressG (j : Fin 3) : (Cartesian →L[ℝ] Cartesian) →L[ℝ] Cartesian :=
    (2 * η) • (ContinuousLinearMap.apply ℝ Cartesian (basisVec3 j)).comp
      ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (Cartesian →L[ℝ] Cartesian) + adjointCLM))
  let qL (j : Fin 3) : ℝ →L[ℝ] Cartesian :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (-(basisVec3 j))
  have hStress_term (j : Fin 3) (q₀ : ℝ) (G₀ : Cartesian →L[ℝ] Cartesian) :
      stress η q₀ G₀ (basisVec3 j) = qL j q₀ + stressG j G₀ := by
    simp [stress, stressG, qL, strain, adjointCLM_apply, ContinuousLinearMap.smulRight_apply]
  have hComp_m (j : Fin 3) : MemLp (fun x => fderiv ℝ ψ x (basisVec3 j)) 2 (volume.restrict halfSpace) :=
    (((hψ_cd.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const |>.memLp_of_hasCompactSupport
      (p := 2) (μ := volume)
      (HasCompactSupport.of_support_subset_isCompact hψ_supp.isCompact fun x hx => by
        by_contra hNot
        have hZero : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hNot
        exact hx (by simp [hZero.fderiv_eq]))).restrict halfSpace
  have hTermTend (j : Fin 3) : Tendsto (fun N : ℕ =>
      ∫ x in halfSpace, ⟪stress η
        (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), qB n x)
        (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), gB n x)
        (basisVec3 j), fderiv ℝ ψ x (basisVec3 j)⟫_ℝ)
      atTop
      (𝓝 (∫ x in halfSpace, ⟪stress η (q x) (G x) (basisVec3 j),
        fderiv ℝ ψ x (basisVec3 j)⟫_ℝ)) := by
    let qN (N : ℕ) (x : Cartesian) := ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), qB n x
    let gN (N : ℕ) (x : Cartesian) := ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), gB n x
    have hqN_m (N : ℕ) : MemLp (qN N) 2 (volume.restrict halfSpace) :=
      memLp_finsetSum_fun (Finset.Ico (-(N : ℤ)) (N : ℤ)) hQBlock
    have hgN_m (N : ℕ) : MemLp (gN N) 2 (volume.restrict halfSpace) :=
      memLp_finsetSum_fun (Finset.Ico (-(N : ℤ)) (N : ℤ)) hGradBlock
    have hqN_t : Tendsto (fun N => (hqN_m N).toLp (qN N)) atTop (𝓝 (hQ2.toLp q)) := by
      have hEq : (fun N : ℕ => ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), (hQBlock n).toLp (qB n)) =
          fun N : ℕ => (hqN_m N).toLp (qN N) :=
        funext fun N => finset_sum_toLp _ hQBlock
      rw [← hEq]
      exact hQTend
    have hgN_t : Tendsto (fun N => (hgN_m N).toLp (gN N)) atTop (𝓝 (hGrad2.toLp G)) := by
      have hEq : (fun N : ℕ => ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), (hGradBlock n).toLp (gB n)) =
          fun N : ℕ => (hgN_m N).toLp (gN N) :=
        funext fun N => finset_sum_toLp _ hGradBlock
      rw [← hEq]
      exact hGradTend
    have hQ_s := tendsto_lp_comp_clm (qL j) hqN_m hQ2 hqN_t
    have hG_s := tendsto_lp_comp_clm (stressG j) hgN_m hGrad2 hgN_t
    have hTot := hQ_s.add hG_s
    have hPair := Filter.Tendsto.inner (𝕜 := ℝ) hTot
      (tendsto_const_nhds (x := (hComp_m j).toLp (fun x => fderiv ℝ ψ x (basisVec3 j))))
    have hLHS_eq (N : ℕ) :
        ⟪((memLp_comp_clm (qL j) (hqN_m N)).1).toLp (fun x => qL j (qN N x)) +
            ((memLp_comp_clm (stressG j) (hgN_m N)).1).toLp (fun x => stressG j (gN N x)),
          (hComp_m j).toLp (fun x => fderiv ℝ ψ x (basisVec3 j))⟫_ℝ =
        ∫ x in halfSpace, ⟪stress η (qN N x) (gN N x) (basisVec3 j), fderiv ℝ ψ x (basisVec3 j)⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add (((memLp_comp_clm (qL j) (hqN_m N)).1).toLp _)
          (((memLp_comp_clm (stressG j) (hgN_m N)).1).toLp _),
        ((memLp_comp_clm (qL j) (hqN_m N)).1).coeFn_toLp,
        ((memLp_comp_clm (stressG j) (hgN_m N)).1).coeFn_toLp,
        (hComp_m j).coeFn_toLp] with x hAdd h1 h2 h3
      simp only [Pi.add_apply] at hAdd
      rw [hAdd, h1, h2, h3, ← hStress_term j]
    have hRHS_eq :
        ⟪((memLp_comp_clm (qL j) hQ2).1).toLp (fun x => qL j (q x)) +
            ((memLp_comp_clm (stressG j) hGrad2).1).toLp (fun x => stressG j (G x)),
          (hComp_m j).toLp (fun x => fderiv ℝ ψ x (basisVec3 j))⟫_ℝ =
        ∫ x in halfSpace, ⟪stress η (q x) (G x) (basisVec3 j),
          fderiv ℝ ψ x (basisVec3 j)⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add (((memLp_comp_clm (qL j) hQ2).1).toLp _)
          (((memLp_comp_clm (stressG j) hGrad2).1).toLp _),
        ((memLp_comp_clm (qL j) hQ2).1).coeFn_toLp,
        ((memLp_comp_clm (stressG j) hGrad2).1).coeFn_toLp,
        (hComp_m j).coeFn_toLp] with x hAdd h1 h2 h3
      simp only [Pi.add_apply] at hAdd
      rw [hAdd, h1, h2, h3, ← hStress_term j]
    have hFunL : (fun N => ⟪((memLp_comp_clm (qL j) (hqN_m N)).1).toLp (fun x => qL j (qN N x)) +
          ((memLp_comp_clm (stressG j) (hgN_m N)).1).toLp (fun x => stressG j (gN N x)),
        (hComp_m j).toLp (fun x => fderiv ℝ ψ x (basisVec3 j))⟫_ℝ) =
        fun N => ∫ x in halfSpace, ⟪stress η (qN N x) (gN N x) (basisVec3 j), fderiv ℝ ψ x (basisVec3 j)⟫_ℝ :=
      funext hLHS_eq
    rw [← hFunL, ← hRHS_eq]
    exact hPair
  have hFrob_eq_sum (q₀ : Cartesian → ℝ) (G₀ : Cartesian → (Cartesian →L[ℝ] Cartesian))
      (hq : MemLp q₀ 2 (volume.restrict halfSpace))
      (hG : MemLp G₀ 2 (volume.restrict halfSpace)) :
      (∫ x in halfSpace, frobeniusPairing (stress η (q₀ x) (G₀ x)) (fderiv ℝ ψ x)) =
        ∑ j : Fin 3, ∫ x in halfSpace, ⟪stress η (q₀ x) (G₀ x) (basisVec3 j), fderiv ℝ ψ x (basisVec3 j)⟫_ℝ := by
    change (∫ x in halfSpace, ∑ j : Fin 3,
        ⟪stress η (q₀ x) (G₀ x) (basisVec3 j), fderiv ℝ ψ x (basisVec3 j)⟫_ℝ) = _
    rw [← integral_finsetSum]
    intro j _
    have hSm : MemLp (fun x => stress η (q₀ x) (G₀ x) (basisVec3 j)) 2 (volume.restrict halfSpace) := by
      have hEq : (fun x => stress η (q₀ x) (G₀ x) (basisVec3 j)) =
          fun x => qL j (q₀ x) + stressG j (G₀ x) := funext fun x => hStress_term j (q₀ x) (G₀ x)
      rw [hEq]
      exact (memLp_comp_clm (qL j) hq).1.add (memLp_comp_clm (stressG j) hG).1
    exact memLp_integrable_inner_local hSm (hComp_m j)
  have hBig := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun j _ => hTermTend j
  have hEqL : (fun N : ℕ => ∑ j : Fin 3, ∫ x in halfSpace,
        ⟪stress η (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), qB n x)
            (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), gB n x) (basisVec3 j),
          fderiv ℝ ψ x (basisVec3 j)⟫_ℝ) =
      fun N : ℕ => ∫ x in halfSpace, frobeniusPairing
        (stress η (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), qB n x)
          (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), gB n x))
        (fderiv ℝ ψ x) :=
    funext fun N => (hFrob_eq_sum
      (fun x => ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), qB n x)
      (fun x => ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), gB n x)
      (memLp_finsetSum_fun (Finset.Ico (-(N : ℤ)) (N : ℤ)) hQBlock)
    (memLp_finsetSum_fun (Finset.Ico (-(N : ℤ)) (N : ℤ)) hGradBlock)).symm
  have hEqR := (hFrob_eq_sum q G hQ2 hGrad2).symm
  rw [← hEqL, ← hEqR]
  exact hBig

/-- Weak Stokes traction identity on `halfSpace` for the half-space traction synthesis
with smooth compactly supported boundary datum `g`. -/
theorem halfSpaceTraction_weak_eq {η : ℝ} (hη : 0 < η)
    {g : Plane → Cartesian} (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    {ψ : Cartesian → Cartesian} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ) :
    (∫ x in halfSpace, frobeniusPairing
        (stress η (halfSpaceTractionPressure η g x) (fderiv ℝ (halfSpaceTractionVelocity η g) x))
        (fderiv ℝ ψ x)) =
      ∫ z' : Plane, ⟪g z', ψ (toHalfSpace z' 0)⟫_ℝ := by
  obtain ⟨B_G, H, M_65, hBG, hH, hM65, hBd, hHold, hMem65, hLp65⟩ :=
    halfSpace_schauder_memLp_helpers hg_cd hg_supp
  obtain ⟨_, hGrad2, hQ2, hGradBlock, hQBlock, hGradTend, hQTend⟩ :=
    halfSpaceTraction_energy_memLp hη (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hBG hH hM65
      (hg_cd.of_le (by simp)) hBd hHold hMem65 hLp65
  let g_c (input : Fin 3) : Plane → ℂ := fun w' => ((g w' input : ℝ) : ℂ)
  have hg_m (input : Fin 3) : AEStronglyMeasurable (g_c input) volume :=
    (Complex.ofRealCLM.continuous.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) input).comp
        ((EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap)).continuous).comp_aestronglyMeasurable
      hg_cd.continuous.aestronglyMeasurable
  have hg_b (input : Fin 3) (w' : Plane) : ‖g_c input w'‖ ≤ B_G := by
    simpa [g_c, Complex.norm_real] using (PiLp.norm_apply_le (g w') input).trans (hBd w')
  have hBlock_ibp (n : ℤ) :=
    halfSpaceTraction_block_weak_eq n hη hBG hg_m hg_b hψ_cd hψ_supp
  -- 2. Sum hBlock_ibp over n ∈ Ico (-N) N and pass N → ∞
  have hPartial_ibp (N : ℕ) :
      (∫ x in halfSpace, frobeniusPairing
          (stress η (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), halfSpaceTractionPressureBlock n η g x)
            (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x))
          (fderiv ℝ ψ x)) =
        ∑ i : Fin 3, ∫ z' : Plane,
          (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
            (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
              (g_c i) z').re) * ψ (toHalfSpace z' 0) i := by
    have hStress_sum (x : Cartesian) :
        frobeniusPairing
            (stress η (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), halfSpaceTractionPressureBlock n η g x)
              (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x))
            (fderiv ℝ ψ x) =
          ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), frobeniusPairing
            (stress η (halfSpaceTractionPressureBlock n η g x)
              (fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x))
            (fderiv ℝ ψ x) := by
      let qB (n : ℤ) := halfSpaceTractionPressureBlock n η g x
      let gB (n : ℤ) := fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x
      let s := Finset.Ico (-(N : ℤ)) (N : ℤ)
      have hAdSum : ContinuousLinearMap.adjoint (∑ n ∈ s, gB n) = ∑ n ∈ s, (gB n).adjoint := by
        change adjointCLM (∑ n ∈ s, gB n) = ∑ n ∈ s, adjointCLM (gB n)
        exact map_sum adjointCLM gB s
      have hStrSum : stress η (∑ n ∈ s, qB n) (∑ n ∈ s, gB n) = ∑ n ∈ s, stress η (qB n) (gB n) := by
        ext v
        simp only [stress, strain, hAdSum, add_apply, smul_apply, ContinuousLinearMap.id_apply,
          FunLike.coe_sum, Finset.sum_apply, neg_smul]
        simp only [Finset.sum_smul, smul_add, Finset.smul_sum, Finset.sum_add_distrib,
          ← Finset.sum_neg_distrib]
      rw [hStrSum]
      unfold frobeniusPairing
      simp_rw [FunLike.coe_sum, Finset.sum_apply, sum_inner]
      exact Finset.sum_comm
    have hInt_n (n : ℤ) : IntegrableOn (fun x => frobeniusPairing
        (stress η (halfSpaceTractionPressureBlock n η g x)
          (fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x))
        (fderiv ℝ ψ x)) halfSpace volume := by
      have hComp_m (j : Fin 3) : MemLp (fun x => fderiv ℝ ψ x (basisVec3 j)) 2 (volume.restrict halfSpace) :=
        (((hψ_cd.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const |>.memLp_of_hasCompactSupport
          (p := 2) (μ := volume)
          (HasCompactSupport.of_support_subset_isCompact hψ_supp.isCompact fun x hx => by
            by_contra hNot
            have hZero : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hNot
            exact hx (by simp [hZero.fderiv_eq]))).restrict halfSpace
      have hStress_m (j : Fin 3) : MemLp (fun x =>
          stress η (halfSpaceTractionPressureBlock n η g x)
            (fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x) (basisVec3 j))
          2 (volume.restrict halfSpace) := by
        let qL : ℝ →L[ℝ] Cartesian :=
          (ContinuousLinearMap.id ℝ ℝ).smulRight (-(basisVec3 j))
        have hEq_s (x : Cartesian) :
            stress η (halfSpaceTractionPressureBlock n η g x)
              (fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x) (basisVec3 j) =
              -(halfSpaceTractionPressureBlock n η g x • basisVec3 j) +
                (2 * η) • strain (fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x) (basisVec3 j) := by
          simp [stress, neg_smul]
        let stressG : (Cartesian →L[ℝ] Cartesian) →L[ℝ] Cartesian :=
          (2 * η) • (ContinuousLinearMap.apply ℝ Cartesian (basisVec3 j)).comp
            ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (Cartesian →L[ℝ] Cartesian) + adjointCLM))
        have hEq2 : (fun x => stress η (halfSpaceTractionPressureBlock n η g x)
            (fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x) (basisVec3 j)) =
            fun x => qL (halfSpaceTractionPressureBlock n η g x) +
              stressG (fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x) := by
          funext x
          rw [hEq_s]
          simp [qL, stressG, strain, adjointCLM_apply, ContinuousLinearMap.smulRight_apply]
        rw [hEq2]
        exact (memLp_comp_clm qL (hQBlock n)).1.add (memLp_comp_clm stressG (hGradBlock n)).1
      change Integrable (fun x => ∑ j : Fin 3,
          ⟪stress η (halfSpaceTractionPressureBlock n η g x)
              (fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x) (basisVec3 j),
            fderiv ℝ ψ x (basisVec3 j)⟫_ℝ) (volume.restrict halfSpace)
      exact integrable_finsetSum _ fun j _ =>
        memLp_integrable_inner_local (hStress_m j) (hComp_m j)
    simp_rw [hStress_sum]
    rw [integral_finsetSum _ fun n _ => hInt_n n]
    simp_rw [hBlock_ibp]
    have hBdy_int' (n : ℤ) (i : Fin 3) : Integrable (fun z' : Plane =>
        (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
          (g_c i) z').re * ψ (toHalfSpace z' 0) i) volume := by
      have hS_cont : Continuous (halfSpaceStressBlockEntry n η g i 2) :=
        continuous_iff_continuousAt.mpr fun x =>
          ((halfSpaceStressBlockEntry_hasDeriv_div_zero n hη hBG hg_m hg_b i x).1 2).continuousAt
      have hContConv : Continuous (fun z' : Plane =>
          (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
            (g_c i) z').re) := by
        have hEq : (fun z' : Plane =>
            (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
              (g_c i) z').re) =
            fun z' => -(halfSpaceStressBlockEntry n η g i 2 (toHalfSpace z' 0)) :=
          funext fun z' => (halfSpaceStressBlockEntry_boundary_traction n hη hBG hg_m hg_b i z').symm
        rw [hEq]
        exact (hS_cont.comp continuous_toHalfSpaceZero).neg
      have hPsi_cont : Continuous (fun z' : Plane => ψ (toHalfSpace z' 0) i) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
          (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).continuous.comp
          (hψ_cd.continuous.comp continuous_toHalfSpaceZero)
      have hPsi_supp : HasCompactSupport (fun z' : Plane =>
          (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
            (g_c i) z').re * ψ (toHalfSpace z' 0) i) := by
        obtain ⟨R₀, hR₀⟩ := hψ_supp.isCompact.isBounded.subset_ball (0 : Cartesian)
        let R := max R₀ 1
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) R) fun z' hz' => ?_
        rw [mem_closedBall_zero_iff]
        by_contra hGt; push Not at hGt
        have hNorm : R ≤ ‖toHalfSpace z' 0‖ := by
          have hSq : ‖z'‖ ^ 2 ≤ ‖toHalfSpace z' 0‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq z',
              EuclideanSpace.real_norm_sq_eq (toHalfSpace z' 0),
              Fin.sum_univ_two, Fin.sum_univ_three]
            change (z' 0) ^ 2 + (z' 1) ^ 2 ≤ (z' 0) ^ 2 + (z' 1) ^ 2 + 0 ^ 2
            linarith [sq_nonneg (0 : ℝ)]
          have hR_le : R ^ 2 ≤ ‖z'‖ ^ 2 := by nlinarith [le_max_right R₀ 1]
          nlinarith [norm_nonneg (toHalfSpace z' 0), le_max_right R₀ 1]
        have hZero : ψ (toHalfSpace z' 0) = 0 := by
          by_contra hne
          have hMem := (hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))) (subset_tsupport ψ hne)
          rw [mem_ball_zero_iff] at hMem; linarith
        exact hz' (by simp [hZero])
      exact (hContConv.mul hPsi_cont).integrable_of_hasCompactSupport hPsi_supp
    have hSwap : (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ∫ z' : Plane, ∑ i : Fin 3,
        (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
          (g_c i) z').re * ψ (toHalfSpace z' 0) i) =
        ∑ i : Fin 3, ∫ z' : Plane,
          (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
            (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
              (g_c i) z').re) * ψ (toHalfSpace z' 0) i := by
      have hSplit (n : ℤ) : (∫ z' : Plane, ∑ i : Fin 3,
          (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
            (g_c i) z').re * ψ (toHalfSpace z' 0) i) =
          ∑ i : Fin 3, ∫ z' : Plane,
            (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
              (g_c i) z').re * ψ (toHalfSpace z' 0) i :=
        integral_finsetSum _ fun i _ => hBdy_int' n i
      simp_rw [hSplit]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_finsetSum _ fun n _ => hBdy_int' n i]
      refine integral_congr_ae (Eventually.of_forall fun z' => ?_)
      dsimp only
      rw [← Finset.sum_mul]
    exact hSwap
  -- 3. LHS converges via L^2 convergence of Q_N → Q and ∇W_N → ∇W
  have hLHS_tend :=
    halfSpaceTraction_lhs_tendsto (η := η) hψ_cd hψ_supp
      (halfSpaceTractionPressure η g) (fderiv ℝ (halfSpaceTractionVelocity η g))
      (fun n => halfSpaceTractionPressureBlock n η g)
      (fun n => fderiv ℝ (halfSpaceTractionVelocityBlock n η g))
      hGrad2 hQ2 hGradBlock hQBlock hGradTend hQTend
  -- 4. RHS converges via uniform boundary convergence on Plane
  have hRHS_tend : Tendsto (fun N : ℕ => ∑ i : Fin 3, ∫ z' : Plane,
      (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
        (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
          (g_c i) z').re) * ψ (toHalfSpace z' 0) i)
      atTop (𝓝 (∫ z' : Plane, ⟪g z', ψ (toHalfSpace z' 0)⟫_ℝ)) := by
    have hSupp_gs (i : Fin 3) : HasCompactSupport (fun z' => ((g z' i : ℝ) : ℂ)) :=
      HasCompactSupport.of_support_subset_isCompact hg_supp.isCompact fun z' hz =>
        subset_tsupport g fun h0 => hz (by simp [h0])
    let gs (i : Fin 3) : Symbol :=
      (hSupp_gs i).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
            (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).contDiff.comp (hg_cd.of_le (by simp))))
    have hPsi_int (i : Fin 3) : Integrable (fun z' : Plane => ‖ψ (toHalfSpace z' 0) i‖) volume := by
      have hCont : Continuous (fun z' : Plane => ‖ψ (toHalfSpace z' 0) i‖) :=
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
          (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).continuous.comp
          (hψ_cd.continuous.comp continuous_toHalfSpaceZero)).norm
      obtain ⟨R₀, hR₀⟩ := hψ_supp.isCompact.isBounded.subset_ball (0 : Cartesian)
      let R := max R₀ 1
      have hSupp : HasCompactSupport (fun z' : Plane => ‖ψ (toHalfSpace z' 0) i‖) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) R) fun z' hz' => ?_
        rw [mem_closedBall_zero_iff]
        by_contra hGt; push Not at hGt
        have hNorm : R ≤ ‖toHalfSpace z' 0‖ := by
          have hSq : ‖z'‖ ^ 2 ≤ ‖toHalfSpace z' 0‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq z',
              EuclideanSpace.real_norm_sq_eq (toHalfSpace z' 0),
              Fin.sum_univ_two, Fin.sum_univ_three]
            change (z' 0) ^ 2 + (z' 1) ^ 2 ≤ (z' 0) ^ 2 + (z' 1) ^ 2 + 0 ^ 2
            linarith [sq_nonneg (0 : ℝ)]
          have hR_le : R ^ 2 ≤ ‖z'‖ ^ 2 := by nlinarith [le_max_right R₀ 1]
          nlinarith [norm_nonneg (toHalfSpace z' 0), le_max_right R₀ 1]
        have hZero : ψ (toHalfSpace z' 0) = 0 := by
          by_contra hne
          have hMem := (hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))) (subset_tsupport ψ hne)
          rw [mem_ball_zero_iff] at hMem; linarith
        exact hz' (by simp [hZero])
      exact hCont.integrable_of_hasCompactSupport hSupp
    have hTerm (i : Fin 3) : Tendsto (fun N : ℕ => ∫ z' : Plane,
        (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
            (g_c i) z').re) * ψ (toHalfSpace z' 0) i)
        atTop (𝓝 (∫ z' : Plane, g z' i * ψ (toHalfSpace z' 0) i)) := by
      obtain ⟨M, _, hM_bd, hErr_tend, hDiff_le⟩ := lpAnnulus_partial_sum_conv_tendsto (gs i)
      have hBound (N : ℕ) : ∀ᵐ z' ∂(volume : Measure Plane),
          ‖(∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
            (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
              (g_c i) z').re) * ψ (toHalfSpace z' 0) i‖ ≤
            M * ‖ψ (toHalfSpace z' 0) i‖ := by
        refine Eventually.of_forall fun z' => ?_
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have h1 : (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
            (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
              (g_c i) z').re) =
            (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
              planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
                (gs i : Plane → ℂ) z').re := by
          simp [gs, Complex.re_sum]; rfl
        rw [h1]
        exact (Complex.abs_re_le_norm _).trans (hM_bd N z')
      have hLim : ∀ᵐ z' ∂(volume : Measure Plane),
          Tendsto (fun N : ℕ => (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
            (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
              (g_c i) z').re) * ψ (toHalfSpace z' 0) i)
            atTop (𝓝 (g z' i * ψ (toHalfSpace z' 0) i)) := by
        refine Eventually.of_forall fun z' => ?_
        have hG_re : (gs i z').re = g z' i := rfl
        have hConv_t : Tendsto (fun N : ℕ =>
            ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
              (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
                (g_c i) z').re)
            atTop (𝓝 (g z' i)) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hErr_tend
          have hEqC : (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
              (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
                (g_c i) z').re) - g z' i =
              ((∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
                planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
                  (gs i : Plane → ℂ) z') - gs i z').re := by
            simp [gs, Complex.re_sum]; rfl
          rw [hEqC]
          exact (Complex.abs_re_le_norm _).trans (hDiff_le N z')
        exact hConv_t.mul_const (ψ (toHalfSpace z' 0) i)
      have hMeas (N : ℕ) : AEStronglyMeasurable (fun z' : Plane =>
          (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
            (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
              (g_c i) z').re) * ψ (toHalfSpace z' 0) i) volume := by
        have hEach (n : ℤ) : Continuous (fun z' : Plane =>
            (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
              (g_c i) z').re) := by
          have hS : Continuous (halfSpaceStressBlockEntry n η g i 2) :=
            continuous_iff_continuousAt.mpr fun x =>
              ((halfSpaceStressBlockEntry_hasDeriv_div_zero n hη hBG hg_m hg_b i x).1 2).continuousAt
          have hEq : (fun z' : Plane =>
              (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
                (g_c i) z').re) =
              fun z' => -(halfSpaceStressBlockEntry n η g i 2 (toHalfSpace z' 0)) :=
            funext fun z' => (halfSpaceStressBlockEntry_boundary_traction n hη hBG hg_m hg_b i z').symm
          rw [hEq]; exact (hS.comp continuous_toHalfSpaceZero).neg
        have hPsi : Continuous (fun z' : Plane => ψ (toHalfSpace z' 0) i) :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
            (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).continuous.comp
            (hψ_cd.continuous.comp continuous_toHalfSpaceZero)
        exact ((continuous_finsetSum _ fun n _ => hEach n).mul hPsi).aestronglyMeasurable
      exact tendsto_integral_of_dominated_convergence (fun z' => M * ‖ψ (toHalfSpace z' 0) i‖)
        hMeas ((hPsi_int i).const_mul M) hBound hLim
    have hBig := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ => hTerm i
    have hInt_lim (i : Fin 3) : Integrable (fun z' : Plane => g z' i * ψ (toHalfSpace z' 0) i) volume := by
      have hCont : Continuous (fun z' : Plane => g z' i * ψ (toHalfSpace z' 0) i) := by
        have hG1 : Continuous (fun z' : Plane => g z' i) :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
            (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).continuous.comp hg_cd.continuous
        have hP1 : Continuous (fun z' : Plane => ψ (toHalfSpace z' 0) i) :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
            (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).continuous.comp
            (hψ_cd.continuous.comp continuous_toHalfSpaceZero)
        exact hG1.mul hP1
      have hSupp : HasCompactSupport (fun z' : Plane => g z' i * ψ (toHalfSpace z' 0) i) :=
        HasCompactSupport.of_support_subset_isCompact hg_supp.isCompact fun z' hz =>
          subset_tsupport g fun h0 => hz (by simp [h0])
      exact hCont.integrable_of_hasCompactSupport hSupp
    have hSum_lim : (∑ i : Fin 3, ∫ z' : Plane, g z' i * ψ (toHalfSpace z' 0) i) =
        ∫ z' : Plane, ⟪g z', ψ (toHalfSpace z' 0)⟫_ℝ := by
      rw [← integral_finsetSum _ fun i _ => hInt_lim i]
      refine integral_congr_ae (Eventually.of_forall fun z' => ?_)
      simp [PiLp.inner_apply, mul_comm]
    simpa only [hSum_lim] using hBig
  -- Conclude equality of limits
  have hLHS_eq_RHS : (fun N : ℕ => ∫ x in halfSpace, frobeniusPairing
      (stress η (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), halfSpaceTractionPressureBlock n η g x)
        (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), fderiv ℝ (halfSpaceTractionVelocityBlock n η g) x))
      (fderiv ℝ ψ x)) =
      fun N : ℕ => ∑ i : Fin 3, ∫ z' : Plane,
        (∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
          (planarConvolution (angularInverse (dilatedAnnulusSchwartz (n := n) : Plane → ℂ))
            (g_c i) z').re) * ψ (toHalfSpace z' 0) i :=
    funext hPartial_ibp
  rw [hLHS_eq_RHS] at hLHS_tend
  exact tendsto_nhds_unique hLHS_tend hRHS_tend

end

end DropFormation.Manuscript.AppA.Lemma05HalfSpaceTraction
