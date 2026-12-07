import DropFormation.Manuscript.AppA.Lemma05HalfSpaceTraction
import DropFormation.Manuscript.AppA.Lemma03MollifierConvergence
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Lagrange

/-!
# Hestenes half-space extension, smooth bump mollification, and dyadic decay

Provides:
1. Order-`k` Hestenes reflection extension `hestenesExtend` from `{x₂ ≥ 0}` to `ℝ³`,
   preserving compact support, `C^k` regularity across `{x₂ = 0}`, and `C^{k,β}`
   `HolderData` budgets (as well as `L^∞` bounds for `k = 0`).
2. `ContDiffBump`-based smooth mollification preserving `L^∞` and `C^{k,β}` bounds
   with uniform and `L²` convergence.
3. Dyadic-shell `L^p` membership and quantitative norm bounds outside a ball for
   functions with power decay `O(‖x‖^(-α))` when `d < p * α`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace Convolution

namespace DropFormation.Manuscript.AppA.Lemma05Hestenes

open Lemma03LocalMollify Lemma03MollifierConvergence Lemma03Translation
open Lemma05Statement Lemma05ClosedPatchAlgebra Lemma05HalfSpaceTraction

noncomputable section

/-! ## Section 1: Normal scaling maps and Lagrange Hestenes weights -/

/-- Linear map scaling the third coordinate `x 2` by `a : ℝ`. -/
def scaleZCLM (a : ℝ) : Cartesian →L[ℝ] Cartesian :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 =>
      match i with
      | 0 => coordProjCLM 0
      | 1 => coordProjCLM 1
      | 2 => a • coordProjCLM 2)

@[simp] lemma scaleZCLM_apply_zero (a : ℝ) (x : Cartesian) : scaleZCLM a x 0 = x 0 := rfl
@[simp] lemma scaleZCLM_apply_one (a : ℝ) (x : Cartesian) : scaleZCLM a x 1 = x 1 := rfl
@[simp] lemma scaleZCLM_apply_two (a : ℝ) (x : Cartesian) : scaleZCLM a x 2 = a * x 2 := rfl

lemma scaleZCLM_on_plane (a : ℝ) {x : Cartesian} (hx : x 2 = 0) : scaleZCLM a x = x := by
  ext i
  fin_cases i <;> simp [hx]

lemma norm_scaleZCLM_le (a : ℝ) : ‖scaleZCLM a‖ ≤ max 1 |a| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_trans zero_le_one (le_max_left 1 |a|)) fun x => ?_
  have hM : 0 ≤ max 1 |a| := le_trans zero_le_one (le_max_left 1 |a|)
  have h1 : (1 : ℝ) ≤ (max 1 |a|) ^ 2 := by
    have : (1 : ℝ) ≤ max 1 |a| := le_max_left _ _
    nlinarith
  have ha : a ^ 2 ≤ (max 1 |a|) ^ 2 := by
    have : |a| ≤ max 1 |a| := le_max_right _ _
    calc
      a ^ 2 = |a| ^ 2 := (sq_abs a).symm
      _ ≤ (max 1 |a|) ^ 2 := sq_le_sq' (by linarith [abs_nonneg a]) this
  have hSq : ‖scaleZCLM a x‖ ^ 2 ≤ (max 1 |a| * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq (scaleZCLM a x), EuclideanSpace.real_norm_sq_eq x,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [scaleZCLM_apply_zero, scaleZCLM_apply_one, scaleZCLM_apply_two, mul_pow]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have hProd_nn : 0 ≤ max 1 |a| * ‖x‖ := mul_nonneg hM (norm_nonneg x)
  nlinarith [norm_nonneg (scaleZCLM a x)]

lemma norm_le_norm_scaleZCLM {a : ℝ} (ha : 1 ≤ |a|) (x : Cartesian) :
    ‖x‖ ≤ ‖scaleZCLM a x‖ := by
  have haSq : 1 ≤ a ^ 2 := by
    have := sq_le_sq' (by linarith) ha
    simpa [sq_abs] using this
  have hSq : ‖x‖ ^ 2 ≤ ‖scaleZCLM a x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq x, EuclideanSpace.real_norm_sq_eq (scaleZCLM a x),
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [scaleZCLM_apply_zero, scaleZCLM_apply_one, scaleZCLM_apply_two, mul_pow]
    nlinarith [sq_nonneg (x 2)]
  nlinarith [norm_nonneg x, norm_nonneg (scaleZCLM a x)]

/-- Distinct negative reflection factors `-(j + 1)` for `j : Fin (k + 1)`. -/
def hestenesNode (k : ℕ) (j : Fin (k + 1)) : ℝ := -((j : ℝ) + 1)

lemma hestenesNode_injective (k : ℕ) : Function.Injective (hestenesNode k) := by
  intro a b hab
  dsimp only [hestenesNode] at hab
  exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))

lemma abs_hestenesNode_ge_one (k : ℕ) (j : Fin (k + 1)) : 1 ≤ |hestenesNode k j| := by
  rw [hestenesNode, abs_neg, abs_of_nonneg (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) j]

lemma hestenesNode_neg (k : ℕ) (j : Fin (k + 1)) : hestenesNode k j < 0 := by
  dsimp only [hestenesNode]
  linarith [Nat.cast_nonneg (α := ℝ) j]

/-- Hestenes reflection weights defined via Lagrange interpolation at `1`. -/
def hestenesCoeff (k : ℕ) (j : Fin (k + 1)) : ℝ :=
  Polynomial.eval 1 (Lagrange.basis Finset.univ (hestenesNode k) j)

lemma hestenesCoeff_zero : hestenesCoeff 0 0 = 1 := by
  simp [hestenesCoeff, Lagrange.basis]

lemma hestenesCoeff_moment (k m : ℕ) (hm : m ≤ k) :
    ∑ j : Fin (k + 1), hestenesCoeff k j * (hestenesNode k j) ^ m = 1 := by
  have hInj : Set.InjOn (hestenesNode k) (Finset.univ : Finset (Fin (k + 1))) :=
    fun a _ b _ hab => hestenesNode_injective k hab
  have hDeg : (Polynomial.X ^ m : Polynomial ℝ).degree <
      ((Finset.univ : Finset (Fin (k + 1))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (Polynomial.degree_X_pow_le m)
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hm))
  have hEq := Lagrange.eq_interpolate (s := Finset.univ) (v := hestenesNode k)
    (f := (Polynomial.X ^ m : Polynomial ℝ)) hInj hDeg
  have hEval := congrArg (Polynomial.eval (1 : ℝ)) hEq
  simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C] at hEval
  refine (Finset.sum_congr rfl fun j _ => ?_).trans hEval.symm
  dsimp only [hestenesCoeff]
  ring

private def projPlane3 : Cartesian →L[ℝ] Cartesian := scaleZCLM 0

private def projNormal3 : Cartesian →L[ℝ] Cartesian :=
  (coordProjCLM 2).smulRight (basisVec3 2)

private lemma scaleZCLM_decomp (a : ℝ) (x : Cartesian) :
    scaleZCLM a x = projPlane3 x + a • projNormal3 x := by
  ext i
  fin_cases i <;> simp [projPlane3, projNormal3, basisVec3, EuclideanSpace.single]

private lemma projPlane3_add_projNormal3 (x : Cartesian) :
    projPlane3 x + projNormal3 x = x := by
  have h1 : scaleZCLM 1 x = x := by ext i; fin_cases i <;> simp
  simpa only [one_smul, h1] using (scaleZCLM_decomp 1 x).symm

private lemma multilinear_split_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F)
    (u v : Fin m → E) :
    L (fun i => u i + v i) =
      ∑ t : Finset (Fin m), L (fun i => if i ∈ t then v i else u i) := by
  classical
  have hGen : ∀ s : Finset (Fin m), ∀ w : Fin m → E,
      L (fun i => if i ∈ s then u i + v i else w i) =
        ∑ t ∈ s.powerset, L (fun i => if i ∈ t then v i else if i ∈ s then u i else w i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro w
      simp
    | @insert a s has ih =>
      intro w
      have hDec : (fun i => if i ∈ insert a s then u i + v i else w i) =
          Function.update (fun i => if i ∈ s then u i + v i else w i) a (u a + v a) := by
        ext i
        by_cases hi : i = a
        · subst hi; simp
        · simp [hi, Finset.mem_insert]
      rw [hDec, L.map_update_add]
      have hU : Function.update (fun i => if i ∈ s then u i + v i else w i) a (u a) =
          fun i => if i ∈ s then u i + v i else Function.update w a (u a) i := by
        ext i
        by_cases hi : i = a
        · subst hi; simp [has]
        · simp [hi]
      have hV : Function.update (fun i => if i ∈ s then u i + v i else w i) a (v a) =
          fun i => if i ∈ s then u i + v i else Function.update w a (v a) i := by
        ext i
        by_cases hi : i = a
        · subst hi; simp [has]
        · simp [hi]
      rw [hU, hV, ih, ih, Finset.powerset_insert, Finset.sum_union]
      · congr 1
        · refine Finset.sum_congr rfl fun t ht => ?_
          have hta : a ∉ t := fun hmem => has (Finset.mem_powerset.mp ht hmem)
          congr 1
          ext i
          by_cases hi : i = a
          · subst hi; simp [hta, has]
          · by_cases hit : i ∈ t
            · simp [hit]
            · simp [hit, hi, Finset.mem_insert]
        · rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun t ht => ?_
            have hta : a ∉ t := fun hmem => has (Finset.mem_powerset.mp ht hmem)
            congr 1
            ext i
            by_cases hi : i = a
            · subst hi; simp [has]
            · by_cases hit : i ∈ t
              · simp [hit]
              · simp [hit, hi, Finset.mem_insert]
          · intro t₁ ht₁ t₂ ht₂ heq
            have h1 : a ∉ t₁ := fun hm => has (Finset.mem_powerset.mp ht₁ hm)
            have h2 : a ∉ t₂ := fun hm => has (Finset.mem_powerset.mp ht₂ hm)
            ext i
            by_cases hi : i = a
            · subst hi; simp [h1, h2]
            · have := congrArg (fun x => i ∈ x) heq
              simpa [Finset.mem_insert, hi] using this
      · rw [Finset.disjoint_left]
        intro t ht hImg
        obtain ⟨t', _, rfl⟩ := Finset.mem_image.mp hImg
        exact has (Finset.mem_powerset.mp ht (Finset.mem_insert_self a t'))
  simpa using hGen Finset.univ (fun _ => 0)

lemma sum_hestenesCoeff_comp_scaleZCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k m : ℕ} (hm : m ≤ k) (L : SpatialJet Cartesian F m) :
    ∑ j : Fin (k + 1),
        hestenesCoeff k j • L.compContinuousLinearMap (fun _ => scaleZCLM (hestenesNode k j)) =
      L := by
  ext v
  simp only [sum_apply, smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hEach (j : Fin (k + 1)) :
      L (fun i => scaleZCLM (hestenesNode k j) (v i)) =
        ∑ t : Finset (Fin m), (hestenesNode k j) ^ t.card •
          L (fun i => if i ∈ t then projNormal3 (v i) else projPlane3 (v i)) := by
    have hEq : (fun i => scaleZCLM (hestenesNode k j) (v i)) =
        fun i => projPlane3 (v i) + hestenesNode k j • projNormal3 (v i) :=
      funext fun i => scaleZCLM_decomp (hestenesNode k j) (v i)
    rw [hEq, multilinear_split_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hFac : (fun i => if i ∈ t then hestenesNode k j • projNormal3 (v i) else projPlane3 (v i)) =
        fun i => (if i ∈ t then hestenesNode k j else 1) •
          (if i ∈ t then projNormal3 (v i) else projPlane3 (v i)) := by
      ext i; split_ifs <;> simp
    rw [hFac, L.map_smul_univ]
    congr 1
    simp [Finset.prod_const]
  simp_rw [hEach, Finset.smul_sum]
  rw [Finset.sum_comm]
  have hBase : L v = ∑ t : Finset (Fin m),
      L (fun i => if i ∈ t then projNormal3 (v i) else projPlane3 (v i)) := by
    have hv : v = fun i => projPlane3 (v i) + projNormal3 (v i) :=
      funext fun i => (projPlane3_add_projNormal3 (v i)).symm
    conv_lhs => rw [hv]
    exact multilinear_split_sum L _ _
  rw [hBase]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hCard : t.card ≤ k := (t.card_le_univ).trans (by simpa [Fintype.card_fin] using hm)
  calc
    ∑ j : Fin (k + 1), hestenesCoeff k j • (hestenesNode k j) ^ t.card •
        L (fun i => if i ∈ t then projNormal3 (v i) else projPlane3 (v i))
        = (∑ j : Fin (k + 1), hestenesCoeff k j * (hestenesNode k j) ^ t.card) •
            L (fun i => if i ∈ t then projNormal3 (v i) else projPlane3 (v i)) := by
          simp_rw [← mul_smul, ← Finset.sum_smul]
    _ = (1 : ℝ) • L (fun i => if i ∈ t then projNormal3 (v i) else projPlane3 (v i)) := by
          rw [hestenesCoeff_moment k t.card hCard]
    _ = _ := one_smul _ _

/-! ## Section 2: Hestenes extension across `{x₂ = 0}` -/

/-- Order-`k` Hestenes extension from `closedHalfSpace` to `ℝ³`. -/
def hestenesExtend {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (f : Cartesian → F) (x : Cartesian) : F :=
  if 0 ≤ x 2 then f x
  else ∑ j : Fin (k + 1), hestenesCoeff k j • f (scaleZCLM (hestenesNode k j) x)

lemma hestenesExtend_eq_of_mem {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (f : Cartesian → F) {x : Cartesian} (hx : 0 ≤ x 2) :
    hestenesExtend k f x = f x := by
  dsimp only [hestenesExtend]
  simp [hx]

lemma hestenesExtend_eq_zero_of_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) {f : Cartesian → F} {r : ℝ}
    (hf : ∀ x ∈ closedHalfSpace, r ≤ ‖x‖ → f x = 0) :
    ∀ x : Cartesian, r ≤ ‖x‖ → hestenesExtend k f x = 0 := by
  intro x hx
  unfold hestenesExtend
  split_ifs with hx2
  · exact hf x hx2 hx
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hy : scaleZCLM (hestenesNode k j) x ∈ closedHalfSpace := by
      change 0 ≤ hestenesNode k j * x 2
      exact mul_nonneg_of_nonpos_of_nonpos (hestenesNode_neg k j).le (le_of_not_ge hx2)
    have hNorm : r ≤ ‖scaleZCLM (hestenesNode k j) x‖ :=
      hx.trans (norm_le_norm_scaleZCLM (abs_hestenesNode_ge_one k j) x)
    rw [hf _ hy hNorm, smul_zero]

lemma hestenesExtend_hasCompactSupport {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) {f : Cartesian → F} {r : ℝ} (_hr : 0 < r)
    (hf : ∀ x ∈ closedHalfSpace, r ≤ ‖x‖ → f x = 0) :
    HasCompactSupport (hestenesExtend k f) ∧ tsupport (hestenesExtend k f) ⊆ closedBall (0 : Cartesian) r := by
  have hSub : tsupport (hestenesExtend k f) ⊆ closedBall (0 : Cartesian) r := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    by_contra hGt
    exact hx (hestenesExtend_eq_zero_of_ball k hf x (le_of_lt (not_le.mp hGt)))
  exact ⟨(isCompact_closedBall (0 : Cartesian) r).of_isClosed_subset
    (isClosed_tsupport _) hSub, hSub⟩

lemma hestenesExtend_zero_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Cartesian → F} {B : ℝ} (_hB : 0 ≤ B)
    (hf : ∀ x ∈ closedHalfSpace, ‖f x‖ ≤ B) (x : Cartesian) :
    ‖hestenesExtend 0 f x‖ ≤ B := by
  unfold hestenesExtend
  split_ifs with hx2
  · exact hf x hx2
  · rw [Fin.sum_univ_one, hestenesCoeff_zero, one_smul]
    refine hf _ ?_
    change 0 ≤ hestenesNode 0 0 * x 2
    exact mul_nonneg_of_nonpos_of_nonpos (hestenesNode_neg 0 0).le (le_of_not_ge hx2)

lemma hestenesExtend_aestronglyMeasurable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) {f : Cartesian → F}
    (hf : AEStronglyMeasurable f (volume.restrict halfSpace)) :
    AEStronglyMeasurable (hestenesExtend k f) volume := by
  have hMeasHalf : MeasurableSet halfSpace := isOpen_halfSpace.measurableSet
  let gPos : Cartesian → F := fun x => if 0 < x 2 then f x else 0
  have hgPos : AEStronglyMeasurable gPos volume :=
    (aestronglyMeasurable_indicator_iff hMeasHalf).mpr hf |>.congr
      (Eventually.of_forall fun x => by
        by_cases hx : 0 < x 2
        · simp [gPos, halfSpace, hx]
        · simp [gPos, halfSpace, hx])
  have hZeroPlane : (volume : Measure Cartesian) {x : Cartesian | x 2 = 0} = 0 := by
    let K : Submodule ℝ Cartesian := LinearMap.ker (coordProjCLM 2 : Cartesian →L[ℝ] ℝ).toLinearMap
    have hK_ne : K ≠ ⊤ := by
      intro hTop
      have hMem : basisVec3 2 ∈ K := hTop ▸ Submodule.mem_top
      have : (coordProjCLM 2 (basisVec3 2)) = 0 := hMem
      simp [basisVec3] at this
    have hEq : {x : Cartesian | x 2 = 0} = (K : Set Cartesian) := by
      ext x; rfl
    rw [hEq]
    exact Measure.addHaar_submodule volume K hK_ne
  let gNeg (j : Fin (k + 1)) : Cartesian → F := fun x =>
    if x 2 < 0 then f (scaleZCLM (hestenesNode k j) x) else 0
  have hgNeg (j : Fin (k + 1)) : AEStronglyMeasurable (gNeg j) volume := by
    let T := scaleZCLM (hestenesNode k j)
    let T_eq : Cartesian ≃L[ℝ] Cartesian :=
      ContinuousLinearEquiv.equivOfInverse T (scaleZCLM (hestenesNode k j)⁻¹)
        (fun x => by ext i; fin_cases i <;> simp [T, (hestenesNode_neg k j).ne])
        (fun x => by ext i; fin_cases i <;> simp [T, (hestenesNode_neg k j).ne])
    have hQMP : Measure.QuasiMeasurePreserving T_eq volume volume := by
      refine ⟨T_eq.continuous.measurable, ?_⟩
      intro s hZero
      obtain ⟨t, hst, htMeas, htZero⟩ := exists_measurable_superset_of_null hZero
      have hMap0 : (Measure.map T_eq volume) t = 0 := by
        have hImg : (T_eq.symm '' t) = (T_eq.symm.toLinearMap '' t) := rfl
        rw [Measure.map_apply T_eq.continuous.measurable htMeas, ← T_eq.image_symm_eq_preimage,
          hImg, Measure.addHaar_image_linearMap volume T_eq.symm.toLinearMap t, htZero, mul_zero]
      exact le_antisymm ((measure_mono hst).trans_eq hMap0) (by positivity)
    have hM := ((aestronglyMeasurable_indicator_iff hMeasHalf).mpr hf).comp_quasiMeasurePreserving hQMP
    have hMeasNeg : MeasurableSet {x : Cartesian | x 2 < 0} :=
      measurableSet_lt (coordProjCLM 2).continuous.measurable measurable_const
    refine (hM.indicator hMeasNeg).congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x 2 < 0
    · have hxT : T_eq x ∈ halfSpace := by
        change 0 < hestenesNode k j * x 2
        exact mul_pos_of_neg_of_neg (hestenesNode_neg k j) hx
      have hxNeg : x ∈ {z : Cartesian | z 2 < 0} := hx
      rw [Set.indicator_of_mem hxNeg, Function.comp_apply, Set.indicator_of_mem hxT]
      simp [gNeg, hx, T_eq, T]
    · have hxNeg : x ∉ {z : Cartesian | z 2 < 0} := hx
      rw [Set.indicator_of_notMem hxNeg]
      simp [gNeg, hx]
  have hSum : AEStronglyMeasurable (fun x => gPos x + ∑ j : Fin (k + 1), hestenesCoeff k j • gNeg j x) volume :=
    hgPos.add ((Finset.aestronglyMeasurable_sum Finset.univ fun j _ =>
      (hgNeg j).const_smul (hestenesCoeff k j)).congr
      (Eventually.of_forall fun x => by simp [Finset.sum_apply]))
  refine hSum.congr ?_
  have hAE : ∀ᵐ x ∂(volume : Measure Cartesian), x 2 ≠ 0 := by
    rw [ae_iff]; simpa using hZeroPlane
  filter_upwards [hAE] with x hx0
  by_cases hx : 0 ≤ x 2
  · have hxPos : 0 < x 2 := lt_of_le_of_ne hx (Ne.symm hx0)
    have hxNot : ¬ x 2 < 0 := not_lt.mpr hx
    simp [gPos, gNeg, hxPos, hxNot, hestenesExtend, hx]
  · have hxNeg : x 2 < 0 := not_le.mp hx
    simp [gPos, gNeg, hxNeg, hestenesExtend, hx, hxNeg.not_gt]

private lemma hasFDerivAt_of_off_hyperplane_est {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : Cartesian → E} {D : Cartesian → Cartesian →L[ℝ] E}
    (hOff : ∀ z : Cartesian, z 2 ≠ 0 → HasFDerivAt h (D z) z)
    {x y : Cartesian} {sign s ε δ : ℝ}
    (hBall : ∀ z : Cartesian, dist z x < δ → dist (D z) (D x) < ε)
    (hy : dist y x < δ / 2) (hs : 0 < s) (hs_lt : s < δ / 2)
    (hSign_abs : |sign| = 1)
    (hSign : ∀ t ∈ Icc (0 : ℝ) 1, (x + (s * sign) • basisVec3 2 + t • (y - x)) 2 ≠ 0) :
    ‖h (y + (s * sign) • basisVec3 2) - h (x + (s * sign) • basisVec3 2) - D x (y - x)‖ ≤
      ε * ‖y - x‖ := by
  let shift : Cartesian := (s * sign) • basisVec3 2
  let φ : ℝ → E := fun t => h (x + shift + t • (y - x)) - D x (t • (y - x))
  have hφ_diff : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt φ ((D (x + shift + t • (y - x)) - D x) (y - x)) (Icc 0 1) t := by
    intro t ht
    have hLine : HasDerivAt (fun τ : ℝ => x + shift + τ • (y - x)) (y - x) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y - x)).const_add _
    have hH := (hOff _ (hSign t ht)).comp_hasDerivAt t hLine
    have hL : HasDerivAt (fun τ : ℝ => D x (τ • (y - x))) (D x (y - x)) t := by
      have hS : (fun τ : ℝ => D x (τ • (y - x))) = fun τ : ℝ => τ • D x (y - x) := by
        ext τ; exact (D x).map_smul τ (y - x)
      rw [hS]
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const (D x (y - x))
    exact (hH.sub hL).hasDerivWithinAt
  have hShift_norm : ‖shift‖ = s := by
    dsimp only [shift]
    rw [norm_smul, show ‖basisVec3 2‖ = 1 by simp [basisVec3], mul_one,
      Real.norm_eq_abs, abs_mul, abs_of_pos hs, hSign_abs, mul_one]
  have hφ_bd : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(D (x + shift + t • (y - x)) - D x) (y - x)‖ ≤ ε * ‖y - x‖ := by
    intro t ht
    have hDist : dist (x + shift + t • (y - x)) x < δ := by
      rw [dist_eq_norm, add_assoc, add_sub_cancel_left]
      have h2 : ‖t • (y - x)‖ ≤ ‖y - x‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      calc
        ‖shift + t • (y - x)‖ ≤ ‖shift‖ + ‖t • (y - x)‖ := norm_add_le _ _
        _ ≤ s + ‖y - x‖ := add_le_add hShift_norm.le h2
        _ < δ / 2 + δ / 2 := add_lt_add hs_lt (by simpa [dist_eq_norm] using hy)
        _ = δ := add_halves δ
    have hOp : ‖D (x + shift + t • (y - x)) - D x‖ ≤ ε := by
      rw [← dist_eq_norm]
      exact (hBall _ hDist).le
    exact ((D (x + shift + t • (y - x)) - D x).le_opNorm (y - x)).trans
      (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))
  have hMV := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_diff hφ_bd
    (convex_Icc (0 : ℝ) 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hPt1 : x + shift + (1 : ℝ) • (y - x) = y + shift := by rw [one_smul]; abel
  have hPt0 : x + shift + (0 : ℝ) • (y - x) = x + shift := by rw [zero_smul, add_zero]
  dsimp only [φ] at hMV
  rw [hPt1, hPt0, zero_smul, map_zero, sub_zero, one_smul] at hMV
  have hNorm10 : ‖(1 : ℝ) - 0‖ = 1 := by norm_num
  rw [hNorm10, mul_one, sub_right_comm] at hMV
  simpa only [shift] using hMV

/-- Gluing lemma across the hyperplane `{x₂ = 0}`: a continuous function with a continuous
candidate derivative `D` matching `fderiv` off `{x₂ = 0}` is differentiable everywhere with
derivative `D`. -/
lemma hasFDerivAt_of_off_hyperplane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : Cartesian → E} {D : Cartesian → Cartesian →L[ℝ] E}
    (hh : Continuous h) (hD : Continuous D)
    (hOff : ∀ x : Cartesian, x 2 ≠ 0 → HasFDerivAt h (D x) x) :
    ∀ x : Cartesian, HasFDerivAt h (D x) x := by
  intro x
  by_cases hx0 : x 2 = 0
  · rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ, hBall⟩ := Metric.continuousAt_iff.mp (hD.continuousAt (x := x)) ε hε
    refine Metric.mem_nhds_iff.mpr ⟨δ / 2, half_pos hδ, fun y hy => ?_⟩
    rw [mem_ball] at hy
    set sign : ℝ := if 0 ≤ y 2 then 1 else -1
    have hSign_abs : |sign| = 1 := by dsimp only [sign]; split_ifs <;> norm_num
    have hSign (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) (hs : 0 < s) :
        (x + (s * sign) • basisVec3 2 + t • (y - x)) 2 ≠ 0 := by
      have h2 : (x + (s * sign) • basisVec3 2 + t • (y - x)) 2 =
          s * sign + t * y 2 := by
        simp [hx0, basisVec3]
      rw [h2]
      by_cases hy2 : 0 ≤ y 2
      · have hsgn : sign = 1 := by simp [sign, hy2]
        rw [hsgn, mul_one]
        exact (add_pos_of_pos_of_nonneg hs (mul_nonneg ht.1 hy2)).ne'
      · have hsgn : sign = -1 := by simp [sign, hy2]
        rw [hsgn, mul_neg_one]
        exact (add_neg_of_neg_of_nonpos (neg_lt_zero.mpr hs)
          (mul_nonpos_of_nonneg_of_nonpos ht.1 (not_le.mp hy2).le)).ne
    have hLim : Tendsto (fun s : ℝ =>
        ‖h (y + (s * sign) • basisVec3 2) - h (x + (s * sign) • basisVec3 2) - D x (y - x)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖h y - h x - D x (y - x)‖) := by
      have hCy : Continuous (fun s : ℝ => y + (s * sign) • basisVec3 2) :=
        continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
      have hCx : Continuous (fun s : ℝ => x + (s * sign) • basisVec3 2) :=
        continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
      have hyT : Tendsto (fun s : ℝ => y + (s * sign) • basisVec3 2) (𝓝[>] (0 : ℝ)) (𝓝 y) :=
        tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hCy.tendsto 0)
      have hxT : Tendsto (fun s : ℝ => x + (s * sign) • basisVec3 2) (𝓝[>] (0 : ℝ)) (𝓝 x) :=
        tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hCx.tendsto 0)
      exact (((hh.continuousAt.tendsto.comp hyT).sub (hh.continuousAt.tendsto.comp hxT)).sub_const
        (D x (y - x))).norm
    have hEv : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
        ‖h (y + (s * sign) • basisVec3 2) - h (x + (s * sign) • basisVec3 2) - D x (y - x)‖ ≤
          ε * ‖y - x‖ := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with s hs
      exact hasFDerivAt_of_off_hyperplane_est hOff hBall hy hs.1 hs.2 hSign_abs
        (fun t ht => hSign t ht s hs.1)
    exact le_of_tendsto hLim hEv
  · exact hOff x hx0

open Classical in
/-- Order-`k` Hestenes extension of a `ClosedPatchJets` representative `J.value` from
`closure U` to `ℝ³`. This agrees with `f` on `U` without assuming continuity of `f` on `∂U`. -/
def hestenesPatchExtend {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) {U : Set Cartesian} {f : Cartesian → F} (J : ClosedPatchJets U f k) : Cartesian → F :=
  hestenesExtend k (fun x => if x ∈ closure U then J.value x else 0)

lemma hestenesPatchExtend_eq_of_mem {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) {U : Set Cartesian} {f : Cartesian → F} (J : ClosedPatchJets U f k)
    {x : Cartesian} (hxH : 0 ≤ x 2) (hxU : x ∈ U) :
    hestenesPatchExtend k J x = f x := by
  classical
  dsimp only [hestenesPatchExtend]
  rw [hestenesExtend_eq_of_mem k _ hxH]
  simp only [subset_closure hxU, ↓reduceIte]
  exact J.value_eq hxU

private def compContinuousLinearMapCLM {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) (T : E →L[ℝ] E) : SpatialJet E F m →L[ℝ] SpatialJet E F m :=
  LinearMap.mkContinuous
    { toFun := fun L => L.compContinuousLinearMap (fun _ => T)
      map_add' := fun L₁ L₂ => by ext v; simp
      map_smul' := fun c L => by ext v; simp }
    (‖T‖ ^ m)
    (fun L => by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
      change ‖L (fun i => T (v i))‖ ≤ ‖T‖ ^ m * ‖L‖ * ∏ i : Fin m, ‖v i‖
      calc
        ‖L (fun i => T (v i))‖ ≤ ‖L‖ * ∏ i : Fin m, ‖T (v i)‖ := L.le_opNorm _
        _ ≤ ‖L‖ * ∏ i : Fin m, (‖T‖ * ‖v i‖) :=
          mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => T.le_opNorm (v i)))
            (norm_nonneg L)
        _ = ‖T‖ ^ m * ‖L‖ * ∏ i : Fin m, ‖v i‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          ring)

@[simp]
private lemma compContinuousLinearMapCLM_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) (T : E →L[ℝ] E) (L : SpatialJet E F m) :
    compContinuousLinearMapCLM m T L = L.compContinuousLinearMap (fun _ => T) := rfl

open Classical in
private def extHalfJetVal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R₀ : ℝ} {f : Cartesian → F} {k : ℕ} (J : ClosedPatchJets (halfSpace ∩ ball 0 R₀) f k)
    (m : ℕ) (x : Cartesian) : SpatialJet Cartesian F m :=
  if x ∈ closure (halfSpace ∩ ball (0 : Cartesian) R₀) then J.jet m x else 0

open Classical in
private def hestenesJetVal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) {R₀ : ℝ} {f : Cartesian → F} (J : ClosedPatchJets (halfSpace ∩ ball 0 R₀) f k)
    (m : ℕ) (x : Cartesian) : SpatialJet Cartesian F m :=
  if 0 ≤ x 2 then extHalfJetVal J m x
  else ∑ j : Fin (k + 1), hestenesCoeff k j •
    compContinuousLinearMapCLM m (scaleZCLM (hestenesNode k j))
      (extHalfJetVal J m (scaleZCLM (hestenesNode k j) x))

private lemma norm_compContinuousLinearMapCLM_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) (T : E →L[ℝ] E) :
    ‖compContinuousLinearMapCLM (F := F) m T‖ ≤ ‖T‖ ^ m :=
  LinearMap.mkContinuous_norm_le _ (pow_nonneg (norm_nonneg T) m) _

private lemma halfSpace_subset_closedHalfSpace : halfSpace ⊆ closedHalfSpace :=
  fun x hx => show 0 ≤ x 2 from le_of_lt hx

private lemma isClosed_closedHalfSpace : IsClosed closedHalfSpace :=
  isClosed_le continuous_const
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).continuous.comp
      (EuclideanSpace.equiv (Fin 3) ℝ).continuous)

private lemma closedHalfSpace_inter_closedBall_eq {r₀ : ℝ} (hr₀ : 0 < r₀) :
    closure (halfSpace ∩ ball (0 : Cartesian) r₀) = closedHalfSpace ∩ closedBall (0 : Cartesian) r₀ := by
  apply Subset.antisymm
  · refine closure_minimal (inter_subset_inter halfSpace_subset_closedHalfSpace ball_subset_closedBall) ?_
    exact isClosed_closedHalfSpace.inter isClosed_closedBall
  · rintro x ⟨hx2, hxB⟩
    rw [mem_closedBall_zero_iff] at hxB
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t := min (ε / 4) (r₀ / 2)
    have ht : 0 < t := lt_min (by positivity) (by positivity)
    let y : Cartesian := (1 - t / r₀) • x + (t / 2) • basisVec3 2
    have hNormY : ‖y‖ < r₀ := by
      have ht_le : t ≤ r₀ / 2 := min_le_right _ _
      have h1 : 0 ≤ 1 - t / r₀ := by
        rw [sub_nonneg, div_le_one hr₀]
        linarith
      calc
        ‖y‖ ≤ ‖(1 - t / r₀) • x‖ + ‖(t / 2) • basisVec3 2‖ := norm_add_le _ _
        _ = (1 - t / r₀) * ‖x‖ + t / 2 := by
          rw [norm_smul, Real.norm_of_nonneg h1, norm_smul, Real.norm_of_nonneg (by positivity),
            show ‖basisVec3 2‖ = 1 by simp [basisVec3], mul_one]
        _ ≤ (1 - t / r₀) * r₀ + t / 2 := add_le_add (mul_le_mul_of_nonneg_left hxB h1) le_rfl
        _ = r₀ - t / 2 := by field_simp [hr₀.ne']; ring
        _ < r₀ := by linarith
    have hy2 : 0 < y 2 := by
      have h1 : 0 ≤ 1 - t / r₀ := by
        rw [sub_nonneg, div_le_one hr₀]
        exact (min_le_right _ _).trans (by linarith)
      change 0 < (1 - t / r₀) * x 2 + (t / 2) * (basisVec3 2 2)
      have hb : basisVec3 2 2 = 1 := by simp [basisVec3]
      rw [hb, mul_one]
      exact add_pos_of_nonneg_of_pos (mul_nonneg h1 hx2) (by positivity)
    have hDist : dist x y < ε := by
      rw [dist_eq_norm]
      have hy_sub : x - y = (t / r₀) • x - (t / 2) • basisVec3 2 := by
        dsimp only [y]; rw [sub_smul, one_smul]; abel
      rw [hy_sub]
      calc
        ‖(t / r₀) • x - (t / 2) • basisVec3 2‖ ≤ ‖(t / r₀) • x‖ + ‖(t / 2) • basisVec3 2‖ :=
          norm_sub_le _ _
        _ = (t / r₀) * ‖x‖ + t / 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_smul,
            Real.norm_of_nonneg (by positivity), show ‖basisVec3 2‖ = 1 by simp [basisVec3], mul_one]
        _ ≤ (t / r₀) * r₀ + t / 2 := add_le_add (mul_le_mul_of_nonneg_left hxB (by positivity)) le_rfl
        _ = (3 / 2) * t := by field_simp [hr₀.ne']; ring
        _ ≤ (3 / 2) * (ε / 4) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ < ε := by linarith
    exact ⟨y, ⟨hy2, mem_ball_zero_iff.mpr hNormY⟩, hDist⟩

private lemma iteratedFDeriv_zero_fun {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (m : ℕ) (x : E) :
    iteratedFDeriv ℝ m (0 : E → F) x = 0 := by
  induction m generalizing x with
  | zero => ext v; simp
  | succ m ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    have hZ : iteratedFDeriv ℝ m (0 : E → F) = fun _ => 0 := funext ih
    have hFD0 : HasFDerivAt (fun _ : E => (0 : SpatialJet E F m)) (0 : E →L[ℝ] SpatialJet E F m) x :=
      hasFDerivAt_const _ x
    rw [hZ, hFD0.fderiv, LinearIsometryEquiv.map_zero]

private lemma iteratedFDeriv_eq_zero_of_eqOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V : Set E} (hV : IsOpen V)
    {f : E → F} (hEq : EqOn f 0 V) (m : ℕ) {x : E} (hx : x ∈ V) :
    iteratedFDeriv ℝ m f x = 0 := by
  have hCF : ContDiffOn ℝ m f V := (contDiffOn_const (c := (0 : F))).congr fun z hz => hEq hz
  have hDiffAt : ContDiffAt ℝ m f x := hCF.contDiffAt (hV.mem_nhds hx)
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn hDiffAt hx,
    iteratedFDerivWithin_congr hEq hx m]
  change iteratedFDerivWithin ℝ m (fun _ : E => (0 : F)) V x = 0
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn contDiffAt_const hx]
  exact iteratedFDeriv_zero_fun m x

private lemma hestenes_jet_eq_zero_of_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {R₀ r₀ : ℝ} (hR₀ : 0 < R₀) (hr₀ : 0 < r₀) (hr₀R₀ : r₀ < R₀)
    {f : Cartesian → F} (J : ClosedPatchJets (halfSpace ∩ ball (0 : Cartesian) R₀) f k)
    (hfSupp : ∀ x ∈ halfSpace, r₀ ≤ ‖x‖ → f x = 0) :
    ∀ m ≤ k, ∀ x ∈ closure (halfSpace ∩ ball (0 : Cartesian) R₀), r₀ ≤ ‖x‖ →
      J.jet m x = 0 := by
  have hClosure_eq := closedHalfSpace_inter_closedBall_eq hR₀
  intro m hm x hx hxNorm
  have hxC : x ∈ closedHalfSpace ∩ closedBall (0 : Cartesian) R₀ := hClosure_eq ▸ hx
  by_cases hxEq : r₀ = ‖x‖
  · have hTend : Tendsto (fun n : ℕ =>
        let s := min ((R₀ - r₀) / (2 * ((n : ℝ) + 1))) (r₀ / 2)
        (1 + s / r₀) • x + (s / 2) • basisVec3 2) atTop (𝓝 x) := by
      have hMin0 : min (0 : ℝ) (r₀ / 2) = 0 := min_eq_left (by positivity)
      have hs0 : Tendsto (fun n : ℕ => min ((R₀ - r₀) / (2 * ((n : ℝ) + 1))) (r₀ / 2)) atTop (𝓝 0) := by
        rw [← hMin0]
        exact (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
            (by norm_num : (0 : ℝ) < 2))).min tendsto_const_nhds
      have h1 : Tendsto (fun n : ℕ => 1 + min ((R₀ - r₀) / (2 * ((n : ℝ) + 1))) (r₀ / 2) / r₀)
          atTop (𝓝 (1 + 0 / r₀)) :=
        tendsto_const_nhds.add (hs0.div_const r₀)
      have hLin := (h1.smul_const x).add ((hs0.div_const 2).smul_const (basisVec3 2))
      simpa using hLin
    have hEvMem : ∀ᶠ n : ℕ in atTop,
        let s := min ((R₀ - r₀) / (2 * ((n : ℝ) + 1))) (r₀ / 2)
        ((1 + s / r₀) • x + (s / 2) • basisVec3 2) ∈ halfSpace ∩ ball (0 : Cartesian) R₀ ∧
        r₀ < ‖(1 + s / r₀) • x + (s / 2) • basisVec3 2‖ := by
      refine Eventually.of_forall fun n => ?_
      let s := min ((R₀ - r₀) / (2 * ((n : ℝ) + 1))) (r₀ / 2)
      have hs_pos : 0 < s := lt_min (div_pos (sub_pos.mpr hr₀R₀) (by positivity)) (half_pos hr₀)
      have hs_le : s ≤ (R₀ - r₀) / 2 :=
        (min_le_left _ _).trans (div_le_div_of_nonneg_left (sub_pos.mpr hr₀R₀).le (by positivity)
          (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      have hy2 : 0 < ((1 + s / r₀) • x + (s / 2) • basisVec3 2) 2 := by
        change 0 < (1 + s / r₀) * x 2 + (s / 2) * (basisVec3 2 2)
        have hb : basisVec3 2 2 = 1 := by simp [basisVec3]
        rw [hb, mul_one]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) hxC.1) (by positivity)
      have hy_gt : r₀ < ‖(1 + s / r₀) • x + (s / 2) • basisVec3 2‖ := by
        have hGe : (1 + s / r₀) * ‖x‖ ≤ ‖(1 + s / r₀) • x + (s / 2) • basisVec3 2‖ := by
          have hSq : ((1 + s / r₀) * ‖x‖) ^ 2 ≤ ‖(1 + s / r₀) • x + (s / 2) • basisVec3 2‖ ^ 2 := by
            rw [mul_pow, EuclideanSpace.real_norm_sq_eq x,
              EuclideanSpace.real_norm_sq_eq ((1 + s / r₀) • x + (s / 2) • basisVec3 2),
              Fin.sum_univ_three, Fin.sum_univ_three]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec3, PiLp.single_apply,
              Fin.isValue, Fin.reduceEq, ↓reduceIte]
            nlinarith [hxC.1, sq_nonneg (s / 2), mul_nonneg (by positivity : 0 ≤ 1 + s / r₀) hxC.1]
          nlinarith [norm_nonneg ((1 + s / r₀) • x + (s / 2) • basisVec3 2), norm_nonneg x,
            show 0 ≤ (1 + s / r₀) * ‖x‖ by positivity]
        calc r₀ < (1 + s / r₀) * r₀ := by nlinarith [div_pos hs_pos hr₀]
          _ = (1 + s / r₀) * ‖x‖ := by rw [← hxEq]
          _ ≤ _ := hGe
      have hy_lt : ‖(1 + s / r₀) • x + (s / 2) • basisVec3 2‖ < R₀ := by
        calc
          ‖(1 + s / r₀) • x + (s / 2) • basisVec3 2‖ ≤ ‖(1 + s / r₀) • x‖ + ‖(s / 2) • basisVec3 2‖ :=
            norm_add_le _ _
          _ = (1 + s / r₀) * r₀ + s / 2 := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), ← hxEq, norm_smul,
              Real.norm_of_nonneg (by positivity), show ‖basisVec3 2‖ = 1 by simp [basisVec3], mul_one]
          _ = r₀ + (3 / 2) * s := by field_simp [hr₀.ne']; ring
          _ ≤ r₀ + (3 / 2) * ((R₀ - r₀) / 2) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hs_le (by positivity))
          _ < R₀ := by linarith
      exact ⟨⟨hy2, mem_ball_zero_iff.mpr hy_lt⟩, hy_gt⟩
    have hVal0 : ∀ᶠ n : ℕ in atTop,
        J.jet m ((1 + min ((R₀ - r₀) / (2 * ((n : ℝ) + 1))) (r₀ / 2) / r₀) • x +
          (min ((R₀ - r₀) / (2 * ((n : ℝ) + 1))) (r₀ / 2) / 2) • basisVec3 2) = 0 := by
      filter_upwards [hEvMem] with n ⟨hnMem, hnGt⟩
      rw [J.agree m hm hnMem]
      let V : Set Cartesian := {z : Cartesian | r₀ < ‖z‖} ∩ (halfSpace ∩ ball (0 : Cartesian) R₀)
      have hOpenV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_halfSpace.inter isOpen_ball)
      have hEq0 : EqOn f 0 V := fun z ⟨hzGt, hzMem⟩ => hfSupp z hzMem.1 hzGt.le
      rw [iteratedFDerivWithin_eq_iteratedFDeriv J.isOpen.uniqueDiffOn
        ((J.contDiffOn.contDiffAt (J.isOpen.mem_nhds hnMem)).of_le (by exact_mod_cast hm)) hnMem]
      exact iteratedFDeriv_eq_zero_of_eqOn hOpenV hEq0 m ⟨hnGt, hnMem⟩
    have hContLim : Tendsto (fun n : ℕ =>
        J.jet m ((1 + min ((R₀ - r₀) / (2 * ((n : ℝ) + 1))) (r₀ / 2) / r₀) • x +
          (min ((R₀ - r₀) / (2 * ((n : ℝ) + 1))) (r₀ / 2) / 2) • basisVec3 2))
        atTop (𝓝 (J.jet m x)) := by
      refine (J.continuous m hm x hx).tendsto.comp ?_
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hTend, hEvMem.mono fun _ hn => subset_closure hn.1⟩
    exact tendsto_nhds_unique hContLim (tendsto_const_nhds.congr' (hVal0.mono fun _ h => h.symm))
  · have hxGt : r₀ < ‖x‖ := lt_of_le_of_ne hxNorm hxEq
    have hx_norm_pos : 0 < ‖x‖ := hr₀.trans hxGt
    have hTend : Tendsto (fun n : ℕ =>
        (1 - min (1 / (2 * ((n : ℝ) + 1))) ((‖x‖ - r₀) / (2 * ‖x‖))) • x +
          (min (1 / (2 * ((n : ℝ) + 1))) ((‖x‖ - r₀) / (2 * ‖x‖)) * r₀ / 4) • basisVec3 2)
        atTop (𝓝 x) := by
      have hMin0 : min (0 : ℝ) ((‖x‖ - r₀) / (2 * ‖x‖)) = 0 :=
        min_eq_left (div_nonneg (sub_pos.mpr hxGt).le (mul_nonneg (by norm_num) hx_norm_pos.le))
      have hs0 : Tendsto (fun n : ℕ => min (1 / (2 * ((n : ℝ) + 1))) ((‖x‖ - r₀) / (2 * ‖x‖))) atTop (𝓝 0) := by
        rw [← hMin0]
        exact (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
            (by norm_num : (0 : ℝ) < 2))).min tendsto_const_nhds
      have h1 : Tendsto (fun n : ℕ => 1 - min (1 / (2 * ((n : ℝ) + 1))) ((‖x‖ - r₀) / (2 * ‖x‖)))
          atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hs0
      have hLin := (h1.smul_const x).add (((hs0.mul_const r₀).div_const 4).smul_const (basisVec3 2))
      simpa using hLin
    have hEvMem : ∀ᶠ n : ℕ in atTop,
        let s := min (1 / (2 * ((n : ℝ) + 1))) ((‖x‖ - r₀) / (2 * ‖x‖))
        let y := (1 - s) • x + (s * r₀ / 4) • basisVec3 2
        y ∈ halfSpace ∩ ball (0 : Cartesian) R₀ ∧ r₀ < ‖y‖ := by
      refine Eventually.of_forall fun n => ?_
      let s := min (1 / (2 * ((n : ℝ) + 1))) ((‖x‖ - r₀) / (2 * ‖x‖))
      have hs_pos : 0 < s := lt_min (by positivity) (div_pos (sub_pos.mpr hxGt) (by positivity))
      have hs_le1 : s ≤ (‖x‖ - r₀) / (2 * ‖x‖) := min_le_right _ _
      have hs_lt1 : s < 1 := by
        have : (‖x‖ - r₀) / (2 * ‖x‖) < 1 / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have h1s : 0 < 1 - s := sub_pos.mpr hs_lt1
      have hy2 : 0 < ((1 - s) • x + (s * r₀ / 4) • basisVec3 2) 2 := by
        change 0 < (1 - s) * x 2 + (s * r₀ / 4) * (basisVec3 2 2)
        have hb : basisVec3 2 2 = 1 := by simp [basisVec3]
        rw [hb, mul_one]
        exact add_pos_of_nonneg_of_pos (mul_nonneg h1s.le hxC.1) (by positivity)
      have hSub_x : ‖(1 - s) • x + (s * r₀ / 4) • basisVec3 2‖ ≥ (1 - s) * ‖x‖ - s * r₀ / 4 := by
        have hIneq := norm_sub_norm_le ((1 - s) • x) (-((s * r₀ / 4) • basisVec3 2))
        rw [sub_neg_eq_add, norm_smul, Real.norm_of_nonneg h1s.le, norm_neg, norm_smul,
          Real.norm_of_nonneg (by positivity), show ‖basisVec3 2‖ = 1 by simp [basisVec3], mul_one] at hIneq
        linarith [le_abs_self ((1 - s) * ‖x‖ - s * r₀ / 4)]
      have hGe_r : r₀ < ‖(1 - s) • x + (s * r₀ / 4) • basisVec3 2‖ := by
        have hsx : s * ‖x‖ ≤ (‖x‖ - r₀) / 2 := by
          calc s * ‖x‖ ≤ ((‖x‖ - r₀) / (2 * ‖x‖)) * ‖x‖ := mul_le_mul_of_nonneg_right hs_le1 hx_norm_pos.le
            _ = (‖x‖ - r₀) / 2 := by field_simp [hx_norm_pos.ne']
        have hsr : s * r₀ / 4 < (‖x‖ - r₀) / 4 := by
          nlinarith [div_pos (sub_pos.mpr hxGt) (by norm_num : (0 : ℝ) < 4), hr₀]
        linarith
      have hLt_R : ‖(1 - s) • x + (s * r₀ / 4) • basisVec3 2‖ < R₀ := by
        have h1 : ‖(1 - s) • x + (s * r₀ / 4) • basisVec3 2‖ ≤ (1 - s) * ‖x‖ + s * r₀ / 4 := by
          calc _ ≤ ‖(1 - s) • x‖ + ‖(s * r₀ / 4) • basisVec3 2‖ := norm_add_le _ _
            _ = _ := by rw [norm_smul, Real.norm_of_nonneg h1s.le, norm_smul,
                Real.norm_of_nonneg (by positivity), show ‖basisVec3 2‖ = 1 by simp [basisVec3], mul_one]
        have h2 : s * r₀ / 4 < s * ‖x‖ := by nlinarith [hxGt, hs_pos]
        have hxR : ‖x‖ ≤ R₀ := mem_closedBall_zero_iff.mp hxC.2
        linarith
      exact ⟨⟨hy2, mem_ball_zero_iff.mpr hLt_R⟩, hGe_r⟩
    have hVal0 : ∀ᶠ n : ℕ in atTop,
        J.jet m ((1 - min (1 / (2 * ((n : ℝ) + 1))) ((‖x‖ - r₀) / (2 * ‖x‖))) • x +
          (min (1 / (2 * ((n : ℝ) + 1))) ((‖x‖ - r₀) / (2 * ‖x‖)) * r₀ / 4) • basisVec3 2) = 0 := by
      filter_upwards [hEvMem] with n ⟨hnMem, hnGt⟩
      rw [J.agree m hm hnMem]
      let V : Set Cartesian := {z : Cartesian | r₀ < ‖z‖} ∩ (halfSpace ∩ ball (0 : Cartesian) R₀)
      have hOpenV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_halfSpace.inter isOpen_ball)
      have hEq0 : EqOn f 0 V := fun z ⟨hzGt, hzMem⟩ => hfSupp z hzMem.1 hzGt.le
      rw [iteratedFDerivWithin_eq_iteratedFDeriv J.isOpen.uniqueDiffOn
        ((J.contDiffOn.contDiffAt (J.isOpen.mem_nhds hnMem)).of_le (by exact_mod_cast hm)) hnMem]
      exact iteratedFDeriv_eq_zero_of_eqOn hOpenV hEq0 m ⟨hnGt, hnMem⟩
    have hContLim : Tendsto (fun n : ℕ =>
        J.jet m ((1 - min (1 / (2 * ((n : ℝ) + 1))) ((‖x‖ - r₀) / (2 * ‖x‖))) • x +
          (min (1 / (2 * ((n : ℝ) + 1))) ((‖x‖ - r₀) / (2 * ‖x‖)) * r₀ / 4) • basisVec3 2))
        atTop (𝓝 (J.jet m x)) := by
      refine (J.continuous m hm x hx).tendsto.comp ?_
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hTend, hEvMem.mono fun _ hn => subset_closure hn.1⟩
    exact tendsto_nhds_unique hContLim (tendsto_const_nhds.congr' (hVal0.mono fun _ h => h.symm))

open Classical in
private lemma hestenes_extHalf_continuousOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {R₀ r₀ : ℝ} (hR₀ : 0 < R₀) (hr₀ : 0 < r₀) (hr₀R₀ : r₀ < R₀)
    {f : Cartesian → F} (J : ClosedPatchJets (halfSpace ∩ ball (0 : Cartesian) R₀) f k)
    (hfSupp : ∀ x ∈ halfSpace, r₀ ≤ ‖x‖ → f x = 0)
    (m : ℕ) (hm : m ≤ k) :
    ContinuousOn (extHalfJetVal J m) closedHalfSpace := by
  have hClosure_eq := closedHalfSpace_inter_closedBall_eq hR₀
  have hJetZero := hestenes_jet_eq_zero_of_ball hR₀ hr₀ hr₀R₀ J hfSupp
  have hClose : ContinuousOn (extHalfJetVal J m) (closedHalfSpace ∩ closedBall (0 : Cartesian) R₀) := by
    rw [← hClosure_eq]
    exact (J.continuous m hm).congr fun x hx => by simp [extHalfJetVal, hx]
  have hOut : ContinuousOn (extHalfJetVal J m) (closedHalfSpace ∩ (ball (0 : Cartesian) r₀)ᶜ) :=
    (continuousOn_const : ContinuousOn (fun _ => (0 : SpatialJet Cartesian F m)) _).congr
      fun x hx => by
        dsimp only [extHalfJetVal]
        split_ifs with hxC
        · have hxGe : r₀ ≤ ‖x‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hx.2)
          exact hJetZero m hm x hxC hxGe
        · rfl
  have hCov : closedHalfSpace = (closedHalfSpace ∩ closedBall (0 : Cartesian) R₀) ∪
      (closedHalfSpace ∩ (ball (0 : Cartesian) r₀)ᶜ) := by
    ext x
    simp only [mem_union, mem_inter_iff, mem_closedBall_zero_iff, mem_compl_iff, mem_ball_zero_iff]
    constructor
    · intro hx; by_cases hlt : ‖x‖ < R₀
      · exact Or.inl ⟨hx, hlt.le⟩
      · exact Or.inr ⟨hx, by linarith⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  rw [hCov]
  exact hClose.union_of_isClosed hOut
    (isClosed_closedHalfSpace.inter isClosed_closedBall)
    (isClosed_closedHalfSpace.inter isOpen_ball.isClosed_compl)

open Classical in
private lemma hestenesJetVal_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {R₀ r₀ : ℝ} (hR₀ : 0 < R₀) (hr₀ : 0 < r₀) (hr₀R₀ : r₀ < R₀)
    {f : Cartesian → F} (J : ClosedPatchJets (halfSpace ∩ ball (0 : Cartesian) R₀) f k)
    (hfSupp : ∀ x ∈ halfSpace, r₀ ≤ ‖x‖ → f x = 0)
    (m : ℕ) (hm : m ≤ k) :
    Continuous (hestenesJetVal k J m) := by
  have hExtHalf := hestenes_extHalf_continuousOn hR₀ hr₀ hr₀R₀ J hfSupp m hm
  let gPos (x : Cartesian) := extHalfJetVal J m x
  let gNeg (x : Cartesian) := ∑ j : Fin (k + 1), hestenesCoeff k j •
    compContinuousLinearMapCLM m (scaleZCLM (hestenesNode k j))
      (extHalfJetVal J m (scaleZCLM (hestenesNode k j) x))
  have hNegC : ContinuousOn gNeg {x : Cartesian | x 2 ≤ 0} := by
    refine continuousOn_finsetSum _ fun j _ => ?_
    refine (continuousOn_const (c := hestenesCoeff k j)).smul ?_
    refine (compContinuousLinearMapCLM m (scaleZCLM (hestenesNode k j))).continuous.comp_continuousOn ?_
    refine hExtHalf.comp (scaleZCLM (hestenesNode k j)).continuous.continuousOn ?_
    intro x hx
    change 0 ≤ hestenesNode k j * x 2
    exact mul_nonneg_of_nonpos_of_nonpos (hestenesNode_neg k j).le hx
  have hClosedNeg : IsClosed {x : Cartesian | x 2 ≤ 0} :=
    isClosed_le ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).continuous.comp
      (EuclideanSpace.equiv (Fin 3) ℝ).continuous) continuous_const
  have hCovUniv : closedHalfSpace ∪ {x : Cartesian | x 2 ≤ 0} = univ := by
    ext x; simp [closedHalfSpace, le_total 0 (x 2)]
  have hPosJ : ContinuousOn (hestenesJetVal k J m) closedHalfSpace :=
    hExtHalf.congr fun x hx => by simp [hestenesJetVal, show 0 ≤ x 2 from hx]
  have hNegJ : ContinuousOn (hestenesJetVal k J m) {x : Cartesian | x 2 ≤ 0} := by
    refine hNegC.congr fun x hx => ?_
    by_cases hx0 : 0 ≤ x 2
    · have h0 : x 2 = 0 := le_antisymm hx hx0
      dsimp only [hestenesJetVal, gNeg, compContinuousLinearMapCLM_apply]
      simp only [hx0, ↓reduceIte]
      simp_rw [scaleZCLM_on_plane _ h0]
      exact (sum_hestenesCoeff_comp_scaleZCLM hm (extHalfJetVal J m x)).symm
    · simp [hestenesJetVal, gNeg, hx0]
  rw [← continuousOn_univ, ← hCovUniv]
  exact hPosJ.union_of_isClosed hNegJ isClosed_closedHalfSpace hClosedNeg

open Classical in
private lemma hestenesJetVal_hasFDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {R₀ r₀ : ℝ} (hR₀ : 0 < R₀) (hr₀ : 0 < r₀) (hr₀R₀ : r₀ < R₀)
    {f : Cartesian → F} (J : ClosedPatchJets (halfSpace ∩ ball (0 : Cartesian) R₀) f k)
    (hfSupp : ∀ x ∈ halfSpace, r₀ ≤ ‖x‖ → f x = 0)
    (m : ℕ) (hm_lt : m < k) :
    ∀ x : Cartesian, HasFDerivAt (hestenesJetVal k J m)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => Cartesian) F
        (hestenesJetVal k J (m + 1) x)) x := by
  have hm : m ≤ k := hm_lt.le
  have hm1 : m + 1 ≤ k := Nat.succ_le_of_lt hm_lt
  have hJetZero := hestenes_jet_eq_zero_of_ball hR₀ hr₀ hr₀R₀ J hfSupp
  let curryL := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => Cartesian) F
  have hExtHalf_fderiv : ∀ z : Cartesian, 0 < z 2 →
      HasFDerivAt (extHalfJetVal J m) (curryL (extHalfJetVal J (m + 1) z)) z := by
    intro z hz2
    by_cases hzR₀ : ‖z‖ < R₀
    · let U : Set Cartesian := halfSpace ∩ ball (0 : Cartesian) R₀
      have hOpenU : IsOpen U := isOpen_halfSpace.inter isOpen_ball
      have hzU : z ∈ U := ⟨hz2, mem_ball_zero_iff.mpr hzR₀⟩
      have hEq : extHalfJetVal J m =ᶠ[𝓝 z] iteratedFDerivWithin ℝ m f U := by
        filter_upwards [hOpenU.mem_nhds hzU] with y hyU
        have hyC : y ∈ closure (halfSpace ∩ ball (0 : Cartesian) R₀) := subset_closure hyU
        dsimp only [extHalfJetVal]
        simp only [hyC, ↓reduceIte]
        exact J.agree m hm hyU
      have hDiffW : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ m f U) U z :=
        J.contDiffOn.differentiableOn_iteratedFDerivWithin (by exact_mod_cast hm_lt) hOpenU.uniqueDiffOn z hzU
      have hDiffAt : DifferentiableAt ℝ (iteratedFDerivWithin ℝ m f U) z :=
        hDiffW.differentiableAt (hOpenU.mem_nhds hzU)
      have hDeriv_eq : fderiv ℝ (iteratedFDerivWithin ℝ m f U) z =
          curryL (extHalfJetVal J (m + 1) z) := by
        rw [← fderivWithin_of_isOpen hOpenU hzU]
        have hSucc := congrFun (iteratedFDerivWithin_succ_eq_comp_left (𝕜 := ℝ) (f := f) (s := U) (n := m)) z
        simp only [Function.comp_apply] at hSucc
        have hEq1 : iteratedFDerivWithin ℝ (m + 1) f U z = extHalfJetVal J (m + 1) z := by
          have hzC : z ∈ closure (halfSpace ∩ ball (0 : Cartesian) R₀) := subset_closure hzU
          dsimp only [extHalfJetVal]
          simp only [hzC, ↓reduceIte]
          exact (J.agree (m + 1) hm1 hzU).symm
        change iteratedFDerivWithin ℝ (m + 1) f U z = curryL.symm (fderivWithin ℝ (iteratedFDerivWithin ℝ m f U) U z) at hSucc
        rw [hEq1] at hSucc
        rw [hSucc, curryL.apply_symm_apply]
      rw [← hDeriv_eq]
      exact hDiffAt.hasFDerivAt.congr_of_eventuallyEq hEq
    · have hzr₀ : r₀ < ‖z‖ := lt_of_lt_of_le hr₀R₀ (not_lt.mp hzR₀)
      have hOpenOut : IsOpen ({y : Cartesian | 0 < y 2} ∩ {y : Cartesian | r₀ < ‖y‖}) :=
        isOpen_halfSpace.inter (isOpen_lt continuous_const continuous_norm)
      have hEq0 : extHalfJetVal J m =ᶠ[𝓝 z] (0 : Cartesian → SpatialJet Cartesian F m) := by
        filter_upwards [hOpenOut.mem_nhds ⟨hz2, hzr₀⟩] with y hy
        dsimp only [extHalfJetVal]
        split_ifs with hyC
        · exact hJetZero m hm y hyC hy.2.le
        · rfl
      have hz_val0 : extHalfJetVal J (m + 1) z = 0 := by
        dsimp only [extHalfJetVal]
        split_ifs with hzC
        · exact hJetZero (m + 1) hm1 z hzC hzr₀.le
        · rfl
      rw [hz_val0]
      simp only [curryL.map_zero]
      exact (hasFDerivAt_const (0 : SpatialJet Cartesian F m) z).congr_of_eventuallyEq hEq0
  refine hasFDerivAt_of_off_hyperplane (hestenesJetVal_continuous hR₀ hr₀ hr₀R₀ J hfSupp m hm)
    (curryL.continuous.comp (hestenesJetVal_continuous hR₀ hr₀ hr₀R₀ J hfSupp (m + 1) hm1))
    fun y hy0 => ?_
  rcases lt_or_gt_of_ne hy0 with hy_neg | hy_pos
  · have hOpenNeg : IsOpen {z : Cartesian | z 2 < 0} :=
      isOpen_lt ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).continuous.comp
        (EuclideanSpace.equiv (Fin 3) ℝ).continuous) continuous_const
    have hEqNeg : hestenesJetVal k J m =ᶠ[𝓝 y] fun z =>
        ∑ j : Fin (k + 1), hestenesCoeff k j •
          compContinuousLinearMapCLM m (scaleZCLM (hestenesNode k j))
            (extHalfJetVal J m (scaleZCLM (hestenesNode k j) z)) := by
      filter_upwards [hOpenNeg.mem_nhds hy_neg] with z hz
      have hNot : ¬ 0 ≤ z 2 := not_le.mpr hz
      simp [hestenesJetVal, hNot]
    have hTerm : ∀ j : Fin (k + 1), HasFDerivAt
        (fun z => hestenesCoeff k j • compContinuousLinearMapCLM m (scaleZCLM (hestenesNode k j))
          (extHalfJetVal J m (scaleZCLM (hestenesNode k j) z)))
        (hestenesCoeff k j • ((compContinuousLinearMapCLM m (scaleZCLM (hestenesNode k j))).comp
          ((curryL (extHalfJetVal J (m + 1) (scaleZCLM (hestenesNode k j) y))).comp
            (scaleZCLM (hestenesNode k j))))) y := by
      intro j
      set T := scaleZCLM (hestenesNode k j)
      have hTy : 0 < (T y) 2 := mul_pos_of_neg_of_neg (hestenesNode_neg k j) hy_neg
      have h1 : HasFDerivAt (fun z => extHalfJetVal J m (T z))
          ((curryL (extHalfJetVal J (m + 1) (T y))).comp T) y :=
        (hExtHalf_fderiv (T y) hTy).comp y T.hasFDerivAt
      have h2 : HasFDerivAt (fun z => compContinuousLinearMapCLM m T (extHalfJetVal J m (T z)))
          ((compContinuousLinearMapCLM m T).comp ((curryL (extHalfJetVal J (m + 1) (T y))).comp T)) y := by
        simpa only [Function.comp_def] using (compContinuousLinearMapCLM m T).hasFDerivAt.comp y h1
      exact h2.const_smul (hestenesCoeff k j)
    have hSum := HasFDerivAt.sum (u := Finset.univ) fun j _ => hTerm j
    have hDerivEq : (∑ j : Fin (k + 1), hestenesCoeff k j •
        ((compContinuousLinearMapCLM m (scaleZCLM (hestenesNode k j))).comp
          ((curryL (extHalfJetVal J (m + 1) (scaleZCLM (hestenesNode k j) y))).comp
            (scaleZCLM (hestenesNode k j))))) = curryL (hestenesJetVal k J (m + 1) y) := by
      ext u v
      simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
        compContinuousLinearMapCLM_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
      have hNotY : ¬ 0 ≤ y 2 := not_le.mpr hy_neg
      dsimp only [hestenesJetVal, curryL]
      simp only [hNotY, ↓reduceIte, continuousMultilinearCurryLeftEquiv_apply, sum_apply,
        smul_apply, compContinuousLinearMapCLM_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2
      ext i
      refine Fin.cases rfl (fun _ => rfl) i
    rw [hDerivEq] at hSum
    exact hSum.congr_of_eventuallyEq (hEqNeg.trans (Eventually.of_forall fun z => by
      simp only [Finset.sum_apply]))
  · have hEqPos : hestenesJetVal k J m =ᶠ[𝓝 y] extHalfJetVal J m := by
      filter_upwards [isOpen_halfSpace.mem_nhds hy_pos] with z hz
      have hz0 : 0 ≤ z 2 := le_of_lt hz
      simp [hestenesJetVal, hz0]
    have hAtY : hestenesJetVal k J (m + 1) y = extHalfJetVal J (m + 1) y := by
      have hy0' : 0 ≤ y 2 := le_of_lt hy_pos
      simp [hestenesJetVal, hy0']
    rw [hAtY]
    exact (hExtHalf_fderiv y hy_pos).congr_of_eventuallyEq hEqPos

open Classical in
private lemma hestenes_iteratedFDeriv_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {R₀ r₀ : ℝ} (hR₀ : 0 < R₀) (hr₀ : 0 < r₀) (hr₀R₀ : r₀ < R₀)
    {f : Cartesian → F} (J : ClosedPatchJets (halfSpace ∩ ball (0 : Cartesian) R₀) f k)
    (hfSupp : ∀ x ∈ halfSpace, r₀ ≤ ‖x‖ → f x = 0) :
    ∀ m ≤ k, iteratedFDeriv ℝ m (hestenesPatchExtend k J) = hestenesJetVal k J m := by
  intro m hm
  induction m with
  | zero =>
    ext x v
    rw [iteratedFDeriv_zero_apply]
    have hv : v = Fin.elim0 := Subsingleton.elim v Fin.elim0
    subst hv
    dsimp only [hestenesJetVal, hestenesPatchExtend, hestenesExtend, extHalfJetVal,
      ClosedPatchJets.value]
    by_cases hx2 : 0 ≤ x 2
    · simp only [hx2, ↓reduceIte]
      split_ifs <;> rfl
    · simp only [hx2, ↓reduceIte, sum_apply, smul_apply, compContinuousLinearMapCLM_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      split_ifs
      · congr 1; exact Subsingleton.elim Fin.elim0 _
      · rfl
  | succ m ih =>
    have hm_lt : m < k := hm
    rw [iteratedFDeriv_succ_eq_comp_left, ih hm_lt.le]
    ext x v
    simp only [Function.comp_apply]
    rw [(hestenesJetVal_hasFDerivAt hR₀ hr₀ hr₀R₀ J hfSupp m hm_lt x).fderiv]
    exact congr_arg (fun L => L v)
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => Cartesian) F).symm_apply_apply _)

open Classical in
private lemma hestenes_extHalf_holder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {R₀ r₀ β : ℝ} (hR₀ : 0 < R₀) (hr₀ : 0 < r₀) (hr₀R₀ : r₀ < R₀) (hβ₀ : 0 < β)
    {f : Cartesian → F} (J : ClosedPatchJets (halfSpace ∩ ball (0 : Cartesian) R₀) f k)
    {M : ℕ → ℝ} {H : ℝ} (hBound : J.HolderBound β M H)
    (hfSupp : ∀ x ∈ halfSpace, r₀ ≤ ‖x‖ → f x = 0) :
    ∀ x ∈ closedHalfSpace, ∀ y ∈ closedHalfSpace,
      ‖extHalfJetVal J k x - extHalfJetVal J k y‖ ≤
        (H + (2 / (R₀ - r₀) ^ β) * M k) * dist x y ^ β := by
  have hClosure_eq := closedHalfSpace_inter_closedBall_eq hR₀
  have hJetZero := hestenes_jet_eq_zero_of_ball hR₀ hr₀ hr₀R₀ J hfSupp
  have hH_half_nn : 0 ≤ H + (2 / (R₀ - r₀) ^ β) * M k :=
    add_nonneg hBound.H_nonneg (mul_nonneg (by positivity) (hBound.M_nonneg k le_rfl))
  intro x hx y hy
  by_cases hxC : x ∈ closure (halfSpace ∩ ball (0 : Cartesian) R₀) <;>
    by_cases hyC : y ∈ closure (halfSpace ∩ ball (0 : Cartesian) R₀)
  · by_cases hxy : x = y
    · subst hxy
      rw [sub_self, norm_zero, dist_self, Real.zero_rpow hβ₀.ne', mul_zero]
    · dsimp only [extHalfJetVal]
      simp only [hxC, hyC, ↓reduceIte]
      exact (hBound.increment_le x hxC y hyC hxy).trans
        (mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg le_rfl
          (mul_nonneg (by positivity) (hBound.M_nonneg k le_rfl)))
          (Real.rpow_nonneg dist_nonneg _))
  · have hyOut : R₀ < ‖y‖ := by
      by_contra hLe
      exact hyC (hClosure_eq.symm ▸ ⟨hy, mem_closedBall_zero_iff.mpr (not_lt.mp hLe)⟩)
    dsimp only [extHalfJetVal]
    simp only [hxC, hyC, ↓reduceIte, sub_zero]
    by_cases hxr₀ : r₀ ≤ ‖x‖
    · rw [hJetZero k le_rfl x hxC hxr₀, norm_zero]
      exact mul_nonneg hH_half_nn (Real.rpow_nonneg dist_nonneg _)
    · have hDist_ge : R₀ - r₀ ≤ dist x y := by
        have h1 : ‖y‖ - ‖x‖ ≤ dist x y := by
          rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le y x
        linarith [not_le.mp hxr₀]
      have hPow : (R₀ - r₀) ^ β ≤ dist x y ^ β :=
        Real.rpow_le_rpow (sub_pos.mpr hr₀R₀).le hDist_ge hβ₀.le
      have hPowPos : 0 < (R₀ - r₀) ^ β := Real.rpow_pos_of_pos (sub_pos.mpr hr₀R₀) _
      have hRhs : M k ≤ (2 / (R₀ - r₀) ^ β) * M k * dist x y ^ β := by
        calc
          M k = (1 / (R₀ - r₀) ^ β) * M k * (R₀ - r₀) ^ β := by field_simp [hPowPos.ne']
          _ ≤ (2 / (R₀ - r₀) ^ β) * M k * dist x y ^ β := by
            refine mul_le_mul ?_ hPow (Real.rpow_nonneg (sub_pos.mpr hr₀R₀).le _)
              (mul_nonneg (div_pos (by norm_num) hPowPos).le (hBound.M_nonneg k le_rfl))
            refine mul_le_mul_of_nonneg_right ?_ (hBound.M_nonneg k le_rfl)
            exact div_le_div_of_nonneg_right (by norm_num) hPowPos.le
      exact (hBound.jet_le k le_rfl x hxC).trans (hRhs.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hBound.H_nonneg)
          (Real.rpow_nonneg dist_nonneg _)))
  · have hxOut : R₀ < ‖x‖ := by
      by_contra hLe
      exact hxC (hClosure_eq.symm ▸ ⟨hx, mem_closedBall_zero_iff.mpr (not_lt.mp hLe)⟩)
    dsimp only [extHalfJetVal]
    simp only [hxC, hyC, ↓reduceIte, zero_sub, norm_neg]
    by_cases hyr₀ : r₀ ≤ ‖y‖
    · rw [hJetZero k le_rfl y hyC hyr₀, norm_zero]
      exact mul_nonneg hH_half_nn (Real.rpow_nonneg dist_nonneg _)
    · have hDist_ge : R₀ - r₀ ≤ dist x y := by
        have h1 : ‖x‖ - ‖y‖ ≤ dist x y := by
          rw [dist_eq_norm]; exact norm_sub_norm_le x y
        linarith [not_le.mp hyr₀]
      have hPow : (R₀ - r₀) ^ β ≤ dist x y ^ β :=
        Real.rpow_le_rpow (sub_pos.mpr hr₀R₀).le hDist_ge hβ₀.le
      have hPowPos : 0 < (R₀ - r₀) ^ β := Real.rpow_pos_of_pos (sub_pos.mpr hr₀R₀) _
      have hRhs : M k ≤ (2 / (R₀ - r₀) ^ β) * M k * dist x y ^ β := by
        calc
          M k = (1 / (R₀ - r₀) ^ β) * M k * (R₀ - r₀) ^ β := by field_simp [hPowPos.ne']
          _ ≤ (2 / (R₀ - r₀) ^ β) * M k * dist x y ^ β := by
            refine mul_le_mul ?_ hPow (Real.rpow_nonneg (sub_pos.mpr hr₀R₀).le _)
              (mul_nonneg (div_pos (by norm_num) hPowPos).le (hBound.M_nonneg k le_rfl))
            refine mul_le_mul_of_nonneg_right ?_ (hBound.M_nonneg k le_rfl)
            exact div_le_div_of_nonneg_right (by norm_num) hPowPos.le
      exact (hBound.jet_le k le_rfl y hyC).trans (hRhs.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hBound.H_nonneg)
          (Real.rpow_nonneg dist_nonneg _)))
  · dsimp only [extHalfJetVal]
    simp only [hxC, hyC, ↓reduceIte, sub_zero, norm_zero]
    exact mul_nonneg hH_half_nn (Real.rpow_nonneg dist_nonneg _)

private lemma hestenesJetVal_neg_term_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k m : ℕ} (hm : m ≤ k) (j : Fin (k + 1)) {L : SpatialJet Cartesian F m} {M_m : ℝ}
    (hL : ‖L‖ ≤ M_m) :
    ‖hestenesCoeff k j • compContinuousLinearMapCLM m (scaleZCLM (hestenesNode k j)) L‖ ≤
      |hestenesCoeff k j| * ((max 1 |hestenesNode k j|) ^ k * M_m) := by
  set T := scaleZCLM (hestenesNode k j)
  set c := max (1 : ℝ) |hestenesNode k j|
  have hc1 : 1 ≤ c := le_max_left 1 _
  have hT_le : ‖T‖ ≤ c := norm_scaleZCLM_le _
  have hPow : ‖T‖ ^ m ≤ c ^ k :=
    (pow_le_pow_left₀ (norm_nonneg _) hT_le m).trans (pow_le_pow_right₀ hc1 hm)
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc
    ‖compContinuousLinearMapCLM m T L‖ ≤ ‖compContinuousLinearMapCLM (F := F) m T‖ * ‖L‖ :=
      (compContinuousLinearMapCLM m T).le_opNorm L
    _ ≤ ‖T‖ ^ m * ‖L‖ := mul_le_mul_of_nonneg_right (norm_compContinuousLinearMapCLM_le m T) (norm_nonneg L)
    _ ≤ c ^ k * M_m := mul_le_mul hPow hL (norm_nonneg L) (pow_nonneg (by positivity) k)

open Classical in
private lemma hestenesJetVal_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {R₀ β : ℝ} {f : Cartesian → F}
    (J : ClosedPatchJets (halfSpace ∩ ball (0 : Cartesian) R₀) f k)
    {M : ℕ → ℝ} {H : ℝ} (hBound : J.HolderBound β M H) :
    ∀ m ≤ k, ∀ x : Cartesian, ‖hestenesJetVal k J m x‖ ≤
      (1 + ∑ j : Fin (k + 1), |hestenesCoeff k j| * (max 1 |hestenesNode k j|) ^ k) * M m := by
  let cNode (j : Fin (k + 1)) : ℝ := max 1 |hestenesNode k j|
  let K_sup : ℝ := 1 + ∑ j : Fin (k + 1), |hestenesCoeff k j| * (cNode j) ^ k
  have hK_sup_ge1 : 1 ≤ K_sup :=
    le_add_of_le_of_nonneg le_rfl (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (pow_nonneg (by positivity) _))
  have hExtHalf_norm : ∀ m ≤ k, ∀ x : Cartesian, ‖extHalfJetVal J m x‖ ≤ M m := by
    intro m hm x
    dsimp only [extHalfJetVal]
    split_ifs with hxC
    · exact hBound.jet_le m hm x hxC
    · rw [norm_zero]; exact hBound.M_nonneg m hm
  intro m hm x
  by_cases hx2 : 0 ≤ x 2
  · simp only [hestenesJetVal, hx2, ↓reduceIte]
    exact (hExtHalf_norm m hm x).trans (le_mul_of_one_le_left (hBound.M_nonneg m hm) hK_sup_ge1)
  · simp only [hestenesJetVal, hx2, ↓reduceIte]
    calc
      ‖∑ j : Fin (k + 1), hestenesCoeff k j •
          compContinuousLinearMapCLM m (scaleZCLM (hestenesNode k j))
            (extHalfJetVal J m (scaleZCLM (hestenesNode k j) x))‖
        ≤ ∑ j : Fin (k + 1), ‖hestenesCoeff k j •
            compContinuousLinearMapCLM m (scaleZCLM (hestenesNode k j))
              (extHalfJetVal J m (scaleZCLM (hestenesNode k j) x))‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin (k + 1), |hestenesCoeff k j| * ((cNode j) ^ k * M m) :=
          Finset.sum_le_sum fun j _ => hestenesJetVal_neg_term_norm_le hm j (hExtHalf_norm m hm _)
      _ = (∑ j : Fin (k + 1), |hestenesCoeff k j| * (cNode j) ^ k) * M m := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ K_sup * M m := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (hBound.M_nonneg m hm)

open Classical in
private lemma hestenesJetVal_neg_term_holder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {R₀ r₀ β : ℝ} (hR₀ : 0 < R₀) (hr₀ : 0 < r₀) (hr₀R₀ : r₀ < R₀) (hβ₀ : 0 < β)
    {f : Cartesian → F} (J : ClosedPatchJets (halfSpace ∩ ball (0 : Cartesian) R₀) f k)
    {M : ℕ → ℝ} {H : ℝ} (hBound : J.HolderBound β M H)
    (hfSupp : ∀ x ∈ halfSpace, r₀ ≤ ‖x‖ → f x = 0)
    (j : Fin (k + 1)) {x y : Cartesian} (hx : x 2 ≤ 0) (hy : y 2 ≤ 0) :
    ‖hestenesCoeff k j • compContinuousLinearMapCLM k (scaleZCLM (hestenesNode k j))
        (extHalfJetVal J k (scaleZCLM (hestenesNode k j) x)) -
      hestenesCoeff k j • compContinuousLinearMapCLM k (scaleZCLM (hestenesNode k j))
        (extHalfJetVal J k (scaleZCLM (hestenesNode k j) y))‖ ≤
      |hestenesCoeff k j| * ((max 1 |hestenesNode k j|) ^ ((k : ℝ) + β) *
        (H + (2 / (R₀ - r₀) ^ β) * M k) * dist x y ^ β) := by
  set T := scaleZCLM (hestenesNode k j)
  set c := max (1 : ℝ) |hestenesNode k j|
  set H_half : ℝ := H + (2 / (R₀ - r₀) ^ β) * M k
  have hH_half_nn : 0 ≤ H_half :=
    add_nonneg hBound.H_nonneg (mul_nonneg (by positivity) (hBound.M_nonneg k le_rfl))
  have hxT : T x ∈ closedHalfSpace := mul_nonneg_of_nonpos_of_nonpos (hestenesNode_neg k j).le hx
  have hyT : T y ∈ closedHalfSpace := mul_nonneg_of_nonpos_of_nonpos (hestenesNode_neg k j).le hy
  have hDistT : dist (T x) (T y) ≤ c * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_scaleZCLM_le _) (norm_nonneg _))
  have hPowT : dist (T x) (T y) ^ β ≤ c ^ β * dist x y ^ β :=
    (Real.rpow_le_rpow dist_nonneg hDistT hβ₀.le).trans (Real.mul_rpow (by positivity) dist_nonneg).le
  have hExtHalf := hestenes_extHalf_holder hR₀ hr₀ hr₀R₀ hβ₀ J hBound hfSupp (T x) hxT (T y) hyT
  set dL : SpatialJet Cartesian F k := extHalfJetVal J k (T x) - extHalfJetVal J k (T y)
  rw [← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc
    ‖compContinuousLinearMapCLM k T dL‖
      ≤ ‖compContinuousLinearMapCLM (F := F) k T‖ * ‖dL‖ :=
          (compContinuousLinearMapCLM (F := F) k T).le_opNorm dL
    _ ≤ ‖T‖ ^ k * ‖dL‖ :=
          mul_le_mul_of_nonneg_right (norm_compContinuousLinearMapCLM_le k T) (norm_nonneg dL)
    _ ≤ c ^ k * (H_half * dist (T x) (T y) ^ β) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_scaleZCLM_le _) k)
            hExtHalf (norm_nonneg dL) (pow_nonneg (by positivity) k)
    _ ≤ c ^ k * (H_half * (c ^ β * dist x y ^ β)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPowT hH_half_nn)
            (pow_nonneg (by positivity) k)
    _ = c ^ ((k : ℝ) + β) * H_half * dist x y ^ β := by
          rw [Real.rpow_add (by positivity : 0 < c), Real.rpow_natCast]; ring

open Classical in
private lemma hestenesJetVal_holder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {R₀ r₀ β : ℝ} (hR₀ : 0 < R₀) (hr₀ : 0 < r₀) (hr₀R₀ : r₀ < R₀) (hβ₀ : 0 < β)
    {f : Cartesian → F} (J : ClosedPatchJets (halfSpace ∩ ball (0 : Cartesian) R₀) f k)
    {M : ℕ → ℝ} {H : ℝ} (hBound : J.HolderBound β M H)
    (hfSupp : ∀ x ∈ halfSpace, r₀ ≤ ‖x‖ → f x = 0) :
    ∀ x y : Cartesian,
      ‖hestenesJetVal k J k x - hestenesJetVal k J k y‖ ≤
        ((1 + ∑ j : Fin (k + 1), |hestenesCoeff k j| * (max 1 |hestenesNode k j|) ^ ((k : ℝ) + β)) *
          (H + (2 / (R₀ - r₀) ^ β) * M k)) * dist x y ^ β := by
  let cNode (j : Fin (k + 1)) : ℝ := max 1 |hestenesNode k j|
  let H_neg_fac : ℝ := ∑ j : Fin (k + 1), |hestenesCoeff k j| * (cNode j) ^ ((k : ℝ) + β)
  let H_half : ℝ := H + (2 / (R₀ - r₀) ^ β) * M k
  have hH_neg_nn : 0 ≤ H_neg_fac :=
    Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)
  have hH_half_nn : 0 ≤ H_half :=
    add_nonneg hBound.H_nonneg (mul_nonneg (by positivity) (hBound.M_nonneg k le_rfl))
  have hExtHalf_holder := hestenes_extHalf_holder hR₀ hr₀ hr₀R₀ hβ₀ J hBound hfSupp
  have hJet_neg_eq : ∀ {x : Cartesian}, x 2 ≤ 0 →
      hestenesJetVal k J k x = ∑ j : Fin (k + 1), hestenesCoeff k j •
        compContinuousLinearMapCLM k (scaleZCLM (hestenesNode k j))
          (extHalfJetVal J k (scaleZCLM (hestenesNode k j) x)) := by
    intro x hx2
    by_cases hx0 : 0 ≤ x 2
    · have h0 : x 2 = 0 := le_antisymm hx2 hx0
      simp only [hestenesJetVal, hx0, ↓reduceIte, compContinuousLinearMapCLM_apply]
      simp_rw [scaleZCLM_on_plane _ h0]
      exact (sum_hestenesCoeff_comp_scaleZCLM le_rfl (extHalfJetVal J k x)).symm
    · simp only [hestenesJetVal, hx0, ↓reduceIte]
  have hJet_holder_neg : ∀ x : Cartesian, x 2 ≤ 0 → ∀ y : Cartesian, y 2 ≤ 0 →
      ‖hestenesJetVal k J k x - hestenesJetVal k J k y‖ ≤ (H_neg_fac * H_half) * dist x y ^ β := by
    intro x hx y hy
    rw [hJet_neg_eq hx, hJet_neg_eq hy, ← Finset.sum_sub_distrib]
    calc
      ‖∑ j : Fin (k + 1), (hestenesCoeff k j •
          compContinuousLinearMapCLM k (scaleZCLM (hestenesNode k j))
            (extHalfJetVal J k (scaleZCLM (hestenesNode k j) x)) -
          hestenesCoeff k j •
          compContinuousLinearMapCLM k (scaleZCLM (hestenesNode k j))
            (extHalfJetVal J k (scaleZCLM (hestenesNode k j) y)))‖
        ≤ ∑ j : Fin (k + 1), ‖hestenesCoeff k j •
            compContinuousLinearMapCLM k (scaleZCLM (hestenesNode k j))
              (extHalfJetVal J k (scaleZCLM (hestenesNode k j) x)) -
            hestenesCoeff k j •
            compContinuousLinearMapCLM k (scaleZCLM (hestenesNode k j))
              (extHalfJetVal J k (scaleZCLM (hestenesNode k j) y))‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin (k + 1), |hestenesCoeff k j| * ((cNode j) ^ ((k : ℝ) + β) * H_half * dist x y ^ β) :=
          Finset.sum_le_sum fun j _ =>
            hestenesJetVal_neg_term_holder hR₀ hr₀ hr₀R₀ hβ₀ J hBound hfSupp j hx hy
      _ = (H_neg_fac * H_half) * dist x y ^ β := by
          dsimp only [H_neg_fac]; rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
  intro x y
  by_cases hx : 0 ≤ x 2 <;> by_cases hy : 0 ≤ y 2
  · simp only [hestenesJetVal, hx, hy, ↓reduceIte]
    exact (hExtHalf_holder x hx y hy).trans
      (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hH_half_nn (le_add_of_le_of_nonneg le_rfl hH_neg_nn))
        (Real.rpow_nonneg dist_nonneg _))
  · have hy_neg : y 2 < 0 := not_le.mp hy
    let t : ℝ := x 2 / (x 2 - y 2)
    let z : Cartesian := (1 - t) • x + t • y
    have hDen_pos : 0 < x 2 - y 2 := sub_pos.mpr (lt_of_lt_of_le hy_neg hx)
    have ht_nn : 0 ≤ t := div_nonneg hx hDen_pos.le
    have ht_le1 : t ≤ 1 := (div_le_one hDen_pos).mpr (by linarith)
    have hz0 : z 2 = 0 := by
      change (1 - t) * x 2 + t * y 2 = 0
      dsimp only [t]; field_simp [hDen_pos.ne']; ring
    have hxz : dist x z ≤ dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : x - z = t • (x - y) := by
        change x - ((1 - t) • x + t • y) = t • (x - y)
        module
      rw [hsub, norm_smul, Real.norm_of_nonneg ht_nn]
      exact mul_le_of_le_one_left (norm_nonneg _) ht_le1
    have hzy : dist z y ≤ dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : z - y = (1 - t) • (x - y) := by
        change (1 - t) • x + t • y - y = (1 - t) • (x - y)
        module
      rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_le1)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    have h1 : ‖hestenesJetVal k J k x - hestenesJetVal k J k z‖ ≤ H_half * dist x y ^ β := by
      simp only [hestenesJetVal, hx, hz0.ge, ↓reduceIte]
      exact (hExtHalf_holder x hx z hz0.ge).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hxz hβ₀.le) hH_half_nn)
    have h2 : ‖hestenesJetVal k J k z - hestenesJetVal k J k y‖ ≤ (H_neg_fac * H_half) * dist x y ^ β :=
      (hJet_holder_neg z hz0.le y hy_neg.le).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hzy hβ₀.le)
          (mul_nonneg hH_neg_nn hH_half_nn))
    calc
      ‖hestenesJetVal k J k x - hestenesJetVal k J k y‖
        ≤ ‖hestenesJetVal k J k x - hestenesJetVal k J k z‖ +
            ‖hestenesJetVal k J k z - hestenesJetVal k J k y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ H_half * dist x y ^ β + (H_neg_fac * H_half) * dist x y ^ β := add_le_add h1 h2
      _ = ((1 + H_neg_fac) * H_half) * dist x y ^ β := by ring
  · have hx_neg : x 2 < 0 := not_le.mp hx
    let t : ℝ := y 2 / (y 2 - x 2)
    let z : Cartesian := (1 - t) • y + t • x
    have hDen_pos : 0 < y 2 - x 2 := sub_pos.mpr (lt_of_lt_of_le hx_neg hy)
    have ht_nn : 0 ≤ t := div_nonneg hy hDen_pos.le
    have ht_le1 : t ≤ 1 := (div_le_one hDen_pos).mpr (by linarith)
    have hz0 : z 2 = 0 := by
      change (1 - t) * y 2 + t * x 2 = 0
      dsimp only [t]; field_simp [hDen_pos.ne']; ring
    have hxz : dist x z ≤ dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : x - z = (1 - t) • (x - y) := by
        change x - ((1 - t) • y + t • x) = (1 - t) • (x - y)
        module
      rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_le1)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    have hzy : dist z y ≤ dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : z - y = t • (x - y) := by
        change (1 - t) • y + t • x - y = t • (x - y)
        module
      rw [hsub, norm_smul, Real.norm_of_nonneg ht_nn]
      exact mul_le_of_le_one_left (norm_nonneg _) ht_le1
    have h1 : ‖hestenesJetVal k J k x - hestenesJetVal k J k z‖ ≤ (H_neg_fac * H_half) * dist x y ^ β :=
      (hJet_holder_neg x hx_neg.le z hz0.le).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hxz hβ₀.le)
          (mul_nonneg hH_neg_nn hH_half_nn))
    have h2 : ‖hestenesJetVal k J k z - hestenesJetVal k J k y‖ ≤ H_half * dist x y ^ β := by
      simp only [hestenesJetVal, hz0.ge, hy, ↓reduceIte]
      exact (hExtHalf_holder z hz0.ge y hy).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hzy hβ₀.le) hH_half_nn)
    calc
      ‖hestenesJetVal k J k x - hestenesJetVal k J k y‖
        ≤ ‖hestenesJetVal k J k x - hestenesJetVal k J k z‖ +
            ‖hestenesJetVal k J k z - hestenesJetVal k J k y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (H_neg_fac * H_half) * dist x y ^ β + H_half * dist x y ^ β := add_le_add h1 h2
      _ = ((1 + H_neg_fac) * H_half) * dist x y ^ β := by ring
  · exact (hJet_holder_neg x (not_le.mp hx).le y (not_le.mp hy).le).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hH_half_nn)
        (Real.rpow_nonneg dist_nonneg _))

private lemma exists_plane_split {x y : Cartesian} (hx : 0 ≤ x 2) (hy : y 2 < 0) :
    ∃ z : Cartesian, z 2 = 0 ∧ dist x z ≤ dist x y ∧ dist z y ≤ dist x y := by
  let t : ℝ := x 2 / (x 2 - y 2)
  let z : Cartesian := (1 - t) • x + t • y
  have hDen_pos : 0 < x 2 - y 2 := sub_pos.mpr (lt_of_lt_of_le hy hx)
  have ht_nn : 0 ≤ t := div_nonneg hx hDen_pos.le
  have ht_le1 : t ≤ 1 := (div_le_one hDen_pos).mpr (by linarith)
  have hz0 : z 2 = 0 := by
    change (1 - t) * x 2 + t * y 2 = 0
    dsimp only [t]; field_simp [hDen_pos.ne']; ring
  have hxz : dist x z ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : x - z = t • (x - y) := by
      change x - ((1 - t) • x + t • y) = t • (x - y)
      module
    rw [hsub, norm_smul, Real.norm_of_nonneg ht_nn]
    exact mul_le_of_le_one_left (norm_nonneg _) ht_le1
  have hzy : dist z y ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : z - y = (1 - t) • (x - y) := by
      change (1 - t) • x + t • y - y = (1 - t) • (x - y)
      module
    rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_le1)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  exact ⟨z, hz0, hxz, hzy⟩

open Classical in
private lemma hestenes_extHalf_littleHolder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {R₀ r₀ β : ℝ} (hR₀ : 0 < R₀) (hr₀ : 0 < r₀) (hr₀R₀ : r₀ < R₀)
    {f : Cartesian → F} (J : ClosedPatchJets (halfSpace ∩ ball (0 : Cartesian) R₀) f k)
    (hfSupp : ∀ x ∈ halfSpace, r₀ ≤ ‖x‖ → f x = 0)
    (hLittle : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ closure (halfSpace ∩ ball (0 : Cartesian) R₀),
        ∀ y ∈ closure (halfSpace ∩ ball (0 : Cartesian) R₀),
          dist x y < δ → ‖J.jet k x - J.jet k y‖ ≤ ε * dist x y ^ β) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ closedHalfSpace, ∀ y ∈ closedHalfSpace,
        dist x y < δ → ‖extHalfJetVal J k x - extHalfJetVal J k y‖ ≤ ε * dist x y ^ β := by
  have hClosure_eq := closedHalfSpace_inter_closedBall_eq hR₀
  have hJetZero := hestenes_jet_eq_zero_of_ball hR₀ hr₀ hr₀R₀ J hfSupp
  intro ε hε
  obtain ⟨δ₀, hδ₀, hMod⟩ := hLittle ε hε
  refine ⟨min δ₀ (R₀ - r₀), lt_min hδ₀ (sub_pos.mpr hr₀R₀), ?_⟩
  intro x hx y hy hDist
  have hDist₀ : dist x y < δ₀ := lt_of_lt_of_le hDist (min_le_left _ _)
  have hDistR : dist x y < R₀ - r₀ := lt_of_lt_of_le hDist (min_le_right _ _)
  by_cases hxC : x ∈ closure (halfSpace ∩ ball (0 : Cartesian) R₀) <;>
    by_cases hyC : y ∈ closure (halfSpace ∩ ball (0 : Cartesian) R₀)
  · dsimp only [extHalfJetVal]
    simp only [hxC, hyC, ↓reduceIte]
    exact hMod x hxC y hyC hDist₀
  · have hyOut : R₀ < ‖y‖ := by
      by_contra hLe
      exact hyC (hClosure_eq.symm ▸ ⟨hy, mem_closedBall_zero_iff.mpr (not_lt.mp hLe)⟩)
    have hxr₀ : r₀ ≤ ‖x‖ := by
      have h1 : ‖y‖ - ‖x‖ ≤ dist x y := by
        rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le y x
      linarith
    dsimp only [extHalfJetVal]
    simp only [hxC, hyC, ↓reduceIte, sub_zero]
    rw [hJetZero k le_rfl x hxC hxr₀, norm_zero]
    exact mul_nonneg hε.le (Real.rpow_nonneg dist_nonneg _)
  · have hxOut : R₀ < ‖x‖ := by
      by_contra hLe
      exact hxC (hClosure_eq.symm ▸ ⟨hx, mem_closedBall_zero_iff.mpr (not_lt.mp hLe)⟩)
    have hyr₀ : r₀ ≤ ‖y‖ := by
      have h1 : ‖x‖ - ‖y‖ ≤ dist x y := by
        rw [dist_eq_norm]; exact norm_sub_norm_le x y
      linarith
    dsimp only [extHalfJetVal]
    simp only [hxC, hyC, ↓reduceIte, zero_sub, norm_neg]
    rw [hJetZero k le_rfl y hyC hyr₀, norm_zero]
    exact mul_nonneg hε.le (Real.rpow_nonneg dist_nonneg _)
  · dsimp only [extHalfJetVal]
    simp only [hxC, hyC, ↓reduceIte, sub_zero, norm_zero]
    exact mul_nonneg hε.le (Real.rpow_nonneg dist_nonneg _)

open Classical in
private lemma hestenesJetVal_neg_term_littleHolder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {R₀ β η δ : ℝ} (hβ₀ : 0 < β) (hη : 0 ≤ η)
    {f : Cartesian → F} (J : ClosedPatchJets (halfSpace ∩ ball (0 : Cartesian) R₀) f k)
    (hExtHalf : ∀ u ∈ closedHalfSpace, ∀ v ∈ closedHalfSpace,
      dist u v < δ → ‖extHalfJetVal J k u - extHalfJetVal J k v‖ ≤ η * dist u v ^ β)
    (j : Fin (k + 1)) {x y : Cartesian} (hx : x 2 ≤ 0) (hy : y 2 ≤ 0)
    (hDist : max (1 : ℝ) |hestenesNode k j| * dist x y < δ) :
    ‖hestenesCoeff k j • compContinuousLinearMapCLM k (scaleZCLM (hestenesNode k j))
        (extHalfJetVal J k (scaleZCLM (hestenesNode k j) x)) -
      hestenesCoeff k j • compContinuousLinearMapCLM k (scaleZCLM (hestenesNode k j))
        (extHalfJetVal J k (scaleZCLM (hestenesNode k j) y))‖ ≤
      |hestenesCoeff k j| * ((max 1 |hestenesNode k j|) ^ ((k : ℝ) + β) * η * dist x y ^ β) := by
  set T := scaleZCLM (hestenesNode k j)
  set c := max (1 : ℝ) |hestenesNode k j|
  have hxT : T x ∈ closedHalfSpace := mul_nonneg_of_nonpos_of_nonpos (hestenesNode_neg k j).le hx
  have hyT : T y ∈ closedHalfSpace := mul_nonneg_of_nonpos_of_nonpos (hestenesNode_neg k j).le hy
  have hDistT : dist (T x) (T y) ≤ c * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_scaleZCLM_le _) (norm_nonneg _))
  have hDistT_lt : dist (T x) (T y) < δ := lt_of_le_of_lt hDistT hDist
  have hPowT : dist (T x) (T y) ^ β ≤ c ^ β * dist x y ^ β :=
    (Real.rpow_le_rpow dist_nonneg hDistT hβ₀.le).trans (Real.mul_rpow (by positivity) dist_nonneg).le
  have hExt := hExtHalf (T x) hxT (T y) hyT hDistT_lt
  set dL : SpatialJet Cartesian F k := extHalfJetVal J k (T x) - extHalfJetVal J k (T y)
  rw [← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc
    ‖compContinuousLinearMapCLM k T dL‖
      ≤ ‖compContinuousLinearMapCLM (F := F) k T‖ * ‖dL‖ :=
          (compContinuousLinearMapCLM (F := F) k T).le_opNorm dL
    _ ≤ ‖T‖ ^ k * ‖dL‖ :=
          mul_le_mul_of_nonneg_right (norm_compContinuousLinearMapCLM_le k T) (norm_nonneg dL)
    _ ≤ c ^ k * (η * dist (T x) (T y) ^ β) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_scaleZCLM_le _) k)
            hExt (norm_nonneg dL) (pow_nonneg (by positivity) k)
    _ ≤ c ^ k * (η * (c ^ β * dist x y ^ β)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPowT hη)
            (pow_nonneg (by positivity) k)
    _ = c ^ ((k : ℝ) + β) * η * dist x y ^ β := by
          rw [Real.rpow_add (by positivity : 0 < c), Real.rpow_natCast]; ring

open Classical in
private lemma hestenesJetVal_littleHolder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {R₀ r₀ β : ℝ} (hR₀ : 0 < R₀) (hr₀ : 0 < r₀) (hr₀R₀ : r₀ < R₀) (hβ₀ : 0 < β)
    {f : Cartesian → F} (J : ClosedPatchJets (halfSpace ∩ ball (0 : Cartesian) R₀) f k)
    (hfSupp : ∀ x ∈ halfSpace, r₀ ≤ ‖x‖ → f x = 0)
    (hLittle : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ closure (halfSpace ∩ ball (0 : Cartesian) R₀),
        ∀ y ∈ closure (halfSpace ∩ ball (0 : Cartesian) R₀),
          dist x y < δ → ‖J.jet k x - J.jet k y‖ ≤ ε * dist x y ^ β) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : Cartesian, dist x y < δ →
        ‖hestenesJetVal k J k x - hestenesJetVal k J k y‖ ≤ ε * dist x y ^ β := by
  let cNode (j : Fin (k + 1)) : ℝ := max 1 |hestenesNode k j|
  let H_neg_fac : ℝ := ∑ j : Fin (k + 1), |hestenesCoeff k j| * (cNode j) ^ ((k : ℝ) + β)
  have hH_neg_nn : 0 ≤ H_neg_fac :=
    Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)
  let cMax : ℝ := (k : ℝ) + 1
  have hcMax_ge1 : 1 ≤ cMax := by dsimp only [cMax]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hcMax_pos : 0 < cMax := lt_of_lt_of_le zero_lt_one hcMax_ge1
  have hcNode_le : ∀ j : Fin (k + 1), cNode j ≤ cMax := by
    intro j
    dsimp only [cNode, cMax, hestenesNode]
    rw [abs_neg, abs_of_nonneg (by positivity)]
    refine max_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) ?_
    have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.mp j.isLt
    have hjR : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hj
    linarith
  have hJet_neg_eq : ∀ {x : Cartesian}, x 2 ≤ 0 →
      hestenesJetVal k J k x = ∑ j : Fin (k + 1), hestenesCoeff k j •
        compContinuousLinearMapCLM k (scaleZCLM (hestenesNode k j))
          (extHalfJetVal J k (scaleZCLM (hestenesNode k j) x)) := by
    intro x hx2
    by_cases hx0 : 0 ≤ x 2
    · have h0 : x 2 = 0 := le_antisymm hx2 hx0
      simp only [hestenesJetVal, hx0, ↓reduceIte, compContinuousLinearMapCLM_apply]
      simp_rw [scaleZCLM_on_plane _ h0]
      exact (sum_hestenesCoeff_comp_scaleZCLM le_rfl (extHalfJetVal J k x)).symm
    · simp only [hestenesJetVal, hx0, ↓reduceIte]
  intro ε hε
  let η : ℝ := ε / (1 + H_neg_fac)
  have hDen_ge1 : 1 ≤ 1 + H_neg_fac := le_add_of_le_of_nonneg le_rfl hH_neg_nn
  have hDen_pos : 0 < 1 + H_neg_fac := lt_of_lt_of_le zero_lt_one hDen_ge1
  have hη_pos : 0 < η := div_pos hε hDen_pos
  have hη_mul : (1 + H_neg_fac) * η = ε := by dsimp only [η]; field_simp [hDen_pos.ne']
  obtain ⟨δ_pos, hδ_pos, hExtHalf⟩ :=
    hestenes_extHalf_littleHolder hR₀ hr₀ hr₀R₀ J hfSupp hLittle η hη_pos
  let δ : ℝ := δ_pos / cMax
  have hδ_pos' : 0 < δ := div_pos hδ_pos hcMax_pos
  have hδ_mul : cMax * δ = δ_pos := by dsimp only [δ]; field_simp [hcMax_pos.ne']
  have hδ_le : δ ≤ δ_pos := by nlinarith
  have hJet_little_neg : ∀ x : Cartesian, x 2 ≤ 0 → ∀ y : Cartesian, y 2 ≤ 0 →
      dist x y < δ →
      ‖hestenesJetVal k J k x - hestenesJetVal k J k y‖ ≤ (H_neg_fac * η) * dist x y ^ β := by
    intro x hx y hy hDist
    rw [hJet_neg_eq hx, hJet_neg_eq hy, ← Finset.sum_sub_distrib]
    calc
      ‖∑ j : Fin (k + 1), (hestenesCoeff k j •
          compContinuousLinearMapCLM k (scaleZCLM (hestenesNode k j))
            (extHalfJetVal J k (scaleZCLM (hestenesNode k j) x)) -
          hestenesCoeff k j •
          compContinuousLinearMapCLM k (scaleZCLM (hestenesNode k j))
            (extHalfJetVal J k (scaleZCLM (hestenesNode k j) y)))‖
        ≤ ∑ j : Fin (k + 1), ‖hestenesCoeff k j •
            compContinuousLinearMapCLM k (scaleZCLM (hestenesNode k j))
              (extHalfJetVal J k (scaleZCLM (hestenesNode k j) x)) -
            hestenesCoeff k j •
            compContinuousLinearMapCLM k (scaleZCLM (hestenesNode k j))
              (extHalfJetVal J k (scaleZCLM (hestenesNode k j) y))‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin (k + 1), |hestenesCoeff k j| * ((cNode j) ^ ((k : ℝ) + β) * η * dist x y ^ β) :=
          Finset.sum_le_sum fun j _ => by
            have hDistJ : cNode j * dist x y < δ_pos := by
              calc
                cNode j * dist x y ≤ cMax * dist x y :=
                  mul_le_mul_of_nonneg_right (hcNode_le j) dist_nonneg
                _ < cMax * δ := mul_lt_mul_of_pos_left hDist hcMax_pos
                _ = δ_pos := hδ_mul
            exact hestenesJetVal_neg_term_littleHolder hβ₀ hη_pos.le J hExtHalf j hx hy hDistJ
      _ = (H_neg_fac * η) * dist x y ^ β := by
          dsimp only [H_neg_fac]; rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
  refine ⟨δ, hδ_pos', ?_⟩
  intro x y hDist
  by_cases hx : 0 ≤ x 2 <;> by_cases hy : 0 ≤ y 2
  · simp only [hestenesJetVal, hx, hy, ↓reduceIte]
    have hη_le : η ≤ ε := by nlinarith [hη_mul, hH_neg_nn, hη_pos]
    exact (hExtHalf x hx y hy (lt_of_lt_of_le hDist hδ_le)).trans
      (mul_le_mul_of_nonneg_right hη_le (Real.rpow_nonneg dist_nonneg _))
  · have hy_neg : y 2 < 0 := not_le.mp hy
    obtain ⟨z, hz0, hxz, hzy⟩ := exists_plane_split hx hy_neg
    have h1 : ‖hestenesJetVal k J k x - hestenesJetVal k J k z‖ ≤ η * dist x y ^ β := by
      simp only [hestenesJetVal, hx, hz0.ge, ↓reduceIte]
      exact (hExtHalf x hx z hz0.ge (lt_of_le_of_lt hxz (lt_of_lt_of_le hDist hδ_le))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hxz hβ₀.le) hη_pos.le)
    have h2 : ‖hestenesJetVal k J k z - hestenesJetVal k J k y‖ ≤ (H_neg_fac * η) * dist x y ^ β :=
      (hJet_little_neg z hz0.le y hy_neg.le (lt_of_le_of_lt hzy hDist)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hzy hβ₀.le)
          (mul_nonneg hH_neg_nn hη_pos.le))
    calc
      ‖hestenesJetVal k J k x - hestenesJetVal k J k y‖
        ≤ ‖hestenesJetVal k J k x - hestenesJetVal k J k z‖ +
            ‖hestenesJetVal k J k z - hestenesJetVal k J k y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ η * dist x y ^ β + (H_neg_fac * η) * dist x y ^ β := add_le_add h1 h2
      _ = ((1 + H_neg_fac) * η) * dist x y ^ β := by ring
      _ = ε * dist x y ^ β := by rw [hη_mul]
  · have hx_neg : x 2 < 0 := not_le.mp hx
    obtain ⟨z, hz0, hyz, hzx⟩ := exists_plane_split hy hx_neg
    have hxz : dist x z ≤ dist x y := by rw [dist_comm x z, dist_comm x y]; exact hzx
    have hzy : dist z y ≤ dist x y := by rw [dist_comm z y, dist_comm x y]; exact hyz
    have h1 : ‖hestenesJetVal k J k x - hestenesJetVal k J k z‖ ≤ (H_neg_fac * η) * dist x y ^ β :=
      (hJet_little_neg x hx_neg.le z hz0.le (lt_of_le_of_lt hxz hDist)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hxz hβ₀.le)
          (mul_nonneg hH_neg_nn hη_pos.le))
    have h2 : ‖hestenesJetVal k J k z - hestenesJetVal k J k y‖ ≤ η * dist x y ^ β := by
      simp only [hestenesJetVal, hz0.ge, hy, ↓reduceIte]
      exact (hExtHalf z hz0.ge y hy (lt_of_le_of_lt hzy (lt_of_lt_of_le hDist hδ_le))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hzy hβ₀.le) hη_pos.le)
    calc
      ‖hestenesJetVal k J k x - hestenesJetVal k J k y‖
        ≤ ‖hestenesJetVal k J k x - hestenesJetVal k J k z‖ +
            ‖hestenesJetVal k J k z - hestenesJetVal k J k y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (H_neg_fac * η) * dist x y ^ β + η * dist x y ^ β := add_le_add h1 h2
      _ = ((1 + H_neg_fac) * η) * dist x y ^ β := by ring
      _ = ε * dist x y ^ β := by rw [hη_mul]
  · have hH_le : H_neg_fac * η ≤ ε := by nlinarith [hη_mul, hη_pos]
    exact (hJet_little_neg x (not_le.mp hx).le y (not_le.mp hy).le hDist).trans
      (mul_le_mul_of_nonneg_right hH_le (Real.rpow_nonneg dist_nonneg _))

open Classical in
/-- Uniform order-`k` Hestenes extension: there exists `C_ext ≥ 0` depending only on
`k`, `β`, `R₀`, and `r₀` (`r₀ < R₀`) such that for every `f`, closed patch jets `J`, and
`HolderBudget` bound `B` with `f` vanishing on `halfSpace` outside `ball 0 r₀`,
`hestenesPatchExtend k J` is globally `ContDiff ℝ k` on `ℝ³`, compactly supported in
`closedBall 0 r₀`, agrees with `f` on `halfSpace`, and satisfies
`HolderData (ball 0 R₁) (hestenesPatchExtend k J) k β (C_ext * B)` for every `R₁ > 0`. -/
theorem hestenesPatchExtend_contDiff_holder_uniform {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (k : ℕ) {R₀ r₀ β : ℝ} (hR₀ : 0 < R₀) (hr₀ : 0 < r₀) (hr₀R₀ : r₀ < R₀)
    (hβ₀ : 0 < β) (_hβ₁ : β < 1) :
    ∃ C_ext : ℝ, 0 ≤ C_ext ∧
      ∀ {f : Cartesian → F}
        (J : ClosedPatchJets (halfSpace ∩ ball (0 : Cartesian) R₀) f k)
        {B : ℝ},
        HolderBudget J β B →
        (∀ x ∈ halfSpace, r₀ ≤ ‖x‖ → f x = 0) →
        ContDiff ℝ k (hestenesPatchExtend k J) ∧
        HasCompactSupport (hestenesPatchExtend k J) ∧
        tsupport (hestenesPatchExtend k J) ⊆ closedBall (0 : Cartesian) r₀ ∧
        (∀ x ∈ halfSpace, hestenesPatchExtend k J x = f x) ∧
        ∀ R₁ > 0, HolderData (ball (0 : Cartesian) R₁) (hestenesPatchExtend k J) k β (C_ext * B) := by
  classical
  let cNode (j : Fin (k + 1)) : ℝ := max 1 |hestenesNode k j|
  let K_sup : ℝ := 1 + ∑ j : Fin (k + 1), |hestenesCoeff k j| * (cNode j) ^ k
  let H_half_fac : ℝ := 1 + 2 / (R₀ - r₀) ^ β
  let H_neg_fac : ℝ := ∑ j : Fin (k + 1), |hestenesCoeff k j| * (cNode j) ^ ((k : ℝ) + β)
  let C_ext_final : ℝ := K_sup + (1 + H_neg_fac) * H_half_fac
  have hH_neg_nn : 0 ≤ H_neg_fac :=
    Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)
  refine ⟨C_ext_final, by positivity, ?_⟩
  intro f J B hJ hfSupp
  obtain ⟨M, H, hBound, hSum⟩ := hJ
  have hJetZero := hestenes_jet_eq_zero_of_ball hR₀ hr₀ hr₀R₀ J hfSupp
  have hExt_halfSpace : ∀ x ∈ halfSpace, hestenesPatchExtend k J x = f x := by
    intro x hx
    dsimp only [hestenesPatchExtend]
    rw [hestenesExtend_eq_of_mem k _ hx.le]
    by_cases hlt : ‖x‖ < R₀
    · have hxU : x ∈ halfSpace ∩ ball (0 : Cartesian) R₀ := ⟨hx, mem_ball_zero_iff.mpr hlt⟩
      simp only [subset_closure hxU, ↓reduceIte, J.value_eq hxU]
    · have hr₀_le : r₀ ≤ ‖x‖ := hr₀R₀.le.trans (not_lt.mp hlt)
      rw [hfSupp x hx hr₀_le]
      split_ifs with hxC
      · change J.jet 0 x Fin.elim0 = 0
        rw [hJetZero 0 (Nat.zero_le _) x hxC hr₀_le]
        rfl
      · rfl
  have hExt_zero_of_ball : ∀ x : Cartesian, r₀ ≤ ‖x‖ → hestenesPatchExtend k J x = 0 := by
    intro x hx
    refine hestenesExtend_eq_zero_of_ball k (fun y _ hyNorm => ?_) x hx
    split_ifs with hyC
    · change J.jet 0 y Fin.elim0 = 0
      rw [hJetZero 0 (Nat.zero_le _) y hyC hyNorm]
      rfl
    · rfl
  have hSupp_ball : HasCompactSupport (hestenesPatchExtend k J) ∧
      tsupport (hestenesPatchExtend k J) ⊆ closedBall (0 : Cartesian) r₀ := by
    have hSub : tsupport (hestenesPatchExtend k J) ⊆ closedBall (0 : Cartesian) r₀ := by
      refine closure_minimal (fun x hx => ?_) isClosed_closedBall
      rw [mem_closedBall_zero_iff]
      by_contra hGt
      exact hx (hExt_zero_of_ball x (le_of_lt (not_le.mp hGt)))
    exact ⟨(isCompact_closedBall (0 : Cartesian) r₀).of_isClosed_subset
      (isClosed_tsupport _) hSub, hSub⟩
  have hIter_eq := hestenes_iteratedFDeriv_eq hR₀ hr₀ hr₀R₀ J hfSupp
  have hContDiff : ContDiff ℝ k (hestenesPatchExtend k J) := by
    change ContDiff ℝ ((k : ℕ∞) : WithTop ℕ∞) (hestenesPatchExtend k J)
    rw [contDiff_iff_continuous_differentiable]
    constructor
    · intro m hm
      have hmNat : m ≤ k := by exact_mod_cast hm
      rw [hIter_eq m hmNat]
      exact hestenesJetVal_continuous hR₀ hr₀ hr₀R₀ J hfSupp m hmNat
    · intro m hm
      have hmLt : m < k := by exact_mod_cast hm
      rw [hIter_eq m hmLt.le]
      intro x
      exact (hestenesJetVal_hasFDerivAt hR₀ hr₀ hr₀R₀ J hfSupp m hmLt x).differentiableAt
  let H_half : ℝ := H + (2 / (R₀ - r₀) ^ β) * M k
  refine ⟨hContDiff, hSupp_ball.1, hSupp_ball.2, hExt_halfSpace, ?_⟩
  intro R₁ _
  let J_ext : ClosedPatchJets (ball (0 : Cartesian) R₁) (hestenesPatchExtend k J) k :=
    { isOpen := isOpen_ball
      contDiffOn := hContDiff.contDiffOn
      jet := hestenesJetVal k J
      agree := fun m hm x hx => by
        rw [iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn
          (hContDiff.contDiffAt.of_le (by exact_mod_cast hm)) hx,
          hIter_eq m hm]
      continuous := fun m hm => (hestenesJetVal_continuous hR₀ hr₀ hr₀R₀ J hfSupp m hm).continuousOn }
  refine ⟨J_ext, fun m => K_sup * M m, (1 + H_neg_fac) * H_half, ?_, ?_⟩
  · refine ⟨fun m hm => mul_nonneg (by positivity) (hBound.M_nonneg m hm),
      mul_nonneg (by positivity) (add_nonneg hBound.H_nonneg (mul_nonneg (by positivity) (hBound.M_nonneg k le_rfl))),
      fun m hm x _ => hestenesJetVal_norm_le J hBound m hm x,
      fun x _ y _ _ => hestenesJetVal_holder hR₀ hr₀ hr₀R₀ hβ₀ J hBound hfSupp x y⟩
  · have hMk_le : M k ≤ ∑ i ∈ Finset.range (k + 1), M i :=
      Finset.single_le_sum (fun i hi => hBound.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
        (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hSumM_le : ∑ i ∈ Finset.range (k + 1), M i ≤ B :=
      le_trans (le_add_of_nonneg_right hBound.H_nonneg) hSum
    have hH_half_le : H_half ≤ H_half_fac * B := by
      dsimp only [H_half, H_half_fac]
      have hM_B : M k ≤ B := hMk_le.trans hSumM_le
      have hH_B : H ≤ B := le_trans (le_add_of_nonneg_left (Finset.sum_nonneg fun i hi =>
        hBound.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))) hSum
      nlinarith [show (0 : ℝ) ≤ 2 / (R₀ - r₀) ^ β by positivity]
    calc
      (∑ i ∈ Finset.range (k + 1), K_sup * M i) + (1 + H_neg_fac) * H_half
        = K_sup * (∑ i ∈ Finset.range (k + 1), M i) + (1 + H_neg_fac) * H_half := by
          rw [← Finset.mul_sum]
      _ ≤ K_sup * B + (1 + H_neg_fac) * (H_half_fac * B) :=
          add_le_add (mul_le_mul_of_nonneg_left hSumM_le (by positivity))
            (mul_le_mul_of_nonneg_left hH_half_le (by positivity))
      _ = C_ext_final * B := by dsimp only [C_ext_final]; ring

/-- The same supported Hestenes extension preserves the full little Hölder class. -/
theorem hestenesPatchExtend_littleData {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {R₀ r₀ R₁ β B : ℝ} (hR₀ : 0 < R₀) (hr₀ : 0 < r₀) (hr₀R₀ : r₀ < R₀)
    (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {f : Cartesian → F} (J : ClosedPatchJets (halfSpace ∩ ball (0 : Cartesian) R₀) f k)
    (hJ : HolderBudget J β B) (hLittle : LittleTop J β)
    (hfSupp : ∀ x ∈ halfSpace, r₀ ≤ ‖x‖ → f x = 0) :
    LittleData (ball (0 : Cartesian) R₁) (hestenesPatchExtend k J) k β := by
  obtain ⟨_, _, hExt⟩ := hestenesPatchExtend_contDiff_holder_uniform (F := F)
    k hR₀ hr₀ hr₀R₀ hβ₀ hβ₁
  have hContDiff := (hExt J hJ hfSupp).1
  have hIter_eq := hestenes_iteratedFDeriv_eq hR₀ hr₀ hr₀R₀ J hfSupp
  let J_ext : ClosedPatchJets (ball (0 : Cartesian) R₁) (hestenesPatchExtend k J) k :=
    { isOpen := isOpen_ball
      contDiffOn := hContDiff.contDiffOn
      jet := hestenesJetVal k J
      agree := fun m hm x hx => by
        rw [iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn
          (hContDiff.contDiffAt.of_le (by exact_mod_cast hm)) hx,
          hIter_eq m hm]
      continuous := fun m hm => (hestenesJetVal_continuous hR₀ hr₀ hr₀R₀ J hfSupp m hm).continuousOn }
  refine ⟨J_ext, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hClose⟩ := hestenesJetVal_littleHolder hR₀ hr₀ hr₀R₀ hβ₀ J hfSupp hLittle ε hε
  exact ⟨δ, hδ, fun x _ y _ hNear => hClose x y hNear⟩

open Classical in
/-- Order-`k` Hestenes extension `hestenesPatchExtend k J` is `ContDiff ℝ k` globally on `ℝ³`
and satisfies a uniform `HolderData (ball 0 R₁)` bound for every `R₁ > 0` whenever `f`
vanishes outside `closedBall 0 r₀` (`r₀ < R₀`). -/
theorem hestenesPatchExtend_contDiff_holder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {R₀ r₀ β B : ℝ} (hR₀ : 0 < R₀) (hr₀ : 0 < r₀) (hr₀R₀ : r₀ < R₀)
    (hβ₀ : 0 < β) (hβ₁ : β < 1) {f : Cartesian → F}
    (J : ClosedPatchJets (halfSpace ∩ ball (0 : Cartesian) R₀) f k)
    (hJ : HolderBudget J β B)
    (hfSupp : ∀ x ∈ halfSpace, r₀ ≤ ‖x‖ → f x = 0) :
    ∃ C_ext : ℝ, 0 ≤ C_ext ∧
      ContDiff ℝ k (hestenesPatchExtend k J) ∧
      HasCompactSupport (hestenesPatchExtend k J) ∧
      tsupport (hestenesPatchExtend k J) ⊆ closedBall (0 : Cartesian) r₀ ∧
      (∀ x ∈ halfSpace, hestenesPatchExtend k J x = f x) ∧
      ∀ R₁ > 0, HolderData (ball (0 : Cartesian) R₁) (hestenesPatchExtend k J) k β (C_ext * B) := by
  obtain ⟨C_ext, hC_ext, hExt⟩ :=
    hestenesPatchExtend_contDiff_holder_uniform (F := F) k hR₀ hr₀ hr₀R₀ hβ₀ hβ₁
  exact ⟨C_ext, hC_ext, hExt J hJ hfSupp⟩

/-! ## Section 3: Smooth bump mollification on finite-dimensional spaces -/

section BumpMollification

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [HasContDiffBump E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Standard smooth nonnegative bump kernel supported in `closedBall 0 r` with unit integral. -/
def bumpKernel (r : ℝ) (hr : 0 < r) : E → ℝ :=
  (⟨r / 2, r, half_pos hr, by linarith⟩ : ContDiffBump (0 : E)).normed volume

lemma bumpKernel_contDiff (r : ℝ) (hr : 0 < r) :
    ContDiff ℝ (⊤ : ℕ∞) (bumpKernel (E := E) r hr) :=
  ContDiffBump.contDiff_normed _

lemma bumpKernel_continuous (r : ℝ) (hr : 0 < r) :
    Continuous (bumpKernel (E := E) r hr) :=
  (bumpKernel_contDiff r hr).continuous

lemma bumpKernel_hasCompactSupport (r : ℝ) (hr : 0 < r) :
    HasCompactSupport (bumpKernel (E := E) r hr) :=
  ContDiffBump.hasCompactSupport_normed _

lemma bumpKernel_nonneg (r : ℝ) (hr : 0 < r) (x : E) :
    0 ≤ bumpKernel (E := E) r hr x :=
  ContDiffBump.nonneg_normed _ x

lemma bumpKernel_integral (r : ℝ) (hr : 0 < r) :
    ∫ x : E, bumpKernel (E := E) r hr x = 1 :=
  ContDiffBump.integral_normed _

lemma bumpKernel_tsupport (r : ℝ) (hr : 0 < r) :
    tsupport (bumpKernel (E := E) r hr) = closedBall (0 : E) r :=
  ContDiffBump.tsupport_normed_eq _

lemma bumpKernel_eq_zero_of_lt {r : ℝ} (hr : 0 < r) {x : E} (hx : r < ‖x‖) :
    bumpKernel (E := E) r hr x = 0 := by
  have hNot : x ∉ tsupport (bumpKernel (E := E) r hr) := by
    rw [bumpKernel_tsupport, mem_closedBall_zero_iff]
    exact not_le.mpr hx
  exact image_eq_zero_of_notMem_tsupport hNot

lemma mollify_bump_eq_translate_integral {r : ℝ} (hr : 0 < r) {f : E → F} :
    ∀ x : E, mollify volume (bumpKernel (E := E) r hr) f x =
      ∫ t : E, bumpKernel (E := E) r hr t • f (x - t) := by
  intro x
  dsimp only [mollify]
  have hEq := (integral_sub_left_eq_self (fun y : E => bumpKernel (E := E) r hr (x - y) • f y) volume x)
  simpa only [sub_sub_cancel] using hEq.symm

lemma mollify_bump_norm_le {r B : ℝ} (hr : 0 < r) (_hB : 0 ≤ B) {f : E → F}
    (hf : LocallyIntegrable f volume) (hfBd : ∀ x : E, ‖f x‖ ≤ B) (x : E) :
    ‖mollify volume (bumpKernel (E := E) r hr) f x‖ ≤ B := by
  rw [mollify_bump_eq_translate_integral hr]
  have hIntK : Integrable (bumpKernel (E := E) r hr) volume :=
    ((bumpKernel_contDiff r hr).continuous).integrable_of_hasCompactSupport
      (bumpKernel_hasCompactSupport r hr)
  have hInt : Integrable (fun t : E => bumpKernel (E := E) r hr t • f (x - t)) volume := by
    have hMeas : AEStronglyMeasurable (fun t : E => bumpKernel (E := E) r hr t • f (x - t)) volume := by
      refine (bumpKernel_contDiff r hr).continuous.aestronglyMeasurable.smul ?_
      exact hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        ((volume : Measure E).measurePreserving_sub_left x).quasiMeasurePreserving
    refine (hIntK.mul_const B).mono' hMeas (Eventually.of_forall fun t => ?_)
    rw [norm_smul, Real.norm_of_nonneg (bumpKernel_nonneg r hr t)]
    exact mul_le_mul_of_nonneg_left (hfBd _) (bumpKernel_nonneg r hr t)
  calc
    ‖∫ t : E, bumpKernel (E := E) r hr t • f (x - t)‖
      ≤ ∫ t : E, ‖bumpKernel (E := E) r hr t • f (x - t)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : E, bumpKernel (E := E) r hr t * B := by
      refine integral_mono hInt.norm (hIntK.mul_const B) fun t => ?_
      rw [norm_smul, Real.norm_of_nonneg (bumpKernel_nonneg r hr t)]
      exact mul_le_mul_of_nonneg_left (hfBd _) (bumpKernel_nonneg r hr t)
    _ = B := by rw [integral_mul_const, bumpKernel_integral, one_mul]

lemma hasFDerivAt_mollify_bump [CompleteSpace F] {r : ℝ} (hr : 0 < r)
    {g : E → F} {Dg : E → E →L[ℝ] F}
    (hg : LocallyIntegrable g volume)
    (hDg_fderiv : ∀ z : E, HasFDerivAt g (Dg z) z)
    (hDg_cont : Continuous Dg) (x₀ : E) :
    HasFDerivAt (mollify volume (bumpKernel (E := E) r hr) g)
      (mollify volume (bumpKernel (E := E) r hr) Dg x₀) x₀ := by
  have hEq : mollify volume (bumpKernel (E := E) r hr) g =
      fun x => ∫ t : E, bumpKernel (E := E) r hr t • g (x - t) := by
    funext x; exact mollify_bump_eq_translate_integral hr x
  rw [hEq, mollify_bump_eq_translate_integral hr]
  let Ff : E → E → F := fun x t => bumpKernel (E := E) r hr t • g (x - t)
  let F' : E → E → E →L[ℝ] F := fun x t => bumpKernel (E := E) r hr t • Dg (x - t)
  have hK_cont : Continuous (bumpKernel (E := E) r hr) := (bumpKernel_contDiff r hr).continuous
  have hK_int : Integrable (bumpKernel (E := E) r hr) volume :=
    hK_cont.integrable_of_hasCompactSupport (bumpKernel_hasCompactSupport r hr)
  obtain ⟨M, hM_pos, hM_bd⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ ball x₀ 1, ∀ t ∈ closedBall (0 : E) r,
      ‖Dg (x - t)‖ ≤ M := by
    have hComp : IsCompact (closedBall x₀ 1 ×ˢ closedBall (0 : E) r) :=
      (isCompact_closedBall x₀ 1).prod (isCompact_closedBall (0 : E) r)
    have hContProd : Continuous (fun p : E × E => ‖Dg (p.1 - p.2)‖) :=
      (hDg_cont.comp (continuous_fst.sub continuous_snd)).norm
    obtain ⟨p, _, hpMax⟩ := hComp.exists_isMaxOn
      ⟨(x₀, 0), mem_closedBall_self zero_le_one, mem_closedBall_self hr.le⟩ hContProd.continuousOn
    refine ⟨‖Dg (p.1 - p.2)‖, norm_nonneg _, fun x hx t ht => ?_⟩
    exact hpMax (show (x, t) ∈ closedBall x₀ 1 ×ˢ closedBall (0 : E) r from ⟨ball_subset_closedBall hx, ht⟩)
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (Ff x) volume := by
    refine Eventually.of_forall fun x => ?_
    refine hK_cont.aestronglyMeasurable.smul ?_
    exact hg.aestronglyMeasurable.comp_quasiMeasurePreserving
      ((volume : Measure E).measurePreserving_sub_left x).quasiMeasurePreserving
  have hF_int : Integrable (Ff x₀) volume := by
    have hBound0 : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ t ∈ closedBall (0 : E) r, ‖g (x₀ - t)‖ ≤ M₀ := by
      have hContG : Continuous (fun t : E => ‖g (x₀ - t)‖) :=
        ((continuous_iff_continuousAt.mpr fun z => (hDg_fderiv z).continuousAt).comp
          (continuous_const.sub continuous_id)).norm
      obtain ⟨t₀, _, ht₀⟩ := (isCompact_closedBall (0 : E) r).exists_isMaxOn
        ⟨0, mem_closedBall_self hr.le⟩ hContG.continuousOn
      exact ⟨‖g (x₀ - t₀)‖, norm_nonneg _, fun t ht => ht₀ ht⟩
    obtain ⟨M₀, _, hM₀⟩ := hBound0
    refine (hK_int.mul_const M₀).mono' (hF_meas.self_of_nhds) (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ closedBall (0 : E) r
    · rw [norm_smul, Real.norm_of_nonneg (bumpKernel_nonneg r hr t)]
      exact mul_le_mul_of_nonneg_left (hM₀ t ht) (bumpKernel_nonneg r hr t)
    · have hKt : bumpKernel (E := E) r hr t = 0 :=
        image_eq_zero_of_notMem_tsupport (by rwa [bumpKernel_tsupport])
      simp [Ff, hKt]
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume :=
    hK_cont.aestronglyMeasurable.smul (hDg_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hBound : ∀ᵐ t ∂volume, ∀ x ∈ ball x₀ 1, ‖F' x t‖ ≤ bumpKernel (E := E) r hr t * M := by
    refine Eventually.of_forall fun t x hx => ?_
    by_cases ht : t ∈ closedBall (0 : E) r
    · rw [norm_smul, Real.norm_of_nonneg (bumpKernel_nonneg r hr t)]
      exact mul_le_mul_of_nonneg_left (hM_bd x hx t ht) (bumpKernel_nonneg r hr t)
    · have hKt : bumpKernel (E := E) r hr t = 0 :=
        image_eq_zero_of_notMem_tsupport (by rwa [bumpKernel_tsupport])
      simp [F', hKt]
  have hDeriv : ∀ᵐ t ∂volume, ∀ x ∈ ball x₀ 1, HasFDerivAt (fun z => Ff z t) (F' x t) x := by
    refine Eventually.of_forall fun t x _ => ?_
    exact ((hDg_fderiv (x - t)).comp x ((hasFDerivAt_id x).sub_const t)).const_smul
      (bumpKernel (E := E) r hr t)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ zero_lt_one)
    hF_meas hF_int hF'_meas hBound (hK_int.mul_const M) hDeriv

lemma iteratedFDeriv_mollify_bump_eq [CompleteSpace F] {k : ℕ} {r : ℝ} (hr : 0 < r)
    {f : E → F} (hf : ContDiff ℝ k f) :
    ∀ m ≤ k, ∀ x : E,
      iteratedFDeriv ℝ m (mollify volume (bumpKernel (E := E) r hr) f) x =
        mollify volume (bumpKernel (E := E) r hr) (iteratedFDeriv ℝ m f) x := by
  intro m hm
  induction m with
  | zero =>
    intro x
    ext v
    have hv : v = Fin.elim0 := Subsingleton.elim v Fin.elim0
    subst hv
    rw [iteratedFDeriv_zero_apply]
    dsimp only [mollify]
    have hInt : Integrable (fun y : E => bumpKernel (E := E) r hr (x - y) • iteratedFDeriv ℝ 0 f y) volume := by
      have hK : HasCompactSupport (fun y : E => bumpKernel (E := E) r hr (x - y)) :=
        (bumpKernel_hasCompactSupport r hr).comp_homeomorph (Homeomorph.subLeft x)
      exact (((bumpKernel_continuous r hr).comp (continuous_const.sub continuous_id)).smul
        ((hf.continuous_iteratedFDeriv (by exact_mod_cast hm)))).integrable_of_hasCompactSupport
          (hK.smul_right)
    rw [ContinuousMultilinearMap.integral_apply hInt Fin.elim0]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [iteratedFDeriv_zero_apply]
  | succ m ih =>
    intro x
    have hm_lt : m < k := hm
    have hm_le : m ≤ k := hm_lt.le
    have hFun : iteratedFDeriv ℝ m (mollify volume (bumpKernel (E := E) r hr) f) =
        mollify volume (bumpKernel (E := E) r hr) (iteratedFDeriv ℝ m f) := by
      funext z; exact ih hm_le z
    let curryL := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F
    have hDiff_iter : ∀ z : E, HasFDerivAt (iteratedFDeriv ℝ m f)
        (curryL (iteratedFDeriv ℝ (m + 1) f z)) z := by
      intro z
      have hD := (hf.differentiable_iteratedFDeriv (by exact_mod_cast hm_lt) z).hasFDerivAt
      have hS := congrFun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := f) (n := m)) z
      simp only [Function.comp_apply] at hS
      have hApply := congrArg curryL hS
      rw [curryL.apply_symm_apply] at hApply
      rw [hApply]
      exact hD
    have hDg_cont : Continuous (fun z : E => curryL (iteratedFDeriv ℝ (m + 1) f z)) :=
      curryL.continuous.comp (hf.continuous_iteratedFDeriv (by exact_mod_cast hm))
    have hLocalInt : LocallyIntegrable (iteratedFDeriv ℝ m f) volume :=
      (hf.continuous_iteratedFDeriv (by exact_mod_cast hm_le)).locallyIntegrable
    have hHasFD := hasFDerivAt_mollify_bump hr hLocalInt hDiff_iter hDg_cont x
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hFun]
    ext v
    let ev : (E [×m]→L[ℝ] F) →L[ℝ] F :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E) F (Fin.tail v)
    have hLine : HasDerivAt (fun t : ℝ => mollify volume (bumpKernel (E := E) r hr) (iteratedFDeriv ℝ m f)
        (x + t • v 0) (Fin.tail v))
        ((fderiv ℝ (mollify volume (bumpKernel (E := E) r hr) (iteratedFDeriv ℝ m f)) x) (v 0) (Fin.tail v)) 0 := by
      have hLineX : HasDerivAt (fun t : ℝ => x + t • v 0) (v 0) (0 : ℝ) := by
        simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (v 0)).const_add x
      have hFD_at0 : HasFDerivAt (mollify volume (bumpKernel (E := E) r hr) (iteratedFDeriv ℝ m f))
          (fderiv ℝ (mollify volume (bumpKernel (E := E) r hr) (iteratedFDeriv ℝ m f)) x) (x + (0 : ℝ) • v 0) := by
        simpa only [zero_smul, add_zero] using hHasFD.differentiableAt.hasFDerivAt
      have hComp := hFD_at0.comp_hasDerivAt (0 : ℝ) hLineX
      simpa only [Function.comp_def, zero_smul, add_zero, ev, ContinuousMultilinearMap.apply_apply] using
        ev.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hComp
    have hK_cont : Continuous (bumpKernel (E := E) r hr) := bumpKernel_continuous r hr
    have hK_int : Integrable (bumpKernel (E := E) r hr) volume :=
      hK_cont.integrable_of_hasCompactSupport (bumpKernel_hasCompactSupport r hr)
    have hK_zero_out : ∀ {y : E}, r < ‖y‖ → bumpKernel (E := E) r hr y = 0 := by
      intro y hy
      apply image_eq_zero_of_notMem_tsupport
      rw [bumpKernel_tsupport, mem_closedBall_zero_iff]
      exact not_le.mpr hy
    have hM_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ ball (0 : ℝ) 1, ∀ y ∈ closedBall (0 : E) r,
        ‖iteratedFDeriv ℝ (m + 1) f (x + t • v 0 - y) v‖ ≤ M := by
      have hContN : Continuous (fun z : E => ‖iteratedFDeriv ℝ (m + 1) f z‖) :=
        (hf.continuous_iteratedFDeriv (by exact_mod_cast hm)).norm
      obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedBall x (‖v 0‖ + r)).exists_isMaxOn
        ⟨x, mem_closedBall_self (by positivity)⟩ hContN.continuousOn
      refine ⟨‖iteratedFDeriv ℝ (m + 1) f z₀‖ * ∏ i : Fin (m + 1), ‖v i‖,
        by positivity, fun t ht y hy => ?_⟩
      have hz_mem : x + t • v 0 - y ∈ closedBall x (‖v 0‖ + r) := by
        rw [mem_closedBall, dist_eq_norm, add_sub_assoc, add_sub_cancel_left]
        calc
          ‖t • v 0 - y‖ ≤ ‖t • v 0‖ + ‖y‖ := norm_sub_le _ _
          _ = ‖t‖ * ‖v 0‖ + ‖y‖ := by rw [norm_smul]
          _ ≤ 1 * ‖v 0‖ + r := add_le_add
              (mul_le_mul_of_nonneg_right (by simpa [mem_ball_zero_iff] using (mem_ball_zero_iff.mp ht).le) (norm_nonneg _))
              (mem_closedBall_zero_iff.mp hy)
          _ = ‖v 0‖ + r := by rw [one_mul]
      exact ((iteratedFDeriv ℝ (m + 1) f (x + t • v 0 - y)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hz₀ hz_mem) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    obtain ⟨M, _, hM⟩ := hM_bound
    have hM0_bound : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ y ∈ closedBall (0 : E) r,
        ‖iteratedFDeriv ℝ m f (x - y) (Fin.tail v)‖ ≤ M₀ := by
      have hContN : Continuous (fun y : E => ‖iteratedFDeriv ℝ m f (x - y)‖) :=
        ((hf.continuous_iteratedFDeriv (by exact_mod_cast hm_le)).comp
          (continuous_const.sub continuous_id)).norm
      obtain ⟨y₀, _, hy₀⟩ := (isCompact_closedBall (0 : E) r).exists_isMaxOn
        ⟨0, mem_closedBall_self hr.le⟩ hContN.continuousOn
      refine ⟨‖iteratedFDeriv ℝ m f (x - y₀)‖ * ∏ i : Fin m, ‖Fin.tail v i‖,
        by positivity, fun y hy => ?_⟩
      exact ((iteratedFDeriv ℝ m f (x - y)).le_opNorm (Fin.tail v)).trans
        (mul_le_mul_of_nonneg_right (hy₀ hy) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    obtain ⟨M₀, _, hM₀⟩ := hM0_bound
    let Ff : ℝ → E → F := fun t y => bumpKernel (E := E) r hr y • iteratedFDeriv ℝ m f (x + t • v 0 - y) (Fin.tail v)
    let F' : ℝ → E → F := fun t y => bumpKernel (E := E) r hr y • iteratedFDeriv ℝ (m + 1) f (x + t • v 0 - y) v
    have hFf_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (Ff t) volume := by
      refine Eventually.of_forall fun t => ?_
      exact hK_cont.aestronglyMeasurable.smul (ev.continuous.comp
        ((hf.continuous_iteratedFDeriv (by exact_mod_cast hm_le)).comp
          ((continuous_const.add continuous_const).sub continuous_id))).aestronglyMeasurable
    have hFf_int : Integrable (Ff (0 : ℝ)) volume := by
      refine (hK_int.mul_const M₀).mono' hFf_meas.self_of_nhds (Eventually.of_forall fun y => ?_)
      dsimp only [Ff]
      rw [zero_smul, add_zero]
      by_cases hy : y ∈ closedBall (0 : E) r
      · rw [norm_smul, Real.norm_of_nonneg (bumpKernel_nonneg r hr y)]
        exact mul_le_mul_of_nonneg_left (hM₀ y hy) (bumpKernel_nonneg r hr y)
      · simp [hK_zero_out (not_le.mp (by simpa [mem_closedBall_zero_iff] using hy))]
    have hF'_meas : AEStronglyMeasurable (F' (0 : ℝ)) volume :=
      hK_cont.aestronglyMeasurable.smul ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) => E) F v).continuous.comp
        ((hf.continuous_iteratedFDeriv (by exact_mod_cast hm)).comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable
    have hBound' : ∀ᵐ y ∂volume, ∀ t ∈ ball (0 : ℝ) 1, ‖F' t y‖ ≤ bumpKernel (E := E) r hr y * M := by
      refine Eventually.of_forall fun y t ht => ?_
      dsimp only [F']
      by_cases hy : y ∈ closedBall (0 : E) r
      · rw [norm_smul, Real.norm_of_nonneg (bumpKernel_nonneg r hr y)]
        exact mul_le_mul_of_nonneg_left (hM t ht y hy) (bumpKernel_nonneg r hr y)
      · simp [hK_zero_out (not_le.mp (by simpa [mem_closedBall_zero_iff] using hy))]
    have hDeriv' : ∀ᵐ y ∂volume, ∀ t ∈ ball (0 : ℝ) 1, HasDerivAt (fun τ => Ff τ y) (F' t y) t := by
      refine Eventually.of_forall fun y t _ => ?_
      have hL : HasDerivAt (fun τ : ℝ => x + τ • v 0 - y) (v 0) t := by
        simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (v 0)).const_add x).sub_const y
      have hComp := (hDiff_iter (x + t • v 0 - y)).comp_hasDerivAt t hL
      have hEv := ev.hasFDerivAt.comp_hasDerivAt t hComp
      have hEqDer : ev (curryL (iteratedFDeriv ℝ (m + 1) f (x + t • v 0 - y)) (v 0)) =
          iteratedFDeriv ℝ (m + 1) f (x + t • v 0 - y) v := by
        simp [ev, curryL]
      rw [hEqDer] at hEv
      exact hEv.const_smul (bumpKernel (E := E) r hr y)
    have hIntDeriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      hFf_meas hFf_int hF'_meas hBound' (hK_int.mul_const M) hDeriv').2
    have hFunEq : (fun t : ℝ => mollify volume (bumpKernel (E := E) r hr) (iteratedFDeriv ℝ m f)
        (x + t • v 0) (Fin.tail v)) = fun t : ℝ => ∫ y : E, Ff t y := by
      funext t
      rw [mollify_bump_eq_translate_integral hr]
      have hInt_m : Integrable (fun y : E => bumpKernel (E := E) r hr y •
          iteratedFDeriv ℝ m f (x + t • v 0 - y)) volume := by
        have hContM : Continuous (fun y : E => ‖iteratedFDeriv ℝ m f (x + t • v 0 - y)‖) :=
          ((hf.continuous_iteratedFDeriv (by exact_mod_cast hm_le)).comp (continuous_const.sub continuous_id)).norm
        obtain ⟨y₁, _, hy₁⟩ := (isCompact_closedBall (0 : E) r).exists_isMaxOn
          ⟨0, mem_closedBall_self hr.le⟩ hContM.continuousOn
        refine (hK_int.mul_const ‖iteratedFDeriv ℝ m f (x + t • v 0 - y₁)‖).mono'
          (hK_cont.aestronglyMeasurable.smul
            ((hf.continuous_iteratedFDeriv (by exact_mod_cast hm_le)).comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ closedBall (0 : E) r
        · rw [norm_smul, Real.norm_of_nonneg (bumpKernel_nonneg r hr y)]
          exact mul_le_mul_of_nonneg_left (hy₁ hy) (bumpKernel_nonneg r hr y)
        · simp [hK_zero_out (not_le.mp (by simpa [mem_closedBall_zero_iff] using hy))]
      rw [ContinuousMultilinearMap.integral_apply hInt_m (Fin.tail v)]
      rfl
    rw [hFunEq] at hLine
    have hLHS := HasDerivAt.unique hLine hIntDeriv
    have hRHS_eq : mollify volume (bumpKernel (E := E) r hr) (iteratedFDeriv ℝ (m + 1) f) x v =
        ∫ y : E, F' (0 : ℝ) y := by
      rw [mollify_bump_eq_translate_integral hr]
      have hInt_m1 : Integrable (fun y : E => bumpKernel (E := E) r hr y •
          iteratedFDeriv ℝ (m + 1) f (x - y)) volume := by
        have hContM1 : Continuous (fun y : E => ‖iteratedFDeriv ℝ (m + 1) f (x - y)‖) :=
          ((hf.continuous_iteratedFDeriv (by exact_mod_cast hm)).comp (continuous_const.sub continuous_id)).norm
        obtain ⟨y₁, _, hy₁⟩ := (isCompact_closedBall (0 : E) r).exists_isMaxOn
          ⟨0, mem_closedBall_self hr.le⟩ hContM1.continuousOn
        refine (hK_int.mul_const ‖iteratedFDeriv ℝ (m + 1) f (x - y₁)‖).mono'
          (hK_cont.aestronglyMeasurable.smul
            ((hf.continuous_iteratedFDeriv (by exact_mod_cast hm)).comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ closedBall (0 : E) r
        · rw [norm_smul, Real.norm_of_nonneg (bumpKernel_nonneg r hr y)]
          exact mul_le_mul_of_nonneg_left (hy₁ hy) (bumpKernel_nonneg r hr y)
        · simp [hK_zero_out (not_le.mp (by simpa [mem_closedBall_zero_iff] using hy))]
      rw [ContinuousMultilinearMap.integral_apply hInt_m1 v]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp [F']
    change (fderiv ℝ (mollify volume (bumpKernel (E := E) r hr) (iteratedFDeriv ℝ m f)) x) (v 0) (Fin.tail v) =
      mollify volume (bumpKernel (E := E) r hr) (iteratedFDeriv ℝ (m + 1) f) x v
    rw [hLHS, hRHS_eq]

lemma holderData_mollify_bump [CompleteSpace F] {k : ℕ} {r R β B : ℝ}
    (hr : 0 < r) (hR : 0 < R) (_hβ₀ : 0 < β) {f : E → F}
    (hf : ContDiff ℝ k f)
    (hGlob : HolderData (ball (0 : E) (R + r)) f k β B) :
    HolderData (ball (0 : E) R) (mollify volume (bumpKernel (E := E) r hr) f) k β B := by
  obtain ⟨J, M, H, hBound, hSum⟩ := hGlob
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) (mollify volume (bumpKernel (E := E) r hr) f) :=
    contDiff_mollify volume (bumpKernel_contDiff r hr) (bumpKernel_hasCompactSupport r hr)
      hf.continuous.locallyIntegrable
  have hSmoothK : ContDiff ℝ k (mollify volume (bumpKernel (E := E) r hr) f) :=
    hSmooth.of_le (by simp)
  let J_mol : ClosedPatchJets (ball (0 : E) R) (mollify volume (bumpKernel (E := E) r hr) f) k :=
    { isOpen := isOpen_ball
      contDiffOn := hSmoothK.contDiffOn
      jet := fun m => iteratedFDeriv ℝ m (mollify volume (bumpKernel (E := E) r hr) f)
      agree := fun m hm x hx => (iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn
        (hSmoothK.contDiffAt.of_le (by exact_mod_cast hm)) hx).symm
      continuous := fun m hm => ((hSmoothK.continuous_iteratedFDeriv (by exact_mod_cast hm)).continuousOn) }
  refine ⟨J_mol, M, H, ?_, hSum⟩
  have hK_int : Integrable (bumpKernel (E := E) r hr) volume :=
    (bumpKernel_contDiff r hr).continuous.integrable_of_hasCompactSupport (bumpKernel_hasCompactSupport r hr)
  have hAgreeOn : ∀ m ≤ k, ∀ z ∈ ball (0 : E) (R + r), iteratedFDeriv ℝ m f z = J.jet m z := by
    intro m hm z hz
    rw [J.agree m hm hz]
    exact (iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn
      (hf.contDiffAt.of_le (by exact_mod_cast hm)) hz).symm
  have hAgreeClosed : ∀ m ≤ k, ∀ z ∈ closedBall (0 : E) (R + r), iteratedFDeriv ℝ m f z = J.jet m z := by
    intro m hm z hz
    by_cases hzB : z ∈ ball (0 : E) (R + r)
    · exact hAgreeOn m hm z hzB
    · have hLim : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • z) atTop (𝓝 z) := by
        have h1 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        simpa using h1.smul_const z
      have hEv : ∀ᶠ n : ℕ in atTop, (1 - 1 / ((n : ℝ) + 2)) • z ∈ ball (0 : E) (R + r) := by
        refine Eventually.of_forall fun n => ?_
        have h1n_nn : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
          rw [sub_nonneg, div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg h1n_nn]
        have hlt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
        calc
          (1 - 1 / ((n : ℝ) + 2)) * ‖z‖ ≤ (1 - 1 / ((n : ℝ) + 2)) * (R + r) :=
            mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) h1n_nn
          _ < 1 * (R + r) := mul_lt_mul_of_pos_right hlt1 (by positivity)
          _ = R + r := one_mul _
      have hLHS : Tendsto (fun n : ℕ => iteratedFDeriv ℝ m f ((1 - 1 / ((n : ℝ) + 2)) • z)) atTop
          (𝓝 (iteratedFDeriv ℝ m f z)) :=
        ((hf.continuous_iteratedFDeriv (by exact_mod_cast hm)).tendsto z).comp hLim
      have hRHS : Tendsto (fun n : ℕ => J.jet m ((1 - 1 / ((n : ℝ) + 2)) • z)) atTop (𝓝 (J.jet m z)) := by
        have hJC := (J.continuous m hm z (by rw [closure_ball _ (by positivity)]; exact hz)).tendsto
        refine hJC.comp ?_
        rw [tendsto_nhdsWithin_iff]
        exact ⟨hLim, hEv.mono fun _ hn => subset_closure hn⟩
      exact tendsto_nhds_unique hLHS (hRHS.congr' (hEv.mono fun _ hn => (hAgreeOn m hm _ hn).symm))
  refine ⟨hBound.M_nonneg, hBound.H_nonneg, ?_, ?_⟩
  · intro m hm x hx
    have hxB : ‖x‖ ≤ R := by
      rwa [closure_ball (0 : E) hR.ne', mem_closedBall_zero_iff] at hx
    change ‖iteratedFDeriv ℝ m (mollify volume (bumpKernel (E := E) r hr) f) x‖ ≤ M m
    rw [iteratedFDeriv_mollify_bump_eq hr hf m hm x, mollify_bump_eq_translate_integral hr]
    have hInt : Integrable (fun t : E => bumpKernel (E := E) r hr t • iteratedFDeriv ℝ m f (x - t)) volume := by
      have hCont : Continuous (fun t : E => bumpKernel (E := E) r hr t • iteratedFDeriv ℝ m f (x - t)) :=
        ((bumpKernel_contDiff r hr).continuous).smul
          ((hf.continuous_iteratedFDeriv (by exact_mod_cast hm)).comp (continuous_const.sub continuous_id))
      exact hCont.integrable_of_hasCompactSupport (bumpKernel_hasCompactSupport r hr).smul_right
    calc
      ‖∫ t : E, bumpKernel (E := E) r hr t • iteratedFDeriv ℝ m f (x - t)‖
        ≤ ∫ t : E, ‖bumpKernel (E := E) r hr t • iteratedFDeriv ℝ m f (x - t)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t : E, bumpKernel (E := E) r hr t * M m := by
        refine integral_mono hInt.norm (hK_int.mul_const (M m)) fun t => ?_
        by_cases ht : t ∈ closedBall (0 : E) r
        · have hxt : x - t ∈ closedBall (0 : E) (R + r) := by
            rw [mem_closedBall_zero_iff]
            calc ‖x - t‖ ≤ ‖x‖ + ‖t‖ := norm_sub_le _ _
              _ ≤ R + r := add_le_add hxB (mem_closedBall_zero_iff.mp ht)
          have hxtC : x - t ∈ closure (ball (0 : E) (R + r)) := by
            rw [closure_ball _ (by positivity)]; exact hxt
          rw [norm_smul, Real.norm_of_nonneg (bumpKernel_nonneg r hr t), hAgreeClosed m hm (x - t) hxt]
          exact mul_le_mul_of_nonneg_left (hBound.jet_le m hm (x - t) hxtC) (bumpKernel_nonneg r hr t)
        · have hKt : bumpKernel (E := E) r hr t = 0 :=
            image_eq_zero_of_notMem_tsupport (by rwa [bumpKernel_tsupport])
          simp [hKt]
      _ = M m := by rw [integral_mul_const, bumpKernel_integral, one_mul]
  · intro x hx y hy hxy
    have hxB : ‖x‖ ≤ R := by rwa [closure_ball (0 : E) hR.ne', mem_closedBall_zero_iff] at hx
    have hyB : ‖y‖ ≤ R := by rwa [closure_ball (0 : E) hR.ne', mem_closedBall_zero_iff] at hy
    change ‖iteratedFDeriv ℝ k (mollify volume (bumpKernel (E := E) r hr) f) x -
        iteratedFDeriv ℝ k (mollify volume (bumpKernel (E := E) r hr) f) y‖ ≤ H * dist x y ^ β
    rw [iteratedFDeriv_mollify_bump_eq hr hf k le_rfl x, iteratedFDeriv_mollify_bump_eq hr hf k le_rfl y,
      mollify_bump_eq_translate_integral hr, mollify_bump_eq_translate_integral hr]
    have hIntX : Integrable (fun t : E => bumpKernel (E := E) r hr t • iteratedFDeriv ℝ k f (x - t)) volume :=
      (((bumpKernel_contDiff r hr).continuous).smul ((hf.continuous_iteratedFDeriv (by exact_mod_cast le_rfl)).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          (bumpKernel_hasCompactSupport r hr).smul_right
    have hIntY : Integrable (fun t : E => bumpKernel (E := E) r hr t • iteratedFDeriv ℝ k f (y - t)) volume :=
      (((bumpKernel_contDiff r hr).continuous).smul ((hf.continuous_iteratedFDeriv (by exact_mod_cast le_rfl)).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          (bumpKernel_hasCompactSupport r hr).smul_right
    rw [← integral_sub hIntX hIntY]
    calc
      ‖∫ t : E, (bumpKernel (E := E) r hr t • iteratedFDeriv ℝ k f (x - t) -
          bumpKernel (E := E) r hr t • iteratedFDeriv ℝ k f (y - t))‖
        ≤ ∫ t : E, ‖bumpKernel (E := E) r hr t • iteratedFDeriv ℝ k f (x - t) -
            bumpKernel (E := E) r hr t • iteratedFDeriv ℝ k f (y - t)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t : E, bumpKernel (E := E) r hr t * (H * dist x y ^ β) := by
        refine integral_mono (hIntX.sub hIntY).norm (hK_int.mul_const _) fun t => ?_
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (bumpKernel_nonneg r hr t)]
        by_cases ht : t ∈ closedBall (0 : E) r
        · have hxt : x - t ∈ closedBall (0 : E) (R + r) := by
            rw [mem_closedBall_zero_iff]; exact (norm_sub_le x t).trans (add_le_add hxB (mem_closedBall_zero_iff.mp ht))
          have hyt : y - t ∈ closedBall (0 : E) (R + r) := by
            rw [mem_closedBall_zero_iff]; exact (norm_sub_le y t).trans (add_le_add hyB (mem_closedBall_zero_iff.mp ht))
          have hxtC : x - t ∈ closure (ball (0 : E) (R + r)) := by rw [closure_ball _ (by positivity)]; exact hxt
          have hytC : y - t ∈ closure (ball (0 : E) (R + r)) := by rw [closure_ball _ (by positivity)]; exact hyt
          rw [hAgreeClosed k le_rfl (x - t) hxt, hAgreeClosed k le_rfl (y - t) hyt]
          have hxy_t : x - t ≠ y - t := fun h => hxy (sub_left_inj.mp h)
          have hDist_eq : dist (x - t) (y - t) = dist x y := by simp [dist_eq_norm]
          refine mul_le_mul_of_nonneg_left ?_ (bumpKernel_nonneg r hr t)
          simpa [hDist_eq] using hBound.increment_le (x - t) hxtC (y - t) hytC hxy_t
        · have hKt : bumpKernel (E := E) r hr t = 0 :=
            image_eq_zero_of_notMem_tsupport (by rwa [bumpKernel_tsupport])
          simp [hKt]
      _ = H * dist x y ^ β := by rw [integral_mul_const, bumpKernel_integral, one_mul]

lemma mollify_bump_sub_norm_le_of_holder [CompleteSpace F] {r R β B : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hβ₀ : 0 < β) {f : E → F}
    (hf : ContDiff ℝ 0 f)
    (hGlob : HolderData (ball (0 : E) (R + r)) f 0 β B) {x : E} (hx : x ∈ closedBall (0 : E) R) :
    ‖mollify volume (bumpKernel (E := E) r hr) f x - f x‖ ≤ B * r ^ β := by
  obtain ⟨J, M, H, hBound, hSum⟩ := hGlob
  rw [Nat.zero_add, Finset.range_one, Finset.sum_singleton] at hSum
  have hM0 := hBound.M_nonneg 0 le_rfl
  have hB_nn : 0 ≤ B := by linarith [hBound.H_nonneg]
  have hH_le_B : H ≤ B := by linarith
  have hK_int : Integrable (bumpKernel (E := E) r hr) volume :=
    (bumpKernel_contDiff r hr).continuous.integrable_of_hasCompactSupport (bumpKernel_hasCompactSupport r hr)
  have hFx_int : Integrable (fun t : E => bumpKernel (E := E) r hr t • f x) volume := hK_int.smul_const (f x)
  have hInt : Integrable (fun t : E => bumpKernel (E := E) r hr t • f (x - t)) volume :=
    (((bumpKernel_contDiff r hr).continuous).smul (hf.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (bumpKernel_hasCompactSupport r hr).smul_right
  rw [mollify_bump_eq_translate_integral hr]
  have hSub_fx : (∫ t : E, bumpKernel (E := E) r hr t • f (x - t)) - f x =
      ∫ t : E, bumpKernel (E := E) r hr t • (f (x - t) - f x) := by
    have h1 : f x = ∫ t : E, bumpKernel (E := E) r hr t • f x := by
      rw [integral_smul_const, bumpKernel_integral, one_smul]
    conv_lhs => rhs; rw [h1]
    rw [← integral_sub hInt hFx_int]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only; rw [smul_sub]
  rw [hSub_fx]
  calc
    ‖∫ t : E, bumpKernel (E := E) r hr t • (f (x - t) - f x)‖
      ≤ ∫ t : E, ‖bumpKernel (E := E) r hr t • (f (x - t) - f x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : E, bumpKernel (E := E) r hr t * (B * r ^ β) := by
      refine integral_mono (hInt.sub hFx_int |>.congr (Eventually.of_forall fun t => (smul_sub _ _ _).symm)).norm
        (hK_int.mul_const _) fun t => ?_
      rw [norm_smul, Real.norm_of_nonneg (bumpKernel_nonneg r hr t)]
      by_cases ht : t ∈ closedBall (0 : E) r
      · by_cases ht0 : t = 0
        · subst ht0
          simp only [sub_zero, sub_self, norm_zero, mul_zero]
          exact mul_nonneg (bumpKernel_nonneg r hr 0) (mul_nonneg hB_nn (Real.rpow_nonneg hr.le _))
        · have hxB : x ∈ ball (0 : E) (R + r) := by
            rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp hx]
          have hxt : x - t ∈ closedBall (0 : E) (R + r) := by
            rw [mem_closedBall_zero_iff]; exact (norm_sub_le x t).trans (add_le_add (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp ht))
          have hxtC : x - t ∈ closure (ball (0 : E) (R + r)) := by
            rw [closure_ball _ (add_pos hR hr).ne']; exact hxt
          have hVal_xt : f (x - t) = J.value (x - t) := by
            by_cases hIn : x - t ∈ ball (0 : E) (R + r)
            · exact (J.value_eq hIn).symm
            · have hLim : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • (x - t)) atTop (𝓝 (x - t)) := by
                have h1 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
                  tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
                    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
                simpa using h1.smul_const (x - t)
              have hEv : ∀ᶠ n : ℕ in atTop, (1 - 1 / ((n : ℝ) + 2)) • (x - t) ∈ ball (0 : E) (R + r) := by
                refine Eventually.of_forall fun n => ?_
                have h1n_nn : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
                  rw [sub_nonneg, div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
                rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg h1n_nn]
                have hlt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
                calc (1 - 1 / ((n : ℝ) + 2)) * ‖x - t‖ ≤ (1 - 1 / ((n : ℝ) + 2)) * (R + r) :=
                    mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hxt) h1n_nn
                  _ < 1 * (R + r) := mul_lt_mul_of_pos_right hlt1 (add_pos hR hr)
                  _ = R + r := one_mul _
              have hJC : Tendsto (fun n : ℕ => J.value ((1 - 1 / ((n : ℝ) + 2)) • (x - t))) atTop (𝓝 (J.value (x - t))) := by
                have hc : ContinuousOn J.value (closure (ball (0 : E) (R + r))) := by
                  intro w hw
                  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) F Fin.elim0).continuous.continuousAt).comp_continuousWithinAt
                    (J.continuous 0 le_rfl w hw)
                refine (hc (x - t) hxtC).tendsto.comp ?_
                rw [tendsto_nhdsWithin_iff]
                exact ⟨hLim, hEv.mono fun _ hn => subset_closure hn⟩
              exact tendsto_nhds_unique (hf.continuous.tendsto (x - t) |>.comp hLim)
                (hJC.congr' (hEv.mono fun _ hn => J.value_eq hn))
          have hDiff0 : ‖f (x - t) - f x‖ = ‖J.jet 0 (x - t) - J.jet 0 x‖ := by
            rw [hVal_xt, ← J.value_eq hxB]
            refine le_antisymm ?_ ?_
            · have h1 : J.value (x - t) - J.value x = (J.jet 0 (x - t) - J.jet 0 x) Fin.elim0 := by
                simp [ClosedPatchJets.value]
              rw [h1]
              simpa using (J.jet 0 (x - t) - J.jet 0 x).le_opNorm Fin.elim0
            · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
              have hv : v = Fin.elim0 := Subsingleton.elim (α := Fin 0 → E) v Fin.elim0
              subst hv
              simp [ClosedPatchJets.value]
          have hDist_le : dist (x - t) x ≤ r := by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
            exact mem_closedBall_zero_iff.mp ht
          have hInc : ‖J.jet 0 (x - t) - J.jet 0 x‖ ≤ B * r ^ β := by
            have hne : x - t ≠ x := fun h => ht0 (sub_eq_self.mp h)
            calc ‖J.jet 0 (x - t) - J.jet 0 x‖ ≤ H * dist (x - t) x ^ β :=
                hBound.increment_le (x - t) hxtC x (subset_closure hxB) hne
              _ ≤ B * r ^ β := mul_le_mul hH_le_B (Real.rpow_le_rpow dist_nonneg hDist_le hβ₀.le)
                  (Real.rpow_nonneg dist_nonneg _) hB_nn
          rw [hDiff0]
          exact mul_le_mul_of_nonneg_left hInc (bumpKernel_nonneg r hr t)
      · have hKt : bumpKernel (E := E) r hr t = 0 :=
          image_eq_zero_of_notMem_tsupport (by rwa [bumpKernel_tsupport])
        simp [hKt]
    _ = B * r ^ β := by rw [integral_mul_const, bumpKernel_integral, one_mul]

lemma tsupport_mollify_bump_subset {r r₀ : ℝ} (hr : 0 < r) (_hr₀ : 0 ≤ r₀) {f : E → F}
    (hf : ∀ x : E, r₀ < ‖x‖ → f x = 0) :
    tsupport (mollify volume (bumpKernel (E := E) r hr) f) ⊆ closedBall (0 : E) (r₀ + r) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra hGt
  have hZero : mollify volume (bumpKernel (E := E) r hr) f x = 0 := by
    rw [mollify_bump_eq_translate_integral hr]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t => show _ = (0 : F) from ?_)
    by_cases ht : t ∈ closedBall (0 : E) r
    · have hxt : r₀ < ‖x - t‖ := by
        have h1 : ‖x‖ - ‖t‖ ≤ ‖x - t‖ := norm_sub_norm_le x t
        linarith [not_le.mp hGt, mem_closedBall_zero_iff.mp ht]
      dsimp only
      rw [hf (x - t) hxt, smul_zero]
    · have hKt : bumpKernel (E := E) r hr t = 0 :=
        image_eq_zero_of_notMem_tsupport (by rwa [bumpKernel_tsupport])
      dsimp only
      rw [hKt, zero_smul]
  exact hx hZero

lemma tendsto_mollify_bump_L2 [CompleteSpace F] {f : E → F} (hf : MemLp f 2 volume) :
    Tendsto (fun n : ℕ =>
      eLpNorm (fun x => mollify volume (bumpKernel (E := E) (1 / ((n : ℝ) + 1)) (by positivity)) f x - f x) 2 volume)
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hSubT : Tendsto (fun t : E => eLpNorm (fun x => f (x - t) - f x) 2 volume) (𝓝 0) (𝓝 0) := by
    have hn : Tendsto (fun t : E => -t) (𝓝 (0 : E)) (𝓝 0) := by
      simpa only [neg_zero] using continuous_neg.tendsto (0 : E)
    have ht := (Lemma03Translation.tendsto_eLpNorm_translate_sub volume (by norm_num) hf).comp hn
    refine ht.congr fun t => ?_
    simp [sub_eq_add_neg]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (ENNReal.tendsto_nhds_zero.mp hSubT ε hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
  refine ⟨N, fun n hn => ?_⟩
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hr : 0 < r := by positivity
  have hr_lt : r < δ := by
    refine lt_of_le_of_lt ?_ hN
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  have hSupp : Function.support (bumpKernel (E := E) r hr) ⊆ closedBall (0 : E) r := by
    rw [← bumpKernel_tsupport r hr]; exact subset_tsupport _
  refine eLpNorm_mollify_sub_le volume (bumpKernel_continuous r hr)
    (bumpKernel_hasCompactSupport r hr) (bumpKernel_nonneg r hr) (bumpKernel_integral r hr) hf ?_
  intro t ht
  have htB : dist t 0 < δ := by
    rw [dist_zero_right]
    exact (mem_closedBall_zero_iff.mp (hSupp ht)).trans_lt hr_lt
  exact hδ htB

lemma tendsto_mollify_bump_uniform_of_compactSupport [CompleteSpace F] {f : E → F}
    (hfC : Continuous f) (hfSupp : HasCompactSupport f) :
    Tendsto (fun n : ℕ => ⨆ x : E,
      ‖mollify volume (bumpKernel (E := E) (1 / ((n : ℝ) + 1)) (by positivity)) f x - f x‖)
      atTop (𝓝 0) := by
  have hUC : UniformContinuous f := hfSupp.uniformContinuous_of_continuous hfC
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hUC (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
  refine ⟨N, fun n hn => ?_⟩
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hr : 0 < r := by positivity
  have hr_lt : r < δ := by
    refine lt_of_le_of_lt ?_ hN
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  have hK_int : Integrable (bumpKernel (E := E) r hr) volume :=
    (bumpKernel_continuous r hr).integrable_of_hasCompactSupport (bumpKernel_hasCompactSupport r hr)
  have hPt : ∀ x : E, ‖mollify volume (bumpKernel (E := E) r hr) f x - f x‖ ≤ ε / 2 := by
    intro x
    have hInt : Integrable (fun t : E => bumpKernel (E := E) r hr t • f (x - t)) volume :=
      ((bumpKernel_continuous r hr).smul
        (hfC.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          (bumpKernel_hasCompactSupport r hr).smul_right
    have hFx_int : Integrable (fun t : E => bumpKernel (E := E) r hr t • f x) volume :=
      hK_int.smul_const (f x)
    rw [mollify_bump_eq_translate_integral hr]
    have hSub_fx : (∫ t : E, bumpKernel (E := E) r hr t • f (x - t)) - f x =
        ∫ t : E, bumpKernel (E := E) r hr t • (f (x - t) - f x) := by
      have h1 : f x = ∫ t : E, bumpKernel (E := E) r hr t • f x := by
        rw [integral_smul_const, bumpKernel_integral, one_smul]
      conv_lhs => rhs; rw [h1]
      rw [← integral_sub hInt hFx_int]
      refine integral_congr_ae (Eventually.of_forall fun t => by simp only [smul_sub])
    rw [hSub_fx]
    calc
      ‖∫ t : E, bumpKernel (E := E) r hr t • (f (x - t) - f x)‖
        ≤ ∫ t : E, ‖bumpKernel (E := E) r hr t • (f (x - t) - f x)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : E, bumpKernel (E := E) r hr t * (ε / 2) := by
        refine integral_mono (hInt.sub hFx_int |>.congr (Eventually.of_forall fun t => (smul_sub _ _ _).symm)).norm
          (hK_int.mul_const _) fun t => ?_
        by_cases ht : t ∈ closedBall (0 : E) r
        · have hDist : dist (x - t) x < δ := by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
            exact (mem_closedBall_zero_iff.mp ht).trans_lt hr_lt
          rw [norm_smul, Real.norm_of_nonneg (bumpKernel_nonneg r hr t)]
          have hNorm_diff : ‖f (x - t) - f x‖ ≤ ε / 2 := by
            simpa [dist_eq_norm] using (hδ hDist).le
          exact mul_le_mul_of_nonneg_left hNorm_diff (bumpKernel_nonneg r hr t)
        · have hKt : bumpKernel (E := E) r hr t = 0 :=
            image_eq_zero_of_notMem_tsupport (by rwa [bumpKernel_tsupport])
          simp [hKt]
      _ = ε / 2 := by rw [integral_mul_const, bumpKernel_integral, one_mul]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun x => norm_nonneg _)]
  exact lt_of_le_of_lt (ciSup_le hPt) (by linarith)

end BumpMollification

/-! ## Section 4: Dyadic-shell `L^p` bounds from polynomial decay -/

section DyadicDecay

lemma memLp_of_decay {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F]
    {f : E → F} {p : ℝ} (hp : 1 ≤ p) (hMeas : AEStronglyMeasurable f volume)
    {R C₀ D α : ℝ} (hR : 0 < R) (_hC₀ : 0 ≤ C₀) (hD : 0 ≤ D)
    (hDim : (Module.finrank ℝ E : ℝ) < p * α)
    (hIn : ∀ x : E, ‖x‖ ≤ R → ‖f x‖ ≤ C₀)
    (hOut : ∀ x : E, R ≤ ‖x‖ → ‖f x‖ ≤ D * ‖x‖ ^ (-α)) :
    MemLp f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := by simp [hp0]
  have hp_neTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨hMeas, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp_ne0 hp_neTop]
  simp only [ENNReal.toReal_ofReal hp0.le]
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_nn : 0 ≤ d := Nat.cast_nonneg _
  have hBallFin : volume (ball (0 : E) 1) < ⊤ := MeasureTheory.measure_ball_lt_top
  -- Split `ℝ^d = closedBall 0 R ∪ {x | R ≤ ‖x‖}`
  have hCov : (univ : Set E) = closedBall (0 : E) R ∪ ⋃ n : ℕ,
      (closedBall (0 : E) (R * (2 : ℝ) ^ (n + 1)) \ ball (0 : E) (R * (2 : ℝ) ^ n)) := by
    ext x
    simp only [mem_univ, mem_union, mem_closedBall_zero_iff, mem_iUnion, Set.mem_sdiff,
      true_iff]
    by_cases hx : ‖x‖ ≤ R
    · exact Or.inl hx
    · right
      have hx_gt : 1 < ‖x‖ / R := by rw [one_lt_div hR]; exact not_le.mp hx
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (‖x‖ / R) (by norm_num : (1 : ℝ) < 2)
      -- Pick minimal `n` with `‖x‖ < R * 2 ^ (n + 1)`
      have hEx : ∃ m : ℕ, ‖x‖ / R < (2 : ℝ) ^ m := ⟨N, hN⟩
      let m := Nat.find hEx
      have hm_lt : ‖x‖ / R < (2 : ℝ) ^ m := Nat.find_spec hEx
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
        rw [hm0, pow_zero] at hm_lt
        linarith
      refine ⟨m - 1, ?_, ?_⟩
      · have hEq : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
        rw [hEq]
        exact ((div_lt_iff₀' hR).mp hm_lt).le
      · rw [mem_ball_zero_iff, not_lt]
        have hm_min := Nat.find_min hEx (Nat.sub_lt hm_pos zero_lt_one)
        rw [not_lt] at hm_min
        calc R * (2 : ℝ) ^ (m - 1) ≤ R * (‖x‖ / R) := mul_le_mul_of_nonneg_left hm_min hR.le
          _ = ‖x‖ := by field_simp [hR.ne']
  have hIn_lt : ∫⁻ x in closedBall (0 : E) R, ‖f x‖ₑ ^ p ∂volume < ⊤ := by
    have hLe : ∀ x ∈ closedBall (0 : E) R, ‖f x‖ₑ ^ p ≤ ENNReal.ofReal (C₀ ^ p) := by
      intro x hx
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _)
        (hIn x (mem_closedBall_zero_iff.mp hx)) hp0.le)
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_closedBall fun x hx => hLe x hx) ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top MeasureTheory.measure_closedBall_lt_top
  -- Geometric bound on dyadic shells
  let q : ℝ := (2 : ℝ) ^ (d - p * α)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hDim)
  let C_shell : ℝ := (D * R ^ (-α)) ^ p * (R * 2) ^ d
  have hC_shell_nn : 0 ≤ C_shell := by positivity
  have hShell_le (n : ℕ) :
      ∫⁻ x in closedBall (0 : E) (R * (2 : ℝ) ^ (n + 1)) \ ball (0 : E) (R * (2 : ℝ) ^ n),
          ‖f x‖ₑ ^ p ∂volume
        ≤ ENNReal.ofReal C_shell * volume (ball (0 : E) 1) * (ENNReal.ofReal q) ^ n := by
    let S_n := closedBall (0 : E) (R * (2 : ℝ) ^ (n + 1)) \ ball (0 : E) (R * (2 : ℝ) ^ n)
    have hS_meas : MeasurableSet S_n := measurableSet_closedBall.diff measurableSet_ball
    have hPt : ∀ x ∈ S_n,
        ‖f x‖ₑ ^ p ≤ ENNReal.ofReal ((D * (R * (2 : ℝ) ^ n) ^ (-α)) ^ p) := by
      intro x hx
      have hx_ge : R * (2 : ℝ) ^ n ≤ ‖x‖ := by
        simpa [mem_ball_zero_iff] using hx.2
      have hx_geR : R ≤ ‖x‖ := by
        calc R = R * (2 : ℝ) ^ (0 : ℕ) := by ring
          _ ≤ R * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by norm_num) (Nat.zero_le n)) hR.le
          _ ≤ ‖x‖ := hx_ge
      have hα_nn : 0 ≤ α := by
        have hdp : 0 < p * α := lt_of_le_of_lt hd_nn hDim
        exact (mul_pos_iff.mp hdp).elim (fun h => h.2.le) (fun h => absurd h.1 (not_lt.mpr hp0.le))
      have hPow_le : ‖x‖ ^ (-α) ≤ (R * (2 : ℝ) ^ n) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hx_ge (neg_nonpos.mpr hα_nn)
      have hFx_le : ‖f x‖ ≤ D * (R * (2 : ℝ) ^ n) ^ (-α) :=
        (hOut x hx_geR).trans (mul_le_mul_of_nonneg_left hPow_le hD)
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hFx_le hp0.le)
    have hVol : volume S_n ≤ ENNReal.ofReal ((R * (2 : ℝ) ^ (n + 1)) ^ d) * volume (ball (0 : E) 1) := by
      refine (measure_mono sdiff_subset).trans_eq ?_
      dsimp only [d]
      rw [MeasureTheory.Measure.addHaar_closedBall volume (0 : E) (r := R * (2 : ℝ) ^ (n + 1)) (by positivity),
        Real.rpow_natCast]
    calc
      ∫⁻ x in S_n, ‖f x‖ₑ ^ p ∂volume
        ≤ ∫⁻ _ in S_n, ENNReal.ofReal ((D * (R * (2 : ℝ) ^ n) ^ (-α)) ^ p) ∂volume :=
          setLIntegral_mono' hS_meas hPt
      _ = ENNReal.ofReal ((D * (R * (2 : ℝ) ^ n) ^ (-α)) ^ p) * volume S_n := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((D * (R * (2 : ℝ) ^ n) ^ (-α)) ^ p) *
            (ENNReal.ofReal ((R * (2 : ℝ) ^ (n + 1)) ^ d) * volume (ball (0 : E) 1)) :=
          mul_le_mul_of_nonneg_left hVol (by positivity)
      _ = ENNReal.ofReal ((D * (R * (2 : ℝ) ^ n) ^ (-α)) ^ p * (R * (2 : ℝ) ^ (n + 1)) ^ d) *
            volume (ball (0 : E) 1) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (C_shell * q ^ n) * volume (ball (0 : E) 1) := by
          congr 2
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
            Real.mul_rpow hR.le (pow_nonneg (by norm_num) n),
            Real.mul_rpow hR.le (pow_nonneg (by norm_num) (n + 1)),
            Real.mul_rpow (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg (pow_nonneg (by norm_num) n) _),
            ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_natCast (2 : ℝ) (n + 1),
            ← Real.rpow_mul hR.le, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
          have h2_d : (2 : ℝ) ^ (↑(n + 1) * d) = 2 ^ d * (2 : ℝ) ^ ((n : ℝ) * d) := by
            push_cast [Nat.cast_add, Nat.cast_one]
            rw [add_mul, one_mul, Real.rpow_add (by norm_num)]
            ring
          have h2_q : q ^ n = (2 : ℝ) ^ ((n : ℝ) * d) * (2 : ℝ) ^ (-(n : ℝ) * p * α) := by
            dsimp only [q]
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (d - p * α)) n, ← Real.rpow_mul (by norm_num)]
            rw [← Real.rpow_add (by norm_num)]
            congr 1; ring
          have hR2 : (R * 2) ^ d = R ^ d * 2 ^ d := Real.mul_rpow hR.le (by norm_num)
          dsimp only [C_shell]
          rw [h2_d, h2_q, hR2, Real.mul_rpow (by positivity) (Real.rpow_nonneg hR.le _),
            ← Real.rpow_mul hR.le]
          ring
      _ = ENNReal.ofReal C_shell * volume (ball (0 : E) 1) * (ENNReal.ofReal q) ^ n := by
          rw [ENNReal.ofReal_mul hC_shell_nn, ← ENNReal.ofReal_pow hq_pos.le]
          ring
  have hUnion_lt : ∫⁻ x in ⋃ n : ℕ,
      (closedBall (0 : E) (R * (2 : ℝ) ^ (n + 1)) \ ball (0 : E) (R * (2 : ℝ) ^ n)),
        ‖f x‖ₑ ^ p ∂volume < ⊤ := by
    calc
      ∫⁻ x in ⋃ n : ℕ,
          (closedBall (0 : E) (R * (2 : ℝ) ^ (n + 1)) \ ball (0 : E) (R * (2 : ℝ) ^ n)),
            ‖f x‖ₑ ^ p ∂volume
        ≤ ∑' n : ℕ, ∫⁻ x in closedBall (0 : E) (R * (2 : ℝ) ^ (n + 1)) \ ball (0 : E) (R * (2 : ℝ) ^ n),
            ‖f x‖ₑ ^ p ∂volume := lintegral_iUnion_le _ _
      _ ≤ ∑' n : ℕ, (ENNReal.ofReal C_shell * volume (ball (0 : E) 1) * (ENNReal.ofReal q) ^ n) :=
          ENNReal.tsum_le_tsum hShell_le
      _ = (ENNReal.ofReal C_shell * volume (ball (0 : E) 1)) * ∑' n : ℕ, (ENNReal.ofReal q) ^ n := by
          rw [ENNReal.tsum_mul_left]
      _ < ⊤ := by
          refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBallFin) ?_
          rw [ENNReal.tsum_geometric, ENNReal.inv_lt_top]
          rw [← ENNReal.ofReal_one, tsub_pos_iff_lt]
          exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hq_lt1
  calc
    ∫⁻ x : E, ‖f x‖ₑ ^ p ∂volume
      = ∫⁻ x in (univ : Set E), ‖f x‖ₑ ^ p ∂volume := (setLIntegral_univ _).symm
    _ ≤ (∫⁻ x in closedBall (0 : E) R, ‖f x‖ₑ ^ p ∂volume) +
          (∫⁻ x in ⋃ n : ℕ, (closedBall (0 : E) (R * (2 : ℝ) ^ (n + 1)) \ ball (0 : E) (R * (2 : ℝ) ^ n)),
            ‖f x‖ₑ ^ p ∂volume) := by
        conv_lhs => rw [hCov]
        exact lintegral_union_le _ _ _
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hIn_lt, hUnion_lt⟩

end DyadicDecay

end

end DropFormation.Manuscript.AppA.Lemma05Hestenes
